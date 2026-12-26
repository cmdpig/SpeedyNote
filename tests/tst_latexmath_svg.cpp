#include <QDir>
#include <QFile>
#include <QFileInfo>
#include <QFont>
#include <QGuiApplication>
#include <QPainterPath>
#include <QRawFont>
#include <QProcess>
#include <QRegularExpression>
#include <QStandardPaths>
#include <QTemporaryDir>
#include <QTest>
#include <QCryptographicHash>
#include <QVector>

#include "LatexMath.h"

namespace {

struct ToolResult {
    int exitCode = -1;
    QString stdOut;
    QString stdErr;
};

ToolResult runTool(const QString& program, const QStringList& args,
                   const QString& workDir)
{
    QProcess p;
    p.setWorkingDirectory(workDir);
    p.start(program, args, QIODevice::ReadOnly);
    if (!p.waitForFinished(60000))
        return ToolResult{-1, QString(), QStringLiteral("timed out")};
    return ToolResult{int(p.exitCode()),
                      QString::fromLocal8Bit(p.readAllStandardOutput()),
                      QString::fromLocal8Bit(p.readAllStandardError())};
}

// Extract bytes passed to Tj/TJ operators inside PDF BT..ET text blocks.
// Supports PDF literal strings (with nested parentheses and escapes) and
// hexadecimal strings.
QVector<unsigned char> extractPdfTextBytes(const QByteArray& pdf)
{
    QVector<unsigned char> out;
    int pos = 0;
    auto isDelim = [](char c) {
        return c == '(' || c == ')' || c == '<' || c == '>' || c == '['
            || c == ']' || c == '/' || c == '%';
    };
    auto isSpace = [](char c) {
        return c == ' ' || c == '\n' || c == '\r' || c == '\t' || c == '\f'
            || c == '\0';
    };

    auto parseLiteral = [&](int& i) {
        QByteArray bytes;
        ++i; // skip '('
        int depth = 1;
        while (i < pdf.size() && depth > 0) {
            char c = pdf[i];
            if (c == '\\') {
                ++i;
                if (i >= pdf.size())
                    break;
                char n = pdf[i];
                if (n >= '0' && n <= '7') {
                    int val = n - '0';
                    int cnt = 1;
                    while (cnt < 3 && i + 1 < pdf.size()
                           && pdf[i + 1] >= '0' && pdf[i + 1] <= '7') {
                        val = val * 8 + (pdf[i + 1] - '0');
                        ++i;
                        ++cnt;
                    }
                    bytes.append(char(val));
                    ++i;
                    continue;
                }
                if (n == 'n') bytes.append('\n');
                else if (n == 'r') bytes.append('\r');
                else if (n == 't') bytes.append('\t');
                else if (n == 'b') bytes.append('\b');
                else if (n == 'f') bytes.append('\f');
                else if (n == '\n') { ++i; continue; }
                else if (n == '\r') {
                    if (i + 1 < pdf.size() && pdf[i + 1] == '\n')
                        ++i;
                    ++i;
                    continue;
                } else bytes.append(n);
                ++i;
                continue;
            }
            if (c == '(') {
                ++depth;
                bytes.append(c);
            } else if (c == ')') {
                --depth;
                if (depth == 0) {
                    ++i;
                    break;
                }
                bytes.append(c);
            } else {
                bytes.append(c);
            }
            ++i;
        }
        return bytes;
    };

    while (pos < pdf.size()) {
        int bt = pdf.indexOf("BT", pos);
        if (bt < 0)
            break;
        int et = pdf.indexOf("ET", bt + 2);
        if (et < 0)
            break;
        pos = et + 2;
        // Ensure BT/ET are standalone tokens.
        if ((bt > 0 && !isSpace(pdf[bt - 1]) && !isDelim(pdf[bt - 1]))
            || (bt + 2 < pdf.size() && !isSpace(pdf[bt + 2]) && !isDelim(pdf[bt + 2])))
            continue;

        QByteArray pendingStrings;
        QByteArray accumulated;
        auto flushShow = [&]() {
            accumulated += pendingStrings;
            pendingStrings.clear();
        };
        int i = bt + 2;
        while (i < et) {
            char c = pdf[i];
            if (isSpace(c)) {
                ++i;
                continue;
            }
            if (c == '%') {
                while (i < et && pdf[i] != '\n' && pdf[i] != '\r')
                    ++i;
                continue;
            }
            if (c == '(') {
                pendingStrings += parseLiteral(i);
                continue;
            }
            if (c == '<' && !(i + 1 < pdf.size() && pdf[i + 1] == '<')) {
                ++i;
                QByteArray hex;
                while (i < et && pdf[i] != '>') {
                    if (!isSpace(pdf[i]))
                        hex.append(pdf[i]);
                    ++i;
                }
                ++i;
                if (hex.size() % 2 == 1)
                    hex.append('0');
                pendingStrings += QByteArray::fromHex(hex);
                continue;
            }
            if (c == '[' || c == ']') {
                ++i;
                continue;
            }
            if (isDelim(c)) {
                pendingStrings.clear();
                ++i;
                continue;
            }
            int start = i;
            while (i < et && !isSpace(pdf[i]) && !isDelim(pdf[i]))
                ++i;
            QByteArray tok = pdf.mid(start, i - start);
            if (tok == "Tj" || tok == "TJ" || tok == "'" || tok == "\"") {
                flushShow();
            } else if (tok == "BT" || tok == "Tf" || tok == "Td" || tok == "TD"
                       || tok == "Tm" || tok == "TL" || tok == "Ts"
                       || tok == "Tc" || tok == "Tw" || tok == "Tz") {
                pendingStrings.clear();
            }
        }
        for (char b : accumulated)
            out.append(static_cast<unsigned char>(b));
    }
    return out;
}

QByteArray pathToD(const QPainterPath& p)
{
    QByteArray d;
    const auto num = [](qreal v) { return QByteArray::number(v, 'f', 6); };
    for (int i = 0; i < p.elementCount(); ) {
        const auto e = p.elementAt(i);
        if (e.type == QPainterPath::MoveToElement) {
            if (!d.isEmpty())
                d += "Z ";
            d += "M " + num(e.x) + " " + num(e.y) + " ";
            ++i;
        } else if (e.type == QPainterPath::LineToElement) {
            d += "L " + num(e.x) + " " + num(e.y) + " ";
            ++i;
        } else if (e.type == QPainterPath::CurveToElement) {
            d += "C " + num(e.x) + " " + num(e.y) + " "
               + num(p.elementAt(i + 1).x) + " " + num(p.elementAt(i + 1).y)
               + " " + num(p.elementAt(i + 2).x) + " "
               + num(p.elementAt(i + 2).y) + " ";
            i += 3;
        } else {
            ++i;
        }
    }
    if (!d.isEmpty())
        d += "Z";
    return d;
}

QByteArray buildCanonicalSvg(const QVector<QPainterPath>& glyphs)
{
    QByteArray svg =
        "<svg xmlns=\"http://www.w3.org/2000/svg\" version=\"1.1\" "
        "width=\"20000\" height=\"4000\" viewBox=\"0 0 20000 4000\">\n";
    for (int i = 0; i < glyphs.size(); ++i) {
        svg += "  <path transform=\"translate("
            + QByteArray::number((i % 20) * 1000) + " "
            + QByteArray::number((i / 20) * 1000) + ")\" d=\""
            + pathToD(glyphs.at(i)) + "\"/>\n";
    }
    svg += "</svg>\n";
    return svg;
}

QByteArray sha256Hex(const QByteArray& bytes)
{
    return QCryptographicHash::hash(bytes, QCryptographicHash::Sha256).toHex();
}

} // namespace

class TestLatexMathSvg : public QObject
{
    Q_OBJECT

private:
    bool m_toolsAvailable = false;

    void requireTools()
    {
        if (!m_toolsAvailable)
            QSKIP("pdflatex, pdffonts, mutool and kpsewhich are required for "
                  "standard LaTeX SVG reference generation");
    }

private slots:
    void initTestCase()
    {
        for (const char* tool : {"pdflatex", "pdffonts", "mutool", "kpsewhich"}) {
            const QString path =
                QStandardPaths::findExecutable(QString::fromLatin1(tool));
            if (path.isEmpty())
                return;
        }
        m_toolsAvailable = true;
    }

    void testMathbbMatchesStandardLatex_data()
    {
        QTest::addColumn<QString>("texBody");
        QTest::newRow("single_R") << QStringLiteral("\\mathbb{R}");
        QTest::newRow("regression_caps") << QStringLiteral("\\mathbb{RNZCHPQK}");
        QTest::newRow("all_caps")
            << QStringLiteral("\\mathbb{ABCDEFGHIJKLMNOPQRSTUVWXYZ}");
        QTest::newRow("with_Bbbk")
            << QStringLiteral("\\mathbb{QRSTUVWXYZ}\\Bbbk\\mathbb{XYZ}");
    }

    void testMathbbMatchesStandardLatex()
    {
        requireTools();
        QFETCH(QString, texBody);

        QTemporaryDir dir;
        QVERIFY2(dir.isValid(), "temporary directory allocation failed");
        const QString work = dir.path();

        // 1. Standard LaTeX reference: pdflatex -> PDF.
        const QString tex = QStringLiteral(
            "\\documentclass[preview,border=0pt]{standalone}\n"
            "\\usepackage{amsmath,amssymb}\n"
            "\\begin{document}\n$%1$\n\\end{document}\n").arg(texBody);
        QFile texFile(work + QStringLiteral("/ref.tex"));
        QVERIFY(texFile.open(QIODevice::WriteOnly));
        texFile.write(tex.toUtf8());
        texFile.close();

        const ToolResult pdflatex =
            runTool(QStringLiteral("pdflatex"),
                    {QStringLiteral("-interaction=nonstopmode"),
                     QStringLiteral("-halt-on-error"),
                     QStringLiteral("ref.tex")}, work);
        QCOMPARE(pdflatex.exitCode, 0);
        QVERIFY(QFileInfo::exists(work + QStringLiteral("/ref.pdf")));

        // Confirm pdflatex embedded AMS MSBM10 and resolve the exact TeX Type1
        // font file used by LaTeX on this system.
        const ToolResult pdfFonts = runTool(
            QStringLiteral("pdffonts"), {QStringLiteral("ref.pdf")}, work);
        QCOMPARE(pdfFonts.exitCode, 0);
        const QStringList fontLines = pdfFonts.stdOut.split('\n');
        QStringList fontNames;
        bool seenSeparator = false;
        for (const QString& line : fontLines) {
            const QString trimmed = line.trimmed();
            if (trimmed.startsWith(QStringLiteral("---"))) {
                seenSeparator = true;
                continue;
            }
            if (seenSeparator && !trimmed.isEmpty())
                fontNames.append(trimmed.section(QRegularExpression("\\s+"), 0, 0));
        }
        QCOMPARE(fontNames.size(), 1);
        QString baseFont = fontNames.first();
        if (baseFont.contains(QLatin1Char('+')))
            baseFont = baseFont.section(QLatin1Char('+'), 1);
        QCOMPARE(baseFont.toUpper(), QStringLiteral("MSBM10"));

        const ToolResult kpse = runTool(
            QStringLiteral("kpsewhich"), {QStringLiteral("msbm10.pfb")}, work);
        QCOMPARE(kpse.exitCode, 0);
        const QString pfbPath = kpse.stdOut.trimmed();
        QVERIFY2(QFileInfo::exists(pfbPath),
                 qPrintable(QStringLiteral("msbm10.pfb not found: ") + pfbPath));

        // 2. Uncompress PDF streams and read LaTeX's actual typeset glyph codes.
        const ToolResult clean = runTool(
            QStringLiteral("mutool"),
            {QStringLiteral("clean"), QStringLiteral("-d"),
             QStringLiteral("ref.pdf"), QStringLiteral("ref_clean.pdf")}, work);
        QCOMPARE(clean.exitCode, 0);
        QFile pdfFile(work + QStringLiteral("/ref_clean.pdf"));
        QVERIFY(pdfFile.open(QIODevice::ReadOnly));
        const QVector<unsigned char> pdfCodes = extractPdfTextBytes(pdfFile.readAll());
        QVERIFY(!pdfCodes.isEmpty());

        const QRawFont refFont(pfbPath, 1000.0, QFont::PreferNoHinting);
        QVERIFY(refFont.isValid());
        QVector<QPainterPath> expectedGlyphs;
        for (unsigned char code : pdfCodes) {
            const QVector<quint32> ids =
                refFont.glyphIndexesForString(QString(QChar(code)));
            QVERIFY(ids.size() == 1);
            QVERIFY(ids.first() != 0);
            expectedGlyphs.append(refFont.pathForGlyph(ids.first()));
        }

        // 3. SpeedyNote side: production parser font & glyph mapping via textRuns.
        QFont base;
        base.setPixelSize(32);
        const QVector<QPair<QFont, QString>> runs =
            LatexMath::textRuns(texBody, base);
        QVector<QPainterPath> actualGlyphs;
        for (const auto& run : runs) {
            QFont f = run.first;
            f.setPixelSize(1000);
            f.setHintingPreference(QFont::PreferNoHinting);
            f.setBold(false);
            f.setItalic(false);
            const QRawFont raw = QRawFont::fromFont(f);
            QVERIFY2(raw.isValid(), qPrintable(raw.familyName()));
            const QVector<quint32> ids = raw.glyphIndexesForString(run.second);
            QVERIFY(ids.size() == 1);
            QVERIFY(ids.first() != 0);
            actualGlyphs.append(raw.pathForGlyph(ids.first()));
        }

        QCOMPARE(actualGlyphs.size(), expectedGlyphs.size());

        // 4. Generate two SVG documents and compare their SHA-256 hashes.
        const QByteArray expectedSvg = buildCanonicalSvg(expectedGlyphs);
        const QByteArray actualSvg = buildCanonicalSvg(actualGlyphs);
        const QByteArray expectedHash = sha256Hex(expectedSvg);
        const QByteArray actualHash = sha256Hex(actualSvg);
        if (actualHash != expectedHash) {
            dir.setAutoRemove(false);
            QFile e(dir.path() + QStringLiteral("/expected.svg")),
                a(dir.path() + QStringLiteral("/actual.svg"));
            e.open(QIODevice::WriteOnly); e.write(expectedSvg); e.close();
            a.open(QIODevice::WriteOnly); a.write(actualSvg); a.close();
            int firstDiff = -1;
            for (int i = 0; i < expectedGlyphs.size(); ++i) {
                if (pathToD(expectedGlyphs[i]) != pathToD(actualGlyphs[i])) {
                    firstDiff = i;
                    break;
                }
            }
            qWarning() << "SVG mismatch saved under" << dir.path()
                       << "first differing glyph index:" << firstDiff
                       << "expected hash:" << expectedHash
                       << "actual hash:" << actualHash;
        }
        QCOMPARE(actualHash, expectedHash);
    }

    void testHashDetectsWrongMathbbFont()
    {
        requireTools();
        const ToolResult kpseLm = runTool(
            QStringLiteral("kpsewhich"),
            {QStringLiteral("latinmodern-math.otf")}, QDir::tempPath());
        QCOMPARE(kpseLm.exitCode, 0);
        const QString lmPath = kpseLm.stdOut.trimmed();
        QVERIFY(QFileInfo::exists(lmPath));

        QTemporaryDir dir;
        QVERIFY(dir.isValid());
        const QString work = dir.path();
        QFile texFile(work + QStringLiteral("/ref.tex"));
        QVERIFY(texFile.open(QIODevice::WriteOnly));
        texFile.write("\\documentclass[preview,border=0pt]{standalone}\n"
                      "\\usepackage{amsmath,amssymb}\n"
                      "\\begin{document}$\\mathbb{R}$\\end{document}\n");
        texFile.close();
        QCOMPARE(runTool(QStringLiteral("pdflatex"),
                         {QStringLiteral("-interaction=nonstopmode"),
                          QStringLiteral("ref.tex")}, work).exitCode, 0);
        QCOMPARE(runTool(QStringLiteral("mutool"),
                         {QStringLiteral("clean"), QStringLiteral("-d"),
                          QStringLiteral("ref.pdf"), QStringLiteral("ref_clean.pdf")},
                         work).exitCode, 0);
        QFile pdfFile(work + QStringLiteral("/ref_clean.pdf"));
        QVERIFY(pdfFile.open(QIODevice::ReadOnly));
        const auto codes = extractPdfTextBytes(pdfFile.readAll());
        QCOMPARE(codes.size(), 1);

        const ToolResult kpseMsbm = runTool(
            QStringLiteral("kpsewhich"), {QStringLiteral("msbm10.pfb")}, work);
        const QRawFont msbmFont(kpseMsbm.stdOut.trimmed(), 1000.0,
                                QFont::PreferNoHinting);
        const QRawFont lmFont(lmPath, 1000.0, QFont::PreferNoHinting);

        const auto refIds = msbmFont.glyphIndexesForString(QString(QChar(codes[0])));
        QVERIFY(refIds.size() == 1);
        const QVector<QPainterPath> expected{msbmFont.pathForGlyph(refIds[0])};

        // Wrong font: Latin Modern Math's Unicode U+211D glyph, not AMS msbm R.
        const auto wrongIds = lmFont.glyphIndexesForString(QString(QChar(0x211D)));
        QVERIFY(wrongIds.size() == 1);
        const QVector<QPainterPath> wrong{lmFont.pathForGlyph(wrongIds[0])};

        QVERIFY(sha256Hex(buildCanonicalSvg(wrong))
                != sha256Hex(buildCanonicalSvg(expected)));
    }
};

int main(int argc, char** argv)
{
    qputenv("QT_QPA_PLATFORM", "offscreen");
    QGuiApplication app(argc, argv);
    TestLatexMathSvg tc;
    return QTest::qExec(&tc, argc, argv);
}

#include "tst_latexmath_svg.moc"
