# Rebuild the paper

The [included PDF](paper.pdf) is ready to read. Use a disposable copy of this directory to rebuild the [source](paper.tex). The official JMLR preprint format is used without an author line. This is an independent manuscript.

The unmodified [JMLR style](https://github.com/JmlrOrg/jmlr-style-file/blob/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty) must be beside the source. Obtain that one file from the upstream project. Its SHA-256 is `a430a875d561235951800e4e21d2631e18ddf0b369646ec276f43ea5080f27c3`. The build script checks it before invoking TeX.

Use Tectonic 0.17.0 on PATH and Python 3.11 or later. The PDF checker needs the packages in [requirements.txt](requirements.txt). In a prepared environment, from this directory on a POSIX shell, run

~~~sh
curl -fsSL https://raw.githubusercontent.com/JmlrOrg/jmlr-style-file/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty -o jmlr2e.sty
export SOURCE_DATE_EPOCH=1798761600
python3 -B build.py paper.tex --output rebuilt.pdf
python3 -B check_pdf.py rebuilt.pdf
~~~

For an offline build after the TeX resources and style are present, add `--cached` to the build command. The release was built with cached resources on Windows and with the epoch above. Other TeX bundles or platforms can change the bytes. Check the diagnostics and inspect the rendered pages. The release PDF has 11 US Letter pages, two tables and a blank author field.

The helper scripts and blank starter retain the [toolkit notice](STYLE-LICENSE). See the [project notice](../NOTICE.md) for the scope of the licenses and [reproduction guide](../REPRODUCE.md) for the mathematics.
