# Rebuild the paper

The source archive includes the article, the class setup, the generated publication fields and the verified BibTeX file. From the extracted directory, run the following with LuaLaTeX, BibTeX and latexmk installed.

    latexmk -lualatex -interaction=nonstopmode warnaar-zudilin-qrious-positivity-unimodality.tex

The companion replay archive contains the exact arithmetic and numerical cross-checks.
