# Rebuild the paper

Extract the source archive. With LuaLaTeX, latexmk and BibTeX installed, run the following command at its root.

    nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error mozgovoy-refined-b-conjecture.tex

The generated paper-standard files and verified bibliography are included. The PDF text is reproducible. Build-time fields in the PDF may vary by installation.
