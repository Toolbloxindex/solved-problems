# Build the paper

Extract the source archive. With LuaLaTeX, latexmk, BibTeX and Latin Modern fonts installed, run the following next to the LaTeX source.

    nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error ayyer-disordered-asymmetric-glauber-partition-function.tex

The archive includes the generated metadata and verified bibliography. The accompanying replay archive has separate verification instructions.
