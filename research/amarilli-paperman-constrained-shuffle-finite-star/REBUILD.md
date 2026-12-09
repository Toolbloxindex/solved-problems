# Build the paper

Extract the source archive. With LuaLaTeX, latexmk, BibTeX, and Latin Modern fonts installed, run the following command next to the LaTeX source.

    latexmk -lualatex -interaction=nonstopmode -halt-on-error amarilli-paperman-constrained-shuffle-finite-star.tex

The archive includes the generated metadata and verified bibliography. The accompanying replay archive has separate verification instructions.
