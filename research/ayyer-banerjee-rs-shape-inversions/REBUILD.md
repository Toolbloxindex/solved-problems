# Build the paper from source

Unpack the LaTeX source archive, then run the following command at its root with LuaLaTeX, latexmk and BibTeX installed.

    nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error ayyer-banerjee-rs-shape-inversions.tex

The companion replay archive provides the executable checks and the data described in the paper. Its SHA-256 is printed in the paper.
