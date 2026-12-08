# Build the paper from source

Unpack the LaTeX source archive. It contains the metadata, the article, the scripted template's rendered macros, and the verified bibliography. Run LuaLaTeX and BibTeX using latexmk.

    latexmk -lualatex -halt-on-error -interaction=nonstopmode nasybullov-quandle-orbit-series-tree.tex

The companion replay archive contains the finite certificate, its input tables and instructions for rerunning the verification.
