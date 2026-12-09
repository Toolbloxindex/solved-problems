# Build the article from source

The source archive contains the LuaLaTeX article, bibliography, verified bibliography and generated metadata. Run `latexmk -lualatex -interaction=nonstopmode -halt-on-error three-qubit-two-body-sector-lengths.tex` from the directory containing the extracted sources. The build uses LuaLaTeX, BibTeX, TikZ and Latin Modern fonts. For the computational checks, unpack the companion replay archive and follow `REPLAY.md`.
