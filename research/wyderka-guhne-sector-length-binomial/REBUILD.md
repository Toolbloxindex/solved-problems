# Build the article from source

The source archive contains the LuaLaTeX article, bibliography, verified bibliography and generated metadata. Run `latexmk -lualatex -interaction=nonstopmode -halt-on-error wyderka-guhne-sector-length-binomial.tex` from the directory containing the extracted sources. The build uses LuaLaTeX, BibTeX and Latin Modern fonts. For the computational checks, unpack the companion replay archive and follow `REPLAY.md`.
