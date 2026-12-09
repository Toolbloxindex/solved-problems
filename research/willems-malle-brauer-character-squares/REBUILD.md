# Rebuild the paper

Extract the source archive into a fresh directory. It contains the LaTeX article, generated metadata and bibliography, plus the input BibTeX file. Run LuaLaTeX, BibTeX, and LuaLaTeX twice on the article basename, or run `latexmk -lualatex` on the article. The bibliography uses the `alpha` style. The separate replay archive contains the character-table checks and exact finite computations.
