# Rebuilding the article

Extract the sources into a directory of your choice. From that directory, run `latexmk -lualatex -interaction=nonstopmode -halt-on-error bona-lackner-sagan-skew-merged-lis.tex` with LuaLaTeX, BibTeX, Latin Modern and the packages listed in `paper-standard.tex`. The archive contains the manuscript, bibliography and the generated TeX inputs needed to build the cited edition.
