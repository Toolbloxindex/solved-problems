# Rebuilding the article

Extract the source archive, then run

    nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error andruskiewitsch-post-nichols-noetherian.tex

The archive contains the manuscript, its BibTeX files and the generated LaTeX declarations. The article is set with LuaLaTeX, BibTeX and Latin Modern.
