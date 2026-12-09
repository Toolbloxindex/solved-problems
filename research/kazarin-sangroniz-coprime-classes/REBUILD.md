# Build the paper

Extract the source archive into a directory containing the paper sources. Run `nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error -file-line-error kazarin-sangroniz-coprime-classes.tex`. The build uses LuaLaTeX, BibTeX, and Latin Modern Roman. The template and resolved bibliography are included. The final PDF is also available on the article's DOI record.
