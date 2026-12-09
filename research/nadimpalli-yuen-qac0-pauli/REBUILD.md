# Build the paper

Extract the source archive, then run:

~~~sh
nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error nadimpalli-yuen-qac0-pauli.tex
~~~

LuaLaTeX, latexmk and BibTeX are required. The archive includes the generated metadata macros and checked bibliography.
