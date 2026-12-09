# Rebuild the paper

Extract the source archive in a clean directory and run LuaLaTeX with BibTeX:

~~~sh
nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error vippathalla-chan-kashyap-fls-omniscience.tex
~~~

The archive contains the compiled metadata input and the verified bibliography used in the original build. The separate replay archive contains the data and code.
