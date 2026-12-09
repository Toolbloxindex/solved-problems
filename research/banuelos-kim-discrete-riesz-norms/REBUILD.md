# Rebuild the paper

Extract the source archive, and run the following with LuaLaTeX, BibTeX and latexmk installed.

~~~sh
latexmk -lualatex -interaction=nonstopmode -halt-on-error banuelos-kim-discrete-riesz-norms.tex
~~~

This builds the paper from the article, the template, the rendered metadata and the verified bibliography shipped with the sources. The replay archive is separate and has its SHA-256 printed in the paper.
