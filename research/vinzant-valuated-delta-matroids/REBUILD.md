# Build the paper

Extract the source archive. With LuaLaTeX, BibTeX, and latexmk installed, run the following.

~~~sh
nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error vinzant-valuated-delta-matroids.tex
~~~

The source archive contains the DOI, rendered metadata and checked bibliography. The separate replay archive includes the Lean formalization and exact-arithmetic data.
