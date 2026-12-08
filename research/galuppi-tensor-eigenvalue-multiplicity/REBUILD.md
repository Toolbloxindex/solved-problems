# Rebuild the paper

The LaTeX source archive includes the article, the template inputs, the verified bibliography and the paper metadata. Run from the unpacked source directory.

~~~sh
latexmk -lualatex -interaction=nonstopmode -halt-on-error galuppi-tensor-eigenvalue-multiplicity.tex
~~~

The paper gives the complete proof and the commands for replaying the exact examples from the companion archive.
