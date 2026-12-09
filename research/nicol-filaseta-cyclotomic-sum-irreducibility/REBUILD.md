# Build the paper from the source archive

Extract the source archive into a directory and run LuaLaTeX with BibTeX.

```sh
nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error nicol-filaseta-cyclotomic-sum-irreducibility.tex
```

The verified bibliography and generated template inputs are packaged with the manuscript. See the Verification appendix for the separately archived checks.
