# Build the paper from the source archive

Extract the source archive into a directory. From that directory run LuaLaTeX and BibTeX using latexmk.

```sh
nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error mulcahy-sinclair-malnormal-matrices.tex
```

The verified bibliography and generated template inputs are packaged with the manuscript. See the paper's Verification appendix for the separately archived numerical checks.
