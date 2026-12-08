# Build the paper

Extract the source archive and run:

```sh
latexmk -lualatex -interaction=nonstopmode -halt-on-error kuehnel-spreer-hopf-cyclic-polytope.tex
```

The build uses LuaLaTeX, latexmk and BibTeX. The LaTeX source, verified bibliography and generated template inputs are supplied. The `metadata.json` in this archive holds build inputs.
