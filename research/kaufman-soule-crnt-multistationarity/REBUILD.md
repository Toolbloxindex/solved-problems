# Build the paper from source

Extract the source archive and build in its root with LuaLaTeX, latexmk and BibTeX.

```sh
latexmk -lualatex -interaction=nonstopmode -halt-on-error kaufman-soule-crnt-multistationarity.tex
```

The supplied metadata and verified bibliography are the inputs used by the paper build. The separate replay archive contains the exact rational check and its instructions.
