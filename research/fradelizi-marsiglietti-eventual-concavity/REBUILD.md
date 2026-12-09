# Build the paper from source

Extract the source archive. Build in that directory with LuaLaTeX, latexmk and BibTeX.

```sh
latexmk -lualatex -interaction=nonstopmode -halt-on-error fradelizi-marsiglietti-eventual-concavity.tex
```

The supplied metadata and verified bibliography are the inputs used by the paper build. The separate replay archive contains the finite examples and their checksums.
