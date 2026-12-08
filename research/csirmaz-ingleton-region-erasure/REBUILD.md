# Build the paper

Extract the source archive. In that directory, run the following with LuaLaTeX, latexmk and BibTeX installed.

```sh
latexmk -lualatex -interaction=nonstopmode -halt-on-error csirmaz-ingleton-region-erasure.tex
```

The archive contains the manuscript, verified bibliography and generated metadata and style files used to build the preprint.
