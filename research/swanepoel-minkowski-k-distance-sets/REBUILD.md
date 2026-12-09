# Build the paper

Extract the source archive, and run these commands from its root using LuaLaTeX, latexmk and BibTeX.

```sh
latexmk -lualatex -interaction=nonstopmode -halt-on-error -jobname=swanepoel-minkowski-k-distance-sets swanepoel-minkowski-k-distance-sets.tex
```

The archive includes the bibliography and the generated author, DOI and publication fields. The PDF's embedded timestamps can vary between builds. The exact publication PDF is attached to the record.
