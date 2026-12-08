# Rebuild the paper

The source archive contains the manuscript, BibTeX references, and the
generated LaTeX inputs for this edition. Extract the archive and run

```sh
nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error -file-line-error eisenbud-codimension-two-golod.tex
```

This uses LuaLaTeX, BibTeX and the Latin Modern fonts. See the paper's
verification appendix and the companion archive for the finite replays.
