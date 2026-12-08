# Rebuild the paper

Extract the source archive. In its root directory run:

```sh
nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error cummings-graph-toric-gvd.tex
```

The source archive contains the article, verified bibliography and generated template inputs. Use LuaLaTeX, TikZ and BibTeX.
