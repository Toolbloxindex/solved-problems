# Rebuild the paper

Extract the LaTeX source archive in its own directory. Run the following command using LuaLaTeX, BibTeX and latexmk.

```sh
nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error stanley-zanello-gorenstein-interval.tex
```

The archive includes the generated declarations and verified bibliography used in the released PDF. The separate replay archive includes the exact rank programs and expected outputs.
