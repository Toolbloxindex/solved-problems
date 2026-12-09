# Build the paper from the source archive

Extract the source archive and run from its root with LuaLaTeX, BibTeX,
latexmk and the Latin Modern fonts installed.

```sh
nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error \
  tang-wang-sequestration-three-steady-states.tex
```
