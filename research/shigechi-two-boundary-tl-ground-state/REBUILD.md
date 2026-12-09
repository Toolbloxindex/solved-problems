# Build the paper from source

Extract the source archive. Build in that directory with LuaLaTeX, latexmk and BibTeX.

```sh
latexmk -lualatex -interaction=nonstopmode -halt-on-error shigechi-two-boundary-tl-ground-state.tex
```

The supplied metadata and verified bibliography are the inputs used by the paper build. The data and code archive contains the exact finite checks and their replay instructions.
