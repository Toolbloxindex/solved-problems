# Build the paper

The source archive includes the generated inputs from the approved article template. From its extracted directory, run LuaLaTeX, latexmk and BibTeX with

```sh
nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error berestycki-romik-percolation-dyadic.tex
```

The citation block identifies the paper's version DOI. The text and PDF are licensed under CC BY 4.0.
