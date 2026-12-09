# Rebuild the paper

The source archive contains the manuscript, bibliography and generated template files. Run LuaLaTeX, latexmk and BibTeX from the extracted directory.

```sh
nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error hagendorf-fendley-eight-vertex-susy.tex
```

The text and PDF are licensed under CC BY 4.0 and the verification code under Apache-2.0.
