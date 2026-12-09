# Rebuild the paper

The source archive contains the manuscript, BibTeX bibliography, and generated inputs from the approved article template. From its extracted directory, build with LuaLaTeX, latexmk and BibTeX.

```sh
nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error clark-laugesen-riesz-brunn-minkowski.tex
```

The version DOI and replay archive digest are printed in the paper. Text and PDF are licensed under CC BY 4.0. Replay code is licensed under Apache-2.0.
