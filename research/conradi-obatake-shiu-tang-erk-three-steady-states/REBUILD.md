# Rebuild the paper

The source archive contains the manuscript, bibliography and generated article template files. From the extracted directory, run the following command using LuaLaTeX, latexmk and BibTeX.

```sh
nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error conradi-obatake-shiu-tang-erk-three-steady-states.tex
```

The article and PDF carry CC BY 4.0. The replay code carries Apache-2.0.
