# Rebuild the paper

Extract the paper source archive. It includes the article, verified bibliography and generated template files. Run LuaLaTeX, latexmk and BibTeX from the extracted directory.

```sh
nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error kanakubo-crystal-monomial-polyhedral.tex
```

The paper cites its Zenodo version DOI. Text and PDF are CC BY 4.0 and code is Apache-2.0.
