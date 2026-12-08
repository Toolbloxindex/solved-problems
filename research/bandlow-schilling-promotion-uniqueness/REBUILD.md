# Rebuild the paper

Extract the source archive, which includes the article, its verified bibliography and generated template files. Run LuaLaTeX, latexmk and BibTeX from the extracted directory.

```sh
nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error bandlow-schilling-promotion-uniqueness.tex
```

The paper cites its Zenodo version DOI. Text and PDF are licensed under CC BY 4.0.
