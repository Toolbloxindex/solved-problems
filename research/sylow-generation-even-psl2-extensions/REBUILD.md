# Rebuild the paper

The source archive includes the article, its BibTeX file, and the rendered template and publication fields. Use LuaLaTeX, BibTeX and latexmk. The filename matches the paper name in the accompanying build metadata.

```sh
latexmk -lualatex -interaction=nonstopmode -halt-on-error sylow-generation-even-psl2-extensions.tex
```

The released version has the paper DOI and companion replay archive digest in the article. The PDF timestamp may vary at rebuild.
