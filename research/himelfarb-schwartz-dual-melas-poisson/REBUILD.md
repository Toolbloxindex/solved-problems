# Rebuild the paper

From the extracted source archive, use LuaLaTeX, latexmk and BibTeX with the supplied TeX macros and verified bibliography.

```sh
nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error himelfarb-schwartz-dual-melas-poisson.tex
```

Compare the generated PDF text using Poppler's `pdftotext -layout`. PDF build timestamps and font subsetting may affect the byte digest. The separate replay archive contains the finite computation checks.
