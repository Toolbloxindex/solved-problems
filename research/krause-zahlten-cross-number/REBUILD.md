# Build the paper

In the extracted source directory, with LuaLaTeX, BibTeX, and latexmk installed, run

```sh
latexmk -lualatex -interaction=nonstopmode -halt-on-error krause-zahlten-cross-number.tex
```

The archive includes the generated author and citation metadata and the verified BibTeX file. The paper's Verification appendix describes the separate replay archive and its checks.
