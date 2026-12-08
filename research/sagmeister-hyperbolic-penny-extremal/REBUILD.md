# Build the article from the published sources

Unpack the LaTeX source archive into a directory containing `paper-standard.tex`, `paper-metadata.tex` and `paper-verified-refs.bib`. With LuaLaTeX, latexmk and BibTeX installed, run:

```sh
nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error sagmeister-hyperbolic-penny-extremal.tex
```

The companion replay archive verifies the scalar inequalities used by the paper. Its SHA-256 and version DOI appear in the article. The bibliography cites the exact arXiv version and the journal sources used in the proof.
