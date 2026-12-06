# Rebuild the article

With LuaLaTeX, latexmk and BibTeX installed, extract the article sources and run

```sh
nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error character-table-derived-length-common-order-65536.tex
```

The archive includes the generated metadata and linked bibliography used by
the build. Consult the paper for the companion archive's SHA-256 digest.
