# Rebuild the preprint

Unpack the source archive and place its files in one directory. The supplied metadata and bibliography were generated and reference-checked with the research paper template. Use LuaLaTeX, latexmk and BibTeX to build the paper.

```sh
nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error cameron-tournament-idempotent-length.tex
```

The companion replay archive contains the finite verification programs and expected outputs. Its SHA-256 is printed in the PDF.
