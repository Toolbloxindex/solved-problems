# Build the paper from sources

Extract the LaTeX source archive. Run the following from its root with LuaLaTeX, latexmk and BibTeX installed.

```sh
nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error blachere-hollander-steif-scenery.tex
```

The bibliography includes the paper's cited editions. The title, citation DOI and data-archive SHA-256 are in the generated metadata file. Replay the finite checks separately using the companion replay archive.
