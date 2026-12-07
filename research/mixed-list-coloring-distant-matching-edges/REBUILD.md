# Build the paper

The source archive includes the article, verified bibliography, generated metadata and preamble. It builds with LuaLaTeX, latexmk and BibTeX. From the extracted source directory run:

```sh
latexmk -lualatex -interaction=nonstopmode -halt-on-error mixed-list-coloring-distant-matching-edges.tex
```

The paper records the companion replay archive's SHA-256 and DOI. The replay is independent of the LaTeX toolchain.
