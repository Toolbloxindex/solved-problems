# Build the article

Extract this archive. Compile the article using LuaLaTeX, BibTeX, TikZ and latexmk from TeX Live 2025.

```sh
latexmk -lualatex -interaction=nonstopmode -halt-on-error mixed-list-coloring-distant-matching-edges.tex
```

The LaTeX source includes the compiled metadata and uses the accompanying verified bibliography. The accompanying Markdown preserves the mathematical text in a readable form. The separate replay archive contains the finite checks. The final PDF may differ byte for byte after a rebuild.

License: text and PDF CC BY 4.0. Code Apache-2.0.
