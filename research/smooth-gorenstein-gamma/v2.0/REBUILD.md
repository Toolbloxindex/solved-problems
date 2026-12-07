# Build the article

In the extracted LaTeX source directory, run the following command with LuaLaTeX, BibTeX and Latin Modern fonts installed.

```sh
latexmk -lualatex -interaction=nonstopmode -halt-on-error smooth-gorenstein-gamma.tex
```

The article gives the computation and replay instructions. The companion replay archive contains the Python programs, their output and the SHA-256 manifests.
