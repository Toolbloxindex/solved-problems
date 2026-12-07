# Build the article

In the extracted LaTeX source directory, run the following command with LuaLaTeX, BibTeX, TikZ and Latin Modern fonts installed.

```sh
latexmk -lualatex -interaction=nonstopmode -halt-on-error arbor-ehrhart-real-roots.tex
```

The companion replay archive contains the Python programs, reference transcripts and checksums. The article gives the exact verification procedure.
