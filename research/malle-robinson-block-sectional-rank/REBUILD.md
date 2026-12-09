# Rebuild the preprint

Unpack the source archive in one directory and run LuaLaTeX and BibTeX through latexmk.

```sh
nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error malle-robinson-block-sectional-rank.tex
```

The companion replay archive contains the exact Python programs and expected outputs. Its SHA-256 appears in the paper.
