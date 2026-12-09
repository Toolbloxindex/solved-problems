# Build the paper

Unpack the LaTeX source archive. Run the following in the extracted directory with LuaLaTeX, BibTeX and latexmk installed.

```sh
export TEXMFCACHE="$PWD/.tex-cache"
export TEXMFVAR="$TEXMFCACHE"
nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error -file-line-error heninger-rains-sloane-bch-weight-enumerator-roots.tex
```

The archive contains the manuscript, template, bibliography, public build metadata and the replay instructions. The companion replay archive contains the executable checks.
