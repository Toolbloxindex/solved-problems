# Rebuild the paper

Extract the source archive. From the extracted directory, run LuaLaTeX and BibTeX through Latexmk.

```sh
mkdir -p .build
TEXMFCACHE="$PWD/.build" TEXMFVAR="$PWD/.build" nice -n 10 latexmk -lualatex -outdir=.build -interaction=nonstopmode -halt-on-error -file-line-error ribbon-cabling-genus-gap.tex
```

The replay archive contains the Python 3.14.4 programs and expected outputs. Verify its SHA-256 against the paper, extract it, and follow `REPLAY.md`.
