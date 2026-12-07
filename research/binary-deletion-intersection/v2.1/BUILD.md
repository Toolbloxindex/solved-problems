# Build the article

The article uses LuaLaTeX, BibTeX and `latexmk`. The matching release’s rendered `paper-metadata.tex` and `paper-verified-refs.bib` are available in the versioned source repository. Place them in this directory and run:

```sh
latexmk -lualatex -interaction=nonstopmode -halt-on-error binary-deletion-intersection.tex
```

The metadata file records the SHA-256 of the distribution archive, so it is distributed separately from the archive itself. See [the replay guide](REPLAY.md) for proof computations and expected outputs.
