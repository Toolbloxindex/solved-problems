# Rebuild the paper

Extract the source archive and compile the paper with LuaLaTeX, latexmk and BibTeX.

```sh
latexmk -lualatex -interaction=nonstopmode -halt-on-error degier-pyatov-tl-qkz-separation.tex
```

The supplementary replay archive contains the computations, expected outputs and SHA-256 manifest. The PDF gives the replay archive digest.
