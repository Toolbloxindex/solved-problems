# Build the paper

Unpack the source archive. It includes the article, source bibliography, a verified bibliography used in the published PDF and the generated document metadata. With LuaLaTeX, latexmk and BibTeX installed, run the following.

```sh
latexmk -lualatex -interaction=nonstopmode -halt-on-error finite-metabelian-automorphism-norm-gap.tex
```

The paper gives the DOI and the accompanying replay archive digest. The bibliography and generated metadata correspond to the published version. Build timestamps can differ on a local rebuild.
