# Rebuild the paper

From this source archive use LuaLaTeX, latexmk and BibTeX. The generated
metadata and verified bibliography are included.

```sh
latexmk -lualatex -interaction=nonstopmode -halt-on-error order-two-khovanov-torsion-in-rational-fillings-of-cap-trivial-tangles.tex
```
