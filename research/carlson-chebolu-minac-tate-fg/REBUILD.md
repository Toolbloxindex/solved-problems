# Rebuild the paper

Extract the source archive. It includes the article, the standard template, the generated metadata macros and the BibTeX source with validated reference links. LuaLaTeX, latexmk and BibTeX are required.

```sh
latexmk -lualatex -interaction=nonstopmode -halt-on-error carlson-chebolu-minac-tate-fg.tex
```

The separate verification archive contains the finite checks. The paper states the scope of the written proof, independent AI review and verification limits.
