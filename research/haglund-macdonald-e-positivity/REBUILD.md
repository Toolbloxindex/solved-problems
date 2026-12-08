# Build the article

With LuaLaTeX, BibTeX and Latin Modern fonts installed, run the following command in the extracted source directory.

```sh
nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error haglund-macdonald-e-positivity.tex
```

The companion replay archive contains the exact arithmetic programs, stored outputs and SHA-256 manifest. The paper and the source files are licensed under CC BY 4.0. The associated programs are licensed under Apache-2.0.
