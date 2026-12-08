# Rebuild the paper

Extract the source archive and run LuaLaTeX, latexmk and BibTeX from the extracted directory.

~~~sh
nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error bachmann-yu-schur-eisenstein-nonvanishing.tex
~~~

The paper cites its Zenodo version DOI. The text and PDF are licensed CC BY 4.0, and the original verification code is licensed Apache-2.0.
