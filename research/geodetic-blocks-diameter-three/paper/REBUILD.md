# Rebuild the article

With LuaLaTeX, BibTeX and latexmk installed, run the following command
in this directory.

    nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error geodetic-blocks-diameter-three.tex

The checked reference records are in reference-check.json. The file
paper-verified-refs.bib supplies the linked bibliography used by the build.
