# Build the paper

Extract the source archive, then run the following command at its root with LuaLaTeX, latexmk and BibTeX installed.

    nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error huneke-polini-ulrich-licci-betti.tex

The source archive includes the generated metadata and bibliography inputs. See the accompanying replay archive for the finite arithmetic check.
