# Build the paper from the source archive

Extract the archive into one directory. Use LuaLaTeX, BibTeX and latexmk. The generated paper configuration, verified bibliography and document template are included.

    latexmk -lualatex -interaction=nonstopmode -halt-on-error friz-marcinkiewicz-expected-signatures.tex

The companion replay archive provides the finite verification described in the paper. Rebuilds can differ in PDF timestamps or TeX toolchain details.
