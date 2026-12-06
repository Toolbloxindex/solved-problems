# Rebuild the paper

Extract the source archive. It contains the version-pinned article, rendered metadata, approved template and verified bibliography. In that directory run

    latexmk -lualatex -interaction=nonstopmode -halt-on-error hyperbolic-weak-aj.tex

Use the certificates archive to rerun the mathematical checks listed in REPLAY.md. The PDF carries the DOI and SHA-256 of that archive.
