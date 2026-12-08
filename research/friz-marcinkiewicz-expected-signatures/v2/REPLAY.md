# Replay the finite checks for the arbitrary-degree theorem

The paper gives the written proof. The supporting programs run with CPython 3.14.4 and need only the standard library. Run the following from the extracted archive.

    sha256sum -c SHA256SUMS
    sha256sum -c data/stage-3-SHA256SUMS
    nice -n 10 python3 -I -B code/check-stage3.py
    nice -n 10 python3 -I -B code/redteam-stage3.py
    nice -n 10 python3 -I -B code/independent.py

The primary checker verifies the weight partition and matrix identities. The two independent checks cover trace identities, spectral endpoints, orbit actions, shifts and cycles. Compare their outputs with the text files in the archive. OpenAI Codex (GPT-6, session model designation) developed the proof and wrote the programs on 8 December 2026. Separate Codex sessions conducted the independent mathematical reviews.

The first edition contains the degree-five computations and their replay instructions. [First edition](https://doi.org/10.5281/zenodo.24972507) · [Original replay archive](https://zenodo.org/api/records/24972507/files/friz-marcinkiewicz-expected-signatures-replay.tar.gz/content)

Text is licensed under CC BY 4.0. Code is licensed under Apache-2.0.
