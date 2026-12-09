# Verification replay

The proof evaluates the three-site marked scheme integral for the unit-area Brownian map. The analytic proof states the endpoint computation’s complete input and output. The certificate consists of exact rational polynomial arithmetic and its output transcript. The calculation clears denominators and verifies a zero numerator as a polynomial in the three shared-edge rates.

Run `bash replay.sh` from the extracted archive with Python 3.14.4 installed as /usr/bin/python3. The script checks the archive SHA-256 manifest, reruns the kernel and residue identities, independently enumerates the four plane schemes, checks an exact specialization and replays the full symbolic computation. The full symbolic replay takes about ten minutes on an Intel Core i5-10400 core. Its output and the other exact outputs are matched against the supplied transcripts.

The independent quadrature uses C++20 with GCC 15.2.0. Compile it with `nice -n 10 g++ -O3 -std=c++20 redteam-2/direct_marked_integral.cpp -o direct-marked-integral` and run `nice -n 10 ./direct-marked-integral`. The output is a floating-point diagnostic without a certified error bound. For the other exact specializations, pass `5 6 39/5` and `4 40001/10000 5` to the endpoint program. The archive contains the corresponding transcripts.

OpenAI Codex derived and implemented the proof. A separate Codex session independently reviewed the argument, repeated the exact algebra and ran the separate scheme census and numerical integration. Human expert review and Lean formalization remain outstanding. The text is CC BY 4.0 and the code is Apache-2.0.
