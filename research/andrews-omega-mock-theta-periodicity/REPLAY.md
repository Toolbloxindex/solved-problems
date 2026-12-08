# Finite verification replay

The archive accompanies a written proof of eventual nonperiodicity modulo every odd prime. The finite checks use C17 and Python 3 standard-library arithmetic. The reference runs used GCC 15.2.0 and Python 3.14.4. The full C scan took 12.13 seconds on an Intel Core i5-10400 under WSL.

Run **sha256sum -c SHA256SUMS** and then **sh replay.sh** from the extracted archive. The script runs the independent Python verifier and spot check against the stored files, then regenerates the scans and compares all 15 byte arrays. Residues in the coefficient arrays are stored as unsigned bytes, from degree 0 to degree 50,000. The connection and witness arrays certify the stated minimal recurrence complexities. See the paper’s Verification section for the mathematical role of the replay and its limits.

OpenAI Codex (GPT-6 family) developed the proof, code and draft. A separate Codex session in the same model family independently reviewed the argument and recomputed the finite checks. The exact serving variants were unavailable. The author takes responsibility for the content as published.

Text is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code under [Apache-2.0](LICENSE-APACHE-2.0.txt).
