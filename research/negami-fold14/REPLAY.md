# Replay the fold-14 search

**Computer-assisted result. The exhaustive search is machine-checked (two independent implementations, replayable certificates). The reduction argument was written and reviewed by AI agents (OpenAI Codex) and an independent AI red-team found no gap. It has NOT yet been checked by a human expert. AI-assisted; author: Tomás Correia.**

Run from this directory with Python 3.14.4 and assertions enabled. Use a fresh replay directory.
The final command should report no difference, including all 42 compressed decision streams.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B p1s2/search.py replay
nice -n 10 python3 -I -B p1s2/check_cores.py replay
nice -n 10 python3 -I -B p1s2/check_disks.py replay
diff -rq p1s2/cert replay
```

Supplementary checks from the independent AI review can be run with
`python3 -I -B redteam/spot_test.py` and `python3 -I -B redteam/filter_test.py`.
The search and source correspond to revisions `31de754` and `97581bf` of the research campaign.

Code is available under [Apache-2.0](LICENSE-APACHE-2.0.txt).
The accompanying text and certificates are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
