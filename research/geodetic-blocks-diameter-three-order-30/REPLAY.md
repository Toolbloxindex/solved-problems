# Order-30 census replay

Download `primary30.tar.gz`, `independent30.tar.gz`, and the order-30 sources from the same Zenodo record. Extract the **sources** in a working directory, put the two transcript archives in its `stage4/` directory, and run these commands from the working directory. Allow space for both sets of uncompressed transcripts.

```sh
(cd stage4 && nice -n 10 sha256sum -c census30.sha256)
nice -n 10 python3 -B -I stage2/certify.py check 30 --directory stage4 --work .scratch/readback
```

The receipt covers all 32 residues per method. The auditor checks canonical shape uniqueness, residue coverage and counters against a separate generating-function count. It reports 6,790,384 rooted shapes per method and zero matches. For fresh computation, the recorded build used GCC 15.2.0 on x86-64, Python 3.14.4, and the following commands. Here residue 0 is an example. Run residues 0 through 31 for full recomputation.

```sh
mkdir -p .scratch
nice -n 10 g++ -std=c++20 -O3 -march=x86-64-v3 -Wall -Wextra -Wpedantic code/search.cpp -o .scratch/search
nice -n 10 g++ -std=c++20 -O3 -march=x86-64-v3 -Wall -Wextra -Wpedantic stage2/partition.cpp -o .scratch/partition
nice -n 10 .scratch/search 30 3 3 29 0 0 32 centered-fast-audit > .scratch/primary-0.tsv
nice -n 10 .scratch/partition 30 3 3 29 0 0 32 audit > .scratch/independent-0.tsv
```

Compare freshly produced rows with the corresponding archived shard, excluding only the final elapsed-time field. Build hashes, prior replay evidence and the independent review are included. The two programs share the reduction to shortest-path trees. The transcript coverage audits and selected fresh replays support machine review. The receipts contain counts and digests, and individual pruned branches have no formal proof certificates. There is no Lean certificate or human expert verification.

Text and PDF are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code is licensed under [Apache-2.0](LICENSE-APACHE-2.0.txt).
