# Geodetic blocks of diameter three

At each of orders 26, 27, 28, and 29, there are zero isomorphism classes of finite simple 2-connected geodetic graphs of diameter exactly three and minimum degree at least three. In combination with the prior census, any such graph has at least 30 vertices.

**Computer-verified, two independent implementations, no human expert check.** The two C++ programs implement a shared reduction to
rooted shortest-path trees. The archive contains the full audited transcripts
for orders 26 through 29, including both independently enumerated root-tree
domains. Stage 2 provided the complete primary order-28 run and the first eight
independent shards. Stage 3 retained those verified bytes and finished the
remaining independent shards. Logs report the fresh runs and any replay checks.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/);
code [Apache-2.0](LICENSE-APACHE-2.0.txt).

## Check and replay

From the extracted archive directory, use Python 3 and a C++20 compiler.
Run Python without optimization because the audit uses assertions.

    sha256sum -c SHA256SUMS
    mkdir -p .scratch
    nice -n 10 g++ -std=c++20 -O3 code/search.cpp -o .scratch/search
    nice -n 10 g++ -std=c++20 -O3 stage2/partition.cpp -o .scratch/partition
    nice -n 10 python3 -IB stage2/controls.py
    nice -n 10 python3 -IB stage2/certify.py check 26 --replay sample
    nice -n 10 python3 -IB stage2/certify.py check 27 --replay sample
    nice -n 10 python3 -IB stage2/certify.py check 28 --directory stage3 --replay sample
    nice -n 10 python3 -IB stage2/certify.py check 29 --directory stage3 --replay sample

Omit the replay option to validate all transcript records and rooted-tree
coverage without repeating the search. Use --replay all to rerun all 32 shards
of each implementation. Each order has a JSON manifest with all member
hashes, tree counts and normalized transcript digests.
