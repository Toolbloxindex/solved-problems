# Replay the finite verification and cross-checks

Verify the archive SHA-256 printed in the paper. Unpack it and run the following from the archive root.

```sh
sha256sum -c data/SHA256SUMS
nice -n 10 python3 -B code/one_hole_base.py | diff -u data/one-hole-base.txt -
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -pedantic code/tournament_bfs.cpp -o tournament_bfs
for n in 3 4 5 6 7; do
    nice -n 10 ./tournament_bfs "$n" all | diff -u "data/n$n.csv" -
done
nice -n 10 ./tournament_bfs 8 named | diff -u data/n8-named.csv -
nice -n 10 python3 -B code/check_exhaustive.py | diff -u data/check-exhaustive.txt -
```

The paper uses the first Python replay for its finite base. Each starting state is a permutation of the vacancy and labelled tokens. Each output entry is the maximum of shortest directed distances between placements with the specified initial and final vacancies. Forward and backward breadth-first searches agree at orders three through six.

The additional searches start from the identity transformation. Each successor changes the full fibre at the source vertex of one arc. Their CSV records give the order, named class when applicable, minimum orbit mask, evaluated mask, number of discovered states, length of the reversal, rank maxima, and a witness per rank. Mask bits correspond to increasing vertex pairs in lexicographic order and are one when the arc points from the smaller endpoint to the larger. Maps are encoded in base n.

The recorded runs used Python 3.14.4 and g++ 15.2.0 on an Intel i5-10400 with about 22.4 GiB available memory. All programs ran as single processes at nice level 10. C++ replay wall times were 0.07 s for all order-six classes, 25.09 s for all order-seven classes, and 6.93 s for the named order-eight tournament. The independent Python tuple-based census through order six took 18.97 s. An independent AI review recomputed the finite base from scratch.

Text and data are CC BY 4.0. Code is Apache-2.0.
