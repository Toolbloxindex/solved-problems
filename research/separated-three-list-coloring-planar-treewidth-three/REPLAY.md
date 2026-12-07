# Finite checks for stacked triangular disks

The written proof covers all finite stacked triangular disks, all boundary
edge subsets and all lists of size at least three. The C++ closure handles
the maximum legal edge set for each list assignment. It records
inclusion-maximal rejection masks on 39 ordered boundary list types.
The Python verifier also checks sharpness by direct coloring enumeration
over the legal boundary edge subsets.

Run `sha256sum -c data/SHA256SUMS` followed by `sh replay.sh` from this
directory. The script compares the closure and sharpness outputs byte
for byte with the supplied text files.

Publication replay used an Intel Core i5-10400, GCC 15.2.0 and Python
3.14.4. The full command took 3.31 seconds and reported a peak resident
set of 149,244 KiB, including compilation.
