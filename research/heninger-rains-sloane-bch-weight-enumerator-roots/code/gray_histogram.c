/* Weighted histograms of affine cosets of a packed binary span. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

int main(void)
{
    unsigned n, rank;
    uint64_t low[62], high[62], count[129] = {0};
    if (scanf("%u %u", &n, &rank) != 2 || n == 0 || n > 128 || rank > 62)
        return EXIT_FAILURE;
    for (unsigned j = 0; j < rank; ++j)
        if (scanf("%" SCNx64 " %" SCNx64, &low[j], &high[j]) != 2)
            return EXIT_FAILURE;

    uint64_t lo, hi, multiplicity, reflected;
    int fields;
    while ((fields = scanf("%" SCNu64 " %" SCNu64 " %" SCNx64 " %" SCNx64,
                           &multiplicity, &reflected, &lo, &hi)) == 4) {
        uint64_t coset_count[129] = {0};
        ++coset_count[__builtin_popcountll(lo) + __builtin_popcountll(hi)];
        for (uint64_t k = 1; k < (UINT64_C(1) << rank); ++k) {
            unsigned flip = __builtin_ctzll(k);
            lo ^= low[flip];
            hi ^= high[flip];
            ++coset_count[__builtin_popcountll(lo) + __builtin_popcountll(hi)];
        }
        for (unsigned w = 0; w <= n; ++w)
            count[w] += multiplicity * coset_count[w] + reflected * coset_count[n - w];
    }
    if (fields != EOF)
        return EXIT_FAILURE;
    for (unsigned w = 0; w <= n; ++w)
        printf("%" PRIu64 "\n", count[w]);
    return EXIT_SUCCESS;
}
