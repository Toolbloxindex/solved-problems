/* AI-assisted (Codex), 2026-12-08. Exact finite-field prefix diagnostics. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static void *allocate(size_t count)
{
    void *result = calloc(count, 1);
    if (!result) {
        perror("calloc");
        exit(EXIT_FAILURE);
    }
    return result;
}

static double cpu_seconds(void)
{
    return (double)clock() / CLOCKS_PER_SEC;
}

static void omega(uint8_t *coefficients, int degree, int prime)
{
    uint8_t *denominator_inverse = allocate((size_t)degree + 1);
    denominator_inverse[0] = 1;

    for (int n = 0; 2*n*(n+1)+1 <= degree; ++n) {
        int start = 2*n*(n+1)+1;
        int step = 2*n+1;
        int limit = degree-start;
        /* An ascending pass multiplies by (1-q^step)^(-1). */
        for (int copy = 0; copy < 2; ++copy) {
            for (int i = step; i <= limit; ++i) {
                unsigned value = denominator_inverse[i] + denominator_inverse[i-step];
                denominator_inverse[i] = value >= (unsigned)prime ? value-prime : value;
            }
        }
        for (int i = 0; i <= limit; ++i) {
            unsigned value = coefficients[start+i] + denominator_inverse[i];
            coefficients[start+i] = value >= (unsigned)prime ? value-prime : value;
        }
    }
    free(denominator_inverse);
}

static void write_bytes(const char *directory, unsigned prime, const char *suffix,
                        const uint8_t *values, size_t count)
{
    char path[4096];
    int written = snprintf(path, sizeof(path), "%s/p%u.%s", directory, prime, suffix);
    if (written < 0 || (size_t)written >= sizeof(path)) {
        fputs("Output path too long\n", stderr);
        exit(EXIT_FAILURE);
    }
    FILE *file = fopen(path, "wb");
    if (!file) {
        perror(path);
        exit(EXIT_FAILURE);
    }
    if (fwrite(values, 1, count, file) != count || fclose(file) != 0) {
        perror(path);
        exit(EXIT_FAILURE);
    }
}

static void berlekamp_massey(const uint8_t *sequence, int count, unsigned prime,
                            const char *directory)
{
    uint8_t *connection = allocate((size_t)count + 1);
    uint8_t *previous = allocate((size_t)count + 1);
    uint8_t *saved = allocate((size_t)count + 1);
    unsigned inverse[14] = {0};
    for (unsigned a = 1; a < prime; ++a) {
        for (unsigned b = 1; b < prime; ++b) {
            if ((a*b) % prime == 1) {
                inverse[a] = b;
                break;
            }
        }
    }
    connection[0] = previous[0] = 1;
    int length = 0;
    int previous_length = 0;
    int last_extension = 0;
    int shift = 1;
    unsigned previous_discrepancy_inverse = 1;
    for (int n = 0; n < count; ++n) {
        unsigned discrepancy = sequence[n];
        for (int i = 1; i <= length; ++i)
            discrepancy += connection[i] * sequence[n-i];
        discrepancy %= prime;

        if (discrepancy) {
            int extend = 2*length <= n;
            if (extend)
                memcpy(saved, connection, (size_t)length + 1);
            unsigned scale = (prime - discrepancy) * previous_discrepancy_inverse % prime;
            uint8_t multiple[14];
            for (unsigned i = 0; i < prime; ++i)
                multiple[i] = scale*i % prime;
            for (int i = 0; i <= previous_length; ++i) {
                unsigned value = connection[i+shift] + multiple[previous[i]];
                connection[i+shift] = value >= prime ? value-prime : value;
            }
            if (extend) {
                memcpy(previous, saved, (size_t)length + 1);
                previous_length = length;
                length = n+1-length;
                last_extension = n;
                previous_discrepancy_inverse = inverse[discrepancy];
                shift = 0;
            }
        }
        ++shift;

        if (n == 5000 || n == 10000 || n == 20000 || n == 50000 || n == count-1)
            printf("p=%u degree=%d complexity=%d\n", prime, n, length);
    }
    write_bytes(directory, prime, "connection.u8", connection, (size_t)length + 1);
    write_bytes(directory, prime, "witness.u8", previous, (size_t)previous_length + 1);
    printf("p=%u witness_index=%d witness_length=%d\n",
           prime, last_extension, previous_length);
    free(connection);
    free(previous);
    free(saved);
}

int main(int argc, char **argv)
{
    if (argc != 3) {
        fprintf(stderr, "usage: %s max_degree output_dir\n", argv[0]);
        return EXIT_FAILURE;
    }
    char *end;
    long limit = strtol(argv[1], &end, 10);
    if (*end || limit < 1 || limit > 1000000) {
        fputs("max_degree must be from 1 to 1000000\n", stderr);
        return EXIT_FAILURE;
    }
    int degree = (int)limit;
    static const unsigned primes[] = {3, 5, 7, 11, 13};
    for (size_t index = 0; index < sizeof(primes)/sizeof(primes[0]); ++index) {
        unsigned prime = primes[index];
        uint8_t *sequence = allocate((size_t)degree + 1);
        double start = cpu_seconds();
        omega(sequence, degree, (int)prime);
        double computed = cpu_seconds();
        write_bytes(argv[2], prime, "omega.u8", sequence, (size_t)degree + 1);
        berlekamp_massey(sequence, degree+1, prime, argv[2]);
        printf("p=%u coefficients_cpu_s=%.6f scan_cpu_s=%.6f\n",
               prime, computed-start, cpu_seconds()-computed);
        fflush(stdout);
        free(sequence);
    }
    return EXIT_SUCCESS;
}
