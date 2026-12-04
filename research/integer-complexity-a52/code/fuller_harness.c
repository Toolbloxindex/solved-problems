/* Harness for Martin N. Fuller's OEIS implementation, downloaded separately. */
#define main fuller_demo
#include "fulleroeis.c"
#undef main

int main(int argc, char **argv) {
    if (argc != 3)
        return 2;
    const unsigned limit = (unsigned)strtoul(argv[1], NULL, 10);
    A005245_array_t table = {0, NULL};
    if (!A005245_init(&table, limit + 1))
        return 3;
    for (unsigned n = 2; n <= limit; ++n) {
        A005245_additions_to_n(&table, n);
        A005245_multiplications_from_n(&table, n);
    }
    FILE *outfile = fopen(argv[2], "wb");
    if (!outfile || fwrite(table.array + 1, 1, limit, outfile) != limit)
        return 4;
    int status = fclose(outfile);
    A005245_free(&table);
    return status != 0;
}
