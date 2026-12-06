/* Independent exhaustive check through nauty's canonical augmentation. */
#include "nauty.h"

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define MAX_HOST 17
typedef uint32_t mask;

static int tree_n, cycle_n;
static mask tree[MAX_HOST];
static int order[MAX_HOST];
static unsigned long long examined[MAX_HOST + 1], kept[MAX_HOST + 1];
static mask endpoints[1u << (MAX_HOST - 1)];
static unsigned long long samples;

static int count(mask bits) { return __builtin_popcount(bits); }
static int least(mask bits) { return __builtin_ctz(bits); }

static void totals(void) {
    for (int n = 1; n <= MAX_HOST; ++n)
        if (examined[n])
            fprintf(stderr, "order=%d examined=%llu kept=%llu\n", n, examined[n], kept[n]);
}

static void initialize(int maxn) {
    const char *path = getenv("RAMSEY_TREE");
    const char *m = getenv("RAMSEY_CYCLE");
    const char *limit = getenv("RAMSEY_SAMPLES");
    FILE *file = path ? fopen(path, "r") : NULL;
    if (!file || !m || maxn > MAX_HOST) exit(2);
    cycle_n = atoi(m);
    if (cycle_n < 3) exit(2);
    samples = limit ? strtoull(limit, NULL, 10) : 0;
    int a, b;
    while (fscanf(file, "%d%d", &a, &b) == 2) {
        if (a < 0 || b < 0 || a >= MAX_HOST || b >= MAX_HOST || a == b) exit(2);
        if (tree_n <= a) tree_n = a + 1;
        if (tree_n <= b) tree_n = b + 1;
        tree[a] |= 1u << b;
        tree[b] |= 1u << a;
    }
    fclose(file);
    if (tree_n < 2) exit(2);
    for (int v = 0; v < tree_n; ++v) {
        int i = v;
        while (i && count(tree[v]) > count(tree[order[i - 1]])) {
            order[i] = order[i - 1];
            --i;
        }
        order[i] = v;
    }
    atexit(totals);
}

static int embeds_tree(const mask *red, int *image, int depth, mask remaining) {
    if (depth == tree_n) return 1;
    const int v = order[depth];
    mask possible = remaining;
    for (int j = 0; j < depth; ++j)
        if (tree[v] & (1u << order[j]))
            possible &= red[image[order[j]]];
    for (; possible; possible &= possible - 1) {
        int u = least(possible);
        if (count(red[u]) < count(tree[v])) continue;
        image[v] = u;
        if (embeds_tree(red, image, depth + 1, remaining ^ (1u << u))) return 1;
    }
    return 0;
}

#ifndef RAMSEY_NO_QUICK
/* A bounded path search usually finds a cycle immediately in dense blue
   graphs. Failure or exhaustion falls through to the subset computation. */
static int quick_cycle(const mask *blue, int start, int end, mask unused,
                       int left, int *budget) {
    if (left == 0) return (blue[end] >> start) & 1;
    if (*budget == 0) return 0;
    --*budget;
    mask choices = blue[end] & unused;
    if (left == 1) return (choices & blue[start]) != 0;
    for (; choices && *budget; choices &= choices - 1) {
        int v = least(choices);
        if (quick_cycle(blue, start, v, unused ^ (1u << v), left - 1, budget)) return 1;
    }
    return 0;
}

#endif

/* The previous graph passed, so a newly present cycle must use the last vertex.
   endpoints[S] records all last vertices of paths starting there through S. */
static int closes_cycle(const mask *blue, int n) {
    const mask bound = 1u << (n - 1), neighbors = blue[n - 1];
    if (count(neighbors) < 2) return 0;
#ifndef RAMSEY_NO_QUICK
    int budget = 96;
    if (quick_cycle(blue, n - 1, n - 1, bound - 1, cycle_n - 1, &budget)) return 1;
#endif
    for (mask visited = 1; visited < bound; ++visited) {
        int size = count(visited);
        if (size >= cycle_n) continue;
        if (size == 1) {
            endpoints[visited] = visited & neighbors;
            continue;
        }
        mask last = 0;
        for (mask choices = visited; choices; choices &= choices - 1) {
            int v = least(choices);
            mask bit = 1u << v;
            if (blue[v] & endpoints[visited ^ bit]) last |= bit;
        }
        endpoints[visited] = last;
        if (size == cycle_n - 1 && (last & neighbors)) return 1;
    }
    return 0;
}

int ramsey_prune(graph *g, int n, int maxn) {
    if (!tree_n) initialize(maxn);
    ++examined[n];
    const mask all = (1u << n) - 1;
    mask red[MAX_HOST] = {0}, blue[MAX_HOST];
    int image[MAX_HOST];
    for (int a = 0; a < n; ++a) {
        for (int b = 0; b < n; ++b)
            if (g[a] & BITT[b]) red[a] |= 1u << b;
        blue[a] = all ^ (red[a] | (1u << a));
    }
    if (n >= tree_n && embeds_tree(red, image, 0, all)) return 1;
    if (n >= cycle_n && closes_cycle(blue, n)) return 1;
    ++kept[n];
    if (n == maxn && kept[n] <= samples) {
        printf("red");
        for (int b = 1; b < n; ++b)
            for (int a = 0; a < b; ++a)
                if (red[b] & (1u << a)) printf(" %d-%d", a, b);
        putchar('\n');
    }
    return 0;
}
