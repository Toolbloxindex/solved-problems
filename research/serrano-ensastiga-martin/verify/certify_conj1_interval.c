/*
 * Rigorous IEEE-754 Outward-Rounded Interval-Arithmetic Certificate
 * Disproving Conjecture 1 of Serrano-Ensastiga & Martin (SciPost Phys. 15, 120, 2023)
 *
 * Spectrum: lambda* = (50, 35, 14, 1) / 100
 * Rational counterexample: O_rat = D^{-1} M_int in SO(4, Q), D = 3,435,544,641.
 *
 * Certification architecture (zero heuristic margins, zero reliance on libm rounding):
 *   1. Permanently enters IEEE-754 FE_UPWARD (+infinity) rounding mode with
 *      #pragma STDC FENV_ACCESS ON and runtime directed-rounding self-tests.
 *      Closed intervals [a, b] are stored as { neg_lo = -a, hi = b }, so all
 *      interval arithmetic uses strictly upward-rounded hardware instructions
 *      with zero mid-loop rounding-mode switches.
 *   2. sin(a) and cos(a) are enclosed via range reduction to [-pi/4, pi/4] and
 *      degree-17 / degree-16 Taylor polynomials with rigorous Lagrange remainder
 *      bounds, evaluated purely in interval arithmetic (zero libm calls).
 *   3. sqrt_up(x) is self-certified via (-r)*r <= -x in FE_UPWARD.
 *   4. At each box center c, an untrusted approximate eigendecomposition (V, D)
 *      is rigorously certified via polar-factor Weyl and Davis-Kahan sin(Theta)
 *      bounds using interval enclosures of ||V^T V - I||_F and ||A(c)V - VD||_F.
 *   5. Boxes [lo, hi] are bisected at exact float64 midpoints so child boxes
 *      partition [0, PI_UP]^3 with zero coverage gap.
 *   6. Both the lower bound N(O_rat Lambda* O_rat^T) > TARGET and the global
 *      upper bound max_{pi, alpha} N(U_tilde(alpha) Lambda_pi U_tilde(alpha)^T) < TARGET
 *      are certified inside the same verified interval arithmetic framework.
 *
 * Compile:
 *   gcc -O2 -fno-fast-math -frounding-math -ffp-contract=off -Wall -Wextra \
 *       certify_conj1_interval.c -lm -o certify_conj1_interval
 */

#pragma STDC FENV_ACCESS ON

#include <fenv.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* Exact IEEE-754 enclosures of pi = 3.1415926535897932384626433832795... */
static const double PI_DN  = 0x1.921fb54442d18p+1; /* < pi */
static const double PI_UP  = 0x1.921fb54442d19p+1; /* > pi */
static const double PI2_DN = 0x1.921fb54442d18p+0; /* < pi/2 (exact 0.5*PI_DN) */
static const double PI2_UP = 0x1.921fb54442d19p+0; /* > pi/2 (exact 0.5*PI_UP) */
static const double PI4_UP = 0x1.921fb54442d19p-1; /* > pi/4 (exact 0.25*PI_UP) */
static const double PI34_UP = 0x1.2d97c7f3321d3p+1; /* > 3*pi/4 = 2.356194490192345... */

/* Target separating threshold: N(U_tilde) < TARGET < N(O_rat) */
static const double TARGET = 0.391094318560;

/* Interval [a, b] represented as { neg_lo = -a, hi = b } under FE_UPWARD. */
typedef struct {
    double neg_lo;
    double hi;
} Iv;

static inline Iv iv_pt(double x) {
    Iv r = { -x, x };
    return r;
}

static inline Iv iv_make(double lo, double hi) {
    Iv r = { -lo, hi };
    return r;
}

static inline Iv iv_neg(Iv x) {
    Iv r = { x.hi, x.neg_lo };
    return r;
}

static inline Iv iv_add(Iv x, Iv y) {
    Iv r = { x.neg_lo + y.neg_lo, x.hi + y.hi };
    return r;
}

static inline Iv iv_sub(Iv x, Iv y) {
    Iv r = { x.neg_lo + y.hi, x.hi + y.neg_lo };
    return r;
}

static inline double fmax4(double a, double b, double c, double d) {
    double m1 = (a > b) ? a : b;
    double m2 = (c > d) ? c : d;
    return (m1 > m2) ? m1 : m2;
}

static inline Iv iv_mul(Iv x, Iv y) {
    double a = -x.neg_lo;
    double b =  x.hi;
    double c = -y.neg_lo;
    double d =  y.hi;
    Iv r;
    r.hi     = fmax4(a * c, a * d, b * c, b * d);
    r.neg_lo = fmax4(x.neg_lo * c, x.neg_lo * d, (-b) * c, (-b) * d);
    return r;
}

static inline Iv iv_scale(Iv x, double k) {
    Iv r;
    if (k >= 0.0) {
        r.neg_lo = x.neg_lo * k;
        r.hi     = x.hi * k;
    } else {
        double mk = -k;
        r.neg_lo = x.hi * mk;
        r.hi     = x.neg_lo * mk;
    }
    return r;
}

static inline double iv_abs_up(Iv x) {
    return (x.neg_lo > x.hi) ? x.neg_lo : x.hi;
}

static inline double iv_mid(Iv x) {
    return 0.5 * (x.hi - x.neg_lo);
}

/* Self-certified upward square root in FE_UPWARD mode. */
static inline double sqrt_up(double x) {
    if (x <= 0.0) return 0.0;
    double r = sqrt(x);
    /* Verify r^2_exact >= x: in FE_UPWARD, (-r)*r >= -r^2_exact, so
       (-r)*r <= -x guarantees r^2_exact >= x. */
    while ((-r) * r > -x) {
        r = nextafter(r, INFINITY);
    }
    return r;
}

/* Self-certified interval enclosure of sqrt(num / den) for positive exact integers. */
static Iv iv_sqrt_rat(double num, double den) {
    double q_up = num / den;
    double q_dn = -((-num) / den);
    double hi = sqrt_up(q_up);
    double lo = sqrt(q_dn);
    /* Verify lo^2_exact <= q_dn <= num/den: in FE_UPWARD, lo*lo >= lo^2_exact,
       so lo*lo <= q_dn guarantees lo <= sqrt(num/den). */
    while (lo > 0.0 && lo * lo > q_dn) {
        lo = nextafter(lo, 0.0);
    }
    return iv_make(lo, hi);
}

/* Precomputed interval constants */
static Iv S13_IV, S23_IV, ONE_IV, ZERO_IV;
static Iv INV_FACT_SIN[9]; /* 1/(2k+1)! for k = 0..8 (1!, 3!, ..., 17!) */
static Iv INV_FACT_COS[9]; /* 1/(2k)!   for k = 0..8 (0!, 2!, ..., 16!) */
static double SQRT2_UP;

static void init_constants(void) {
    ZERO_IV = iv_pt(0.0);
    ONE_IV  = iv_pt(1.0);
    S13_IV  = iv_sqrt_rat(1.0, 3.0);
    S23_IV  = iv_sqrt_rat(2.0, 3.0);
    SQRT2_UP = sqrt_up(2.0);

    /* Exact factorials up to 17! = 355687428096000 < 2^53 */
    double f = 1.0;
    INV_FACT_COS[0] = iv_pt(1.0);
    INV_FACT_SIN[0] = iv_pt(1.0);
    for (int k = 1; k <= 8; k++) {
        f *= (double)(2 * k);
        /* 1 / (2k)! enclosed outwardly in FE_UPWARD */
        INV_FACT_COS[k].neg_lo = (-1.0) / f;
        INV_FACT_COS[k].hi     =  1.0   / f;

        f *= (double)(2 * k + 1);
        INV_FACT_SIN[k].neg_lo = (-1.0) / f;
        INV_FACT_SIN[k].hi     =  1.0   / f;
    }

    /* Self-check S13_IV and S23_IV against exact rational squares */
    double lo13 = -S13_IV.neg_lo, hi13 = S13_IV.hi;
    double lo23 = -S23_IV.neg_lo, hi23 = S23_IV.hi;
    if (!(3.0 * (lo13 * lo13) <= 1.0 && 3.0 * ((-hi13) * hi13) <= -1.0)) {
        fprintf(stderr, "FATAL: S13_IV self-check failed\n");
        exit(2);
    }
    if (!(3.0 * (lo23 * lo23) <= 2.0 && 3.0 * ((-hi23) * hi23) <= -2.0)) {
        fprintf(stderr, "FATAL: S23_IV self-check failed\n");
        exit(2);
    }
}

/* Validated Taylor sin(x) and cos(x) for |x| <= 0.786, purely in interval arithmetic. */
static inline void taylor_sincos(Iv x, Iv *s_out, Iv *c_out) {
    if (iv_abs_up(x) > 0.786) {
        fprintf(stderr, "FATAL: Taylor range reduction violation (|x|=%.17g)\n", iv_abs_up(x));
        exit(2);
    }
    Iv x2 = iv_mul(x, x);

    /* Horner for sin(x)/x = sum_{k=0}^8 (-1)^k x^{2k} / (2k+1)! */
    Iv ps = INV_FACT_SIN[8];
    for (int k = 7; k >= 0; k--) {
        Iv term = (k & 1) ? iv_neg(INV_FACT_SIN[k]) : INV_FACT_SIN[k];
        ps = iv_add(term, iv_mul(x2, ps));
    }
    Iv sv = iv_mul(x, ps);
    /* Remainder |R_s| <= 0.786^19 / 19! < 8.5e-20 < 1e-18 */
    sv.neg_lo += 1e-18;
    sv.hi     += 1e-18;
    if (sv.neg_lo > 1.0) sv.neg_lo = 1.0;
    if (sv.hi     > 1.0) sv.hi     = 1.0;

    /* Horner for cos(x) = sum_{k=0}^8 (-1)^k x^{2k} / (2k)! */
    Iv pc = INV_FACT_COS[8];
    for (int k = 7; k >= 0; k--) {
        Iv term = (k & 1) ? iv_neg(INV_FACT_COS[k]) : INV_FACT_COS[k];
        pc = iv_add(term, iv_mul(x2, pc));
    }
    /* Remainder |R_c| <= 0.786^18 / 18! < 2.1e-18 < 1e-17 */
    pc.neg_lo += 1e-17;
    pc.hi     += 1e-17;
    if (pc.neg_lo > 1.0) pc.neg_lo = 1.0;
    if (pc.hi     > 1.0) pc.hi     = 1.0;

    *s_out = sv;
    *c_out = pc;
}

/* Validated sin(a), cos(a) for exact float64 point a in [0, PI_UP]. */
static inline void iv_sincos(double a, Iv *s_out, Iv *c_out) {
    Iv a_iv = iv_pt(a);
    if (a <= PI4_UP) {
        taylor_sincos(a_iv, s_out, c_out);
    } else if (a <= PI34_UP) {
        Iv pi2_iv = iv_make(PI2_DN, PI2_UP);
        Iv x = iv_sub(a_iv, pi2_iv);
        Iv sx, cx;
        taylor_sincos(x, &sx, &cx);
        *s_out = cx;
        *c_out = iv_neg(sx);
    } else {
        Iv pi_iv = iv_make(PI_DN, PI_UP);
        Iv x = iv_sub(pi_iv, a_iv);
        Iv sx, cx;
        taylor_sincos(x, &sx, &cx);
        *s_out = sx;
        *c_out = iv_neg(cx);
    }
}

/* Build interval A = (V3 rho V3^T)^{T_A} from symmetric 4x4 interval rho. */
static inline void build_A_iv(const Iv rho[4][4], Iv A[6][6]) {
    const Iv v[6] = { ONE_IV, S23_IV, S13_IV, S13_IV, S23_IV, ONE_IV };
    const int col[6] = { 0, 1, 2, 1, 2, 3 };
    for (int ia = 0; ia < 2; ia++) {
        for (int ib = 0; ib < 3; ib++) {
            int i = ia * 3 + ib;
            for (int ja = 0; ja < 2; ja++) {
                for (int jb = 0; jb < 3; jb++) {
                    int j = ja * 3 + jb;
                    int xi = ja * 3 + ib;
                    int xj = ia * 3 + jb;
                    Iv vv = iv_mul(v[xi], v[xj]);
                    A[i][j] = iv_mul(vv, rho[col[xi]][col[xj]]);
                }
            }
        }
    }
}

/* Evaluate interval enclosures of U_tilde(a1,a2,a3) and dU_tilde/da_k. */
static inline void eval_U_dU_iv(double a1, double a2, double a3,
                                Iv U[4][4], Iv dU[3][4][4]) {
    Iv s1, c1, s2, c2, s3, c3;
    iv_sincos(a1, &s1, &c1);
    iv_sincos(a2, &s2, &c2);
    iv_sincos(a3, &s3, &c3);

    Iv c1s2 = iv_mul(c1, s2), s1c2 = iv_mul(s1, c2);
    Iv c1c2 = iv_mul(c1, c2), s1s2 = iv_mul(s1, s2);
    Iv s1c3 = iv_mul(s1, c3), s1s3 = iv_mul(s1, s3);
    Iv c1c3 = iv_mul(c1, c3), c1s3 = iv_mul(c1, s3);

    Iv c1c2s3 = iv_mul(c1c2, s3), c1c2c3 = iv_mul(c1c2, c3);
    Iv s1c2s3 = iv_mul(s1c2, s3), s1c2c3 = iv_mul(s1c2, c3);
    Iv s1s2s3 = iv_mul(s1s2, s3), s1s2c3 = iv_mul(s1s2, c3);
    Iv c1s2s3 = iv_mul(c1s2, s3), c1s2c3 = iv_mul(c1s2, c3);

    U[0][0] = ZERO_IV;     U[0][1] = iv_neg(c1s2); U[0][2] = iv_sub(s1c3, c1c2s3);        U[0][3] = iv_neg(iv_add(c1c2c3, s1s3));
    U[1][0] = c1;          U[1][1] = s1c2;         U[1][2] = iv_neg(s1s2s3);              U[1][3] = iv_neg(s1s2c3);
    U[2][0] = ZERO_IV;     U[2][1] = s1s2;         U[2][2] = iv_add(c1c3, s1c2s3);        U[2][3] = iv_sub(s1c2c3, c1s3);
    U[3][0] = s1;          U[3][1] = iv_neg(c1c2); U[3][2] = c1s2s3;                      U[3][3] = c1s2c3;

    /* dU/da1 */
    dU[0][0][0] = ZERO_IV;    dU[0][0][1] = s1s2;         dU[0][0][2] = iv_add(c1c3, s1c2s3);  dU[0][0][3] = iv_sub(s1c2c3, c1s3);
    dU[0][1][0] = iv_neg(s1); dU[0][1][1] = c1c2;         dU[0][1][2] = iv_neg(c1s2s3);        dU[0][1][3] = iv_neg(c1s2c3);
    dU[0][2][0] = ZERO_IV;    dU[0][2][1] = c1s2;         dU[0][2][2] = iv_sub(c1c2s3, s1c3);  dU[0][2][3] = iv_add(c1c2c3, s1s3);
    dU[0][3][0] = c1;         dU[0][3][1] = s1c2;         dU[0][3][2] = iv_neg(s1s2s3);        dU[0][3][3] = iv_neg(s1s2c3);

    /* dU/da2 */
    dU[1][0][0] = ZERO_IV; dU[1][0][1] = iv_neg(c1c2); dU[1][0][2] = c1s2s3;         dU[1][0][3] = c1s2c3;
    dU[1][1][0] = ZERO_IV; dU[1][1][1] = iv_neg(s1s2); dU[1][1][2] = iv_neg(s1c2s3); dU[1][1][3] = iv_neg(s1c2c3);
    dU[1][2][0] = ZERO_IV; dU[1][2][1] = s1c2;         dU[1][2][2] = iv_neg(s1s2s3); dU[1][2][3] = iv_neg(s1s2c3);
    dU[1][3][0] = ZERO_IV; dU[1][3][1] = c1s2;         dU[1][3][2] = c1c2s3;         dU[1][3][3] = c1c2c3;

    /* dU/da3 */
    dU[2][0][0] = ZERO_IV; dU[2][0][1] = ZERO_IV; dU[2][0][2] = iv_neg(iv_add(s1s3, c1c2c3)); dU[2][0][3] = iv_sub(c1c2s3, s1c3);
    dU[2][1][0] = ZERO_IV; dU[2][1][1] = ZERO_IV; dU[2][1][2] = iv_neg(s1s2c3);               dU[2][1][3] = s1s2s3;
    dU[2][2][0] = ZERO_IV; dU[2][2][1] = ZERO_IV; dU[2][2][2] = iv_sub(s1c2c3, c1s3);         dU[2][2][3] = iv_neg(iv_add(s1c2s3, c1c3));
    dU[2][3][0] = ZERO_IV; dU[2][3][1] = ZERO_IV; dU[2][3][2] = c1s2c3;                       dU[2][3][3] = iv_neg(c1s2s3);
}

/* Untrusted fast cyclic Jacobi solver for 6x6 real symmetric matrix.
   Its output (eigs, V) is treated as an approximate witness and certified
   rigorously in interval arithmetic by certify_eigs(). */
static void jacobi6_untrusted(const double Ain[6][6], double eigs[6], double V[6][6]) {
    double A[6][6];
    memcpy(A, Ain, sizeof(A));
    for (int i = 0; i < 6; i++)
        for (int j = 0; j < 6; j++)
            V[i][j] = (i == j) ? 1.0 : 0.0;

    for (int sweep = 0; sweep < 20; sweep++) {
        double off = 0.0;
        for (int p = 0; p < 5; p++)
            for (int q = p + 1; q < 6; q++)
                off += A[p][q] * A[p][q];
        if (off < 1e-30) break;

        for (int p = 0; p < 5; p++) {
            for (int q = p + 1; q < 6; q++) {
                double apq = A[p][q];
                if (fabs(apq) < 1e-16) continue;
                double diff = A[q][q] - A[p][p];
                double t;
                if (fabs(apq) < 1e-15 * fabs(diff)) {
                    t = apq / diff;
                } else {
                    double tau = diff / (2.0 * apq);
                    t = (tau >= 0.0) ? (1.0 / (tau + sqrt(1.0 + tau * tau)))
                                     : (-1.0 / (-tau + sqrt(1.0 + tau * tau)));
                }
                double c = 1.0 / sqrt(1.0 + t * t);
                double s = t * c;
                double app = A[p][p], aqq = A[q][q];
                A[p][p] = c * c * app - 2.0 * s * c * apq + s * s * aqq;
                A[q][q] = s * s * app + 2.0 * s * c * apq + c * c * aqq;
                A[p][q] = A[q][p] = 0.0;
                for (int k = 0; k < 6; k++) {
                    if (k != p && k != q) {
                        double akp = A[k][p], akq = A[k][q];
                        A[k][p] = A[p][k] = c * akp - s * akq;
                        A[k][q] = A[q][k] = s * akp + c * akq;
                    }
                    double vkp = V[k][p], vkq = V[k][q];
                    V[k][p] = c * vkp - s * vkq;
                    V[k][q] = s * vkp + c * vkq;
                }
            }
        }
    }
    for (int i = 0; i < 6; i++) eigs[i] = A[i][i];

    /* Insertion sort ascending */
    for (int i = 1; i < 6; i++) {
        double e = eigs[i];
        double colv[6];
        for (int k = 0; k < 6; k++) colv[k] = V[k][i];
        int j = i - 1;
        while (j >= 0 && eigs[j] > e) {
            eigs[j + 1] = eigs[j];
            for (int k = 0; k < 6; k++) V[k][j + 1] = V[k][j];
            j--;
        }
        eigs[j + 1] = e;
        for (int k = 0; k < 6; k++) V[k][j + 1] = colv[k];
    }
}

/*
 * Rigorously certify eigenvalues of any real symmetric 6x6 matrix A in A_iv
 * with ||A||_op <= 1, given untrusted (eigs, V):
 *   eps_orth >= ||V^T V - I_6||_F
 *   eps_res  >= ||A V - V diag(eigs)||_F
 *   If eps_orth < 0.5, polar factor W = V(V^T V)^{-1/2} is exact orthogonal with
 *   ||W - V||_F <= eps_orth, and ||W^T A W - diag(eigs)||_F <= eta, so by Weyl:
 *     |mu_i(A) - eigs[i]| <= eta  for all i = 0..5.
 */
static void certify_eigs(const Iv A_iv[6][6], const double eigs[6], const double V[6][6],
                         double *eps_orth_out, double *eps_res_out, double *eta_out) {
    /* 1. Bound ||V^T V - I_6||_F in interval arithmetic */
    double sum_e2 = 0.0;
    for (int i = 0; i < 6; i++) {
        for (int j = i; j < 6; j++) {
            Iv s = ZERO_IV;
            for (int k = 0; k < 6; k++) {
                s = iv_add(s, iv_scale(iv_pt(V[k][i]), V[k][j]));
            }
            if (i == j) s = iv_sub(s, ONE_IV);
            double m = iv_abs_up(s);
            double m2 = m * m;
            sum_e2 += (i == j) ? m2 : (2.0 * m2);
        }
    }
    double eps_orth = sqrt_up(sum_e2);

    /* 2. Bound ||A V - V diag(eigs)||_F in interval arithmetic */
    double sum_r2 = 0.0;
    for (int i = 0; i < 6; i++) {
        for (int j = 0; j < 6; j++) {
            Iv s = ZERO_IV;
            for (int k = 0; k < 6; k++) {
                s = iv_add(s, iv_scale(A_iv[i][k], V[k][j]));
            }
            Iv dv = iv_scale(iv_pt(V[i][j]), eigs[j]);
            Iv r = iv_sub(s, dv);
            double m = iv_abs_up(r);
            sum_r2 += m * m;
        }
    }
    double eps_res = sqrt_up(sum_r2);

    double d_op = 0.0;
    for (int i = 0; i < 6; i++) {
        double a = fabs(eigs[i]);
        if (a > d_op) d_op = a;
    }

    /* Polar factor Weyl bound: eta = eps_res + (1 + ||D||_op) * eps_orth */
    double eta = eps_res + (1.0 + d_op) * eps_orth;

    *eps_orth_out = eps_orth;
    *eps_res_out  = eps_res;
    *eta_out      = eta;
}

typedef struct {
    double lo[3];
    double hi[3];
    int depth;
} Box;

static long long total_evals = 0;
static int max_depth_seen = 0;
static double global_max_f0_up = 0.0;
static double max_eta_seen = 0.0;
static double max_orth_seen = 0.0;
static double max_res_seen = 0.0;

static void certify_perm(const int np[4], const double K[3], const double L[3]) {
    Iv lp_iv[4];
    for (int i = 0; i < 4; i++) {
        double n = (double)np[i];
        lp_iv[i].neg_lo = (-n) / 100.0;
        lp_iv[i].hi     =   n  / 100.0;
    }

    int cap = 100000;
    Box *stack = (Box *)malloc((size_t)cap * sizeof(Box));
    if (!stack) { fprintf(stderr, "OOM\n"); exit(2); }
    int sp = 0;

    /* Root box [0, PI_UP]^3 strictly covers [0, pi]^3 */
    Box root;
    for (int k = 0; k < 3; k++) {
        root.lo[k] = 0.0;
        root.hi[k] = PI_UP;
    }
    root.depth = 0;
    stack[sp++] = root;

    while (sp > 0) {
        Box b = stack[--sp];
        total_evals++;
        if (b.depth > max_depth_seen) max_depth_seen = b.depth;

        /* Exact float64 center c and rigorous upward half-width h >= max(hi-c, c-lo) */
        double c[3], h[3];
        for (int k = 0; k < 3; k++) {
            c[k] = 0.5 * (b.lo[k] + b.hi[k]);
            if (c[k] < b.lo[k]) c[k] = b.lo[k];
            if (c[k] > b.hi[k]) c[k] = b.hi[k];
            double d1 = b.hi[k] - c[k]; /* rounded UP */
            double d2 = c[k] - b.lo[k]; /* rounded UP */
            h[k] = (d1 > d2) ? d1 : d2;
        }

        Iv U_iv[4][4], dU_iv[3][4][4];
        eval_U_dU_iv(c[0], c[1], c[2], U_iv, dU_iv);

        Iv rho_iv[4][4];
        for (int i = 0; i < 4; i++) {
            for (int j = i; j < 4; j++) {
                Iv s = ZERO_IV;
                for (int m = 0; m < 4; m++) {
                    Iv um = iv_mul(U_iv[i][m], lp_iv[m]);
                    s = iv_add(s, iv_mul(um, U_iv[j][m]));
                }
                rho_iv[i][j] = rho_iv[j][i] = s;
            }
        }

        Iv A_iv[6][6];
        build_A_iv(rho_iv, A_iv);

        double A_mid[6][6];
        for (int i = 0; i < 6; i++) {
            A_mid[i][i] = iv_mid(A_iv[i][i]);
            for (int j = i + 1; j < 6; j++) {
                double m = iv_mid(A_iv[i][j]);
                A_mid[i][j] = A_mid[j][i] = m;
            }
        }

        double eigs[6], V[6][6];
        jacobi6_untrusted(A_mid, eigs, V);

        double eps_orth, eps_res, eta;
        certify_eigs(A_iv, eigs, V, &eps_orth, &eps_res, &eta);
        if (eps_orth > max_orth_seen) max_orth_seen = eps_orth;
        if (eps_res  > max_res_seen)  max_res_seen  = eps_res;
        if (eta      > max_eta_seen)  max_eta_seen  = eta;

        if (eps_orth < 0.5) {
            /* Rigorous upper bound on f_pi(c) */
            double f0_up = 0.0;
            for (int i = 0; i < 6; i++) {
                double neg_i = (-eigs[i]) + eta; /* >= -mu_i(A(c)) */
                if (neg_i > 0.0) {
                    f0_up += 2.0 * neg_i;
                }
            }
            if (f0_up > global_max_f0_up) global_max_f0_up = f0_up;

            /* Test 1: Unconditional first-order global Lipschitz bound */
            double ub1 = f0_up + L[0] * h[0] + L[1] * h[1] + L[2] * h[2];
            if (ub1 < TARGET) continue;

            /* Test 2: Second-order Kato-Weyl bound when no eigenvalue crosses zero on B */
            double dF = K[0] * h[0] + K[1] * h[1] + K[2] * h[2];
            double sep_thresh = eta + dF;
            int no_cross = 1;
            int r = 0;
            for (int i = 0; i < 6; i++) {
                if (fabs(eigs[i]) <= sep_thresh) {
                    no_cross = 0;
                    break;
                }
                if (eigs[i] < 0.0) r++;
            }

            if (no_cross) {
                if (r == 0) continue; /* f_pi == 0 everywhere on B */

                if (r < 6) {
                    /* Rigorous lower bounds on gamma = mu_{r+1} - mu_r - 2*dF
                       and Davis-Kahan gap dk = mu_{r+1} - eigs[r-1] */
                    double neg_gap0_up = (-eigs[r]) + eigs[r - 1]; /* >= -(eigs[r]-eigs[r-1]) */
                    double gamma_dn = -(neg_gap0_up + 2.0 * eta + 2.0 * dF);
                    double dk_dn    = -(neg_gap0_up + eta);

                    if (gamma_dn > 0.0 && dk_dn > 0.0) {
                        /* Davis-Kahan + polar perturbation bound on ||P_-(c) - P_tilde||_F */
                        double eps_P = (SQRT2_UP * eta) / dk_dn
                                     + (1.0 + sqrt_up(1.0 + eps_orth)) * eps_orth;

                        /* Interval enclosure of P_tilde = sum_{m < r} v_m v_m^T */
                        Iv Pneg[6][6];
                        for (int i = 0; i < 6; i++) {
                            for (int j = i; j < 6; j++) {
                                Iv s = ZERO_IV;
                                for (int m = 0; m < r; m++) {
                                    s = iv_add(s, iv_scale(iv_pt(V[i][m]), V[j][m]));
                                }
                                Pneg[i][j] = Pneg[j][i] = s;
                            }
                        }

                        /* Interval enclosure of H(P_tilde) = -V3^T (P_tilde^{T_A}) V3 */
                        const Iv v_iv[6] = { ONE_IV, S23_IV, S13_IV, S13_IV, S23_IV, ONE_IV };
                        const int col[6] = { 0, 1, 2, 1, 2, 3 };
                        Iv H_iv[4][4];
                        for (int i = 0; i < 4; i++)
                            for (int j = 0; j < 4; j++)
                                H_iv[i][j] = ZERO_IV;

                        for (int ia = 0; ia < 2; ia++) {
                            for (int ib = 0; ib < 3; ib++) {
                                int i = ia * 3 + ib;
                                for (int ja = 0; ja < 2; ja++) {
                                    for (int jb = 0; jb < 3; jb++) {
                                        int j = ja * 3 + jb;
                                        Iv p_ta = Pneg[ja * 3 + ib][ia * 3 + jb];
                                        Iv vv   = iv_mul(v_iv[i], v_iv[j]);
                                        H_iv[col[i]][col[j]] = iv_sub(H_iv[col[i]][col[j]],
                                                                      iv_mul(vv, p_ta));
                                    }
                                }
                            }
                        }

                        /* Interval enclosure of HU[j][m] = (sum_i H[j][i] U[i][m]) * lp[m] */
                        Iv HU[4][4];
                        for (int j = 0; j < 4; j++) {
                            for (int m = 0; m < 4; m++) {
                                Iv s = ZERO_IV;
                                for (int i = 0; i < 4; i++) {
                                    s = iv_add(s, iv_mul(H_iv[j][i], U_iv[i][m]));
                                }
                                HU[j][m] = iv_mul(s, lp_iv[m]);
                            }
                        }

                        /* |d_k f_pi(c)| <= |4 Tr(H(P_tilde) dU_k Lambda U^T)| + 2 eps_P K_k */
                        double gabs_up[3];
                        for (int k = 0; k < 3; k++) {
                            Iv s = ZERO_IV;
                            for (int j = 0; j < 4; j++) {
                                for (int m = 0; m < 4; m++) {
                                    s = iv_add(s, iv_mul(HU[j][m], dU_iv[k][j][m]));
                                }
                            }
                            double g_tilde_up = 4.0 * iv_abs_up(s);
                            gabs_up[k] = g_tilde_up + 2.0 * eps_P * K[k];
                        }

                        /* Second-order Kato-Weyl upper bound on B (all ops in FE_UPWARD) */
                        double qterm = 0.0;
                        for (int j = 0; j < 3; j++) {
                            for (int k = 0; k < 3; k++) {
                                double Kmax = K[(j > k) ? j : k];
                                qterm += Kmax * (h[j] * h[k]);
                            }
                        }
                        double ub2 = f0_up
                                   + gabs_up[0] * h[0] + gabs_up[1] * h[1] + gabs_up[2] * h[2]
                                   + 2.0 * sqrt_up((double)r) * qterm
                                   + (dF * dF) / gamma_dn;
                        if (ub2 < TARGET) continue;
                    }
                }
            }
        }

        if (b.depth >= 45) {
            fprintf(stderr, "ABORT: exceeded depth 45! perm=(%d,%d,%d,%d)\n",
                    np[0], np[1], np[2], np[3]);
            free(stack);
            exit(1);
        }

        /* Bisect along argmax_k (K[k] * h[k]) with exact partition [lo,mid] U [mid,hi] */
        int split = 0;
        double best_kh = K[0] * h[0];
        if (K[1] * h[1] > best_kh) { best_kh = K[1] * h[1]; split = 1; }
        if (K[2] * h[2] > best_kh) { split = 2; }

        double mid = 0.5 * (b.lo[split] + b.hi[split]);
        if (!(b.lo[split] < mid && mid < b.hi[split])) {
            fprintf(stderr, "ABORT: box width underflow at depth %d\n", b.depth);
            free(stack);
            exit(1);
        }

        if (sp + 2 >= cap) {
            cap *= 2;
            stack = (Box *)realloc(stack, (size_t)cap * sizeof(Box));
            if (!stack) { fprintf(stderr, "OOM\n"); exit(2); }
        }
        Box b1 = b, b2 = b;
        b1.hi[split] = mid; b1.depth = b.depth + 1;
        b2.lo[split] = mid; b2.depth = b.depth + 1;
        stack[sp++] = b1;
        stack[sp++] = b2;
    }

    free(stack);
}

/* Certify rigorous lower bound on N(O_rat Lambda* O_rat^T) > TARGET inside FE_UPWARD. */
static void certify_Orat_lower_bound(void) {
    const double D = 3435544641.0; /* exact (< 2^53) */
    const double M_int[4][4] = {
        {   719735359.0, -2430817600.0,  2269002400.0,   477181200.0 },
        {  2513697600.0,   556855359.0,   274105200.0, -2258112000.0 },
        {  -557322400.0,  2243654800.0,  2529975359.0,   239992800.0 },
        {  2157698800.0,   741632000.0,  -422712800.0,  2533495359.0 }
    };
    const double lnum[4] = { 50.0, 35.0, 14.0, 1.0 };

    Iv O_iv[4][4], lam_iv[4];
    for (int i = 0; i < 4; i++) {
        lam_iv[i].neg_lo = (-lnum[i]) / 100.0;
        lam_iv[i].hi     =   lnum[i]  / 100.0;
        for (int j = 0; j < 4; j++) {
            O_iv[i][j].neg_lo = (-M_int[i][j]) / D;
            O_iv[i][j].hi     =   M_int[i][j]  / D;
        }
    }

    /* Enclose O_rat^T O_rat - I_4 as sanity check */
    double orth_err = 0.0;
    for (int i = 0; i < 4; i++) {
        for (int j = 0; j < 4; j++) {
            Iv s = ZERO_IV;
            for (int k = 0; k < 4; k++) s = iv_add(s, iv_mul(O_iv[k][i], O_iv[k][j]));
            if (i == j) s = iv_sub(s, ONE_IV);
            double m = iv_abs_up(s);
            if (m > orth_err) orth_err = m;
        }
    }

    Iv rho_iv[4][4];
    for (int i = 0; i < 4; i++) {
        for (int j = i; j < 4; j++) {
            Iv s = ZERO_IV;
            for (int m = 0; m < 4; m++) {
                s = iv_add(s, iv_mul(iv_mul(O_iv[i][m], lam_iv[m]), O_iv[j][m]));
            }
            rho_iv[i][j] = rho_iv[j][i] = s;
        }
    }

    Iv A_iv[6][6];
    build_A_iv(rho_iv, A_iv);

    double A_mid[6][6];
    for (int i = 0; i < 6; i++)
        for (int j = 0; j < 6; j++)
            A_mid[i][j] = iv_mid(A_iv[i][j]);

    double eigs[6], V[6][6];
    jacobi6_untrusted(A_mid, eigs, V);

    double eps_orth, eps_res, eta;
    certify_eigs(A_iv, eigs, V, &eps_orth, &eps_res, &eta);
    if (!(eps_orth < 0.5)) {
        fprintf(stderr, "FATAL: O_rat eigensolver certification failed\n");
        exit(2);
    }

    /* Rigorous lower bound on N(O_rat) = -2*(mu_0 + mu_1) */
    double mu0_up = eigs[0] + eta; /* >= mu_0(A_rat) */
    double mu1_up = eigs[1] + eta; /* >= mu_1(A_rat) */
    double n_orat_dn = -(2.0 * mu0_up + 2.0 * mu1_up); /* <= -2(mu_0 + mu_1) */

    /* Also rigorous upper bound on N(O_rat) */
    double n_orat_up = 0.0;
    for (int i = 0; i < 6; i++) {
        double neg_i = (-eigs[i]) + eta;
        if (neg_i > 0.0) n_orat_up += 2.0 * neg_i;
    }

    printf("=== CERTIFIED RATIONAL COUNTEREXAMPLE O_rat ===\n");
    printf("  Interval ||O_rat^T O_rat - I||_max <= %.3e\n", orth_err);
    printf("  Polar-Weyl certification: eps_orth=%.3e, eps_res=%.3e, eta=%.3e\n",
           eps_orth, eps_res, eta);
    printf("  Certified enclosure: N(O_rat) in [%.15f, %.15f]\n", n_orat_dn, n_orat_up);
    printf("  Target threshold:    TARGET    =  %.15f\n", TARGET);
    if (!(n_orat_dn > TARGET)) {
        fprintf(stderr, "FATAL: O_rat lower bound does not exceed TARGET!\n");
        exit(2);
    }
    printf("  STRICT SEPARATION CERTIFIED: N(O_rat) >= %.15f > %.15f = TARGET\n\n",
           n_orat_dn, TARGET);
}

int main(void) {
    /* Enter permanent IEEE-754 FE_UPWARD rounding mode and self-test! */
    if (fesetround(FE_UPWARD) != 0 || fegetround() != FE_UPWARD) {
        fprintf(stderr, "FATAL: failed to set FE_UPWARD rounding mode\n");
        return 2;
    }

    /* Runtime directed-rounding verification (volatile prevents compile-time folding) */
    volatile double one = 1.0, tiny = 1e-300, neg_one = -1.0, neg_tiny = -1e-300, three = 3.0;
    volatile double q = one / three;
    if (!(one + tiny > 1.0 && neg_one + neg_tiny == -1.0 && q * three > 1.0)) {
        fprintf(stderr, "FATAL: FE_UPWARD hardware rounding self-test failed!\n");
        return 2;
    }
    printf("IEEE-754 FE_UPWARD directed-rounding self-test: PASSED\n");

    init_constants();

    /* Self-check validated Taylor sin/cos across [0, PI_UP]: 1 in sin^2 + cos^2 */
    for (int i = 0; i <= 100; i++) {
        double a = (PI_UP * (double)i) / 100.0;
        if (a > PI_UP) a = PI_UP;
        Iv s, c;
        iv_sincos(a, &s, &c);
        Iv sum2 = iv_add(iv_mul(s, s), iv_mul(c, c));
        if (!(-sum2.neg_lo <= 1.0 && 1.0 <= sum2.hi && (sum2.hi + sum2.neg_lo) < 1e-13)) {
            fprintf(stderr, "FATAL: iv_sincos self-check failed at a=%.17g\n", a);
            return 2;
        }
    }
    printf("Validated Taylor interval sin/cos self-test (101 points): PASSED\n");

    certify_Orat_lower_bound();

    /* Exact upward-rounded Kato-Weyl constants for lambda* = (50, 35, 14, 1)/100:
       K1 = 2*sqrt((25^2 + 10^2 + 11^2 + 24^2)/100^2) = sqrt(5688)/100
       K2 = sqrt(2)*49/100
       L1 = 4*((50+35)-(14+1))/100 = 280/100
       L2 = 4*49/100 = 196/100 */
    double K1 = sqrt_up(5688.0) / 100.0;
    double K2 = (SQRT2_UP * 49.0) / 100.0;
    double L1 = 280.0 / 100.0;
    double L2 = 196.0 / 100.0;

    printf("Certified upward constants: K1=%.15f, K2=%.15f, L1=%.15f, L2=%.15f\n\n",
           K1, K2, L1, L2);

    const int lnum[4] = { 50, 35, 14, 1 };
    const int perms12[12][4] = {
        {0,1,2,3}, {1,0,2,3},
        {0,2,1,3}, {2,0,1,3},
        {0,3,1,2}, {3,0,1,2},
        {1,2,0,3}, {2,1,0,3},
        {1,3,0,2}, {3,1,0,2},
        {2,3,0,1}, {3,2,0,1}
    };

    struct timespec ts0, ts1;
    clock_gettime(CLOCK_MONOTONIC, &ts0);

    for (int p = 0; p < 12; p++) {
        int np[4] = { lnum[perms12[p][0]], lnum[perms12[p][1]],
                      lnum[perms12[p][2]], lnum[perms12[p][3]] };
        int diff34 = abs(np[2] - np[3]);
        double K[3] = { K1, K2, (SQRT2_UP * (double)diff34) / 100.0 };
        double L[3] = { L1, L2, (4.0 * (double)diff34) / 100.0 };

        long long before = total_evals;
        certify_perm(np, K, L);
        printf("  perm (%d,%d,%d,%d): pruned to EMPTY in %9lld boxes (max center UB so far: %.12f)\n",
               perms12[p][0], perms12[p][1], perms12[p][2], perms12[p][3],
               total_evals - before, global_max_f0_up);
        fflush(stdout);
    }

    clock_gettime(CLOCK_MONOTONIC, &ts1);
    double secs = (double)(ts1.tv_sec - ts0.tv_sec) + 1e-9 * (double)(ts1.tv_nsec - ts0.tv_nsec);

    /* Confirm FE_UPWARD remained active throughout the entire sweep */
    if (fegetround() != FE_UPWARD) {
        fprintf(stderr, "FATAL: rounding mode changed during execution!\n");
        return 2;
    }

    printf("\n=== RIGOROUS INTERVAL-ARITHMETIC CERTIFICATION COMPLETE ===\n");
    printf("  Rounding mode verified:  FE_UPWARD (start & end)\n");
    printf("  Inequivalent perms:      12 / 12 pruned to EMPTY SET\n");
    printf("  Total boxes certified:   %lld\n", total_evals);
    printf("  Max tree depth:          %d\n", max_depth_seen);
    printf("  Max ||V^T V - I||_F:     %.3e\n", max_orth_seen);
    printf("  Max ||AV - VD||_F:       %.3e\n", max_res_seen);
    printf("  Max Polar-Weyl eta:      %.3e\n", max_eta_seen);
    printf("  Max center f_pi UB:      %.12f\n", global_max_f0_up);
    printf("  Certified global bound:  max_{pi,alpha} N(U_tilde) < %.12f < N(O_rat)\n", TARGET);
    printf("  Wall runtime:            %.2f s\n", secs);
    return 0;
}
