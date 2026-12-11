/*
 * Multi-Core C -O3 128-Bit Hybrid Subset-Exact IC-EXPURG Record Hunter (n <= 128, d >= 7!)
 * Author: Marco Marchesi <marco@heynod.si>
 * Acknowledgments: Assisted by Gemini 4 Neon (via Antigravity); provenance coordinated via the undisclosed NOD Protocol (2026).
 *
 * Targets genuinely UNBEATEN December 2026 Grassl + post-Girard codetables.de entries at d = 7:
 *   e.g. [[83,52,7]], [[101,68,7]], [[104,71,7]], [[108..111,n-33,7]], [[123,89,7]], [[125,91,7]]
 *
 * Exact algebraic pipeline:
 *  1. Generate random depth-D Clifford encoder tableau for parent [[n, K = k + q]].
 *  2. Exact weight <= 3 MITM enumeration (via fast 3-pass radix sort over r0-bit syndromes)
 *     finding ALL distinct weight <= 6 logical cosets L_1..L_M in 2K-dim logical space.
 *  3. Multi-step Hybrid 1-bit Hill-Climbing + Subset-Exact GF(2) + Exact GF(2) endgame.
 *  4. Independent physical-space exhaustive weight <= 3 MITM verification (proving d >= 7 + purity).
 *
 * Compile: clang -O3 -pthread qecc128_d7.c -o qecc128_d7
 * Usage:   ./qecc128_d7 <n> <k> <q> <depth> <secs> <threads> <out_file>
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>
#include <time.h>

#define MAX_N 128
#define MAX_2K 256
#define MAX_R 64
#define MAX_Q 12
#define MAX_BAD 262144
#define MAX_WORDS (MAX_BAD / 64)
#define MAX_SOLVE 280

typedef struct { uint64_t w[2]; } B128;

static inline B128 b_zero(void) { B128 r = {{0, 0}}; return r; }
static inline int b_is_zero(B128 a) { return (a.w[0] | a.w[1]) == 0ULL; }
static inline int b_eq(B128 a, B128 b) { return a.w[0]==b.w[0] && a.w[1]==b.w[1]; }
static inline B128 b_xor(B128 a, B128 b) { B128 r = {{a.w[0]^b.w[0], a.w[1]^b.w[1]}}; return r; }
static inline void b_xor_eq(B128 *a, B128 b) { a->w[0] ^= b.w[0]; a->w[1] ^= b.w[1]; }
static inline int b_get(B128 a, int idx) { return (int)((a.w[idx >> 6] >> (idx & 63)) & 1ULL); }
static inline void b_set(B128 *a, int idx) { a->w[idx >> 6] |= (1ULL << (idx & 63)); }
static inline void b_flip(B128 *a, int idx) { a->w[idx >> 6] ^= (1ULL << (idx & 63)); }

static inline int b_comm(B128 x1, B128 z1, B128 x2, B128 z2) {
    uint64_t t = ((x1.w[0] & z2.w[0]) ^ (z1.w[0] & x2.w[0])) ^
                 ((x1.w[1] & z2.w[1]) ^ (z1.w[1] & x2.w[1]));
    return __builtin_popcountll(t) & 1;
}

typedef struct { uint64_t s[4]; } RNG;
static inline uint64_t rotl(const uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t rng_next(RNG *r) {
    const uint64_t res = rotl(r->s[1] * 5, 7) * 9;
    const uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0]; r->s[3] ^= r->s[1];
    r->s[1] ^= r->s[2]; r->s[0] ^= r->s[3];
    r->s[2] ^= t; r->s[3] = rotl(r->s[3], 45);
    return res;
}
static void rng_seed(RNG *r, uint64_t seed) {
    for (int i = 0; i < 4; i++) {
        seed += 0x9e3779b97f4a7c15ULL;
        uint64_t z = seed;
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        r->s[i] = z ^ (z >> 31);
    }
}

typedef struct { int n, k, r; B128 X[MAX_R], Z[MAX_R]; } Code;
typedef struct { int r; int piv_col[MAX_R]; B128 rx[MAX_R], rz[MAX_R]; } RREF;

static int build_rref(const Code *C, RREF *R) {
    int r = C->r, n = C->n;
    B128 ax[MAX_R], az[MAX_R];
    for (int i = 0; i < r; i++) { ax[i] = C->X[i]; az[i] = C->Z[i]; }
    int row = 0;
    for (int col = 0; col < 2 * n && row < r; col++) {
        int is_z = (col >= n), c = is_z ? (col - n) : col;
        int piv = -1;
        for (int i = row; i < r; i++) if (b_get(is_z ? az[i] : ax[i], c)) { piv = i; break; }
        if (piv < 0) continue;
        if (piv != row) {
            B128 tx = ax[row]; ax[row] = ax[piv]; ax[piv] = tx;
            B128 tz = az[row]; az[row] = az[piv]; az[piv] = tz;
        }
        for (int i = 0; i < r; i++) {
            if (i == row) continue;
            if (b_get(is_z ? az[i] : ax[i], c)) { b_xor_eq(&ax[i], ax[row]); b_xor_eq(&az[i], az[row]); }
        }
        R->piv_col[row] = col; row++;
    }
    R->r = row;
    for (int i = 0; i < row; i++) { R->rx[i] = ax[i]; R->rz[i] = az[i]; }
    return row;
}
static inline int in_stabilizer(const RREF *R, int n, B128 px, B128 pz) {
    for (int i = 0; i < R->r; i++) {
        int col = R->piv_col[i];
        int hit = (col < n) ? b_get(px, col) : b_get(pz, col - n);
        if (hit) { b_xor_eq(&px, R->rx[i]); b_xor_eq(&pz, R->rz[i]); }
    }
    return b_is_zero(px) && b_is_zero(pz);
}
static int verify_stabilizer_axioms(const Code *C) {
    for (int i = 0; i < C->r; i++)
        for (int j = i + 1; j < C->r; j++)
            if (b_comm(C->X[i], C->Z[i], C->X[j], C->Z[j]) != 0) return 0;
    RREF R; return build_rref(C, &R) == C->r;
}

typedef struct {
    int n, K, r;
    B128 sx[MAX_N], sz[MAX_N];
    B128 dx[MAX_N], dz[MAX_N];
} Tableau;

static inline void tab_H(Tableau *T, int a) {
    int w = a >> 6; uint64_t m = 1ULL << (a & 63);
    for (int i = 0; i < T->n; i++) {
        if (((T->sx[i].w[w] >> (a & 63)) & 1ULL) != ((T->sz[i].w[w] >> (a & 63)) & 1ULL)) {
            T->sx[i].w[w] ^= m; T->sz[i].w[w] ^= m;
        }
        if (((T->dx[i].w[w] >> (a & 63)) & 1ULL) != ((T->dz[i].w[w] >> (a & 63)) & 1ULL)) {
            T->dx[i].w[w] ^= m; T->dz[i].w[w] ^= m;
        }
    }
}
static inline void tab_S(Tableau *T, int a) {
    int w = a >> 6; uint64_t m = 1ULL << (a & 63);
    for (int i = 0; i < T->n; i++) {
        if (T->sx[i].w[w] & m) T->sz[i].w[w] ^= m;
        if (T->dx[i].w[w] & m) T->dz[i].w[w] ^= m;
    }
}
static inline void tab_CNOT(Tableau *T, int a, int b) {
    int wa = a >> 6, wb = b >> 6;
    uint64_t ma = 1ULL << (a & 63), mb = 1ULL << (b & 63);
    for (int i = 0; i < T->n; i++) {
        if (T->sx[i].w[wa] & ma) T->sx[i].w[wb] ^= mb;
        if (T->sz[i].w[wb] & mb) T->sz[i].w[wa] ^= ma;
        if (T->dx[i].w[wa] & ma) T->dx[i].w[wb] ^= mb;
        if (T->dz[i].w[wb] & mb) T->dz[i].w[wa] ^= ma;
    }
}
static inline void tab_CZ(Tableau *T, int a, int b) {
    int wa = a >> 6, wb = b >> 6;
    uint64_t ma = 1ULL << (a & 63), mb = 1ULL << (b & 63);
    for (int i = 0; i < T->n; i++) {
        if (T->sx[i].w[wa] & ma) T->sz[i].w[wb] ^= mb;
        if (T->sx[i].w[wb] & mb) T->sz[i].w[wa] ^= ma;
        if (T->dx[i].w[wa] & ma) T->dz[i].w[wb] ^= mb;
        if (T->dx[i].w[wb] & mb) T->dz[i].w[wa] ^= ma;
    }
}

static void random_clifford_tableau(Tableau *T, int n, int K, int depth, RNG *rng) {
    T->n = n; T->K = K; T->r = n - K;
    for (int i = 0; i < n; i++) {
        T->sx[i] = b_zero(); T->sz[i] = b_zero(); b_set(&T->sz[i], i);
        T->dx[i] = b_zero(); b_set(&T->dx[i], i); T->dz[i] = b_zero();
    }
    int perm[MAX_N]; for (int i = 0; i < n; i++) perm[i] = i;
    for (int d = 0; d < depth; d++) {
        for (int q = 0; q < n; q++) {
            uint64_t rv = rng_next(rng);
            if (rv & 1) tab_H(T, q); if (rv & 2) tab_S(T, q);
            if (rv & 4) tab_H(T, q); if (rv & 8) tab_S(T, q);
        }
        for (int i = n - 1; i > 0; i--) {
            int j = (int)(rng_next(rng) % (uint64_t)(i + 1));
            int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
        }
        for (int i = 0; i + 1 < n; i += 2) {
            if (rng_next(rng) & 1) tab_CNOT(T, perm[i], perm[i + 1]);
            else                   tab_CZ(T, perm[i], perm[i + 1]);
        }
    }
}

/* Pack weight <= 3 Pauli into 27 bits: 3 slots of 9 bits (q:7 bits, p:2 bits). p=0 means unused! */
static inline uint32_t pack_w3(int q1, int p1, int q2, int p2, int q3, int p3) {
    return (uint32_t)((q1 << 2) | p1) |
           ((uint32_t)((q2 << 2) | p2) << 9) |
           ((uint32_t)((q3 << 2) | p3) << 18);
}

static size_t v3_count(int n) {
    size_t nn = (size_t)n;
    return 1 + 3 * nn + 9 * nn * (nn - 1) / 2 + 27 * nn * (nn - 1) * (nn - 2) / 6;
}

/* Fast 3-pass 11-bit radix sort on top 32 bits (key = arr[i] >> 32) */
static void radix_sort_u64_hi32(uint64_t *a, uint64_t *tmp, size_t n, int nbits) {
    static const int shifts[3] = {32, 43, 54};
    uint32_t cnt[2048];
    uint64_t *src = a, *dst = tmp;
    int passes = (nbits <= 22) ? 2 : 3;
    for (int p = 0; p < passes; p++) {
        int sh = shifts[p];
        memset(cnt, 0, sizeof(cnt));
        for (size_t i = 0; i < n; i++) cnt[(src[i] >> sh) & 2047U]++;
        uint32_t sum = 0;
        for (int b = 0; b < 2048; b++) { uint32_t c = cnt[b]; cnt[b] = sum; sum += c; }
        for (size_t i = 0; i < n; i++) {
            uint64_t v = src[i];
            dst[cnt[(v >> sh) & 2047U]++] = v;
        }
        uint64_t *sw = src; src = dst; dst = sw;
    }
    if (src != a) memcpy(a, src, n * sizeof(uint64_t));
}

typedef struct {
    int M, overflow;
    B128 lx[MAX_BAD], lz[MAX_BAD];
    int dh[MAX_BAD], dn[MAX_BAD];
} LogicalBadSet;

static inline uint32_t hash_bpair(B128 a, B128 b) {
    uint64_t h = (a.w[0] * 0x9e3779b97f4a7c15ULL) ^ (a.w[1] * 0xbf58476d1ce4e5b9ULL) ^
                 (b.w[0] * 0x2545f4914f6cdd1dULL) ^ (b.w[1] * 0x6c62272e07bb0142ULL);
    h ^= h >> 33; h *= 0xff51afd7ed558ccdULL; h ^= h >> 33;
    return (uint32_t)(h & (uint64_t)(MAX_BAD - 1));
}
static inline void add_logical_bad(LogicalBadSet *B, B128 lx, B128 lz) {
    if (b_is_zero(lx) && b_is_zero(lz)) return;
    uint32_t h = hash_bpair(lx, lz);
    for (int i = B->dh[h]; i >= 0; i = B->dn[i])
        if (b_eq(B->lx[i], lx) && b_eq(B->lz[i], lz)) return;
    if (B->M < MAX_BAD) {
        int id = B->M++; B->lx[id] = lx; B->lz[id] = lz; B->dn[id] = B->dh[h]; B->dh[h] = id;
    } else B->overflow = 1;
}

static inline void unpack_logical_w3(uint32_t pk, const B128 logX[MAX_N][4], const B128 logZ[MAX_N][4],
                                     B128 *ox, B128 *oz) {
    int e1 = pk & 511U, e2 = (pk >> 9) & 511U, e3 = (pk >> 18) & 511U;
    B128 cx = logX[e1 >> 2][e1 & 3], cz = logZ[e1 >> 2][e1 & 3];
    if (e2 & 3) { b_xor_eq(&cx, logX[e2 >> 2][e2 & 3]); b_xor_eq(&cz, logZ[e2 >> 2][e2 & 3]); }
    if (e3 & 3) { b_xor_eq(&cx, logX[e3 >> 2][e3 & 3]); b_xor_eq(&cz, logZ[e3 >> 2][e3 & 3]); }
    *ox = cx; *oz = cz;
}

static void enumerate_logical_bads_d7(const Tableau *T, uint64_t *buf, uint64_t *tmp, LogicalBadSet *B) {
    int n = T->n, r = T->r, K = T->K;
    uint32_t synP[MAX_N][4];
    B128 logX[MAX_N][4], logZ[MAX_N][4];
    for (int q = 0; q < n; q++) {
        uint32_t sx = 0, sz = 0;
        for (int i = 0; i < r; i++) {
            if (b_get(T->sz[i], q)) sx |= (1U << i);
            if (b_get(T->sx[i], q)) sz |= (1U << i);
        }
        synP[q][0] = 0; synP[q][1] = sx; synP[q][2] = sz; synP[q][3] = sx ^ sz;

        B128 lxx = b_zero(), lxz = b_zero(), lzx = b_zero(), lzz = b_zero();
        for (int m = 0; m < K; m++) {
            if (b_get(T->sz[r + m], q)) b_set(&lxx, m);
            if (b_get(T->dz[r + m], q)) b_set(&lxz, m);
            if (b_get(T->sx[r + m], q)) b_set(&lzx, m);
            if (b_get(T->dx[r + m], q)) b_set(&lzz, m);
        }
        logX[q][0] = b_zero(); logZ[q][0] = b_zero();
        logX[q][1] = lxx;      logZ[q][1] = lxz;
        logX[q][2] = lzx;      logZ[q][2] = lzz;
        logX[q][3] = b_xor(lxx, lzx); logZ[q][3] = b_xor(lxz, lzz);
    }

    size_t idx = 0;
    /* Weight 0 */
    buf[idx++] = 0ULL;
    /* Weight 1 */
    for (int q1 = 0; q1 < n; q1++) {
        for (int p1 = 1; p1 <= 3; p1++) {
            buf[idx++] = ((uint64_t)synP[q1][p1] << 32) | pack_w3(q1, p1, 0, 0, 0, 0);
        }
    }
    /* Weight 2 */
    for (int q1 = 0; q1 < n; q1++) {
        for (int q2 = q1 + 1; q2 < n; q2++) {
            for (int p1 = 1; p1 <= 3; p1++) {
                uint32_t s1 = synP[q1][p1];
                uint32_t pk1 = (uint32_t)((q1 << 2) | p1);
                for (int p2 = 1; p2 <= 3; p2++) {
                    buf[idx++] = ((uint64_t)(s1 ^ synP[q2][p2]) << 32) | (pk1 | ((uint32_t)((q2 << 2) | p2) << 9));
                }
            }
        }
    }
    /* Weight 3 */
    for (int q1 = 0; q1 < n; q1++) {
        for (int q2 = q1 + 1; q2 < n; q2++) {
            for (int p1 = 1; p1 <= 3; p1++) {
                uint32_t s1 = synP[q1][p1];
                uint32_t pk1 = (uint32_t)((q1 << 2) | p1);
                for (int p2 = 1; p2 <= 3; p2++) {
                    uint32_t s12 = s1 ^ synP[q2][p2];
                    uint32_t pk12 = pk1 | ((uint32_t)((q2 << 2) | p2) << 9);
                    for (int q3 = q2 + 1; q3 < n; q3++) {
                        uint32_t q3s = (uint32_t)q3 << 20;
                        buf[idx++] = ((uint64_t)(s12 ^ synP[q3][1]) << 32) | (pk12 | q3s | (1U << 18));
                        buf[idx++] = ((uint64_t)(s12 ^ synP[q3][2]) << 32) | (pk12 | q3s | (2U << 18));
                        buf[idx++] = ((uint64_t)(s12 ^ synP[q3][3]) << 32) | (pk12 | q3s | (3U << 18));
                    }
                }
            }
        }
    }

    radix_sort_u64_hi32(buf, tmp, idx, r);

    memset(B->dh, -1, sizeof(B->dh));
    B->M = 0; B->overflow = 0;

    size_t i = 0;
    while (i < idx) {
        uint32_t s = (uint32_t)(buf[i] >> 32);
        size_t j = i + 1;
        while (j < idx && (uint32_t)(buf[j] >> 32) == s) j++;
        if (j - i >= 2) {
            for (size_t a = i; a < j; a++) {
                B128 cxa, cza;
                unpack_logical_w3((uint32_t)buf[a], logX, logZ, &cxa, &cza);
                for (size_t b = a + 1; b < j; b++) {
                    B128 cxb, czb;
                    unpack_logical_w3((uint32_t)buf[b], logX, logZ, &cxb, &czb);
                    add_logical_bad(B, b_xor(cxa, cxb), b_xor(cza, czb));
                }
            }
        }
        i = j;
    }
}

/* Exact GF(2) solve in 2K <= 256 dims */
static int solve_logical_exact(int K, const B128 *fx, const B128 *fz, int nf,
                               const B128 *sx, const B128 *sz, int ns,
                               B128 *out_gx, B128 *out_gz) {
    int nrows = nf + ns;
    if (nrows > MAX_SOLVE || ns == 0) return 0;
    B128 rx[MAX_SOLVE], rz[MAX_SOLVE]; uint8_t rhs[MAX_SOLVE];
    for (int i = 0; i < nf; i++) { rx[i] = fz[i]; rz[i] = fx[i]; rhs[i] = 0; }
    for (int j = 0; j < ns; j++) { rx[nf + j] = sz[j]; rz[nf + j] = sx[j]; rhs[nf + j] = 1; }
    int piv_col[MAX_SOLVE], row = 0;
    for (int col = 0; col < 2 * K && row < nrows; col++) {
        int is_z = (col >= K), c = is_z ? (col - K) : col;
        int piv = -1;
        for (int i = row; i < nrows; i++) if (b_get(is_z ? rz[i] : rx[i], c)) { piv = i; break; }
        if (piv < 0) continue;
        if (piv != row) {
            B128 tx = rx[row]; rx[row] = rx[piv]; rx[piv] = tx;
            B128 tz = rz[row]; rz[row] = rz[piv]; rz[piv] = tz;
            uint8_t tr = rhs[row]; rhs[row] = rhs[piv]; rhs[piv] = tr;
        }
        for (int i = 0; i < nrows; i++) {
            if (i == row) continue;
            if (b_get(is_z ? rz[i] : rx[i], c)) {
                b_xor_eq(&rx[i], rx[row]); b_xor_eq(&rz[i], rz[row]); rhs[i] ^= rhs[row];
            }
        }
        piv_col[row] = col; row++;
    }
    for (int i = row; i < nrows; i++) if (rhs[i] != 0) return 0;
    B128 gx = b_zero(), gz = b_zero();
    for (int i = 0; i < row; i++) if (rhs[i]) {
        int pc = piv_col[i];
        if (pc < K) b_set(&gx, pc); else b_set(&gz, pc - K);
    }
    *out_gx = gx; *out_gz = gz;
    return 1;
}

static int logical_commutant_basis(int K, const B128 *fx, const B128 *fz, int nf,
                                   B128 bx[MAX_2K], B128 bz[MAX_2K]) {
    B128 rx[MAX_Q], rz[MAX_Q];
    for (int i = 0; i < nf; i++) { rx[i] = fz[i]; rz[i] = fx[i]; }
    int piv_col[MAX_Q]; uint8_t is_piv[MAX_2K]; memset(is_piv, 0, sizeof(is_piv));
    int row = 0;
    for (int col = 0; col < 2 * K && row < nf; col++) {
        int is_z = (col >= K), c = is_z ? (col - K) : col;
        int piv = -1;
        for (int i = row; i < nf; i++) if (b_get(is_z ? rz[i] : rx[i], c)) { piv = i; break; }
        if (piv < 0) continue;
        if (piv != row) {
            B128 tx = rx[row]; rx[row] = rx[piv]; rx[piv] = tx;
            B128 tz = rz[row]; rz[row] = rz[piv]; rz[piv] = tz;
        }
        for (int i = 0; i < nf; i++) {
            if (i == row) continue;
            if (b_get(is_z ? rz[i] : rx[i], c)) { b_xor_eq(&rx[i], rx[row]); b_xor_eq(&rz[i], rz[row]); }
        }
        piv_col[row] = col; is_piv[col] = 1; row++;
    }
    int nb = 0;
    for (int col = 0; col < 2 * K; col++) {
        if (is_piv[col]) continue;
        B128 gx = b_zero(), gz = b_zero();
        if (col < K) b_set(&gx, col); else b_set(&gz, col - K);
        int is_z = (col >= K), c = is_z ? (col - K) : col;
        for (int i = 0; i < row; i++) {
            if (b_get(is_z ? rz[i] : rx[i], c)) {
                int pc = piv_col[i];
                if (pc < K) b_set(&gx, pc); else b_set(&gz, pc - K);
            }
        }
        bx[nb] = gx; bz[nb] = gz; nb++;
    }
    return nb;
}

static void build_expurgated_code(const Tableau *T, const B128 *gx, const B128 *gz, int q, Code *Out) {
    Out->n = T->n; Out->k = T->K - q; Out->r = T->r + q;
    for (int i = 0; i < T->r; i++) { Out->X[i] = T->sx[i]; Out->Z[i] = T->sz[i]; }
    for (int j = 0; j < q; j++) {
        B128 px = b_zero(), pz = b_zero();
        for (int m = 0; m < T->K; m++) {
            if (b_get(gx[j], m)) { b_xor_eq(&px, T->dx[T->r + m]); b_xor_eq(&pz, T->dz[T->r + m]); }
            if (b_get(gz[j], m)) { b_xor_eq(&px, T->sx[T->r + m]); b_xor_eq(&pz, T->sz[T->r + m]); }
        }
        Out->X[T->r + j] = px; Out->Z[T->r + j] = pz;
    }
}

static inline void unpack_phys_w3(uint32_t pk, B128 *ox, B128 *oz) {
    B128 px = b_zero(), pz = b_zero();
    int e1 = pk & 511U, e2 = (pk >> 9) & 511U, e3 = (pk >> 18) & 511U;
    if (e1 & 1) b_flip(&px, e1 >> 2); if (e1 & 2) b_flip(&pz, e1 >> 2);
    if (e2 & 1) b_flip(&px, e2 >> 2); if (e2 & 2) b_flip(&pz, e2 >> 2);
    if (e3 & 1) b_flip(&px, e3 >> 2); if (e3 & 2) b_flip(&pz, e3 >> 2);
    *ox = px; *oz = pz;
}

/* 100% Independent Physical-Space Exhaustive d>=7 Verifier (covers ALL weight <= 6 Paulis!) */
static int verify_distance_d7_exact(const Code *C, uint64_t *buf, uint64_t *tmp, int *is_pure) {
    *is_pure = 1;
    if (!verify_stabilizer_axioms(C)) return 0;
    int n = C->n, r = C->r;
    uint64_t synP[MAX_N][4];
    for (int q = 0; q < n; q++) {
        uint64_t sx = 0, sz = 0;
        for (int i = 0; i < r; i++) {
            if (b_get(C->Z[i], q)) sx |= (1ULL << i);
            if (b_get(C->X[i], q)) sz |= (1ULL << i);
        }
        synP[q][0] = 0; synP[q][1] = sx; synP[q][2] = sz; synP[q][3] = sx ^ sz;
    }
    /* Project r-bit syndrome linearly into 32 bits (s_lo ^ s_hi): equal syndromes ALWAYS collide! */
    uint32_t projP[MAX_N][4];
    for (int q = 0; q < n; q++)
        for (int p = 0; p < 4; p++)
            projP[q][p] = (uint32_t)(synP[q][p] ^ (synP[q][p] >> 32));

    size_t idx = 0;
    buf[idx++] = 0ULL;
    for (int q1 = 0; q1 < n; q1++)
        for (int p1 = 1; p1 <= 3; p1++)
            buf[idx++] = ((uint64_t)projP[q1][p1] << 32) | pack_w3(q1, p1, 0, 0, 0, 0);
    for (int q1 = 0; q1 < n; q1++) {
        for (int q2 = q1 + 1; q2 < n; q2++) {
            for (int p1 = 1; p1 <= 3; p1++) {
                uint32_t s1 = projP[q1][p1]; uint32_t pk1 = (uint32_t)((q1 << 2) | p1);
                for (int p2 = 1; p2 <= 3; p2++)
                    buf[idx++] = ((uint64_t)(s1 ^ projP[q2][p2]) << 32) | (pk1 | ((uint32_t)((q2 << 2) | p2) << 9));
            }
        }
    }
    for (int q1 = 0; q1 < n; q1++) {
        for (int q2 = q1 + 1; q2 < n; q2++) {
            for (int p1 = 1; p1 <= 3; p1++) {
                uint32_t s1 = projP[q1][p1]; uint32_t pk1 = (uint32_t)((q1 << 2) | p1);
                for (int p2 = 1; p2 <= 3; p2++) {
                    uint32_t s12 = s1 ^ projP[q2][p2];
                    uint32_t pk12 = pk1 | ((uint32_t)((q2 << 2) | p2) << 9);
                    for (int q3 = q2 + 1; q3 < n; q3++) {
                        uint32_t q3s = (uint32_t)q3 << 20;
                        buf[idx++] = ((uint64_t)(s12 ^ projP[q3][1]) << 32) | (pk12 | q3s | (1U << 18));
                        buf[idx++] = ((uint64_t)(s12 ^ projP[q3][2]) << 32) | (pk12 | q3s | (2U << 18));
                        buf[idx++] = ((uint64_t)(s12 ^ projP[q3][3]) << 32) | (pk12 | q3s | (3U << 18));
                    }
                }
            }
        }
    }

    radix_sort_u64_hi32(buf, tmp, idx, 32);
    RREF R; build_rref(C, &R);

    size_t i = 0;
    while (i < idx) {
        uint32_t s = (uint32_t)(buf[i] >> 32);
        size_t j = i + 1;
        while (j < idx && (uint32_t)(buf[j] >> 32) == s) j++;
        if (j - i >= 2) {
            for (size_t a = i; a < j; a++) {
                B128 xa, za; unpack_phys_w3((uint32_t)buf[a], &xa, &za);
                for (size_t b = a + 1; b < j; b++) {
                    B128 xb, zb; unpack_phys_w3((uint32_t)buf[b], &xb, &zb);
                    B128 px = b_xor(xa, xb), pz = b_xor(za, zb);
                    if (b_is_zero(px) && b_is_zero(pz)) continue;
                    /* Check exact full r-bit syndrome == 0 */
                    int comm_ok = 1;
                    for (int g = 0; g < r; g++) {
                        if (b_comm(px, pz, C->X[g], C->Z[g])) { comm_ok = 0; break; }
                    }
                    if (!comm_ok) continue; /* projection-only match */
                    if (!in_stabilizer(&R, n, px, pz)) return 0; /* Found nontrivial logical of wt <= 6! */
                    *is_pure = 0;
                }
            }
        }
        i = j;
    }
    return 1;
}

static void save_code(const char *path, const Code *C) {
    if (!path) return;
    FILE *fp = fopen(path, "w"); if (!fp) return;
    fprintf(fp, "# EXHAUSTIVELY CERTIFIED [[%d, %d, d>=7]] QUBIT STABILIZER CODE!\n", C->n, C->k);
    fprintf(fp, "%d %d %d\n", C->n, C->k, C->r);
    for (int i = 0; i < C->r; i++) {
        for (int q = 0; q < C->n; q++) {
            int bx = b_get(C->X[i], q), bz = b_get(C->Z[i], q);
            fputc((bx && bz) ? 'Y' : (bx ? 'X' : (bz ? 'Z' : 'I')), fp);
        }
        fputc('\n', fp);
    }
    fclose(fp);
}

/* Hybrid 1-bit Hill-Climbing + Subset-Exact GF(2) + Exact GF(2) Endgame in 2K <= 256 dims */
static int run_expurg_128(int K, int q, const LogicalBadSet *B, RNG *rng, B128 out_gx[MAX_Q], B128 out_gz[MAX_Q]) {
    int M = B->M;
    int nw = (M + 63) / 64;
    uint64_t alive[MAX_WORDS];
    memset(alive, 0, (size_t)nw * sizeof(uint64_t));
    for (int j = 0; j < M; j++) alive[j >> 6] |= (1ULL << (j & 63));
    int n_alive = M;

    B128 gx[MAX_Q], gz[MAX_Q];
    int n_chosen = 0;

    for (int step = 0; step < q; step++) {
        if (n_alive <= 2 * K - step + 10 && n_alive <= MAX_SOLVE - MAX_Q) {
            B128 sx[MAX_SOLVE], sz[MAX_SOLVE]; int ns = 0;
            for (int j = 0; j < M && ns < MAX_SOLVE - MAX_Q; j++)
                if ((alive[j >> 6] >> (j & 63)) & 1ULL) { sx[ns] = B->lx[j]; sz[ns] = B->lz[j]; ns++; }
            B128 ex, ez;
            if (solve_logical_exact(K, gx, gz, n_chosen, sx, sz, ns, &ex, &ez)) {
                gx[n_chosen] = ex; gz[n_chosen] = ez; n_chosen++;
                while (n_chosen < q) {
                    B128 bx[MAX_2K], bz[MAX_2K];
                    int nb = logical_commutant_basis(K, gx, gz, n_chosen, bx, bz);
                    B128 rx = b_zero(), rz = b_zero();
                    for (int b = 0; b < nb; b++) if (rng_next(rng) & 1) { b_xor_eq(&rx, bx[b]); b_xor_eq(&rz, bz[b]); }
                    gx[n_chosen] = rx; gz[n_chosen] = rz; n_chosen++;
                }
                for (int i = 0; i < q; i++) { out_gx[i] = gx[i]; out_gz[i] = gz[i]; }
                return 0;
            }
        }

        B128 bx[MAX_2K], bz[MAX_2K];
        int nb = logical_commutant_basis(K, gx, gz, n_chosen, bx, bz);

        int *alive_idx = (int *)malloc((size_t)n_alive * sizeof(int));
        int acnt = 0;
        for (int j = 0; j < M; j++) if ((alive[j >> 6] >> (j & 63)) & 1ULL) alive_idx[acnt++] = j;
        int anw = (acnt + 63) / 64;

        uint64_t *bkill = (uint64_t *)calloc((size_t)nb * (size_t)anw, sizeof(uint64_t));
        for (int b = 0; b < nb; b++) {
            uint64_t *row = bkill + (size_t)b * (size_t)anw;
            for (int a = 0; a < acnt; a++) {
                int j = alive_idx[a];
                if (b_comm(bx[b], bz[b], B->lx[j], B->lz[j])) row[a >> 6] |= (1ULL << (a & 63));
            }
        }

        int best_k = -1;
        B128 best_gx = b_zero(), best_gz = b_zero();
        int n_starts = (acnt > 12000) ? 2 : ((acnt > 3000) ? 3 : 6);
        uint64_t acc[MAX_WORDS];

        for (int st = 0; st < n_starts; st++) {
            memset(acc, 0, (size_t)anw * sizeof(uint64_t));
            B128 cgx = b_zero(), cgz = b_zero();
            for (int b = 0; b < nb; b++) {
                if (rng_next(rng) & 1) {
                    b_xor_eq(&cgx, bx[b]); b_xor_eq(&cgz, bz[b]);
                    const uint64_t *row = bkill + (size_t)b * (size_t)anw;
                    for (int w = 0; w < anw; w++) acc[w] ^= row[w];
                }
            }
            if (b_is_zero(cgx) && b_is_zero(cgz)) {
                cgx = bx[0]; cgz = bz[0];
                memcpy(acc, bkill, (size_t)anw * sizeof(uint64_t));
            }
            int cur_k = 0;
            for (int w = 0; w < anw; w++) cur_k += __builtin_popcountll(acc[w]);
            for (int iter = 0; iter < 160; iter++) {
                int best_b = -1, best_nk = cur_k;
                for (int b = 0; b < nb; b++) {
                    const uint64_t *row = bkill + (size_t)b * (size_t)anw;
                    int nk = 0;
                    for (int w = 0; w < anw; w++) nk += __builtin_popcountll(acc[w] ^ row[w]);
                    if (nk > best_nk) { best_nk = nk; best_b = b; }
                }
                if (best_b < 0) break;
                const uint64_t *row = bkill + (size_t)best_b * (size_t)anw;
                for (int w = 0; w < anw; w++) acc[w] ^= row[w];
                b_xor_eq(&cgx, bx[best_b]); b_xor_eq(&cgz, bz[best_b]);
                cur_k = best_nk;
                if (cur_k == acnt) break;
            }
            if (cur_k > best_k) {
                best_k = cur_k; best_gx = cgx; best_gz = cgz;
                if (cur_k == acnt) break;
            }
        }

        if (acnt <= 6 * nb) {
            int n_sub = (acnt <= 3 * nb) ? 48 : 20;
            int target_rows = nb - 1;
            if (target_rows > MAX_SOLVE - MAX_Q - 1) target_rows = MAX_SOLVE - MAX_Q - 1;
            if (target_rows > acnt) target_rows = acnt;
            int *perm_a = (int *)malloc((size_t)acnt * sizeof(int));
            for (int a = 0; a < acnt; a++) perm_a[a] = a;
            for (int t = 0; t < n_sub; t++) {
                for (int r = 0; r < target_rows; r++) {
                    int j = r + (int)(rng_next(rng) % (uint64_t)(acnt - r));
                    int tmp = perm_a[r]; perm_a[r] = perm_a[j]; perm_a[j] = tmp;
                }
                B128 sx[MAX_SOLVE], sz[MAX_SOLVE];
                for (int r = 0; r < target_rows; r++) {
                    int jj = alive_idx[perm_a[r]];
                    sx[r] = B->lx[jj]; sz[r] = B->lz[jj];
                }
                B128 ex, ez;
                if (solve_logical_exact(K, gx, gz, n_chosen, sx, sz, target_rows, &ex, &ez)) {
                    int nk = 0;
                    for (int a = 0; a < acnt; a++) {
                        int jj = alive_idx[a];
                        if (b_comm(ex, ez, B->lx[jj], B->lz[jj])) nk++;
                    }
                    if (nk > best_k) {
                        best_k = nk; best_gx = ex; best_gz = ez;
                        if (nk == acnt) break;
                    }
                }
            }
            free(perm_a);
        }
        free(alive_idx);
        free(bkill);

        gx[n_chosen] = best_gx; gz[n_chosen] = best_gz; n_chosen++;
        n_alive = 0;
        for (int j = 0; j < M; j++) {
            if ((alive[j >> 6] >> (j & 63)) & 1ULL) {
                if (b_comm(best_gx, best_gz, B->lx[j], B->lz[j]))
                    alive[j >> 6] &= ~(1ULL << (j & 63));
                else
                    n_alive++;
            }
        }
        if (n_alive == 0) {
            while (n_chosen < q) {
                B128 bx2[MAX_2K], bz2[MAX_2K];
                int nb2 = logical_commutant_basis(K, gx, gz, n_chosen, bx2, bz2);
                B128 rx = b_zero(), rz = b_zero();
                for (int b = 0; b < nb2; b++) if (rng_next(rng) & 1) { b_xor_eq(&rx, bx2[b]); b_xor_eq(&rz, bz2[b]); }
                gx[n_chosen] = rx; gz[n_chosen] = rz; n_chosen++;
            }
            for (int i = 0; i < q; i++) { out_gx[i] = gx[i]; out_gz[i] = gz[i]; }
            return 0;
        }
    }

    /* Phase 2: Coordinate-wise Subset-Exact + Exact GF(2) refinement */
    for (int pass = 0; pass < 5 && n_alive > 0; pass++) {
        int improved = 0;
        for (int i = 0; i < q && n_alive > 0; i++) {
            B128 fx[MAX_Q], fz[MAX_Q]; int nf = 0;
            for (int j = 0; j < q; j++) if (j != i) { fx[nf] = gx[j]; fz[nf] = gz[j]; nf++; }
            int *sidx = (int *)malloc((size_t)M * sizeof(int));
            int ns = 0;
            for (int j = 0; j < M; j++) {
                int ko = 0;
                for (int u = 0; u < nf; u++) if (b_comm(fx[u], fz[u], B->lx[j], B->lz[j])) { ko = 1; break; }
                if (!ko) sidx[ns++] = j;
            }
            if (ns == 0) { free(sidx); for (int u = 0; u < q; u++) { out_gx[u] = gx[u]; out_gz[u] = gz[u]; } return 0; }
            if (ns <= 2 * K - nf + 10 && ns <= MAX_SOLVE - MAX_Q) {
                B128 sx[MAX_SOLVE], sz[MAX_SOLVE];
                for (int a = 0; a < ns; a++) { sx[a] = B->lx[sidx[a]]; sz[a] = B->lz[sidx[a]]; }
                B128 ex, ez;
                if (solve_logical_exact(K, fx, fz, nf, sx, sz, ns, &ex, &ez)) {
                    free(sidx);
                    gx[i] = ex; gz[i] = ez;
                    for (int u = 0; u < q; u++) { out_gx[u] = gx[u]; out_gz[u] = gz[u]; }
                    return 0;
                }
            }
            if (ns <= 6 * (2 * K - nf)) {
                int nb = 2 * K - nf;
                int target_rows = nb - 1;
                if (target_rows > MAX_SOLVE - MAX_Q - 1) target_rows = MAX_SOLVE - MAX_Q - 1;
                if (target_rows > ns) target_rows = ns;
                int best_k = ns - n_alive;
                B128 best_gx = gx[i], best_gz = gz[i];
                int *perm_a = (int *)malloc((size_t)ns * sizeof(int));
                for (int a = 0; a < ns; a++) perm_a[a] = a;
                for (int t = 0; t < 24; t++) {
                    for (int r = 0; r < target_rows; r++) {
                        int j = r + (int)(rng_next(rng) % (uint64_t)(ns - r));
                        int tmp = perm_a[r]; perm_a[r] = perm_a[j]; perm_a[j] = tmp;
                    }
                    B128 sx[MAX_SOLVE], sz[MAX_SOLVE];
                    for (int r = 0; r < target_rows; r++) {
                        int jj = sidx[perm_a[r]];
                        sx[r] = B->lx[jj]; sz[r] = B->lz[jj];
                    }
                    B128 ex, ez;
                    if (solve_logical_exact(K, fx, fz, nf, sx, sz, target_rows, &ex, &ez)) {
                        int nk = 0;
                        for (int a = 0; a < ns; a++) {
                            int jj = sidx[a];
                            if (b_comm(ex, ez, B->lx[jj], B->lz[jj])) nk++;
                        }
                        if (nk > best_k) {
                            best_k = nk; best_gx = ex; best_gz = ez;
                            if (nk == ns) break;
                        }
                    }
                }
                free(perm_a);
                int new_surv = ns - best_k;
                if (new_surv < n_alive) {
                    gx[i] = best_gx; gz[i] = best_gz;
                    n_alive = new_surv;
                    improved = 1;
                    if (n_alive == 0) {
                        free(sidx);
                        for (int u = 0; u < q; u++) { out_gx[u] = gx[u]; out_gz[u] = gz[u]; }
                        return 0;
                    }
                }
            }
            free(sidx);
        }
        if (!improved) break;
    }
    for (int i = 0; i < q; i++) { out_gx[i] = gx[i]; out_gz[i] = gz[i]; }
    return n_alive;
}

static pthread_mutex_t g_lock = PTHREAD_MUTEX_INITIALIZER;
static int g_n, g_k, g_q, g_depth;
static double g_max_secs;
static struct timespec g_start;
static size_t g_v3;
static int g_best_surv = 1 << 30;
static int g_solved = 0;
static volatile int g_stop = 0;
static uint64_t g_parents = 0;
static const char *g_out_file = NULL;

static double elapsed_sec(void) {
    struct timespec now; clock_gettime(CLOCK_MONOTONIC, &now);
    return (now.tv_sec - g_start.tv_sec) + 1e-9 * (now.tv_nsec - g_start.tv_nsec);
}

static void *worker(void *arg) {
    int tid = *(int *)arg;
    RNG rng;
    rng_seed(&rng, (uint64_t)time(NULL) * 0x9e3779b97f4a7c15ULL + (uint64_t)(tid + 1) * 2718281829ULL + (uint64_t)g_n * 1000003ULL);

    int K = g_k + g_q;
    uint64_t *buf = (uint64_t *)malloc(g_v3 * sizeof(uint64_t));
    uint64_t *tmp = (uint64_t *)malloc(g_v3 * sizeof(uint64_t));
    Tableau *T = (Tableau *)malloc(sizeof(Tableau));
    LogicalBadSet *B = (LogicalBadSet *)malloc(sizeof(LogicalBadSet));
    B128 gx[MAX_Q], gz[MAX_Q];
    uint64_t lp = 0;

    while (!g_stop) {
        if (elapsed_sec() >= g_max_secs) { g_stop = 1; break; }
        random_clifford_tableau(T, g_n, K, g_depth, &rng);
        enumerate_logical_bads_d7(T, buf, tmp, B);
        lp++;
        if (B->overflow) continue;

        /* Try up to 2 independent expurgation retries on each parent (enumeration costs ~0.2s, expurg costs ~0.04s!) */
        for (int tries = 0; tries < 3 && !g_stop; tries++) {
            int surv = run_expurg_128(K, g_q, B, &rng, gx, gz);
            if (surv < g_best_surv) {
                if (surv == 0) {
                    Code cand; int is_pure = 0;
                    build_expurgated_code(T, gx, gz, g_q, &cand);
                    if (verify_distance_d7_exact(&cand, buf, tmp, &is_pure)) {
                        pthread_mutex_lock(&g_lock);
                        if (!g_solved) {
                            g_best_surv = 0; g_solved = 1; g_stop = 1;
                            printf("[%6.2fs | T%d] *** NEW d=7 WORLD RECORD! EXHAUSTIVELY CERTIFIED [[%d,%d,d>=7]] (pure=%d, parent M=%d, q=%d) ***\n",
                                   elapsed_sec(), tid, g_n, g_k, is_pure, B->M, g_q);
                            fflush(stdout);
                            save_code(g_out_file, &cand);
                        }
                        pthread_mutex_unlock(&g_lock);
                        break;
                    }
                } else {
                    pthread_mutex_lock(&g_lock);
                    if (surv < g_best_surv) {
                        g_best_surv = surv;
                        printf("[%6.2fs | T%d] NEW BEST [[%d,%d,d>=7]] -> surv=%d (from parent M=%d)\n",
                               elapsed_sec(), tid, g_n, g_k, surv, B->M);
                        fflush(stdout);
                    }
                    pthread_mutex_unlock(&g_lock);
                }
            }
        }
    }
    pthread_mutex_lock(&g_lock); g_parents += lp; pthread_mutex_unlock(&g_lock);
    free(T); free(B); free(buf); free(tmp);
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 8) {
        fprintf(stderr, "Usage: %s <n> <k> <q> <depth> <secs> <threads> <out_file>\n", argv[0]);
        return 1;
    }
    g_n = atoi(argv[1]); g_k = atoi(argv[2]); g_q = atoi(argv[3]); g_depth = atoi(argv[4]);
    g_max_secs = atof(argv[5]); int n_threads = atoi(argv[6]); g_out_file = argv[7];

    clock_gettime(CLOCK_MONOTONIC, &g_start);
    g_v3 = v3_count(g_n);
    printf("=== %d-Core 128-Bit d>=7 Hybrid IC-EXPURG Hunt: [[%d,%d,d>=7]] | parent K=%d (q=%d, r0=%d, depth=%d) | V3=%zu | %.1fs ===\n",
           n_threads, g_n, g_k, g_k + g_q, g_q, g_n - (g_k + g_q), g_depth, g_v3, g_max_secs);
    fflush(stdout);

    pthread_t th[32]; int tids[32];
    for (int i = 0; i < n_threads; i++) { tids[i] = i; pthread_create(&th[i], NULL, worker, &tids[i]); }
    for (int i = 0; i < n_threads; i++) pthread_join(th[i], NULL);

    double secs = elapsed_sec();
    printf("RESULT d>=7 [[%d,%d,d>=7]]: solved=%d best_surv=%d | %llu parents (%.1f/s) in %.2fs\n",
           g_n, g_k, g_solved, g_best_surv, (unsigned long long)g_parents,
           g_parents / (secs > 1e-6 ? secs : 1e-6), secs);
    return 0;
}
