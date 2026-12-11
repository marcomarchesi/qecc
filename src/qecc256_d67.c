/*
 * 10-Core Parallel-MITM C -O3 256-Bit Hybrid Subset-Exact IC-EXPURG Record Hunter
 * Author: Marco Marchesi <marco@heynod.si>
 * Acknowledgments: Assisted by Gemini 4 Neon (via Antigravity); provenance coordinated via the undisclosed NOD Protocol (2026).
 * Supports BOTH d >= 6 (weight<=2 hash + weight<=3 streaming probe) AND d >= 7 (parallel 256-bucket weight<=3 MITM)
 * across the ENTIRE n <= 256 Grassl table!
 *
 * Targets:
 *   - All 6 open d = 6 cells (n = 247..254, incl. +2k jumps at n = 248, 251, 254!)
 *   - All 16 remaining high-n d = 7 cells (n = 223..255, incl. +2k jumps at n = 236, 240, 251, 254!)
 *
 * Compile: clang -O3 -Wall -Wextra -pthread qecc256_d67.c -o qecc256_d67
 * Usage:   ./qecc256_d67 <d:6|7> <n> <k> <q> <depth> <secs> <threads> <out_file>
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>
#include <time.h>

#define MAX_N 256
#define MAX_2K 512
#define MAX_R 64
#define MAX_Q 12
#define MAX_BAD 262144
#define MAX_WORDS (MAX_BAD / 64)
#define MAX_SOLVE 560
#define MAX_THREADS 16

typedef struct { uint64_t w[4]; } B256;

static inline B256 b_zero(void) { B256 r = {{0, 0, 0, 0}}; return r; }
static inline int b_is_zero(B256 a) { return (a.w[0] | a.w[1] | a.w[2] | a.w[3]) == 0ULL; }
static inline int b_eq(B256 a, B256 b) {
    return a.w[0]==b.w[0] && a.w[1]==b.w[1] && a.w[2]==b.w[2] && a.w[3]==b.w[3];
}
static inline B256 b_xor(B256 a, B256 b) {
    B256 r = {{a.w[0]^b.w[0], a.w[1]^b.w[1], a.w[2]^b.w[2], a.w[3]^b.w[3]}};
    return r;
}
static inline void b_xor_eq(B256 *a, B256 b) {
    a->w[0] ^= b.w[0]; a->w[1] ^= b.w[1]; a->w[2] ^= b.w[2]; a->w[3] ^= b.w[3];
}
static inline int b_get(B256 a, int idx) { return (int)((a.w[idx >> 6] >> (idx & 63)) & 1ULL); }
static inline void b_set(B256 *a, int idx) { a->w[idx >> 6] |= (1ULL << (idx & 63)); }
static inline void b_flip(B256 *a, int idx) { a->w[idx >> 6] ^= (1ULL << (idx & 63)); }

static inline int b_comm(B256 x1, B256 z1, B256 x2, B256 z2) {
    uint64_t t = ((x1.w[0] & z2.w[0]) ^ (z1.w[0] & x2.w[0])) ^
                 ((x1.w[1] & z2.w[1]) ^ (z1.w[1] & x2.w[1])) ^
                 ((x1.w[2] & z2.w[2]) ^ (z1.w[2] & x2.w[2])) ^
                 ((x1.w[3] & z2.w[3]) ^ (z1.w[3] & x2.w[3]));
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

typedef struct { int n, k, r; B256 X[MAX_R], Z[MAX_R]; } Code;
typedef struct { int r; int piv_col[MAX_R]; B256 rx[MAX_R], rz[MAX_R]; } RREF;

static int build_rref(const Code *C, RREF *R) {
    int r = C->r, n = C->n;
    B256 ax[MAX_R], az[MAX_R];
    for (int i = 0; i < r; i++) { ax[i] = C->X[i]; az[i] = C->Z[i]; }
    int row = 0;
    for (int col = 0; col < 2 * n && row < r; col++) {
        int is_z = (col >= n), c = is_z ? (col - n) : col;
        int piv = -1;
        for (int i = row; i < r; i++) if (b_get(is_z ? az[i] : ax[i], c)) { piv = i; break; }
        if (piv < 0) continue;
        if (piv != row) {
            B256 tx = ax[row]; ax[row] = ax[piv]; ax[piv] = tx;
            B256 tz = az[row]; az[row] = az[piv]; az[piv] = tz;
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
static inline int in_stabilizer(const RREF *R, int n, B256 px, B256 pz) {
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
    B256 sx[MAX_N], sz[MAX_N];
    B256 dx[MAX_N], dz[MAX_N];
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

/* Pack weight <= 3 Pauli on n <= 256 into 30 bits: 3 slots of 10 bits (q:8 bits, p:2 bits). p=0 means unused! */
static inline uint32_t pack30(int q1, int p1, int q2, int p2, int q3, int p3) {
    return (uint32_t)((q1 << 2) | p1) |
           ((uint32_t)((q2 << 2) | p2) << 10) |
           ((uint32_t)((q3 << 2) | p3) << 20);
}
static inline uint64_t syn_of_pk30(uint32_t pk, const uint64_t synP[MAX_N][4]) {
    int e1 = pk & 1023U, e2 = (pk >> 10) & 1023U, e3 = (pk >> 20) & 1023U;
    uint64_t s = synP[e1 >> 2][e1 & 3];
    if (e2 & 3) s ^= synP[e2 >> 2][e2 & 3];
    if (e3 & 3) s ^= synP[e3 >> 2][e3 & 3];
    return s;
}
static inline void unpack_logical30(uint32_t pk, const B256 logX[MAX_N][4], const B256 logZ[MAX_N][4],
                                    B256 *ox, B256 *oz) {
    int e1 = pk & 1023U, e2 = (pk >> 10) & 1023U, e3 = (pk >> 20) & 1023U;
    B256 cx = logX[e1 >> 2][e1 & 3], cz = logZ[e1 >> 2][e1 & 3];
    if (e2 & 3) { b_xor_eq(&cx, logX[e2 >> 2][e2 & 3]); b_xor_eq(&cz, logZ[e2 >> 2][e2 & 3]); }
    if (e3 & 3) { b_xor_eq(&cx, logX[e3 >> 2][e3 & 3]); b_xor_eq(&cz, logZ[e3 >> 2][e3 & 3]); }
    *ox = cx; *oz = cz;
}
static inline void unpack_phys30(uint32_t pk, B256 *ox, B256 *oz) {
    B256 px = b_zero(), pz = b_zero();
    int e1 = pk & 1023U, e2 = (pk >> 10) & 1023U, e3 = (pk >> 20) & 1023U;
    if (e1 & 1) b_flip(&px, e1 >> 2); if (e1 & 2) b_flip(&pz, e1 >> 2);
    if (e2 & 1) b_flip(&px, e2 >> 2); if (e2 & 2) b_flip(&pz, e2 >> 2);
    if (e3 & 1) b_flip(&px, e3 >> 2); if (e3 & 2) b_flip(&pz, e3 >> 2);
    *ox = px; *oz = pz;
}

static size_t v3_count(int n) {
    size_t nn = (size_t)n;
    return 1 + 3 * nn + 9 * nn * (nn - 1) / 2 + 27 * nn * (nn - 1) * (nn - 2) / 6;
}
static size_t v2_count(int n) {
    size_t nn = (size_t)n;
    return 1 + 3 * nn + 9 * nn * (nn - 1) / 2;
}

typedef struct {
    int M, overflow;
    B256 lx[MAX_BAD], lz[MAX_BAD];
    int dh[MAX_BAD], dn[MAX_BAD];
} LogicalBadSet;

static inline uint32_t hash_bpair(B256 a, B256 b) {
    uint64_t h = (a.w[0] * 0x9e3779b97f4a7c15ULL) ^ (a.w[1] * 0xbf58476d1ce4e5b9ULL) ^
                 (a.w[2] * 0x94d049bb133111ebULL) ^ (a.w[3] * 0x517cc1b727220a95ULL) ^
                 (b.w[0] * 0x2545f4914f6cdd1dULL) ^ (b.w[1] * 0x6c62272e07bb0142ULL) ^
                 (b.w[2] * 0xd6e8feb86659fd93ULL) ^ (b.w[3] * 0xa24baed4963ee407ULL);
    h ^= h >> 33; h *= 0xff51afd7ed558ccdULL; h ^= h >> 33;
    return (uint32_t)(h & (uint64_t)(MAX_BAD - 1));
}
static inline void add_logical_bad(LogicalBadSet *B, B256 lx, B256 lz) {
    if (b_is_zero(lx) && b_is_zero(lz)) return;
    uint32_t h = hash_bpair(lx, lz);
    for (int i = B->dh[h]; i >= 0; i = B->dn[i])
        if (b_eq(B->lx[i], lx) && b_eq(B->lz[i], lz)) return;
    if (B->M < MAX_BAD) {
        int id = B->M++; B->lx[id] = lx; B->lz[id] = lz; B->dn[id] = B->dh[h]; B->dh[h] = id;
    } else B->overflow = 1;
}

/* ============================================================================
 * PARALLEL 256-BUCKET WEIGHT<=3 MITM ENGINE (for BOTH d=7 logical enum & physical verify!)
 * ============================================================================ */
typedef struct {
    int n, r, K, mode; /* mode 0: logical enum, mode 1: physical verify */
    int n_threads;
    uint64_t synP[MAX_N][4];
    uint32_t projP[MAX_N][4];
    B256 logX[MAX_N][4], logZ[MAX_N][4];
    const Code *C;
    const RREF *R;
    uint64_t *buf;
    size_t local_cnt[MAX_THREADS][256];
    size_t b_start[256], b_len[256];
    size_t t_off[MAX_THREADS][256];
    volatile int next_bucket;
    pthread_mutex_t lock;
    LogicalBadSet *B;
    volatile int phys_failed;
    volatile int phys_impure;
} ParD7Ctx;

/* Dynamic interleaved q1 assignment: thread tid handles q1 % n_threads == tid (balanced load!) */
static void *d7_count_worker(void *arg) {
    ParD7Ctx *ctx = ((ParD7Ctx **)arg)[0];
    int tid = (int)(intptr_t)(((void **)arg)[1]);
    int n = ctx->n, nt = ctx->n_threads;
    size_t *lc = ctx->local_cnt[tid];
    memset(lc, 0, 256 * sizeof(size_t));
    if (tid == 0) lc[0]++; /* weight 0 */
    for (int q1 = tid; q1 < n; q1 += nt) {
        for (int p1 = 1; p1 <= 3; p1++) {
            uint32_t s1 = ctx->projP[q1][p1];
            lc[s1 >> 24]++;
            for (int q2 = q1 + 1; q2 < n; q2++) {
                for (int p2 = 1; p2 <= 3; p2++) {
                    uint32_t s12 = s1 ^ ctx->projP[q2][p2];
                    lc[s12 >> 24]++;
                    for (int q3 = q2 + 1; q3 < n; q3++) {
                        lc[(s12 ^ ctx->projP[q3][1]) >> 24]++;
                        lc[(s12 ^ ctx->projP[q3][2]) >> 24]++;
                        lc[(s12 ^ ctx->projP[q3][3]) >> 24]++;
                    }
                }
            }
        }
    }
    return NULL;
}

static void *d7_fill_worker(void *arg) {
    ParD7Ctx *ctx = ((ParD7Ctx **)arg)[0];
    int tid = (int)(intptr_t)(((void **)arg)[1]);
    int n = ctx->n, nt = ctx->n_threads;
    size_t *to = ctx->t_off[tid];
    uint64_t *buf = ctx->buf;
    if (tid == 0) buf[to[0]++] = 0ULL;
    for (int q1 = tid; q1 < n; q1 += nt) {
        for (int p1 = 1; p1 <= 3; p1++) {
            uint32_t s1 = ctx->projP[q1][p1];
            uint32_t pk1 = (uint32_t)((q1 << 2) | p1);
            buf[to[s1 >> 24]++] = ((uint64_t)s1 << 32) | pk1;
            for (int q2 = q1 + 1; q2 < n; q2++) {
                for (int p2 = 1; p2 <= 3; p2++) {
                    uint32_t s12 = s1 ^ ctx->projP[q2][p2];
                    uint32_t pk12 = pk1 | ((uint32_t)((q2 << 2) | p2) << 10);
                    buf[to[s12 >> 24]++] = ((uint64_t)s12 << 32) | pk12;
                    for (int q3 = q2 + 1; q3 < n; q3++) {
                        uint32_t q3s = (uint32_t)q3 << 22;
                        uint32_t k1 = s12 ^ ctx->projP[q3][1];
                        uint32_t k2 = s12 ^ ctx->projP[q3][2];
                        uint32_t k3 = s12 ^ ctx->projP[q3][3];
                        buf[to[k1 >> 24]++] = ((uint64_t)k1 << 32) | (pk12 | q3s | (1U << 20));
                        buf[to[k2 >> 24]++] = ((uint64_t)k2 << 32) | (pk12 | q3s | (2U << 20));
                        buf[to[k3 >> 24]++] = ((uint64_t)k3 << 32) | (pk12 | q3s | (3U << 20));
                    }
                }
            }
        }
    }
    return NULL;
}

static void radix_sort_bucket_24bit(uint64_t *a, uint64_t *tmp, size_t n) {
    uint32_t cnt[4096];
    /* Pass 0: bits 32..43 */
    memset(cnt, 0, sizeof(cnt));
    for (size_t i = 0; i < n; i++) cnt[(a[i] >> 32) & 4095U]++;
    uint32_t sum = 0;
    for (int b = 0; b < 4096; b++) { uint32_t c = cnt[b]; cnt[b] = sum; sum += c; }
    for (size_t i = 0; i < n; i++) { uint64_t v = a[i]; tmp[cnt[(v >> 32) & 4095U]++] = v; }
    /* Pass 1: bits 44..55 */
    memset(cnt, 0, sizeof(cnt));
    for (size_t i = 0; i < n; i++) cnt[(tmp[i] >> 44) & 4095U]++;
    sum = 0;
    for (int b = 0; b < 4096; b++) { uint32_t c = cnt[b]; cnt[b] = sum; sum += c; }
    for (size_t i = 0; i < n; i++) { uint64_t v = tmp[i]; a[cnt[(v >> 44) & 4095U]++] = v; }
}

static void *d7_scan_worker(void *arg) {
    ParD7Ctx *ctx = (ParD7Ctx *)arg;
    size_t max_b = 0;
    for (int b = 0; b < 256; b++) if (ctx->b_len[b] > max_b) max_b = ctx->b_len[b];
    uint64_t *tmp = (uint64_t *)malloc((max_b + 16) * sizeof(uint64_t));

    /* Local bad buffer to minimize lock contention */
    int lcap = 32768, lcnt = 0;
    B256 *blx = NULL, *blz = NULL;
    if (ctx->mode == 0) {
        blx = (B256 *)malloc((size_t)lcap * sizeof(B256));
        blz = (B256 *)malloc((size_t)lcap * sizeof(B256));
    }

    while (1) {
        if (ctx->mode == 1 && ctx->phys_failed) break;
        int b = __sync_fetch_and_add(&ctx->next_bucket, 1);
        if (b >= 256) break;
        size_t len = ctx->b_len[b];
        if (len < 2) continue;
        uint64_t *arr = ctx->buf + ctx->b_start[b];
        radix_sort_bucket_24bit(arr, tmp, len);

        size_t i = 0;
        while (i < len) {
            uint32_t k = (uint32_t)(arr[i] >> 32);
            size_t j = i + 1;
            while (j < len && (uint32_t)(arr[j] >> 32) == k) j++;
            if (j - i >= 2) {
                for (size_t a = i; a < j; a++) {
                    uint32_t pka = (uint32_t)arr[a];
                    uint64_t sa = syn_of_pk30(pka, ctx->synP);
                    for (size_t c = a + 1; c < j; c++) {
                        uint32_t pkc = (uint32_t)arr[c];
                        if (syn_of_pk30(pkc, ctx->synP) != sa) continue;
                        if (ctx->mode == 0) {
                            B256 cxa, cza, cxc, czc;
                            unpack_logical30(pka, ctx->logX, ctx->logZ, &cxa, &cza);
                            unpack_logical30(pkc, ctx->logX, ctx->logZ, &cxc, &czc);
                            B256 dx = b_xor(cxa, cxc), dz = b_xor(cza, czc);
                            if (b_is_zero(dx) && b_is_zero(dz)) continue;
                            if (lcnt == lcap) {
                                pthread_mutex_lock(&ctx->lock);
                                for (int u = 0; u < lcnt; u++) add_logical_bad(ctx->B, blx[u], blz[u]);
                                pthread_mutex_unlock(&ctx->lock);
                                lcnt = 0;
                            }
                            blx[lcnt] = dx; blz[lcnt] = dz; lcnt++;
                        } else {
                            B256 xa, za, xc, zc;
                            unpack_phys30(pka, &xa, &za);
                            unpack_phys30(pkc, &xc, &zc);
                            B256 px = b_xor(xa, xc), pz = b_xor(za, zc);
                            if (b_is_zero(px) && b_is_zero(pz)) continue;
                            if (!in_stabilizer(ctx->R, ctx->n, px, pz)) {
                                ctx->phys_failed = 1;
                                goto done_bucket;
                            }
                            ctx->phys_impure = 1;
                        }
                    }
                }
            }
            i = j;
        }
    done_bucket:;
    }

    if (ctx->mode == 0 && lcnt > 0) {
        pthread_mutex_lock(&ctx->lock);
        for (int u = 0; u < lcnt; u++) add_logical_bad(ctx->B, blx[u], blz[u]);
        pthread_mutex_unlock(&ctx->lock);
    }
    free(blx); free(blz); free(tmp);
    return NULL;
}

static void run_parallel_d7_mitm(ParD7Ctx *ctx) {
    int nt = ctx->n_threads;
    pthread_t th[MAX_THREADS];
    void *args[MAX_THREADS][2];
    for (int t = 0; t < nt; t++) {
        args[t][0] = ctx; args[t][1] = (void *)(intptr_t)t;
        pthread_create(&th[t], NULL, d7_count_worker, args[t]);
    }
    for (int t = 0; t < nt; t++) pthread_join(th[t], NULL);

    size_t cur = 0;
    for (int b = 0; b < 256; b++) {
        ctx->b_start[b] = cur;
        size_t bl = 0;
        for (int t = 0; t < nt; t++) {
            ctx->t_off[t][b] = cur + bl;
            bl += ctx->local_cnt[t][b];
        }
        ctx->b_len[b] = bl;
        cur += bl;
    }

    for (int t = 0; t < nt; t++) pthread_create(&th[t], NULL, d7_fill_worker, args[t]);
    for (int t = 0; t < nt; t++) pthread_join(th[t], NULL);

    ctx->next_bucket = 0;
    for (int t = 0; t < nt; t++) pthread_create(&th[t], NULL, d7_scan_worker, ctx);
    for (int t = 0; t < nt; t++) pthread_join(th[t], NULL);
}

/* ============================================================================
 * PARALLEL d=6 MITM ENGINE (weight<=2 hash table + 10-core weight<=3 streaming probe!)
 * ============================================================================ */
typedef struct {
    int n, r, K, mode, n_threads;
    uint64_t synP[MAX_N][4];
    B256 logX[MAX_N][4], logZ[MAX_N][4];
    const Code *C;
    const RREF *R;
    /* Hash table of all weight <= 2 Paulis */
    int ht_mask;
    int *ht_head, *ht_next;
    uint64_t *w2_syn;
    uint32_t *w2_pk;
    int w2_cnt;
    pthread_mutex_t lock;
    LogicalBadSet *B;
    volatile int phys_failed;
    volatile int phys_impure;
} ParD6Ctx;

static inline uint32_t hash64_mask(uint64_t s, int mask) {
    s ^= s >> 33; s *= 0xff51afd7ed558ccdULL; s ^= s >> 33;
    return (uint32_t)(s & (uint64_t)mask);
}

static void build_d6_w2_table(ParD6Ctx *ctx) {
    int n = ctx->n;
    int idx = 0;
    memset(ctx->ht_head, -1, (size_t)(ctx->ht_mask + 1) * sizeof(int));
    /* w = 0 */
    ctx->w2_syn[idx] = 0; ctx->w2_pk[idx] = 0;
    uint32_t h = hash64_mask(0, ctx->ht_mask);
    ctx->ht_next[idx] = ctx->ht_head[h]; ctx->ht_head[h] = idx++;
    /* w = 1 */
    for (int q1 = 0; q1 < n; q1++) {
        for (int p1 = 1; p1 <= 3; p1++) {
            uint64_t s = ctx->synP[q1][p1];
            ctx->w2_syn[idx] = s; ctx->w2_pk[idx] = pack30(q1, p1, 0, 0, 0, 0);
            h = hash64_mask(s, ctx->ht_mask);
            ctx->ht_next[idx] = ctx->ht_head[h]; ctx->ht_head[h] = idx++;
        }
    }
    /* w = 2 */
    for (int q1 = 0; q1 < n; q1++) {
        for (int q2 = q1 + 1; q2 < n; q2++) {
            for (int p1 = 1; p1 <= 3; p1++) {
                uint64_t s1 = ctx->synP[q1][p1];
                uint32_t pk1 = (uint32_t)((q1 << 2) | p1);
                for (int p2 = 1; p2 <= 3; p2++) {
                    uint64_t s = s1 ^ ctx->synP[q2][p2];
                    ctx->w2_syn[idx] = s; ctx->w2_pk[idx] = pk1 | ((uint32_t)((q2 << 2) | p2) << 10);
                    h = hash64_mask(s, ctx->ht_mask);
                    ctx->ht_next[idx] = ctx->ht_head[h]; ctx->ht_head[h] = idx++;
                }
            }
        }
    }
    ctx->w2_cnt = idx;
}

static void *d6_probe_worker(void *arg) {
    ParD6Ctx *ctx = ((ParD6Ctx **)arg)[0];
    int tid = (int)(intptr_t)(((void **)arg)[1]);
    int n = ctx->n, nt = ctx->n_threads;
    int mask = ctx->ht_mask;
    const int *head = ctx->ht_head, *next = ctx->ht_next;
    const uint64_t *w2s = ctx->w2_syn;
    const uint32_t *w2p = ctx->w2_pk;

    int lcap = 16384, lcnt = 0;
    B256 *blx = NULL, *blz = NULL;
    if (ctx->mode == 0) {
        blx = (B256 *)malloc((size_t)lcap * sizeof(B256));
        blz = (B256 *)malloc((size_t)lcap * sizeof(B256));
    }

    /* Check w2 x w2 collisions (covers weight <= 4) on thread 0 */
    if (tid == 0) {
        for (int i = 0; i < ctx->w2_cnt; i++) {
            if (ctx->mode == 1 && ctx->phys_failed) break;
            uint64_t s = w2s[i];
            uint32_t h = hash64_mask(s, mask);
            for (int j = head[h]; j >= 0; j = next[j]) {
                if (j <= i || w2s[j] != s) continue;
                if (ctx->mode == 0) {
                    B256 cxa, cza, cxb, czb;
                    unpack_logical30(w2p[i], ctx->logX, ctx->logZ, &cxa, &cza);
                    unpack_logical30(w2p[j], ctx->logX, ctx->logZ, &cxb, &czb);
                    B256 dx = b_xor(cxa, cxb), dz = b_xor(cza, czb);
                    if (b_is_zero(dx) && b_is_zero(dz)) continue;
                    if (lcnt == lcap) {
                        pthread_mutex_lock(&ctx->lock);
                        for (int u = 0; u < lcnt; u++) add_logical_bad(ctx->B, blx[u], blz[u]);
                        pthread_mutex_unlock(&ctx->lock);
                        lcnt = 0;
                    }
                    blx[lcnt] = dx; blz[lcnt] = dz; lcnt++;
                } else {
                    B256 xa, za, xb, zb;
                    unpack_phys30(w2p[i], &xa, &za);
                    unpack_phys30(w2p[j], &xb, &zb);
                    B256 px = b_xor(xa, xb), pz = b_xor(za, zb);
                    if (b_is_zero(px) && b_is_zero(pz)) continue;
                    if (!in_stabilizer(ctx->R, n, px, pz)) { ctx->phys_failed = 1; break; }
                    ctx->phys_impure = 1;
                }
            }
        }
    }

    /* Stream ALL weight == 3 Paulis probing weight <= 2 hash table (covers weight == 5!) */
    for (int q1 = tid; q1 < n; q1 += nt) {
        if (ctx->mode == 1 && ctx->phys_failed) break;
        for (int q2 = q1 + 1; q2 < n; q2++) {
            for (int p1 = 1; p1 <= 3; p1++) {
                uint64_t s1 = ctx->synP[q1][p1];
                uint32_t pk1 = (uint32_t)((q1 << 2) | p1);
                for (int p2 = 1; p2 <= 3; p2++) {
                    uint64_t s12 = s1 ^ ctx->synP[q2][p2];
                    uint32_t pk12 = pk1 | ((uint32_t)((q2 << 2) | p2) << 10);
                    for (int q3 = q2 + 1; q3 < n; q3++) {
                        uint32_t q3s = (uint32_t)q3 << 22;
                        for (int p3 = 1; p3 <= 3; p3++) {
                            uint64_t s = s12 ^ ctx->synP[q3][p3];
                            int j = head[hash64_mask(s, mask)];
                            while (j >= 0) {
                                if (w2s[j] == s) {
                                    uint32_t pk3 = pk12 | q3s | ((uint32_t)p3 << 20);
                                    if (ctx->mode == 0) {
                                        B256 cxa, cza, cxb, czb;
                                        unpack_logical30(pk3, ctx->logX, ctx->logZ, &cxa, &cza);
                                        unpack_logical30(w2p[j], ctx->logX, ctx->logZ, &cxb, &czb);
                                        B256 dx = b_xor(cxa, cxb), dz = b_xor(cza, czb);
                                        if (!(b_is_zero(dx) && b_is_zero(dz))) {
                                            if (lcnt == lcap) {
                                                pthread_mutex_lock(&ctx->lock);
                                                for (int u = 0; u < lcnt; u++) add_logical_bad(ctx->B, blx[u], blz[u]);
                                                pthread_mutex_unlock(&ctx->lock);
                                                lcnt = 0;
                                            }
                                            blx[lcnt] = dx; blz[lcnt] = dz; lcnt++;
                                        }
                                    } else {
                                        B256 xa, za, xb, zb;
                                        unpack_phys30(pk3, &xa, &za);
                                        unpack_phys30(w2p[j], &xb, &zb);
                                        B256 px = b_xor(xa, xb), pz = b_xor(za, zb);
                                        if (!(b_is_zero(px) && b_is_zero(pz))) {
                                            if (!in_stabilizer(ctx->R, n, px, pz)) { ctx->phys_failed = 1; goto done_d6; }
                                            ctx->phys_impure = 1;
                                        }
                                    }
                                }
                                j = next[j];
                            }
                        }
                    }
                }
            }
        }
    }
done_d6:
    if (ctx->mode == 0 && lcnt > 0) {
        pthread_mutex_lock(&ctx->lock);
        for (int u = 0; u < lcnt; u++) add_logical_bad(ctx->B, blx[u], blz[u]);
        pthread_mutex_unlock(&ctx->lock);
    }
    free(blx); free(blz);
    return NULL;
}

static void run_parallel_d6_mitm(ParD6Ctx *ctx) {
    build_d6_w2_table(ctx);
    pthread_t th[MAX_THREADS];
    void *args[MAX_THREADS][2];
    for (int t = 0; t < ctx->n_threads; t++) {
        args[t][0] = ctx; args[t][1] = (void *)(intptr_t)t;
        pthread_create(&th[t], NULL, d6_probe_worker, args[t]);
    }
    for (int t = 0; t < ctx->n_threads; t++) pthread_join(th[t], NULL);
}

/* ============================================================================
 * HYBRID 1-BIT HILL-CLIMBING + SUBSET-EXACT GF(2) EXPURGATION (2K <= 512)
 * ============================================================================ */
static int solve_logical_exact(int K, const B256 *fx, const B256 *fz, int nf,
                               const B256 *sx, const B256 *sz, int ns,
                               B256 *out_gx, B256 *out_gz) {
    int nrows = nf + ns;
    if (nrows > MAX_SOLVE || ns == 0) return 0;
    B256 rx[MAX_SOLVE], rz[MAX_SOLVE]; uint8_t rhs[MAX_SOLVE];
    for (int i = 0; i < nf; i++) { rx[i] = fz[i]; rz[i] = fx[i]; rhs[i] = 0; }
    for (int j = 0; j < ns; j++) { rx[nf + j] = sz[j]; rz[nf + j] = sx[j]; rhs[nf + j] = 1; }
    int piv_col[MAX_SOLVE], row = 0;
    for (int col = 0; col < 2 * K && row < nrows; col++) {
        int is_z = (col >= K), c = is_z ? (col - K) : col;
        int piv = -1;
        for (int i = row; i < nrows; i++) if (b_get(is_z ? rz[i] : rx[i], c)) { piv = i; break; }
        if (piv < 0) continue;
        if (piv != row) {
            B256 tx = rx[row]; rx[row] = rx[piv]; rx[piv] = tx;
            B256 tz = rz[row]; rz[row] = rz[piv]; rz[piv] = tz;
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
    B256 gx = b_zero(), gz = b_zero();
    for (int i = 0; i < row; i++) if (rhs[i]) {
        int pc = piv_col[i];
        if (pc < K) b_set(&gx, pc); else b_set(&gz, pc - K);
    }
    *out_gx = gx; *out_gz = gz;
    return 1;
}

static int logical_commutant_basis(int K, const B256 *fx, const B256 *fz, int nf,
                                   B256 bx[MAX_2K], B256 bz[MAX_2K]) {
    B256 rx[MAX_Q], rz[MAX_Q];
    for (int i = 0; i < nf; i++) { rx[i] = fz[i]; rz[i] = fx[i]; }
    int piv_col[MAX_Q]; uint8_t is_piv[MAX_2K]; memset(is_piv, 0, sizeof(is_piv));
    int row = 0;
    for (int col = 0; col < 2 * K && row < nf; col++) {
        int is_z = (col >= K), c = is_z ? (col - K) : col;
        int piv = -1;
        for (int i = row; i < nf; i++) if (b_get(is_z ? rz[i] : rx[i], c)) { piv = i; break; }
        if (piv < 0) continue;
        if (piv != row) {
            B256 tx = rx[row]; rx[row] = rx[piv]; rx[piv] = tx;
            B256 tz = rz[row]; rz[row] = rz[piv]; rz[piv] = tz;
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
        B256 gx = b_zero(), gz = b_zero();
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

static void build_expurgated_code(const Tableau *T, const B256 *gx, const B256 *gz, int q, Code *Out) {
    Out->n = T->n; Out->k = T->K - q; Out->r = T->r + q;
    for (int i = 0; i < T->r; i++) { Out->X[i] = T->sx[i]; Out->Z[i] = T->sz[i]; }
    for (int j = 0; j < q; j++) {
        B256 px = b_zero(), pz = b_zero();
        for (int m = 0; m < T->K; m++) {
            if (b_get(gx[j], m)) { b_xor_eq(&px, T->dx[T->r + m]); b_xor_eq(&pz, T->dz[T->r + m]); }
            if (b_get(gz[j], m)) { b_xor_eq(&px, T->sx[T->r + m]); b_xor_eq(&pz, T->sz[T->r + m]); }
        }
        Out->X[T->r + j] = px; Out->Z[T->r + j] = pz;
    }
}

static int run_expurg_256(int K, int q, const LogicalBadSet *B, RNG *rng, B256 out_gx[MAX_Q], B256 out_gz[MAX_Q]) {
    int M = B->M;
    int nw = (M + 63) / 64;
    uint64_t alive[MAX_WORDS];
    memset(alive, 0, (size_t)nw * sizeof(uint64_t));
    for (int j = 0; j < M; j++) alive[j >> 6] |= (1ULL << (j & 63));
    int n_alive = M;

    B256 gx[MAX_Q], gz[MAX_Q];
    int n_chosen = 0;

    for (int step = 0; step < q; step++) {
        if (n_alive <= 2 * K - step + 10 && n_alive <= MAX_SOLVE - MAX_Q) {
            B256 sx[MAX_SOLVE], sz[MAX_SOLVE]; int ns = 0;
            for (int j = 0; j < M && ns < MAX_SOLVE - MAX_Q; j++)
                if ((alive[j >> 6] >> (j & 63)) & 1ULL) { sx[ns] = B->lx[j]; sz[ns] = B->lz[j]; ns++; }
            B256 ex, ez;
            if (solve_logical_exact(K, gx, gz, n_chosen, sx, sz, ns, &ex, &ez)) {
                gx[n_chosen] = ex; gz[n_chosen] = ez; n_chosen++;
                while (n_chosen < q) {
                    B256 bx[MAX_2K], bz[MAX_2K];
                    int nb = logical_commutant_basis(K, gx, gz, n_chosen, bx, bz);
                    B256 rx = b_zero(), rz = b_zero();
                    for (int b = 0; b < nb; b++) if (rng_next(rng) & 1) { b_xor_eq(&rx, bx[b]); b_xor_eq(&rz, bz[b]); }
                    gx[n_chosen] = rx; gz[n_chosen] = rz; n_chosen++;
                }
                for (int i = 0; i < q; i++) { out_gx[i] = gx[i]; out_gz[i] = gz[i]; }
                return 0;
            }
        }

        B256 bx[MAX_2K], bz[MAX_2K];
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
        B256 best_gx = b_zero(), best_gz = b_zero();
        int n_starts = (acnt > 12000) ? 1 : ((acnt > 3000) ? 2 : 4);
        uint64_t acc[MAX_WORDS];

        for (int st = 0; st < n_starts; st++) {
            memset(acc, 0, (size_t)anw * sizeof(uint64_t));
            B256 cgx = b_zero(), cgz = b_zero();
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
            for (int iter = 0; iter < 256; iter++) {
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
            int n_sub = (acnt <= 3 * nb) ? 40 : 16;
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
                B256 sx[MAX_SOLVE], sz[MAX_SOLVE];
                for (int r = 0; r < target_rows; r++) {
                    int jj = alive_idx[perm_a[r]];
                    sx[r] = B->lx[jj]; sz[r] = B->lz[jj];
                }
                B256 ex, ez;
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
                B256 bx2[MAX_2K], bz2[MAX_2K];
                int nb2 = logical_commutant_basis(K, gx, gz, n_chosen, bx2, bz2);
                B256 rx = b_zero(), rz = b_zero();
                for (int b = 0; b < nb2; b++) if (rng_next(rng) & 1) { b_xor_eq(&rx, bx2[b]); b_xor_eq(&rz, bz2[b]); }
                gx[n_chosen] = rx; gz[n_chosen] = rz; n_chosen++;
            }
            for (int i = 0; i < q; i++) { out_gx[i] = gx[i]; out_gz[i] = gz[i]; }
            return 0;
        }
    }

    /* Phase 2: Coordinate-wise Subset-Exact + Exact GF(2) refinement */
    for (int pass = 0; pass < 4 && n_alive > 0; pass++) {
        int improved = 0;
        for (int i = 0; i < q && n_alive > 0; i++) {
            B256 fx[MAX_Q], fz[MAX_Q]; int nf = 0;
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
                B256 sx[MAX_SOLVE], sz[MAX_SOLVE];
                for (int a = 0; a < ns; a++) { sx[a] = B->lx[sidx[a]]; sz[a] = B->lz[sidx[a]]; }
                B256 ex, ez;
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
                B256 best_gx = gx[i], best_gz = gz[i];
                int *perm_a = (int *)malloc((size_t)ns * sizeof(int));
                for (int a = 0; a < ns; a++) perm_a[a] = a;
                for (int t = 0; t < 20; t++) {
                    for (int r = 0; r < target_rows; r++) {
                        int j = r + (int)(rng_next(rng) % (uint64_t)(ns - r));
                        int tmp = perm_a[r]; perm_a[r] = perm_a[j]; perm_a[j] = tmp;
                    }
                    B256 sx[MAX_SOLVE], sz[MAX_SOLVE];
                    for (int r = 0; r < target_rows; r++) {
                        int jj = sidx[perm_a[r]];
                        sx[r] = B->lx[jj]; sz[r] = B->lz[jj];
                    }
                    B256 ex, ez;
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

typedef struct {
    int K, q, tid;
    const LogicalBadSet *B;
    uint64_t seed;
    volatile int *found_flag;
    pthread_mutex_t *lock;
    int *best_surv;
    B256 *win_gx, *win_gz;
} ExpurgJob;

static void *expurg_worker(void *arg) {
    ExpurgJob *J = (ExpurgJob *)arg;
    RNG rng; rng_seed(&rng, J->seed);
    B256 gx[MAX_Q], gz[MAX_Q];
    if (*J->found_flag) return NULL;
    int surv = run_expurg_256(J->K, J->q, J->B, &rng, gx, gz);
    pthread_mutex_lock(J->lock);
    if (surv < *J->best_surv) {
        *J->best_surv = surv;
        if (surv == 0 && !(*J->found_flag)) {
            *J->found_flag = 1;
            for (int i = 0; i < J->q; i++) { J->win_gx[i] = gx[i]; J->win_gz[i] = gz[i]; }
        }
    }
    pthread_mutex_unlock(J->lock);
    return NULL;
}

static void save_code(const char *path, const Code *C, int d_target) {
    if (!path) return;
    FILE *fp = fopen(path, "w"); if (!fp) return;
    fprintf(fp, "# EXHAUSTIVELY CERTIFIED [[%d, %d, d>=%d]] QUBIT STABILIZER CODE!\n", C->n, C->k, d_target);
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

static void fill_tableau_tables(const Tableau *T, uint64_t synP[MAX_N][4], uint32_t projP[MAX_N][4],
                                B256 logX[MAX_N][4], B256 logZ[MAX_N][4]) {
    int n = T->n, r = T->r, K = T->K;
    for (int q = 0; q < n; q++) {
        uint64_t sx = 0, sz = 0;
        for (int i = 0; i < r; i++) {
            if (b_get(T->sz[i], q)) sx |= (1ULL << i);
            if (b_get(T->sx[i], q)) sz |= (1ULL << i);
        }
        synP[q][0] = 0; synP[q][1] = sx; synP[q][2] = sz; synP[q][3] = sx ^ sz;
        if (projP) {
            for (int p = 0; p < 4; p++) projP[q][p] = (uint32_t)(synP[q][p] ^ (synP[q][p] >> 32));
        }
        B256 lxx = b_zero(), lxz = b_zero(), lzx = b_zero(), lzz = b_zero();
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
}

static void fill_code_tables(const Code *C, uint64_t synP[MAX_N][4], uint32_t projP[MAX_N][4]) {
    int n = C->n, r = C->r;
    for (int q = 0; q < n; q++) {
        uint64_t sx = 0, sz = 0;
        for (int i = 0; i < r; i++) {
            if (b_get(C->Z[i], q)) sx |= (1ULL << i);
            if (b_get(C->X[i], q)) sz |= (1ULL << i);
        }
        synP[q][0] = 0; synP[q][1] = sx; synP[q][2] = sz; synP[q][3] = sx ^ sz;
        if (projP) {
            for (int p = 0; p < 4; p++) projP[q][p] = (uint32_t)(synP[q][p] ^ (synP[q][p] >> 32));
        }
    }
}

int main(int argc, char **argv) {
    if (argc < 9) {
        fprintf(stderr, "Usage: %s <d:6|7> <n> <k> <q> <depth> <secs> <threads> <out_file>\n", argv[0]);
        return 1;
    }
    int d_target = atoi(argv[1]);
    int n = atoi(argv[2]), k = atoi(argv[3]), q = atoi(argv[4]), depth = atoi(argv[5]);
    double max_secs = atof(argv[6]);
    int nt = atoi(argv[7]); if (nt > MAX_THREADS) nt = MAX_THREADS;
    const char *out_file = argv[8];

    struct timespec t0, now;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    int K = k + q, r0 = n - K;
    size_t v3 = v3_count(n), v2 = v2_count(n);
    printf("=== %d-Core 256-Bit d>=%d Parallel-MITM Hunt: [[%d,%d,d>=%d]] | parent K=%d (q=%d, r0=%d) | V3=%zu | %.1fs ===\n",
           nt, d_target, n, k, d_target, K, q, r0, v3, max_secs);
    fflush(stdout);

    Tableau *T = (Tableau *)malloc(sizeof(Tableau));
    LogicalBadSet *B = (LogicalBadSet *)malloc(sizeof(LogicalBadSet));
    ParD7Ctx *d7 = NULL;
    ParD6Ctx *d6 = NULL;

    if (d_target == 7) {
        d7 = (ParD7Ctx *)calloc(1, sizeof(ParD7Ctx));
        d7->n = n; d7->K = K; d7->n_threads = nt;
        d7->buf = (uint64_t *)malloc(v3 * sizeof(uint64_t));
        pthread_mutex_init(&d7->lock, NULL);
    } else {
        d6 = (ParD6Ctx *)calloc(1, sizeof(ParD6Ctx));
        d6->n = n; d6->K = K; d6->n_threads = nt;
        int sz = 1; while ((size_t)sz < v2 * 4) sz <<= 1;
        d6->ht_mask = sz - 1;
        d6->ht_head = (int *)malloc((size_t)sz * sizeof(int));
        d6->ht_next = (int *)malloc(v2 * sizeof(int));
        d6->w2_syn = (uint64_t *)malloc(v2 * sizeof(uint64_t));
        d6->w2_pk = (uint32_t *)malloc(v2 * sizeof(uint32_t));
        pthread_mutex_init(&d6->lock, NULL);
    }

    RNG main_rng;
    rng_seed(&main_rng, (uint64_t)time(NULL) * 0x9e3779b97f4a7c15ULL + (uint64_t)n * 1000003ULL + (uint64_t)k * 97ULL);

    int solved = 0, global_best = 1 << 30, parents = 0;
    pthread_mutex_t exp_lock = PTHREAD_MUTEX_INITIALIZER;

    while (!solved) {
        clock_gettime(CLOCK_MONOTONIC, &now);
        double el = (now.tv_sec - t0.tv_sec) + 1e-9 * (now.tv_nsec - t0.tv_nsec);
        if (el >= max_secs) break;

        random_clifford_tableau(T, n, K, depth, &main_rng);
        memset(B->dh, -1, sizeof(B->dh)); B->M = 0; B->overflow = 0;

        if (d_target == 7) {
            d7->r = r0; d7->mode = 0; d7->B = B;
            fill_tableau_tables(T, d7->synP, d7->projP, d7->logX, d7->logZ);
            run_parallel_d7_mitm(d7);
        } else {
            d6->r = r0; d6->mode = 0; d6->B = B;
            fill_tableau_tables(T, d6->synP, NULL, d6->logX, d6->logZ);
            run_parallel_d6_mitm(d6);
        }
        parents++;
        if (B->overflow) continue;

        /* Fan out nt independent Hybrid Subset-Exact expurgation runs on this parent in parallel! */
        volatile int found_flag = 0;
        int p_best = 1 << 30;
        B256 win_gx[MAX_Q], win_gz[MAX_Q];
        ExpurgJob jobs[MAX_THREADS];
        pthread_t th[MAX_THREADS];
        for (int t = 0; t < nt; t++) {
            jobs[t].K = K; jobs[t].q = q; jobs[t].tid = t; jobs[t].B = B;
            jobs[t].seed = rng_next(&main_rng);
            jobs[t].found_flag = &found_flag; jobs[t].lock = &exp_lock;
            jobs[t].best_surv = &p_best; jobs[t].win_gx = win_gx; jobs[t].win_gz = win_gz;
            pthread_create(&th[t], NULL, expurg_worker, &jobs[t]);
        }
        for (int t = 0; t < nt; t++) pthread_join(th[t], NULL);

        clock_gettime(CLOCK_MONOTONIC, &now);
        el = (now.tv_sec - t0.tv_sec) + 1e-9 * (now.tv_nsec - t0.tv_nsec);

        if (found_flag) {
            Code cand;
            build_expurgated_code(T, win_gx, win_gz, q, &cand);
            int ok = verify_stabilizer_axioms(&cand);
            int is_pure = 1;
            if (ok) {
                RREF R; build_rref(&cand, &R);
                if (d_target == 7) {
                    d7->r = cand.r; d7->mode = 1; d7->C = &cand; d7->R = &R;
                    d7->phys_failed = 0; d7->phys_impure = 0;
                    fill_code_tables(&cand, d7->synP, d7->projP);
                    run_parallel_d7_mitm(d7);
                    ok = !d7->phys_failed; is_pure = !d7->phys_impure;
                } else {
                    d6->r = cand.r; d6->mode = 1; d6->C = &cand; d6->R = &R;
                    d6->phys_failed = 0; d6->phys_impure = 0;
                    fill_code_tables(&cand, d6->synP, NULL);
                    run_parallel_d6_mitm(d6);
                    ok = !d6->phys_failed; is_pure = !d6->phys_impure;
                }
            }
            if (ok) {
                clock_gettime(CLOCK_MONOTONIC, &now);
                el = (now.tv_sec - t0.tv_sec) + 1e-9 * (now.tv_nsec - t0.tv_nsec);
                printf("[%6.2fs] *** NEW d=%d WORLD RECORD! EXHAUSTIVELY CERTIFIED [[%d,%d,d>=%d]] (pure=%d, parent M=%d, q=%d) ***\n",
                       el, d_target, n, k, d_target, is_pure, B->M, q);
                fflush(stdout);
                save_code(out_file, &cand, d_target);
                global_best = 0; solved = 1;
                break;
            }
        } else if (p_best < global_best) {
            global_best = p_best;
            printf("[%6.2fs | P%d] NEW BEST [[%d,%d,d>=%d]] -> surv=%d (parent M=%d)\n",
                   el, parents, n, k, d_target, p_best, B->M);
            fflush(stdout);
        }
    }

    clock_gettime(CLOCK_MONOTONIC, &now);
    double secs = (now.tv_sec - t0.tv_sec) + 1e-9 * (now.tv_nsec - t0.tv_nsec);
    printf("RESULT d>=%d [[%d,%d,d>=%d]]: solved=%d best_surv=%d | %d parents in %.2fs\n",
           d_target, n, k, d_target, solved, global_best, parents, secs);
    return 0;
}
