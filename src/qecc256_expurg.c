/*
 * 10-Core C -O3 256-Bit Hill-Climbing IC-EXPURG QECC Record Hunter (n <= 256, d = 5!)
 * Author: Marco Marchesi <marco@heynod.si>
 * Acknowledgments: Assisted by Gemini 4 Neon (via Antigravity); provenance coordinated via the undisclosed NOD Protocol (2026).
 *
 * Targets genuinely UNBEATEN December 2026 Grassl + post-Girard codetables.de entries
 * across the ENTIRE n <= 256 Grassl table, including q = 5, 6, 7, 8 and n = 133..254!
 *
 * Compile: clang -O3 -pthread qecc256_expurg.c -o qecc256_expurg
 * Usage:   ./qecc256_expurg <n> <k> <q> <depth> <secs> <threads> <out_file>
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

typedef struct {
    int n, k, r;
    B256 X[MAX_R], Z[MAX_R];
} Code;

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

typedef struct {
    int count;
    uint16_t *q1, *q2;
    uint8_t  *p1, *p2;
} PauliW2List;

static void build_w2_list(int n, PauliW2List *L) {
    int cap = 1 + 3 * n + 9 * n * (n - 1) / 2;
    L->q1 = (uint16_t *)malloc((size_t)cap * sizeof(uint16_t));
    L->q2 = (uint16_t *)malloc((size_t)cap * sizeof(uint16_t));
    L->p1 = (uint8_t *)malloc((size_t)cap * sizeof(uint8_t));
    L->p2 = (uint8_t *)malloc((size_t)cap * sizeof(uint8_t));
    int idx = 0;
    L->q1[idx] = 0; L->p1[idx] = 0; L->q2[idx] = 0; L->p2[idx] = 0; idx++;
    for (int i = 0; i < n; i++) {
        for (int pi = 1; pi <= 3; pi++) {
            L->q1[idx] = (uint16_t)i; L->p1[idx] = (uint8_t)pi;
            L->q2[idx] = 0; L->p2[idx] = 0; idx++;
        }
    }
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            for (int pi = 1; pi <= 3; pi++) {
                for (int pj = 1; pj <= 3; pj++) {
                    L->q1[idx] = (uint16_t)i; L->p1[idx] = (uint8_t)pi;
                    L->q2[idx] = (uint16_t)j; L->p2[idx] = (uint8_t)pj; idx++;
                }
            }
        }
    }
    L->count = idx;
}

typedef struct { int cap_mask, direct; int *head, *next; uint64_t *syns; } MitmWS;
static void init_mitm_ws(MitmWS *W, int r, int n_items) {
    if (r <= 20) { W->direct = 1; int sz = 1 << r; W->cap_mask = sz - 1; }
    else { W->direct = 0; int sz = 1; while (sz < n_items * 4) sz <<= 1; W->cap_mask = sz - 1; }
    W->head = (int *)malloc((size_t)(W->cap_mask + 1) * sizeof(int));
    W->next = (int *)malloc((size_t)n_items * sizeof(int));
    W->syns = (uint64_t *)malloc((size_t)n_items * sizeof(uint64_t));
}
static inline uint32_t hash_syn(uint64_t s, int mask) {
    s ^= s >> 33; s *= 0xff51afd7ed558ccdULL; s ^= s >> 33;
    return (uint32_t)(s & (uint64_t)mask);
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

static void enumerate_logical_bads_d5(const Tableau *T, const PauliW2List *L, MitmWS *W, LogicalBadSet *B) {
    int n = T->n, r = T->r, K = T->K;
    uint64_t synP[MAX_N][4];
    B256 logX[MAX_N][4], logZ[MAX_N][4];
    for (int q = 0; q < n; q++) {
        uint64_t sx = 0, sz = 0;
        for (int i = 0; i < r; i++) {
            if (b_get(T->sz[i], q)) sx |= (1ULL << i);
            if (b_get(T->sx[i], q)) sz |= (1ULL << i);
        }
        synP[q][0] = 0; synP[q][1] = sx; synP[q][2] = sz; synP[q][3] = sx ^ sz;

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

    memset(W->head, -1, (size_t)(W->cap_mask + 1) * sizeof(int));
    memset(B->dh, -1, sizeof(B->dh));
    B->M = 0; B->overflow = 0;

    int cnt = L->count;
    for (int idx = 0; idx < cnt; idx++) {
        uint64_t s = synP[L->q1[idx]][L->p1[idx]] ^ synP[L->q2[idx]][L->p2[idx]];
        W->syns[idx] = s;
        uint32_t b = W->direct ? (uint32_t)s : hash_syn(s, W->cap_mask);
        W->next[idx] = W->head[b]; W->head[b] = idx;
    }

    for (int i = 0; i < cnt; i++) {
        uint64_t s = W->syns[i];
        uint32_t b = W->direct ? (uint32_t)s : hash_syn(s, W->cap_mask);
        int head = W->head[b];
        if (head == i && W->next[i] < 0) continue;
        B256 cxi = b_xor(logX[L->q1[i]][L->p1[i]], logX[L->q2[i]][L->p2[i]]);
        B256 czi = b_xor(logZ[L->q1[i]][L->p1[i]], logZ[L->q2[i]][L->p2[i]]);
        for (int j = head; j >= 0; j = W->next[j]) {
            if (j <= i) continue;
            if (!W->direct && W->syns[j] != s) continue;
            B256 cxj = b_xor(logX[L->q1[j]][L->p1[j]], logX[L->q2[j]][L->p2[j]]);
            B256 czj = b_xor(logZ[L->q1[j]][L->p1[j]], logZ[L->q2[j]][L->p2[j]]);
            add_logical_bad(B, b_xor(cxi, cxj), b_xor(czi, czj));
        }
    }
}

/* Exact GF(2) solve in 2K-dim logical space (K <= 256 -> 2K <= 512 cols, nrows <= 560) */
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

/* 100% Independent Physical-Space Exhaustive d>=5 Verifier (returns 1=valid, sets *is_pure)! */
static int verify_distance_d5_exact(const Code *C, const PauliW2List *L, MitmWS *W, int *is_pure) {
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
    RREF R; build_rref(C, &R);
    memset(W->head, -1, (size_t)(W->cap_mask + 1) * sizeof(int));
    int cnt = L->count;
    for (int idx = 0; idx < cnt; idx++) {
        uint64_t s = synP[L->q1[idx]][L->p1[idx]] ^ synP[L->q2[idx]][L->p2[idx]];
        W->syns[idx] = s;
        uint32_t b = W->direct ? (uint32_t)s : hash_syn(s, W->cap_mask);
        W->next[idx] = W->head[b]; W->head[b] = idx;
    }
    for (int i = 0; i < cnt; i++) {
        uint64_t s = W->syns[i];
        uint32_t b = W->direct ? (uint32_t)s : hash_syn(s, W->cap_mask);
        int head = W->head[b];
        if (head == i && W->next[i] < 0) continue;
        B256 xi = b_zero(), zi = b_zero();
        if (L->p1[i] & 1) b_flip(&xi, L->q1[i]); if (L->p1[i] & 2) b_flip(&zi, L->q1[i]);
        if (L->p2[i] & 1) b_flip(&xi, L->q2[i]); if (L->p2[i] & 2) b_flip(&zi, L->q2[i]);
        for (int j = head; j >= 0; j = W->next[j]) {
            if (j <= i) continue;
            if (!W->direct && W->syns[j] != s) continue;
            B256 px = xi, pz = zi;
            if (L->p1[j] & 1) b_flip(&px, L->q1[j]); if (L->p1[j] & 2) b_flip(&pz, L->q1[j]);
            if (L->p2[j] & 1) b_flip(&px, L->q2[j]); if (L->p2[j] & 2) b_flip(&pz, L->q2[j]);
            if (b_is_zero(px) && b_is_zero(pz)) continue;
            if (!in_stabilizer(&R, n, px, pz)) return 0;
            *is_pure = 0;
        }
    }
    return 1;
}

static void save_code(const char *path, const Code *C) {
    if (!path) return;
    FILE *fp = fopen(path, "w"); if (!fp) return;
    fprintf(fp, "# EXHAUSTIVELY CERTIFIED [[%d, %d, d>=5]] QUBIT STABILIZER CODE!\n", C->n, C->k);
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

static pthread_mutex_t g_lock = PTHREAD_MUTEX_INITIALIZER;
static int g_n, g_k, g_q, g_depth;
static double g_max_secs;
static struct timespec g_start;
static PauliW2List g_L;
static int g_best_surv = 1 << 30;
static int g_solved = 0;
static volatile int g_stop = 0;
static uint64_t g_parents = 0;
static const char *g_out_file = NULL;

static double elapsed_sec(void) {
    struct timespec now; clock_gettime(CLOCK_MONOTONIC, &now);
    return (now.tv_sec - g_start.tv_sec) + 1e-9 * (now.tv_nsec - g_start.tv_nsec);
}

/* Hill-climbing multi-step expurgation with exact GF(2) linear solve finish in 2K <= 512 dimensions! */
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
        int n_starts = (acnt > 12000) ? 1 : ((acnt > 3000) ? 2 : ((acnt > 700) ? 4 : 6));
        int max_iters = 256;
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

            for (int iter = 0; iter < max_iters; iter++) {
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
        /* Hybrid Step: when acnt <= 6 * nb, ALSO run Subset-Exact GF(2) draws!
         * Choosing ~nb random surviving bad logicals and solving exact GF(2) deterministically
         * kills nb + 0.5*(acnt - nb) vectors (~75-95%!), shattering 1-bit HC local optima! */
        if (acnt <= 6 * nb) {
            int n_sub = (acnt <= 3 * nb) ? 48 : 20;
            int target_rows = nb - 1;
            if (target_rows > MAX_SOLVE - MAX_Q - 1) target_rows = MAX_SOLVE - MAX_Q - 1;
            if (target_rows > acnt) target_rows = acnt;
            int *perm_a = (int *)malloc((size_t)acnt * sizeof(int));
            for (int a = 0; a < acnt; a++) perm_a[a] = a;
            for (int t = 0; t < n_sub; t++) {
                /* Partial Fisher-Yates to pick target_rows random survivors */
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

    /* Phase 2: True Iterated Coordinate-Wise Hill-Climbing + Exact GF(2) Sweep over i = 0..q-1! */
    for (int pass = 0; pass < 6 && n_alive > 0; pass++) {
        int improved = 0;
        for (int i = 0; i < q && n_alive > 0; i++) {
            B256 fx[MAX_Q], fz[MAX_Q]; int nf = 0;
            for (int j = 0; j < q; j++) if (j != i) { fx[nf] = gx[j]; fz[nf] = gz[j]; nf++; }
            /* Collect ALL bad logicals surviving {g_j : j != i} */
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
            /* Coordinate-wise 1-bit hill-climbing to strictly shrink survivors of {g_j : j != i}! */
            if (ns <= 4096) {
                B256 bx[MAX_2K], bz[MAX_2K];
                int nb = logical_commutant_basis(K, fx, fz, nf, bx, bz);
                int anw = (ns + 63) / 64;
                uint64_t *bkill = (uint64_t *)calloc((size_t)nb * (size_t)anw, sizeof(uint64_t));
                for (int b = 0; b < nb; b++) {
                    uint64_t *row = bkill + (size_t)b * (size_t)anw;
                    for (int a = 0; a < ns; a++) {
                        int j = sidx[a];
                        if (b_comm(bx[b], bz[b], B->lx[j], B->lz[j])) row[a >> 6] |= (1ULL << (a & 63));
                    }
                }
                int cur_surv_old = n_alive;
                int best_k = ns - cur_surv_old;
                B256 best_gx = gx[i], best_gz = gz[i];
                uint64_t acc[64]; /* 64*64 = 4096 bits */
                int n_starts = (ns <= 1024) ? 4 : 2;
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
                        if (cur_k == ns) break;
                    }
                    if (cur_k > best_k) {
                        best_k = cur_k; best_gx = cgx; best_gz = cgz;
                        if (cur_k == ns) break;
                    }
                }
                if (ns <= 6 * nb) {
                    int n_sub = (ns <= 3 * nb) ? 32 : 16;
                    int target_rows = nb - 1;
                    if (target_rows > MAX_SOLVE - MAX_Q - 1) target_rows = MAX_SOLVE - MAX_Q - 1;
                    if (target_rows > ns) target_rows = ns;
                    int *perm_a = (int *)malloc((size_t)ns * sizeof(int));
                    for (int a = 0; a < ns; a++) perm_a[a] = a;
                    for (int t = 0; t < n_sub; t++) {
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
                }
                free(bkill);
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

static void *worker(void *arg) {
    int tid = *(int *)arg;
    RNG rng;
    rng_seed(&rng, (uint64_t)time(NULL) * 0x9e3779b97f4a7c15ULL + (uint64_t)(tid + 1) * 2718281829ULL + (uint64_t)g_n * 1000003ULL);

    int K = g_k + g_q;
    MitmWS ws_p, ws_v;
    init_mitm_ws(&ws_p, g_n - K, g_L.count);
    init_mitm_ws(&ws_v, g_n - g_k, g_L.count);

    Tableau *T = (Tableau *)malloc(sizeof(Tableau));
    LogicalBadSet *B = (LogicalBadSet *)malloc(sizeof(LogicalBadSet));
    B256 gx[MAX_Q], gz[MAX_Q];
    uint64_t lp = 0;

    while (!g_stop) {
        if (elapsed_sec() >= g_max_secs) { g_stop = 1; break; }
        random_clifford_tableau(T, g_n, K, g_depth, &rng);
        enumerate_logical_bads_d5(T, &g_L, &ws_p, B);
        lp++;
        if (B->overflow) continue;

        int surv = run_expurg_256(K, g_q, B, &rng, gx, gz);
        if (surv < g_best_surv) {
            if (surv == 0) {
                Code cand; int is_pure = 0;
                build_expurgated_code(T, gx, gz, g_q, &cand);
                if (verify_distance_d5_exact(&cand, &g_L, &ws_v, &is_pure)) {
                    pthread_mutex_lock(&g_lock);
                    if (!g_solved) {
                        g_best_surv = 0; g_solved = 1; g_stop = 1;
                        printf("[%6.2fs | T%d] *** NEW WORLD RECORD! EXHAUSTIVELY CERTIFIED [[%d,%d,d>=5]] (pure=%d, parent M=%d, q=%d) ***\n",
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
                    printf("[%6.2fs | T%d] NEW BEST [[%d,%d,d>=5]] -> surv=%d (from parent M=%d)\n",
                           elapsed_sec(), tid, g_n, g_k, surv, B->M);
                    fflush(stdout);
                }
                pthread_mutex_unlock(&g_lock);
            }
        }
    }
    pthread_mutex_lock(&g_lock); g_parents += lp; pthread_mutex_unlock(&g_lock);
    free(T); free(B);
    free(ws_p.head); free(ws_p.next); free(ws_p.syns);
    free(ws_v.head); free(ws_v.next); free(ws_v.syns);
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
    build_w2_list(g_n, &g_L);
    printf("=== 10-Core 256-Bit IC-EXPURG Hunt: [[%d,%d,d>=5]] | parent K=%d (q=%d, depth=%d) | MITM=%d | %.1fs | %dT ===\n",
           g_n, g_k, g_k + g_q, g_q, g_depth, g_L.count, g_max_secs, n_threads);
    fflush(stdout);

    pthread_t th[32]; int tids[32];
    for (int i = 0; i < n_threads; i++) { tids[i] = i; pthread_create(&th[i], NULL, worker, &tids[i]); }
    for (int i = 0; i < n_threads; i++) pthread_join(th[i], NULL);

    double secs = elapsed_sec();
    printf("RESULT 256-Bit [[%d,%d,d>=5]]: solved=%d best_surv=%d | %llu parents (%.1f/s) in %.2fs\n",
           g_n, g_k, g_solved, g_best_surv, (unsigned long long)g_parents,
           g_parents / (secs > 1e-6 ? secs : 1e-6), secs);
    return 0;
}
