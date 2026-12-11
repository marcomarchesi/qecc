/*
 * Standalone Zero-Shared-Code Exhaustive MITM Distance & Purity Certifier (d = 5, 6, 7; n <= 256)
 * Author: Marco Marchesi <marco@heynod.si>
 * Acknowledgments: Assisted by Gemini 4 Neon (via Antigravity); provenance coordinated via the undisclosed NOD Protocol (2026).
 *
 * Reads standard X|Z stabilizer files (codes/stabilizers/nNNN_kKKK_dDD.txt) directly and proves:
 *   1. Exact pairwise symplectic commutativity of all r*(r-1)/2 generator pairs.
 *   2. Full GF(2)^(2n) rank = r = n - k.
 *   3. Exhaustive Meet-in-the-Middle (MITM) coverage of all weight <= d-1 Paulis:
 *      - d = 5: ball weight <= 2 (all collisions cover weight <= 4)
 *      - d = 6: ball weight <= 2 hash table probed by shell weight == 3 (covers weight <= 5)
 *      - d = 7: ball weight <= 3 radix-sorted by syndrome projection (covers weight <= 6)
 *   4. Exact completeness check against closed-form ball/shell Pauli counts.
 *   5. Purity check: counts nonzero stabilizers of weight <= d-1 (0 => pure).
 *
 * Compile: cc -O3 verify_mitm.c -o verify_mitm
 * Usage:   ./verify_mitm codes/stabilizers/n*.txt
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct { uint64_t w[4]; } Bits;
static inline void b_flip(Bits *a, int i) { a->w[i >> 6] ^= (1ULL << (i & 63)); }
static inline int b_get(Bits a, int i) { return (int)((a.w[i >> 6] >> (i & 63)) & 1ULL); }
static inline int b_zero(Bits a) { return (a.w[0] | a.w[1] | a.w[2] | a.w[3]) == 0ULL; }
static inline Bits b_xor(Bits a, Bits b) {
    Bits r = {{a.w[0]^b.w[0], a.w[1]^b.w[1], a.w[2]^b.w[2], a.w[3]^b.w[3]}};
    return r;
}
static inline int b_comm(Bits x1, Bits z1, Bits x2, Bits z2) {
    uint64_t t = ((x1.w[0]&z2.w[0])^(z1.w[0]&x2.w[0])) ^ ((x1.w[1]&z2.w[1])^(z1.w[1]&x2.w[1])) ^
                 ((x1.w[2]&z2.w[2])^(z1.w[2]&x2.w[2])) ^ ((x1.w[3]&z2.w[3])^(z1.w[3]&x2.w[3]));
    return __builtin_popcountll(t) & 1;
}

static inline uint32_t pack30(int q1, int p1, int q2, int p2, int q3, int p3) {
    return (uint32_t)((q1<<2)|p1) | ((uint32_t)((q2<<2)|p2)<<10) | ((uint32_t)((q3<<2)|p3)<<20);
}
static inline void unpack30(uint32_t pk, Bits *ox, Bits *oz) {
    Bits px = {{0,0,0,0}}, pz = {{0,0,0,0}};
    int e1 = pk & 1023U, e2 = (pk >> 10) & 1023U, e3 = (pk >> 20) & 1023U;
    if (e1 & 1) b_flip(&px, e1 >> 2); if (e1 & 2) b_flip(&pz, e1 >> 2);
    if (e2 & 1) b_flip(&px, e2 >> 2); if (e2 & 2) b_flip(&pz, e2 >> 2);
    if (e3 & 1) b_flip(&px, e3 >> 2); if (e3 & 2) b_flip(&pz, e3 >> 2);
    *ox = px; *oz = pz;
}
static inline uint64_t syn_pk30(uint32_t pk, const uint64_t synP[256][4]) {
    int e1 = pk & 1023U, e2 = (pk >> 10) & 1023U, e3 = (pk >> 20) & 1023U;
    uint64_t s = synP[e1 >> 2][e1 & 3];
    if (e2 & 3) s ^= synP[e2 >> 2][e2 & 3];
    if (e3 & 3) s ^= synP[e3 >> 2][e3 & 3];
    return s;
}

static void radix_sort_hi32(uint64_t *a, size_t n) {
    uint64_t *tmp = (uint64_t *)malloc(n * sizeof(uint64_t));
    uint32_t cnt[2048];
    static const int sh[3] = {32, 43, 54};
    uint64_t *src = a, *dst = tmp;
    for (int p = 0; p < 3; p++) {
        memset(cnt, 0, sizeof(cnt));
        for (size_t i = 0; i < n; i++) cnt[(src[i] >> sh[p]) & 2047U]++;
        uint32_t sum = 0;
        for (int b = 0; b < 2048; b++) { uint32_t c = cnt[b]; cnt[b] = sum; sum += c; }
        for (size_t i = 0; i < n; i++) { uint64_t v = src[i]; dst[cnt[(v >> sh[p]) & 2047U]++] = v; }
        uint64_t *sw = src; src = dst; dst = sw;
    }
    if (src != a) memcpy(a, src, n * sizeof(uint64_t));
    free(tmp);
}

static int verify_file(const char *path) {
    FILE *fp = fopen(path, "r");
    if (!fp) { fprintf(stderr, "Cannot open %s\n", path); return 0; }
    char line[1024];
    int n = 0, k = 0, d = 0, r = 0;
    Bits gx[64], gz[64];
    memset(gx, 0, sizeof(gx)); memset(gz, 0, sizeof(gz));
    while (fgets(line, sizeof(line), fp)) {
        if (line[0] == '#') {
            sscanf(line, "# [[%d,%d,%d]]", &n, &k, &d);
            continue;
        }
        char *bar = strchr(line, '|');
        if (!bar) continue;
        *bar = '\0';
        char *xs = line, *zs = bar + 1;
        int len = (int)strlen(xs);
        if (n == 0) n = len;
        if (len != n) { fclose(fp); return 0; }
        for (int i = 0; i < n; i++) {
            if (xs[i] == '1') b_flip(&gx[r], i);
            if (zs[i] == '1') b_flip(&gz[r], i);
        }
        r++;
    }
    fclose(fp);
    if (r == 0 || r != n - k || (d != 5 && d != 6 && d != 7)) {
        fprintf(stderr, "Invalid header/rank in %s\n", path); return 0;
    }

    struct timespec t0, t1; clock_gettime(CLOCK_MONOTONIC, &t0);

    /* 1. Pairwise commutativity */
    for (int i = 0; i < r; i++)
        for (int j = i + 1; j < r; j++)
            if (b_comm(gx[i], gz[i], gx[j], gz[j]) != 0) {
                fprintf(stderr, "FAIL %s: non-commuting (%d,%d)\n", path, i, j); return 0;
            }

    /* 2. Exact GF(2)^(2n) RREF rank */
    Bits rx[64], rz[64]; memcpy(rx, gx, sizeof(gx)); memcpy(rz, gz, sizeof(gz));
    int piv_col[64], row = 0;
    for (int col = 0; col < 2 * n && row < r; col++) {
        int is_z = (col >= n), c = is_z ? (col - n) : col, piv = -1;
        for (int i = row; i < r; i++) if (b_get(is_z ? rz[i] : rx[i], c)) { piv = i; break; }
        if (piv < 0) continue;
        if (piv != row) { Bits tx = rx[row]; rx[row]=rx[piv]; rx[piv]=tx; Bits tz = rz[row]; rz[row]=rz[piv]; rz[piv]=tz; }
        for (int i = 0; i < r; i++) if (i != row && b_get(is_z ? rz[i] : rx[i], c)) {
            rx[i] = b_xor(rx[i], rx[row]); rz[i] = b_xor(rz[i], rz[row]);
        }
        piv_col[row++] = col;
    }
    if (row != r) { fprintf(stderr, "FAIL %s: rank %d != %d\n", path, row, r); return 0; }

    /* 3. Single-qubit syndromes */
    uint64_t synP[256][4]; uint32_t projP[256][4];
    for (int q = 0; q < n; q++) {
        uint64_t sx = 0, sz = 0;
        for (int i = 0; i < r; i++) {
            if (b_get(gz[i], q)) sx |= (1ULL << i);
            if (b_get(gx[i], q)) sz |= (1ULL << i);
        }
        synP[q][0] = 0; synP[q][1] = sx; synP[q][2] = sz; synP[q][3] = sx ^ sz;
        for (int p = 0; p < 4; p++) projP[q][p] = (uint32_t)(synP[q][p] ^ (synP[q][p] >> 32));
    }

    size_t nn = (size_t)n;
    size_t v2 = 1 + 3*nn + 9*nn*(nn-1)/2;
    size_t v3_only = 27*nn*(nn-1)*(nn-2)/6;
    size_t v3 = v2 + v3_only;

    size_t bad_log = 0, low_stab = 0, visited = 0;

    if (d == 5 || d == 7) {
        size_t cap = (d == 5) ? v2 : v3;
        uint64_t *arr = (uint64_t *)malloc(cap * sizeof(uint64_t));
        size_t idx = 0;
        arr[idx++] = 0ULL;
        for (int q1 = 0; q1 < n; q1++)
            for (int p1 = 1; p1 <= 3; p1++)
                arr[idx++] = ((uint64_t)projP[q1][p1] << 32) | pack30(q1,p1,0,0,0,0);
        for (int q1 = 0; q1 < n; q1++)
            for (int q2 = q1 + 1; q2 < n; q2++)
                for (int p1 = 1; p1 <= 3; p1++) {
                    uint32_t s1 = projP[q1][p1], pk1 = (uint32_t)((q1<<2)|p1);
                    for (int p2 = 1; p2 <= 3; p2++)
                        arr[idx++] = ((uint64_t)(s1 ^ projP[q2][p2]) << 32) | (pk1 | ((uint32_t)((q2<<2)|p2)<<10));
                }
        if (d == 7) {
            for (int q1 = 0; q1 < n; q1++)
                for (int q2 = q1 + 1; q2 < n; q2++)
                    for (int p1 = 1; p1 <= 3; p1++) {
                        uint32_t s1 = projP[q1][p1], pk1 = (uint32_t)((q1<<2)|p1);
                        for (int p2 = 1; p2 <= 3; p2++) {
                            uint32_t s12 = s1 ^ projP[q2][p2], pk12 = pk1 | ((uint32_t)((q2<<2)|p2)<<10);
                            for (int q3 = q2 + 1; q3 < n; q3++) {
                                uint32_t q3s = (uint32_t)q3 << 22;
                                arr[idx++] = ((uint64_t)(s12 ^ projP[q3][1]) << 32) | (pk12 | q3s | (1U<<20));
                                arr[idx++] = ((uint64_t)(s12 ^ projP[q3][2]) << 32) | (pk12 | q3s | (2U<<20));
                                arr[idx++] = ((uint64_t)(s12 ^ projP[q3][3]) << 32) | (pk12 | q3s | (3U<<20));
                            }
                        }
                    }
        }
        visited = idx;
        radix_sort_hi32(arr, idx);
        size_t i = 0;
        while (i < idx) {
            uint32_t key = (uint32_t)(arr[i] >> 32);
            size_t j = i + 1;
            while (j < idx && (uint32_t)(arr[j] >> 32) == key) j++;
            if (j - i >= 2) {
                for (size_t a = i; a < j; a++) {
                    uint32_t pka = (uint32_t)arr[a];
                    uint64_t sa = syn_pk30(pka, synP);
                    for (size_t b = a + 1; b < j; b++) {
                        uint32_t pkb = (uint32_t)arr[b];
                        if (syn_pk30(pkb, synP) != sa) continue;
                        Bits xa, za, xb, zb; unpack30(pka, &xa, &za); unpack30(pkb, &xb, &zb);
                        Bits px = b_xor(xa, xb), pz = b_xor(za, zb);
                        if (b_zero(px) && b_zero(pz)) continue;
                        for (int u = 0; u < row; u++) {
                            int col = piv_col[u];
                            if ((col < n) ? b_get(px, col) : b_get(pz, col - n)) { px = b_xor(px, rx[u]); pz = b_xor(pz, rz[u]); }
                        }
                        if (b_zero(px) && b_zero(pz)) low_stab++; else bad_log++;
                    }
                }
            }
            i = j;
        }
        free(arr);
    } else {
        /* d = 6: hash table on weight <= 2, stream weight == 3 */
        size_t sz = 1; while (sz < v2 * 4) sz <<= 1;
        size_t mask = sz - 1;
        int *head = (int *)malloc(sz * sizeof(int));
        int *next = (int *)malloc(v2 * sizeof(int));
        uint64_t *w2s = (uint64_t *)malloc(v2 * sizeof(uint64_t));
        uint32_t *w2p = (uint32_t *)malloc(v2 * sizeof(uint32_t));
        memset(head, -1, sz * sizeof(int));
        int idx = 0;
        #define INS_W2(S, PK) do { \
            uint64_t _s = (S); uint64_t _h = _s ^ (_s>>33); _h *= 0xff51afd7ed558ccdULL; _h ^= _h>>33; \
            size_t _b = (size_t)_h & mask; w2s[idx] = _s; w2p[idx] = (PK); next[idx] = head[_b]; head[_b] = idx++; \
        } while(0)
        INS_W2(0ULL, 0U);
        for (int q1 = 0; q1 < n; q1++)
            for (int p1 = 1; p1 <= 3; p1++)
                INS_W2(synP[q1][p1], pack30(q1,p1,0,0,0,0));
        for (int q1 = 0; q1 < n; q1++)
            for (int q2 = q1 + 1; q2 < n; q2++)
                for (int p1 = 1; p1 <= 3; p1++)
                    for (int p2 = 1; p2 <= 3; p2++)
                        INS_W2(synP[q1][p1] ^ synP[q2][p2], pack30(q1,p1,q2,p2,0,0));
        visited = (size_t)idx;
        /* w2 x w2 */
        for (int i = 0; i < idx; i++) {
            uint64_t _s = w2s[i], _h = _s ^ (_s>>33); _h *= 0xff51afd7ed558ccdULL; _h ^= _h>>33;
            for (int j = head[(size_t)_h & mask]; j >= 0; j = next[j]) {
                if (j <= i || w2s[j] != _s) continue;
                Bits xa, za, xb, zb; unpack30(w2p[i], &xa, &za); unpack30(w2p[j], &xb, &zb);
                Bits px = b_xor(xa, xb), pz = b_xor(za, zb);
                if (b_zero(px) && b_zero(pz)) continue;
                for (int u = 0; u < row; u++) {
                    int col = piv_col[u];
                    if ((col < n) ? b_get(px, col) : b_get(pz, col - n)) { px = b_xor(px, rx[u]); pz = b_xor(pz, rz[u]); }
                }
                if (b_zero(px) && b_zero(pz)) low_stab++; else bad_log++;
            }
        }
        /* w3 x w2 */
        for (int q1 = 0; q1 < n; q1++)
            for (int q2 = q1 + 1; q2 < n; q2++)
                for (int p1 = 1; p1 <= 3; p1++) {
                    uint64_t s1 = synP[q1][p1]; uint32_t pk1 = (uint32_t)((q1<<2)|p1);
                    for (int p2 = 1; p2 <= 3; p2++) {
                        uint64_t s12 = s1 ^ synP[q2][p2]; uint32_t pk12 = pk1 | ((uint32_t)((q2<<2)|p2)<<10);
                        for (int q3 = q2 + 1; q3 < n; q3++) {
                            uint32_t q3s = (uint32_t)q3 << 22;
                            for (int p3 = 1; p3 <= 3; p3++) {
                                visited++;
                                uint64_t _s = s12 ^ synP[q3][p3], _h = _s ^ (_s>>33); _h *= 0xff51afd7ed558ccdULL; _h ^= _h>>33;
                                for (int j = head[(size_t)_h & mask]; j >= 0; j = next[j]) {
                                    if (w2s[j] != _s) continue;
                                    Bits xa, za, xb, zb;
                                    unpack30(pk12 | q3s | ((uint32_t)p3<<20), &xa, &za);
                                    unpack30(w2p[j], &xb, &zb);
                                    Bits px = b_xor(xa, xb), pz = b_xor(za, zb);
                                    if (b_zero(px) && b_zero(pz)) continue;
                                    for (int u = 0; u < row; u++) {
                                        int col = piv_col[u];
                                        if ((col < n) ? b_get(px, col) : b_get(pz, col - n)) { px = b_xor(px, rx[u]); pz = b_xor(pz, rz[u]); }
                                    }
                                    if (b_zero(px) && b_zero(pz)) low_stab++; else bad_log++;
                                }
                            }
                        }
                    }
                }
        free(head); free(next); free(w2s); free(w2p);
    }

    size_t expected = (d == 5) ? v2 : v3;
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double dt = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
    int pass = (visited == expected && bad_log == 0);
    printf("[[%3d,%3d,%d]] r=%2d | rank=%2d/%2d | visited=%10zu/%10zu | bad=%zu | pure=%s | %.2fs | %s\n",
           n, k, d, r, row, r, visited, expected, bad_log, low_stab == 0 ? "True" : "False", dt, pass ? "PASS" : "FAIL");
    return pass;
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "Usage: %s <stabilizer_file.txt> ...\n", argv[0]); return 1; }
    int ok = 0;
    for (int i = 1; i < argc; i++) ok += verify_file(argv[i]);
    printf("\nSUMMARY: %d / %d codes EXHAUSTIVELY CERTIFIED PASS.\n", ok, argc - 1);
    return (ok == argc - 1) ? 0 : 1;
}
