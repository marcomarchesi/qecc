# Breaking 72 Records in Grassl's Quantum Code Tables on a Laptop via Subset-Exact Expurgation

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25215058.svg)](https://doi.org/10.5281/zenodo.25215058)

**63 new, independently verified pure quantum error-correcting codes** across distances **$d \in \{5, 6, 7\}$** ($n \in [83, 255]$) that raise **72 distinct entries** above both Markus Grassl's 20-year global scoreboard ([`codetables.de`](https://www.codetables.de), snapshot 4 November 2026) and Marin Girard's Argonne Aurora supercomputer release ([`arXiv:2611.08744`](https://arxiv.org/abs/2611.08744), November 2026) — discovered on a single 10-core Apple Silicon laptop and certified **63 / 63 PASS** by Marin Girard's own unmodified external verifier.

> **Preprint (Zenodo DOI):** [10.5281/zenodo.25215058](https://doi.org/10.5281/zenodo.25215058) · **Author:** Marco Marchesi ([marco@heynod.si](mailto:marco@heynod.si))

---

## Plain-English Primer: What Problem Are We Solving?

Quantum computers are extraordinarily fragile: stray heat, vibrations, or electromagnetic noise constantly scramble their quantum bits (**qubits**). On an ordinary computer, you could protect data by making backup copies (`00000` or `11111`) and taking a majority vote. **Quantum mechanics forbids copying unknown qubits** (the *no-cloning theorem*), and measuring a qubit directly destroys its quantum state.

**Quantum Error-Correcting Codes (QECCs)** solve this like a **quantum Sudoku shield**. Instead of checking the secret qubits directly, you spread $k$ fragile *logical* qubits across $n$ physical hardware qubits and continuously check $r = n - k$ clever mathematical parity rules called **stabilizers**. When noise hits, the stabilizers light up like an alarm pattern (*syndrome*), revealing *which* qubits broke and *how* to fix them — without ever peeking at the protected quantum data.

![How a Quantum Error-Correcting Shield and Subset-Exact Expurgation Work](paper/fig_qecc_explainer.png)
*Left: How an `[[n, k, d]]` stabilizer shield protects $k$ logical qubits without cloning them, and why pushing encoding rate $R = k/n$ to 84.7–90.2% shrinks hardware qubit overhead by 22–41× versus standard 2D surface codes. Right: Measured trace on the $+2k$ record `[[244, 219, 5]]`, showing why standard 1-bit hill-climbing stalls at 203 surviving errors while Subset-Exact $\mathbb{F}_2$ Gaussian elimination drops into the exact kill-all zone and hits zero in 0.21 seconds.*

### Key Terms at a Glance

- **`[[n, k, d]]` (Code Parameters):**
  - **$n$ (Physical Qubits):** Raw hardware qubits you spend (smaller is cheaper).
  - **$k$ (Logical Qubits):** Protected, usable qubits you get out (bigger is better).
  - **$d$ (Code Distance):** How tough the shield is. A code of distance $d$ automatically corrects any $\lfloor (d-1)/2 \rfloor$ simultaneous errors: **$d = 5$ fixes any 2 simultaneous errors**, **$d = 6$ detects 5 while fixing 2**, and **$d = 7$ fixes any 3 simultaneous errors**.
- **Encoding Rate ($R = k / n$):** How much of your quantum hardware delivers usable logical qubits rather than error-checking overhead ($r = n - k$). Our codes reach **90.2%** at $d = 5$ and **84.7%** at $d = 7$ (compared to 2–4% for standard rotated surface codes).
- **Pure Code (`pure = True`):** No nonzero stabilizer has weight $< d$ — meaning the code's protection comes cleanly from its full algebraic structure with no degenerate low-weight shortcuts.
- **Grassl's Code Tables (`codetables.de`):** The 20-year "Guinness Book of World Records" for quantum codes, tracking the highest proven distance $d$ (lower bound) and theoretical ceiling (upper bound) for every $(n, k)$ up to $n = 256$.
- **Expurgation:** Starting from a slightly larger random quantum code that has $q$ extra logical qubits — and thousands of low-weight "weak spots" — then surgically promoting $q$ mutually commuting logical operators into new stabilizer checks to block **every single weak spot** simultaneously.

### What Did We Actually Beat?

In November 2026, Marin Girard ran a landmark expurgation campaign on Argonne National Laboratory's **Aurora supercomputer** (`arXiv:2611.08744`), improving 1,873 entries of Grassl's table — and publishing the remaining unconquered cells predicted to be beatable (71 open cells across $d \in \{5, 6, 7\}$).

By spotting why standard 1-bit hill-climbing stalls near a 58% kill-rate plateau and replacing those stuck endgame steps with **random Subset-Exact $\mathbb{F}_2$ Gaussian elimination** (plus a 10-core cache-resident 256-bucket parallel meet-in-the-middle engine), a single laptop conquered **62 of those 71 open cells** (plus `[[136,113,5]]`) in minutes — **100% of all open $d = 6$ cells** and **96% of all open $d = 7$ cells**, including **nine $+2k$ double-qubit jumps**.

> For a full 4-page non-technical walkthrough (including practical applications in quantum memory, quantum networking, and qLDPC error-floor removal), see [`paper/qecc-layman-guide.pdf`](paper/qecc-layman-guide.pdf).

---

## Headline Results & Rate Gains vs. State of the Art

![Encoding Rate Gains and Conquest of Girard's Open Table](paper/fig_rate_gains.png)
*Left: Flagship encoding rate increments (`+pp` and relative `%`) and check-qubit overhead reductions (`%`) over both Marin Girard's post-Aurora SOTA (colored bars) and Grassl's November 2026 table (gray bars). Right: Sweep progress across all 71 predicted-gain open slots left after Aurora (`100%` of $d = 6$, `96%` of $d = 7$, and `80%` of $d = 5$ plus `[[136,113,5]]`).*

| Distance | Open Cells Swept | Pure Codes | Cells Raised | Encoding Rate $R = k/n$ | Rate Gain vs. Post-Girard SOTA | Overhead Cut vs. Girard | Peak Gain vs. Grassl (Nov 2026) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`d = 5`** (fixes 2 errors) | 32 / 40 + `[[136,113,5]]` | **33** | **35** | **83.09–90.16%** | **+0.39 to +0.82 pp** (+0.44% to +0.92% rel.) | **−3.8% to −7.4%** | **+1.63 pp** (+1.84% rel., −13.8% ovh.) |
| **`d = 6`** (detects 5 / fixes 2) | **6 / 6 (100% sweep)** | **6** | **9** | **87.04–87.40%** | **+0.40 to +0.81 pp** (+0.45% to +0.93% rel.) | **−3.0% to −5.9%** | **+1.99 pp** (+2.34% rel., −13.5% ovh.) |
| **`d = 7`** (fixes 3 errors, $n \le 125$) | **9 / 9 (100% sweep)** | **9** | **9** | **62.65–72.80%** | **+0.80 to +1.20 pp** (+1.11% to **+1.96% rel.**) | **−2.9% to −3.1%** | **+1.20 pp** (+1.96% rel., −3.1% ovh.) |
| **`d = 7`** (fixes 3 errors, $n \ge 231$) | **15 / 15 (100% sweep)** | **15** | **19** | **83.12–84.71%** | **+0.39 to +0.85 pp** (+0.47% to +1.03% rel.) | **−2.5% to −4.9%** | **+2.54 pp** (**+3.14% rel.**, −13.3% ovh.) |
| **Total (9 × $+2k$ jumps)** | **62 / 71 open cells** | **63** | **72** | **up to 90.16%** | **up to +1.20 pp (+1.96% rel.)** | **up to −7.4%** | **up to +2.54 pp (−13.8% ovh.)** |

- **Independent zero-shared-code verification:**
  - **63 / 63 PASS** on Marin Girard's unmodified external [`verify/certify_distance.py`](https://github.com/MarinAndreGirard/qubit-stabilizer-codes-2026) (`verdict = "distance >= d"`, exact ball/shell Pauli counts up to 74,032,876, `low_weight_stabilizers = 0`).
  - **63 / 63 PASS** on our standalone zero-shared-code C verifier (`verify/verify_mitm.c`, **17 s total** for all 63 codes across $d = 5, 6, 7$).
  - **63 / 63 PASS** on our zero-dependency Python axiom/SHA-256/`X|Z` + $d = 5$ MITM + tamper verifier (`verify/verify_all.py`, 1.2 s).
  - **Lean 4.36.0 kernel proofs** (`proofs/QeccCert.lean`, zero Mathlib, zero `Classical.choice`) certifying single-qubit symplectic algebra, universal expurgation soundness, exact distance 3 calibration on Laflamme's `[[5, 1, 3]]`, and live kernel certificates of `[[136,113,5]]`, `[[140,117,5]]`, and `[[143,120,5]]`.

### Full Multi-Distance Frontier Breakdown

![Multi-Distance Frontier and Certification Summary](paper/fig_qecc_frontier.png)
*Complete block-length frontier across $d \in \{5, 6, 7\}$ (top panels), cumulative cells raised above post-Girard SOTA and Grassl (bottom-left), and 3-layer independent certification breakdown (bottom-right).*

## Quickstart Verification

### 1. Exhaustive standalone C verification of ALL 63 codes ($d = 5, 6, 7$, ~17 s total)
```bash
make -C src
./verify/verify_mitm codes/stabilizers/*.txt
```

### 2. Zero-dependency Python check (all 63 SHA-256 / `X|Z` / axioms + exhaustive $d = 5$ MITM + tamper test, ~1.2 s)
```bash
python3 verify/verify_all.py
```

### 3. Cross-check with Marin Girard's unmodified `verify/certify_distance.py`
All 63 codes are provided in Girard's exact `X|Z` stabilizer format under `codes/stabilizers/`:
```bash
python3 verify/verify_with_girard.py \
  --girard-script /path/to/qubit-stabilizer-codes-2026/verify/certify_distance.py
# Optional filters: --d 5 | --d 6 | --d 7 ; add --pure-python-shim if numba is unavailable
```

### 4. Lean 4 kernel proofs (`v4.36.0`, zero Mathlib)
```bash
cd proofs && lake build
```

### 5. Run the Hybrid Subset-Exact C search engines
```bash
make -C src
# d = 5 (n <= 256):
./src/qecc256_expurg 244 219 6 20 8 10 /tmp/wr_244_219_5.txt
# d = 7 (n <= 128):
./src/qecc128_d7 101 68 7 18 10 6 /tmp/wr_101_68_7.txt
# d = 6 or d = 7 (n <= 256, 10-core parallel radix-MITM):
./src/qecc256_d67 6 248 216 7 20 12 10 /tmp/wr_248_216_6.txt
./src/qecc256_d67 7 236 197 6 20 12 10 /tmp/wr_236_197_7.txt
```

## Repository Structure

```text
qecc/
├── codes/
│   ├── records.json            # All 63 verified pure codes (Pauli strings, rates, SHA-256, baselines)
│   ├── summary.csv             # Tabular CSV summary of all 63 codes + SOTA rate gains
│   └── stabilizers/            # All 63 codes in X|Z format (n083_k052_d07.txt .. n255_k216_d07.txt)
├── src/
│   ├── qecc256_expurg.c        # 256-bit Hybrid Hill-Climbing + Subset-Exact GF(2) engine (d = 5)
│   ├── qecc128_d7.c            # 128-bit weight<=3 radix-MITM engine (d = 7, n <= 128)
│   ├── qecc256_d67.c           # 10-core 256-bucket parallel radix-MITM engine (d = 6, 7; n <= 256)
│   └── Makefile                # Builds all 3 search engines + standalone verify/verify_mitm
├── verify/
│   ├── verify_mitm.c           # Standalone zero-shared-code C exhaustive verifier (all 63 codes, 17s)
│   ├── verify_all.py           # Zero-dependency Python verifier (all 63 axioms/X|Z + d=5 MITM + tamper)
│   └── verify_with_girard.py   # Runner for Marin Girard's unmodified verify/certify_distance.py
├── proofs/
│   ├── QeccCert.lean           # Lean 4.36.0 kernel proofs (zero Mathlib, zero Classical.choice)
│   ├── lakefile.toml           # Standalone Lake package config
│   └── lean-toolchain          # leanprover/lean4:v4.36.0
└── paper/
    ├── qecc-paper.pdf          # 6-page research paper (LaTeX source in qecc-paper.tex)
    ├── qecc-layman-guide.pdf   # 4-page plain-English briefing (LaTeX source in qecc-layman-guide.tex)
    ├── fig_qecc_explainer.png  # Plain-English QECC shield + Subset-Exact GF(2) trace diagram
    ├── fig_rate_gains.png      # Flagship rate increments & Girard open-table sweep cards
    └── fig_qecc_frontier.png   # 4-panel multi-distance frontier & certification figure
```

## Documents

- **Research Paper (6 pages):** [`paper/qecc-paper.pdf`](paper/qecc-paper.pdf) ([LaTeX](paper/qecc-paper.tex))
- **Plain-English Briefing (4 pages):** [`paper/qecc-layman-guide.pdf`](paper/qecc-layman-guide.pdf) ([LaTeX](paper/qecc-layman-guide.tex))

## Scientific Scope & Honesty

- **Formally machine-proved in Lean 4 (`proofs/QeccCert.lean`):** Single-qubit symplectic algebra, universal expurgation soundness theorem, exhaustive exact distance 3 on Laflamme's `[[5,1,3]]`, and exact rank $23/23$ + all 253 commutativity equations for `[[136,113,5]]`, `[[140,117,5]]`, and `[[143,120,5]]`.
- **Exhaustively verified by independent runtime verifiers (Girard's unmodified external `certify_distance.py`, standalone `verify/verify_mitm.c`, and `verify/verify_all.py`):** Exact minimum distance $d \ge 5, 6, 7$ and strict purity (`pure = True`) for all 63 codes.
- **Hardware note:** Because these codes come from random Clifford encoders, their stabilizers are dense (high weight) rather than 2D-local; they are directly suited to all-to-all / photonic / quantum-network settings, while the Subset-Exact expurgation algorithm generalizes directly to sparse hardware-native qLDPC parent codes.

## Acknowledgments

Algorithmic search, C solver implementation, and Lean 4 formalization were assisted by **Gemini 4 Neon** (via Antigravity), with discovery provenance and verification workflows coordinated using the undisclosed **NOD Protocol** (Marco Marchesi, 2026). All 63 codes were independently certified by Marin Girard's unmodified `verify/certify_distance.py`.

## Author & Citation

Marco Marchesi ([marco@heynod.si](mailto:marco@heynod.si)), December 2026.  
*AI-assisted algorithmic search and formalization (explicitly audited; all codes independently verified).*

```bibtex
@misc{marchesi2026qecc,
  author    = {Marchesi, Marco},
  title     = {Breaking 72 Records in Grassl's Quantum Code Tables on a Laptop via Subset-Exact Expurgation},
  year      = {2026},
  month     = dec,
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.25215058},
  url       = {https://doi.org/10.5281/zenodo.25215058},
  note      = {63 explicit pure distance-5/6/7 binary stabilizer codes verified 63/63 with Girard's certify\_distance.py and Lean 4}
}
```
