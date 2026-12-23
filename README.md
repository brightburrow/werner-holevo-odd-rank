# Explicit Optimal Random-Unitary Decompositions of Symmetric Werner--Holevo Channels in Infinite Prime and Composite Odd Dimensions

**BrightBurrow Labs** — <https://brightburrowlabs.com> — `research@brightburrowlabs.com`

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25539290.svg)](https://doi.org/10.5281/zenodo.25539290)
[![Concept DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25528396.svg)](https://doi.org/10.5281/zenodo.25528396)
[![Lean 4](https://img.shields.io/badge/Lean%204-v4.33.1%20zero--Mathlib%20zero--custom--axiom-blue)](#verification)
[![Python Audit](https://img.shields.io/badge/Python%20Audit-28%20dimensions%20up%20to%20d%3D173-brightgreen)](#verification)

## Overview

Girard, Leung, Levick, Li, Paulsen, Poon, and Watrous (*Commun. Math. Phys.* **394**, 919–951 (2022), [arXiv:2003.14405](https://arxiv.org/abs/2003.14405)) conjectured that for every integer $d \ge 2$, the symmetric Werner–Holevo channel
$$\Phi_d(X) = \frac{\operatorname{Tr}(X) I_d + X^{\mathsf{T}}}{d + 1}$$
achieves minimal mixed-unitary rank equal to its Choi rank $r_d = d(d+1)/2$, equivalently that $\operatorname{Sym}^2(\mathbb{C}^d)$ admits an orthogonal basis of $r_d$ symmetric unitary matrices (QIQCOP Zoo open problem `op_a40ad449c54093d7`). Following $d = 3$ (Girard et al.) and primes $d \equiv 7 \pmod 8$ (Levick–Rahaman, 2021), recent independent works resolved $d = 5$ algebraically and every odd $3 \le d \le 67$ via interval arithmetic on chirped circulants (Q. Ma, Nov 2026, Hexagon `2611.00505v1`) and constructed an infinite matching-support family in $d \equiv 7 \pmod 8$ from symmetric Hadamard matrices (C.-K. Li, 2026, unpublished note).

This repository contains the complete paper (v1.1.0), standalone pure Lean 4 (`v4.33.1`, zero Mathlib, zero custom axioms, zero `sorry`) kernel-verified certificates, and reproducible Python audit suite proving:

1. **Universal Two-Matrix Reduction (Theorem 2.2):** For every odd $d = 2m + 1 \ge 3$, symmetric unistochasticity of $A_d = \frac{1}{2} I_d + \frac{1}{2d} J_d$ together with unistochasticity of $B_m = \frac{1}{2m+1}\begin{pmatrix} m+1 & \mathbf{1}_m^{\mathsf{T}} \\ \mathbf{1}_m & 2 J_m \end{pmatrix}$ yields an explicit orthogonal unitary basis of $\operatorname{Sym}^2(\mathbb{C}^d)$, proving $N(\Phi_d) = d(d+1)/2$ and constructing a new unextendible maximally entangled basis (UMEB) of cardinality $d(d+1)/2$ in $\mathbb{C}^d \otimes \mathbb{C}^d$.
2. **Unconditional Infinite Family I ($d \equiv 3 \pmod 8$, prime & composite):** Every $d = 2m + 1$ admitting a symmetric conference matrix of order $m + 1$, in particular every $d = 2q + 1$ for every prime power $q \equiv 1 \pmod 4$ ($d = 11, 19, 27, 35, 51, 59, \dots$). This breaks the real Hadamard matching-support obstruction and gives the first unconditional infinite family outside $d \equiv 7 \pmod 8$.
3. **Unconditional Infinite Family II ($d \equiv 7 \pmod 8$, prime & composite):** An independent Two-Matrix derivation for every $d = 2n - 1$ admitting a symmetric Hadamard matrix of order $n \equiv 0 \pmod 4$, including all Mersenne dimensions $d = 2^k - 1$ ($3, 7, 15, 31, 63, \dots$) and Sylvester–Paley products $d = 2^a \prod (q_i + 1) - 1$ ($23, 39, 47, 55, 71, \dots$), complementing Li's independent matching-support construction.
4. **Unified Two-Line Family ($d \in \{3, 5, 7\}$) and Closed-Form $d \equiv 1, 5 \pmod 8$ Resolutions:** Compact explicit bases for $d = 5$ in $\mathbb{Q}(\omega_5, i\sqrt{15})$, $d = 7$ purely in $\mathbb{Q}(\omega_7)$, radical-clean $d = 9$ over $\mathbb{Q}(\sqrt{3}, \sqrt{5}, i)$, and closed-form quadratic-radical constructions for $d \in \{13, 17, 29, 61, 109, 125, 157, 173\}$ — completing every odd $3 \le d \le 19$ in closed form and extending explicitly beyond Ma's $d \le 67$ interval-arithmetic range to $d = 109, 125, 157, 173$.
5. **Breaking the Conference-Matrix Barrier (Theorem 5.1):** An $L = 3$ CAZAC–Hadamard Implicit Function Theorem ($\det J_{\mathrm{ZC},3} = \frac{9}{4}$, $\det J_{b,3} = -\frac{63\sqrt{6}}{2}$) proving unistochasticity of $B_m$ for all sufficiently large $m = 3(4t - 1)$ with a Hadamard matrix $H_{4t}$, covering infinitely many $m \equiv 1 \pmod 4$ that are not sums of two squares.

## Repository Contents

- `paper/main.tex`, `paper/main.pdf`: Full self-contained manuscript.
- `lean/WernerHolevoOdd.lean`: Standalone pure Lean 4 (`v4.33.1`, zero Mathlib, zero `sorry`/`admit`/`axiom`/`native_decide`/`set_option`) formal verification of exact certificates for $d = 3, 5, 7, 9$ and universal algebraic inequalities for Theorems 2.2, 3.1–3.4, 4.1–4.2, and 5.1.
- `scripts/audit_all_constructions.py`: Exhaustive `python3 -W error` verification across 26 unique exact closed-form dimensions (28 closed-form construction audits, with $d = 5, 7$ audited under two constructions each) up to $d = 173$ ($r = 15{,}051$ unitaries), plus 2 numerical circulant solutions ($d = 21, 25$; 28 unique dimensions total) and an 80-digit `mpmath` audit of Theorem 5.1.
- `scripts/generate_figures.py`: Generates `paper/figures/overview.pdf` and `paper/figures/overview.png`.
- `verify.sh`: One-command full verification pipeline (Lean 4 kernel check + Python `-W error` audit + figure generation + TeX build).
- `SHA256SUMS.txt`: Cryptographic checksums for all artifacts.

## Verification

```bash
bash verify.sh
```

## License

Released under the MIT License (`LICENSE`).
