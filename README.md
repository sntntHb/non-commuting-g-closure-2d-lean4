# Resolution of Milton's Open Question on 2D Non-Commuting, Non-Well-Ordered G-Closures (`arXiv:2008.03394v1`)

[![Lean 4](https://img.shields.io/badge/Lean-4.36.0_(Init--only)-blue)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![unsolved-science PR #4727](https://img.shields.io/badge/unsolved--science-PR%20%234727-purple)](https://github.com/Okidoki9903/unsolved-science/pull/4727)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24990802.svg)](https://doi.org/10.5281/zenodo.24990802)
[![Verify Lean 4](https://github.com/sntntHb/non-commuting-g-closure-2d-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/non-commuting-g-closure-2d-lean4/actions/workflows/verify.yml)

Standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, zero custom axioms) formalization affirmatively resolving **Section 2, Remark 2.1** (`source/main.tex`, lines 470–473) of Graeme W. Milton, *Some open problems in the theory of composites* (`arXiv:2008.03394v1`, Aug 2020; *Phil. Trans. R. Soc. A* 379, 2021).

> **Section 2, Remark 2.1.** Equivalence of $G_f(L_1, L_2)$ and $G_f^L(L_1, L_2)$ in 2D conductivity ($n = 1$) when $L_1, L_2 \in \mathrm{Sym}_+^2(\mathbb{R})$ **do not commute** and $L_1 - L_2$ is **neither positive nor negative semidefinite** (non-well-ordered).

**Answer: Yes.** For **all** $L_1, L_2 \in \mathrm{Sym}_+^2(\mathbb{R})$ and **all** volume fractions $f \in (0, 1)$,

$$
G_f(L_1, L_2) = G_f^L(L_1, L_2),
$$

with every effective tensor $L_{\ast} \in G_f(L_1, L_2)$ explicitly attained by a **finite-rank laminate of rank at most $3$** (rank at most $2$ on the boundary of the translation-Wiener lens and whenever $\det L_1 = \det L_2$, and an explicit closed-form rank $3$ laminate via affine un-lamination in the strict interior).

## Formalized Proof Architecture

1. **Simultaneous Congruence & Equivariance (`simultaneous_congruence`, `lam2_cong_equivariant`, `inLam_cong`, `inLam_swap`):** Reduces arbitrary non-commuting SPD pairs $(L_1, L_2)$ to $(I, \mathrm{diag}(\lambda_1, \lambda_2))$ with $0 < \lambda_1 < 1 < \lambda_2$ and $\lambda_1 \lambda_2 \ge 1$.
2. **Strict Saddle Sign & Five Miracle Identities (`saddle_sign`, `miracle_P`, `miracle_Q`, `miracle_detM1`, `miracle_detM2`, `miracle_lens_comb`):** Proves $\det(L_{\ast} - I) < 0$ and $\det(L_{\ast} - D) < 0$ throughout the lens and establishes five exact polynomial identities linking the translation-Wiener lens $(P_f, Q_f)$ to the Tartar matrices $M_1, M_2$.
3. **Rank $\le 2$ Boundary & Equal-Determinant Attainment (`equal_det_attainment`, `boundary_attainment_P`, `boundary_attainment_Q`):** Realizes all boundary and equal-determinant tensors via explicit rank at most $2$ Tartar laminates.
4. **Closed-Form Rank $3$ Interior Attainment (`unlam_identities`, `interior_attainment_rank3`, `non_commuting_non_well_ordered_G_closure`):** Proves $Q_{f'(\theta)}(L'(\theta)) \cdot d(\theta)$ is exact affine along the un-lamination ray, giving a closed-form linear root $\theta_{\ast} \in (0, \theta_0)$ and an exact rank $3$ laminate.

## Repository Contents

- [`NonCommutingGClosure2D.lean`](NonCommutingGClosure2D.lean) — Standalone pure Lean `4.36.0` formalization (2,527 lines, 24 exported theorems, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- [`REPORT.md`](REPORT.md) — Complete mathematical proof, prior-art audit, and theorem inventory.
- [`verify_all.py`](verify_all.py) — Portable stdlib-only verification script (hygiene, Lean 4 compilation and `#print axioms` audit, exact rational verification, and 300-case non-commuting stress test).

## Quick Verification

```bash
python verify_all.py
```

Expected result: exit code `0`, zero warnings, all 24 exported theorems verified with standard axioms only.
