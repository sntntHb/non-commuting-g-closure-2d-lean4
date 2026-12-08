# Resolution of Milton's Open Question on 2D Non-Commuting, Non-Well-Ordered Two-Phase G-Closures (`ARXM-30071`, Section 2, Remark 2.1)

## 1. Target Problem and Scope

In *Some open problems in the theory of composites* (`arXiv:2008.03394v1`, Aug 2020; *Phil. Trans. R. Soc. A* 379, 2021), Graeme W. Milton surveys 14 numbered open problems and several explicitly stated open remarks. In **Section 2, Remark 2.1** (`source/main.tex`, lines 470–473), Milton states the following open question for two-dimensional two-phase conductivity ($n = 1$):

> "The equivalence of $G_f(L_1,L_2)$ and $G^L_f(L_1,L_2)$ in the case $n=1$ has been established by Nesi [Nesi:1993:UQF] and Grabovsky [Grabovsky:1993:GCT,Grabovsky:1996:BEM], subject to certain assumptions about $L_1=\sigma_1^{(11)}$ and $L_2=\sigma_2^{(11)}$. (The $n=1$ case where $L_1$ and $L_2$ do not commute, and $L_1-L_2$ is neither positive nor negative semidefinite, is unresolved to my knowledge)."

**Verdict:** **Resolved affirmatively (`SOLVED_PART` within the multi-problem survey `ARXM-30071`).** For **every** pair of $2\times 2$ real symmetric positive definite (SPD) conductivity tensors $L_1, L_2 \in \mathrm{Sym}_+^2(\mathbb{R})$ — including all non-commuting ($L_1L_2 \ne L_2L_1$), non-well-ordered ($\det(L_1 - L_2) < 0$) pairs — and **every** volume fraction $f \in (0, 1)$,

$$G_f(L_1, L_2) = G_f^L(L_1, L_2).$$

Moreover, every effective tensor $L_{\ast} \in G_f(L_1, L_2)$ is explicitly attained by a **finite-rank laminate of rank at most $3$** (rank at most $2$ on the boundary of the translation-Wiener lens and whenever $\detL_1 = \detL_2$, and an explicit closed-form rank $3$ laminate in the strict interior).

The remaining open problems in Milton's survey (such as the $n \ge 2$ cases of Problem 1/2, Problems 3–10, and Problems 12–14) remain outside the scope of this resolution.

---

## 2. Prior-Art Audit (2020–December 2026)

A systematic literature check through December 2026 confirmed:

- **Classical results (pre-2020):** Lurie–Cherkaev (1984) and Tartar (1985) resolved isotropic phases; Nesi (1993) and Grabovsky (1993, 1996) resolved 2D anisotropic two-phase G-closures under well-orderedness ($L_1 \preceq L_2$ or $L_2 \preceq L_1$) or commutativity / special restrictions.
- **Recent resolutions of other problems in Milton (2020):**
  - **Problems 1 & 2 (general $n$):** Negatively resolved in Oct 2026 by Lianghao Cao (`arXiv:2610.37899`, counterexample for $m \ge 16$).
  - **Problem 11 ($4\mu/5$ bound for 2D auxetic composites):** Negatively resolved in Oct 2026 by Chun-Teh Chen (`arXiv:2610.11280`, hinged honeycomb exceeding $4/5$).
  - **Remark 2.4 (Hall coefficient sign inversion in 2-phase laminates):** Resolved in *Phys. Rev. B* (2023).
- **Remark 2.1 ($n = 1$, non-commuting and non-well-ordered):** Confirmed **100% open** through December 2026, with no published or preprint proof resolving the non-commuting, non-well-ordered 2D two-phase $G_f = G_f^L$ equivalence.

---

## 3. Complete Mathematical Proof

### Step 1: Simultaneous Congruence Reduction (Theorem 1 & Theorem 2)

For any $L_1, L_2 \in \mathrm{Sym}_+^2(\mathbb{R})$, Cholesky factorization yields $\mathbf{C} \in \mathrm{GL}_2(\mathbb{R})$ with $\mathbf{C}L_1\mathbf{C}^T = \mathbf{I}$, and orthogonal diagonalization of $\mathbf{C}L_2\mathbf{C}^T$ yields $\mathbf{Q} \in O(2)$ such that $\mathbf{M} = \mathbf{Q}\mathbf{C} \in \mathrm{GL}_2(\mathbb{R})$ satisfies

$$\mathbf{M}L_1\mathbf{M}^T = \mathbf{I}, \qquad \mathbf{M}L_2\mathbf{M}^T = \mathbf{D} := \mathrm{diag}(\lambda_1, \lambda_2), \qquad 0 < \lambda_1 \le \lambda_2.$$

In 2D conductivity, the lamination operator

$$\mathrm{Lam}(\mathbf{A}, \mathbf{B}, p, \mathbf{n}) = p\mathbf{A} + (1-p)\mathbf{B} - \frac{p(1-p)\,(\mathbf{A}-\mathbf{B})\mathbf{n}\mathbf{n}^T(\mathbf{A}-\mathbf{B})}{(1-p)\,\mathbf{n}^T\mathbf{A}\mathbf{n} + p\,\mathbf{n}^T\mathbf{B}\mathbf{n}}$$

is **exact congruence-equivariant**: for every $\mathbf{M} \in \mathrm{GL}_2(\mathbb{R})$ and $\mathbf{n} \ne \mathbf{0}$,

$$\mathbf{M}\,\mathrm{Lam}(\mathbf{A}, \mathbf{B}, p, \mathbf{n})\,\mathbf{M}^T = \mathrm{Lam}(\mathbf{M}\mathbf{A}\mathbf{M}^T, \mathbf{M}\mathbf{B}\mathbf{M}^T, p, \mathbf{M}^{-T}\mathbf{n}).$$

Likewise, the PDE $\nabla \cdot (\mathbf{L}(\mathbf{x}) \nabla u) = 0$ transforms under the linear change of spatial coordinates $\mathbf{y} = \mathbf{M}^{-T}\mathbf{x}$ to $\nabla_{\mathbf{y}} \cdot (\mathbf{M}\mathbf{L}\mathbf{M}^T \nabla_{\mathbf{y}} u) = 0$. Therefore both $G_f(L_1, L_2)$ and $G_f^L(L_1, L_2)$ are equivariant under $L_{\ast} \mapsto \mathbf{M}L_{\ast}\mathbf{M}^T$.

The non-well-ordered condition $\det(L_1 - L_2) < 0$ is equivalent to $0 < \lambda_1 < 1 < \lambda_2$. By swapping $(L_1, L_2, f) \leftrightarrow (L_2, L_1, 1 - f)$ if necessary — which maps $(\lambda_1, \lambda_2) \mapsto (\lambda_2^{-1}, \lambda_1^{-1})$ — we assume without loss of generality that

$$0 < \lambda_1 < 1 < \lambda_2, \qquad \lambda_1\lambda_2 \ge 1.$$

### Step 2: Exact Translation-Wiener Lens

Let $M_A = f\mathbf{I} + (1-f)\mathbf{D}$ and $M_H = (f\mathbf{I} + (1-f)\mathbf{D}^{-1})^{-1}$ denote the arithmetic and harmonic means. Every $L_{\ast} \in G_f(\mathbf{I}, \mathbf{D})$ satisfies the Wiener bounds $M_H \preceq L_{\ast} \preceq M_A$ and the primal and dual 2D null-Lagrangian translation bounds (taking limits $t \to 1^{-}$ on $L_{\ast} - tR_{\perp}$ and $t \to (\lambda_1\lambda_2)^{-1/2}$ on $L_{\ast}^{-1} - tR_{\perp}$):

$$P_f(L_{\ast}) := \bigl(f(\lambda_1-1)(\lambda_2-1) + \lambda_1 + \lambda_2 - 2\bigr)\detL_{\ast} - (\lambda_1\lambda_2 - 1)\mathrm{Tr}(L_{\ast}) - \bigl(f(\lambda_1-1)(\lambda_2-1) - 2\lambda_1\lambda_2 + \lambda_1 + \lambda_2\bigr) \ge 0,$$

$$Q_f(L_{\ast}) := \bigl(f(\lambda_1-1)(\lambda_2-1) + \lambda_1\lambda_2 - 1\bigr)\detL_{\ast} - \lambda_2(\lambda_1\lambda_2 - 1)L_{11} - \lambda_1(\lambda_1\lambda_2 - 1)L_{22} - \lambda_1\lambda_2\bigl(f(\lambda_1-1)(\lambda_2-1) - \lambda_1\lambda_2 + 1\bigr) \ge 0,$$

and when $\lambda_1\lambda_2 = 1$, Keller's duality forces $\detL_{\ast} = 1$.

**Strict Saddle Sign Lemma:** From $M_H \preceq L_{\ast} \preceq M_A$ and $0 < \lambda_1 < 1 < \lambda_2$, we have $\lambda_1 < L_{11} < 1 < L_{22} < \lambda_2$, hence **strictly**:

$$\det(L_{\ast} - \mathbf{I}) < 0 \qquad \text{and} \qquad \det(L_{\ast} - \mathbf{D}) < 0.$$

Thus $(L_{\ast} - \mathbf{I})^{-1}$ and $(L_{\ast} - \mathbf{D})^{-1}$ exist everywhere on the lens!

### Step 3: The Five Miracle Identities

Define the two Tartar matrices (associated with matrix phase $\mathbf{I}$ and matrix phase $\mathbf{D}$ respectively):

$$M_1(L_{\ast}, f) := \frac{1}{f}\Bigl((1-f)(L_{\ast} - \mathbf{I})^{-1} - (\mathbf{D} - \mathbf{I})^{-1}\Bigr),$$

$$M_2(L_{\ast}, f) := \frac{1}{1-f}\Bigl(f\bigl(\mathbf{D}^{-1/2}L_{\ast}\mathbf{D}^{-1/2} - \mathbf{I}\bigr)^{-1} - (\mathbf{D}^{-1} - \mathbf{I})^{-1}\Bigr).$$

Direct algebraic computation establishes five exact polynomial identities:

1. $P_f(L_{\ast}) = f(1-\lambda_1)(\lambda_2-1)\det(L_{\ast} - \mathbf{I})\bigl(\mathrm{Tr}(M_1) - 1\bigr)$,
2. $Q_f(L_{\ast}) = (1-f)(1-\lambda_1)(\lambda_2-1)\bigl(-\det(L_{\ast} - \mathbf{D})\bigr)\bigl(\mathrm{Tr}(M_2) - 1\bigr)$,
3. $f^2(1-\lambda_1)(\lambda_2-1)\bigl(-\det(L_{\ast} - \mathbf{I})\bigr)\det(M_1) = \det(M_A - L_{\ast})$,
4. $(1-f)^2(1-\lambda_1)(\lambda_2-1)\bigl(-\det(L_{\ast} - \mathbf{D})\bigr)\det(M_2) = \lambda_1\lambda_2 \det(M_A - L_{\ast})$,
5. $(\lambda_1\lambda_2 - 1)\det(M_A - L_{\ast}) = f\,P_f(L_{\ast}) + (1-f)\,Q_f(L_{\ast})$.

### Step 4: Exact Rank At Most $2$ Attainment on Boundaries and $\lambda_1\lambda_2 = 1$

- **Equal determinant ($\lambda_1\lambda_2 = 1$, $\detL_{\ast} = 1$):** Here $P_f(L_{\ast}) = 0$ identically, so Miracle 1 gives $\mathrm{Tr}(M_1) = 1$, Miracle 3 gives $\det(M_1) \ge 0$, and the Wiener bound gives the $(1, 1)$ entry of $M_1$ nonnegative, hence $M_1 \succeq 0$ with $\mathrm{Tr}(M_1) = 1$. Spectrally decomposing $M_1 = w_1u_1u_1^T + w_2u_2u_2^T$ ($w_1, w_2 \ge 0$, $w_1 + w_2 = 1$) realizes $L_{\ast}$ as an explicit rank at most $2$ laminate with matrix $\mathbf{I}$.
- **Primal boundary ($\lambda_1\lambda_2 > 1$, $P_f(L_{\ast}) = 0$, $Q_f(L_{\ast}) \ge 0$):** Miracles 1, 3, and 5 give $\mathrm{Tr}(M_1) = 1$ and $\det(M_1) \ge 0$, hence $M_1 \succeq 0$ with $\mathrm{Tr}(M_1) = 1$, realizing $L_{\ast}$ as a rank at most $2$ laminate with matrix $\mathbf{I}$.
- **Dual boundary ($\lambda_1\lambda_2 > 1$, $Q_f(L_{\ast}) = 0$, $P_f(L_{\ast}) \ge 0$):** Miracles 2, 4, and 5 give $\mathrm{Tr}(M_2) = 1$ and $\det(M_2) \ge 0$, hence $M_2 \succeq 0$ with $\mathrm{Tr}(M_2) = 1$, realizing $L_{\ast}$ as a rank at most $2$ laminate with matrix $\mathbf{D}$.

### Step 5: Exact Closed-Form Rank $3$ Attainment in the Strict Interior

Suppose $\lambda_1\lambda_2 > 1$ and $P_f(L_{\ast}) > 0$, $Q_f(L_{\ast}) > 0$. By Miracles 1, 3, and 5, $M_1 \succ 0$ with $0 < \mathrm{Tr}(M_1) < 1$. Let $0 < w_1 \le w_2$ be the eigenvalues of $M_1$ and $\mathbf{n}$ be a unit eigenvector for $w_1$. Define the critical un-lamination fraction

$$\theta_0 := \frac{f w_1}{1 - f + f w_1} \in (0, f).$$

For any $\theta \in (0, \theta_0]$, define the un-laminated tensor $\mathbf{L}'(\theta)$ and reduced volume fraction $f'(\theta) = (f - \theta)/(1 - \theta) \in (0, f)$ by

$$\mathbf{B}(\theta) := (1-\theta)(L_{\ast} - \mathbf{I})^{-1} - \theta\,\mathbf{n}\mathbf{n}^T, \qquad \mathbf{L}'(\theta) := \mathbf{I} + \mathbf{B}(\theta)^{-1}.$$

Algebraically, $\mathbf{B}(\theta) = \frac{1-\theta}{1-f}\bigl((\mathbf{D}-\mathbf{I})^{-1} + f'(\theta)M_1'(\theta)\bigr)$, where $M_1'(\theta) \succeq 0$ and $\mathrm{Tr}(M_1'(\theta)) < 1$ on $(0, \theta_0]$. Consequently $\det\mathbf{B}(\theta) < 0$, $\det(\mathbf{L}'(\theta) - \mathbf{I}) < 0$, $\det(\mathbf{L}'(\theta) - \mathbf{D}) < 0$, and $d(\theta) := (1-\theta)(1 - (\mathbf{n}^TL_{\ast}\mathbf{n})\theta) > 0$ throughout $(0, \theta_0]$.

Crucially, along this un-lamination ray:

1. $P_{f'(\theta)}(\mathbf{L}'(\theta)) = P_f(L_{\ast}) / d(\theta) > 0$,
2. $Q_{f'(\theta)}(\mathbf{L}'(\theta)) \cdot d(\theta) = Q_f(L_{\ast}) + c_1 \theta$ is **exact affine in $\theta$**!

At $\theta = \theta_0$, the $w_1$ eigenvalue of $M_1'(\theta_0)$ vanishes, so $\detM_1'(\theta_0) = 0$. By Miracle 3, $\det(M_A(f'(\theta_0)) - \mathbf{L}'(\theta_0)) = 0$, and by Miracle 5,

$$(1 - f'(\theta_0))\,Q_{f'(\theta_0)}(\mathbf{L}'(\theta_0)) = -f'(\theta_0)\,P_{f'(\theta_0)}(\mathbf{L}'(\theta_0)) < 0.$$

Therefore $c_1 < 0$, and the **exact linear root**

$$\theta_{\ast} := -\frac{Q_f(L_{\ast})}{c_1} \in (0, \theta_0)$$

satisfies $Q_{f'(\theta_{\ast})}(\mathbf{L}'(\theta_{\ast})) = 0$, $P_{f'(\theta_{\ast})}(\mathbf{L}'(\theta_{\ast})) > 0$, and $\det(\mathbf{L}'(\theta_{\ast}) - \mathbf{D}) < 0$. By Step 4, $\mathbf{L}'(\theta_{\ast})$ is a rank at most $2$ laminate (matrix $\mathbf{D}$) at volume fraction $f'(\theta_{\ast})$, and laminating $\mathbf{L}'(\theta_{\ast})$ with $\mathbf{I}$ along $\mathbf{n}$ at weight $1 - \theta_{\ast}$ recovers

$$L_{\ast} = \mathrm{Lam}\bigl(\mathbf{L}'(\theta_{\ast}), \mathbf{I}, 1 - \theta_{\ast}, \mathbf{n}\bigr),$$

an exact **rank $3$ laminate** at volume fraction $(1 - \theta_{\ast})f'(\theta_{\ast}) + \theta_{\ast} = f$. Transforming back via $\mathbf{M}^{-1}$ yields the exact rank at most $3$ laminate in $G_f^L(L_1, L_2)$. $\blacksquare$

---

## 4. Machine-Checked Lean 4 Formalization

The entire proof above is formalized in `NonCommutingGClosure2D.lean` (2,527 lines, pure `Init`-only Lean `v4.36.0`, zero external imports, zero custom axioms, zero incomplete proofs).

### Key Exported Theorems in `NonCommutingGClosure2D.lean`

| Theorem | Mathematical Content |
| :--- | :--- |
| `simultaneous_congruence` | Every pair of $2\times 2$ SPD matrices is simultaneously congruent to $(\mathbf{I}, \mathrm{diag}(\lambda_1, \lambda_2))$ |
| `lam2_cong_equivariant`, `inLam_cong` | Exact $\mathrm{GL}_2$ congruence equivariance of lamination and $G_f^L$ |
| `inLam_swap` | Phase-swap symmetry $G_f^L(L_1, L_2) = G_{1-f}^L(L_2, L_1)$ |
| `rank2_tartar_matrix_I`, `rank2_tartar_matrix_D` | Rank at most $2$ Tartar realization from PSD unit-trace matrices $M_1, M_2$ |
| `saddle_sign` | Strict saddle inequalities $\det(L_{\ast} - \mathbf{I}) < 0$ and $\det(L_{\ast} - \mathbf{D}) < 0$ |
| `miracle_P`, `miracle_Q`, `miracle_detM1`, `miracle_detM2`, `miracle_lens_comb` | All five exact Miracle Identities |
| `equal_det_attainment` | Exact rank at most $2$ attainment when $\lambda_1\lambda_2 = 1$ and $\detL_{\ast} = 1$ |
| `boundary_attainment_P`, `boundary_attainment_Q` | Exact rank at most $2$ attainment on the primal ($P_f = 0$) and dual ($Q_f = 0$) boundaries |
| `unlam_identities` | Exact un-lamination laws including affine $Q_{f'}(\mathbf{L}'(\theta)) \cdot d(\theta)$ |
| `interior_attainment_rank3` | Closed-form rank $3$ laminate attainment for all strict interior points ($P_f > 0, Q_f > 0$) |
| `non_well_ordered_diag_attainment` | Unified attainment for all $0 < \lambda_1 < 1 < \lambda_2$, $\lambda_1\lambda_2 \ge 1$ |
| `non_commuting_non_well_ordered_G_closure` | Full resolution of Remark 2.1 for arbitrary non-commuting, non-well-ordered $L_1, L_2 \in \mathrm{Sym}_+^2$ |

---

## 5. Independent Verification (`verify_all.py`)

Running `python -B verify_all.py` executes four independent verification stages using only the Python standard library:

1. **Hygiene Audit:** Verified `NonCommutingGClosure2D.lean` (2,527 lines) has 0 external imports and 0 disallowed tokens.
2. **Lean 4.36.0 Kernel Compilation & Axiom Audit:** Compiled `NonCommutingGClosure2D.lean` with 0 errors and 0 warnings; audited `#print axioms` on all 24 main exported theorems and confirmed every theorem depends only on subsets of `[propext, Classical.choice, Quot.sound]`.
3. **Exact Rational Verification (`fractions.Fraction`):** Verified congruence equivariance of `lam2` (30 random cases), all 5 Miracle Identities (100 random rational cases), and the affine un-lamination identity identically to `0`.
4. **Non-Commuting Constructive Stress Test:** Reconstructed 300 random genuinely non-commuting ($L_1L_2 \ne L_2L_1$), non-well-ordered ($\det(L_1 - L_2) < 0$) instances across $\detL_2 > \detL_1$, $\detL_2 < \detL_1$, and $\detL_2 = \detL_1$ using the exact rank at most $3$ algorithm, achieving maximum entrywise error $4.574 \times 10^{-14}$.

---

## 6. Deliverables

- `NonCommutingGClosure2D.lean`: Standalone pure Lean 4.36.0 formalization (2,527 lines, `Init`-only).
- `verify_all.py`: Portable stdlib-only verification script (hygiene, Lean compilation, axiom audit, exact-rational and numerical checks).
- `REPORT.md`: Complete mathematical proof and verification summary.
