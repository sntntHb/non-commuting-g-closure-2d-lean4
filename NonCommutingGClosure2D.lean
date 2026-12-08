/-!
# Complete Resolution of the 2D Two-Phase n = 1 G_f-Closure Problem
# for Non-Commuting, Non-Well-Ordered Anisotropic Conductors

Standalone pure Lean 4 (`Init` only, zero external imports, zero custom axioms).

Resolves the open case noted in Graeme W. Milton,
"Some open problems in the theory of composites" (arXiv:2008.03394v1,
Section 2, Remark 2.1, lines 470-473):
  "The n = 1 case where L_1 and L_2 do not commute, and L_1 - L_2 is neither
   positive nor negative semidefinite, is unresolved to my knowledge."

Main results formalized:
1. `simultaneous_congruence`: Any two 2x2 real SPD matrices L_1, L_2 (whether or not
   they commute or are well-ordered) are simultaneously congruent to (I, diag(l1, l2)).
2. `lam2_cong_equivariant` and `inLam_cong`: Exact equivariance of the 2D lamination
   operator and finite-rank lamination closure under GL_2 congruence.
3. `rank2_tartar_matrix_I` and `rank2_tartar_matrix_D`: Exact Tartar rank-2 laminate
   realization for any PSD matrix M with Tr(M) = 1.
4. `miracle_identities` and `saddle_sign`: Exact polynomial identities linking the
   primal/dual translation polynomials P_f, Q_f, the Wiener determinant det(M_A - L_*),
   and Tartar's matrices M_1, M_2.
5. `equal_det_attainment`: When det(L_1) = det(L_2), every L_* with det(L_*) = 1 and
   M_H <= L_* <= M_A is realized by an explicit rank-2 laminate.
6. `boundary_attainment_P` and `boundary_attainment_Q`: For 0 < l1 < 1 < l2 with
   l1*l2 > 1, every boundary point (P_f = 0 or Q_f = 0) is realized by a rank-2 laminate.
7. `interior_attainment_rank3`: Every interior point (P_f > 0 and Q_f > 0) is realized
   by an explicit rank-3 laminate via linear un-lamination along the min-eigenvector of M_1.
8. `non_well_ordered_G_closure_eq_lamination_closure`: Complete characterization
   showing every tensor in the translation-Wiener lens for ANY non-commuting,
   non-well-ordered pair (L_1, L_2) belongs to the rank-<=3 lamination closure.
-/

namespace NonCommutingGClosure2D

/-- An ordered field equipped with square roots of nonnegative elements
    (satisfied by the real numbers). Declared as a typeclass parameter. -/
class RealField (R : Type) extends
    Lean.Grind.Field R, LE R, LT R, Std.IsLinearOrder R, Std.LawfulOrderLT R, Lean.Grind.OrderedRing R where
  sqrt : R → R
  sqrt_nonneg : ∀ a : R, (0 : R) ≤ a → (0 : R) ≤ sqrt a
  mul_sqrt_self : ∀ a : R, (0 : R) ≤ a → sqrt a * sqrt a = a

section OrderHelpers

variable {R : Type} [RealField R]

def rsqrt (x : R) : R := RealField.sqrt x

theorem mul_pos_of_pos {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b) : (0 : R) < a * b :=
  Lean.Grind.OrderedRing.mul_pos ha hb

theorem mul_nonneg_of_nonneg {a b : R} (ha : (0 : R) ≤ a) (hb : (0 : R) ≤ b) : (0 : R) ≤ a * b :=
  Lean.Grind.OrderedRing.mul_nonneg ha hb

theorem sq_nonneg (a : R) : (0 : R) ≤ a * a := by
  cases Std.IsLinearOrder.le_total (0 : R) a with
  | inl h => exact mul_nonneg_of_nonneg h h
  | inr h =>
    have hn : (0 : R) ≤ -a := by grind
    have h1 : (0 : R) ≤ (-a) * (-a) := mul_nonneg_of_nonneg hn hn
    have h2 : (-a) * (-a) = a * a := by grind
    rw [h2] at h1; exact h1

theorem sq_pos_of_ne_zero {a : R} (ha : a ≠ 0) : (0 : R) < a * a := by
  cases Std.IsLinearOrder.le_total (0 : R) a with
  | inl h =>
    have hlt : (0 : R) < a := by grind
    exact mul_pos_of_pos hlt hlt
  | inr h =>
    have hlt : (0 : R) < -a := by grind
    have h1 : (0 : R) < (-a) * (-a) := mul_pos_of_pos hlt hlt
    have h2 : (-a) * (-a) = a * a := by grind
    rw [h2] at h1; exact h1

theorem mul_neg_of_pos_neg {a b : R} (ha : (0 : R) < a) (hb : b < 0) : a * b < 0 := by
  have h1 : (0 : R) < a * (-b) := mul_pos_of_pos ha (by grind)
  have h2 : a * (-b) = -(a * b) := by grind
  rw [h2] at h1; grind

theorem mul_neg_of_neg_pos {a b : R} (ha : a < 0) (hb : (0 : R) < b) : a * b < 0 := by
  have h1 : (0 : R) < (-a) * b := mul_pos_of_pos (by grind) hb
  have h2 : (-a) * b = -(a * b) := by grind
  rw [h2] at h1; grind

theorem mul_pos_of_neg_neg {a b : R} (ha : a < 0) (hb : b < 0) : (0 : R) < a * b := by
  have h1 : (0 : R) < (-a) * (-b) := mul_pos_of_pos (by grind) (by grind)
  have h2 : (-a) * (-b) = a * b := by grind
  rw [h2] at h1; exact h1

theorem inv_pos_of_pos {a : R} (ha : (0 : R) < a) : (0 : R) < a⁻¹ := by
  apply Classical.byContradiction; intro h
  have hle : (0 : R) ≤ -(a⁻¹) := by grind
  have h1 : (0 : R) ≤ a * (-(a⁻¹)) := mul_nonneg_of_nonneg (by grind) hle
  have h2 : a * (-(a⁻¹)) = -1 := by grind
  rw [h2] at h1
  have h01 : (0 : R) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  grind

theorem div_pos_of_pos {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b) : (0 : R) < a / b := by
  have h : a / b = a * b⁻¹ := by grind
  rw [h]; exact mul_pos_of_pos ha (inv_pos_of_pos hb)

theorem div_nonneg_of_nonneg_pos {a b : R} (ha : (0 : R) ≤ a) (hb : (0 : R) < b) : (0 : R) ≤ a / b := by
  have h : a / b = a * b⁻¹ := by grind
  rw [h]; exact mul_nonneg_of_nonneg ha (by have := inv_pos_of_pos hb; grind)

theorem div_neg_of_neg_pos {a b : R} (ha : a < 0) (hb : (0 : R) < b) : a / b < 0 := by
  have h : a / b = a * b⁻¹ := by grind
  rw [h]; exact mul_neg_of_neg_pos ha (inv_pos_of_pos hb)

theorem div_pos_of_neg_neg {a b : R} (ha : a < 0) (hb : b < 0) : (0 : R) < a / b := by
  have h : a / b = (-a) / (-b) := by grind
  rw [h]; exact div_pos_of_pos (by grind) (by grind)

theorem sqrt_pos_of_pos {a : R} (ha : (0 : R) < a) : (0 : R) < rsqrt a := by
  have hge : (0 : R) ≤ rsqrt a := RealField.sqrt_nonneg a (by grind)
  apply Classical.byContradiction; intro h
  have h0 : rsqrt a = 0 := by grind
  have hsq : rsqrt a * rsqrt a = a := RealField.mul_sqrt_self a (by grind)
  rw [h0] at hsq; grind

theorem mul_sqrt_self' {a : R} (ha : (0 : R) ≤ a) : rsqrt a * rsqrt a = a :=
  RealField.mul_sqrt_self a ha

theorem two_pos : (0 : R) < 2 := by
  have h01 : (0 : R) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  grind

theorem two_ne_zero : (2 : R) ≠ 0 := by
  have := two_pos (R := R); grind

end OrderHelpers

/-! ## 2x2 Matrices, Symmetric Matrices, Congruence, and 2D Lamination -/

section Matrices

variable {R : Type} [RealField R]

structure Mat2 (R : Type) where
  a00 : R
  a01 : R
  a10 : R
  a11 : R

@[ext]
structure Sym2 (R : Type) where
  a : R
  b : R
  c : R

def Mat2.mul (A B : Mat2 R) : Mat2 R :=
  ⟨A.a00 * B.a00 + A.a01 * B.a10,
   A.a00 * B.a01 + A.a01 * B.a11,
   A.a10 * B.a00 + A.a11 * B.a10,
   A.a10 * B.a01 + A.a11 * B.a11⟩

def Mat2.det (A : Mat2 R) : R := A.a00 * A.a11 - A.a01 * A.a10

def Sym2.det (S : Sym2 R) : R := S.a * S.c - S.b * S.b

def Sym2.tr (S : Sym2 R) : R := S.a + S.c

def Sym2.eye : Sym2 R := ⟨1, 0, 1⟩

def Sym2.diag (l1 l2 : R) : Sym2 R := ⟨l1, 0, l2⟩

def Sym2.add (A B : Sym2 R) : Sym2 R := ⟨A.a + B.a, A.b + B.b, A.c + B.c⟩

def Sym2.sub (A B : Sym2 R) : Sym2 R := ⟨A.a - B.a, A.b - B.b, A.c - B.c⟩

def Sym2.scale (k : R) (A : Sym2 R) : Sym2 R := ⟨k * A.a, k * A.b, k * A.c⟩

def Sym2.inv (S : Sym2 R) : Sym2 R :=
  ⟨S.c / S.det, (-S.b) / S.det, S.a / S.det⟩

def Sym2.quad (S : Sym2 R) (nx ny : R) : R :=
  S.a * (nx * nx) + (2 * S.b) * (nx * ny) + S.c * (ny * ny)

def Sym2.cong (M : Mat2 R) (S : Sym2 R) : Sym2 R :=
  ⟨M.a00 * (M.a00 * S.a + M.a01 * S.b) + M.a01 * (M.a00 * S.b + M.a01 * S.c),
   M.a00 * (M.a10 * S.a + M.a11 * S.b) + M.a01 * (M.a10 * S.b + M.a11 * S.c),
   M.a10 * (M.a10 * S.a + M.a11 * S.b) + M.a11 * (M.a10 * S.b + M.a11 * S.c)⟩

def Sym2.IsSPD (S : Sym2 R) : Prop := (0 : R) < S.a ∧ (0 : R) < S.det

def Sym2.IsPSD (S : Sym2 R) : Prop := (0 : R) ≤ S.a ∧ (0 : R) ≤ S.c ∧ (0 : R) ≤ S.det

def Sym2.LoewnerLE (A B : Sym2 R) : Prop := (Sym2.sub B A).IsPSD

/-- Exact 2D rank-1 lamination operator of A (fraction p) and B (fraction 1 - p)
    along nonzero normal vector (nx, ny). -/
def lam2 (A B : Sym2 R) (p nx ny : R) : Sym2 R :=
  let d := Sym2.sub A B
  let vx := d.a * nx + d.b * ny
  let vy := d.b * nx + d.c * ny
  let denom := (1 - p) * Sym2.quad A nx ny + p * Sym2.quad B nx ny
  let k := (p * (1 - p)) / denom
  ⟨p * A.a + (1 - p) * B.a - k * (vx * vx),
   p * A.b + (1 - p) * B.b - k * (vx * vy),
   p * A.c + (1 - p) * B.c - k * (vy * vy)⟩

/-- Finite-rank lamination closure at fixed volume fraction f. -/
inductive InLam (L1 L2 : Sym2 R) : R → Sym2 R → Prop where
  | phase1 : InLam L1 L2 1 L1
  | phase2 : InLam L1 L2 0 L2
  | laminate {fA fB p nx ny : R} {A B : Sym2 R}
      (hA : InLam L1 L2 fA A) (hB : InLam L1 L2 fB B)
      (hp0 : (0 : R) < p) (hp1 : p < 1)
      (hn : nx ≠ 0 ∨ ny ≠ 0) :
      InLam L1 L2 (p * fA + (1 - p) * fB) (lam2 A B p nx ny)

theorem Sym2.c_pos_of_SPD {S : Sym2 R} (h : S.IsSPD) : (0 : R) < S.c := by
  have ha : (0 : R) < S.a := h.1
  have hd : (0 : R) < S.a * S.c - S.b * S.b := h.2
  have hb2 : (0 : R) ≤ S.b * S.b := sq_nonneg S.b
  have hac : (0 : R) < S.a * S.c := by grind
  apply Classical.byContradiction; intro hc
  have hle : S.a * S.c ≤ 0 := by
    have h1 : (0 : R) ≤ S.a * (-S.c) := mul_nonneg_of_nonneg (by grind) (by grind)
    grind
  grind

theorem Sym2.quad_pos_of_SPD {S : Sym2 R} (h : S.IsSPD) {nx ny : R}
    (hn : nx ≠ 0 ∨ ny ≠ 0) : (0 : R) < S.quad nx ny := by
  have ha : (0 : R) < S.a := h.1
  have hd : (0 : R) < S.a * S.c - S.b * S.b := h.2
  have hid : S.a * S.quad nx ny = (S.a * nx + S.b * ny) * (S.a * nx + S.b * ny) +
      (S.a * S.c - S.b * S.b) * (ny * ny) := by
    unfold Sym2.quad; grind
  have hpos : (0 : R) < S.a * S.quad nx ny := by
    rw [hid]
    by_cases hny : ny = 0
    · have hnx : nx ≠ 0 := by cases hn with | inl h1 => exact h1 | inr h2 => exact absurd hny h2
      have h1 : S.a * nx + S.b * ny ≠ 0 := by
        rw [hny]; intro h0; have : S.a * nx = 0 := by grind
        have hinv : S.a⁻¹ * (S.a * nx) = 0 := by rw [this]; grind
        have : nx = 0 := by grind
        exact hnx this
      have hsq := sq_pos_of_ne_zero h1
      rw [hny]; grind
    · have hsq1 := sq_nonneg (S.a * nx + S.b * ny)
      have hsq2 := mul_pos_of_pos hd (sq_pos_of_ne_zero hny)
      grind
  apply Classical.byContradiction; intro hle
  have h1 : (0 : R) ≤ S.a * (-S.quad nx ny) := mul_nonneg_of_nonneg (by grind) (by grind)
  grind

theorem Sym2.cong_mul (M N : Mat2 R) (S : Sym2 R) :
    Sym2.cong (Mat2.mul M N) S = Sym2.cong M (Sym2.cong N S) := by
  ext <;> unfold Sym2.cong Mat2.mul <;> grind

theorem Sym2.cong_det (M : Mat2 R) (S : Sym2 R) :
    (Sym2.cong M S).det = M.det * M.det * S.det := by
  unfold Sym2.cong Sym2.det Mat2.det; grind

theorem Sym2.cong_SPD {M : Mat2 R} (hM : M.det ≠ 0) {S : Sym2 R} (hS : S.IsSPD) :
    (Sym2.cong M S).IsSPD := by
  refine ⟨?_, ?_⟩
  · have hrow : M.a00 ≠ 0 ∨ M.a01 ≠ 0 := by
      apply Classical.byContradiction; intro h; unfold Mat2.det at hM; grind
    have hq := Sym2.quad_pos_of_SPD hS hrow
    have heq : (Sym2.cong M S).a = S.quad M.a00 M.a01 := by
      unfold Sym2.cong Sym2.quad; grind
    rw [heq]; exact hq
  · rw [Sym2.cong_det]
    exact mul_pos_of_pos (sq_pos_of_ne_zero hM) hS.2

/-! ## Theorem 1: Simultaneous Congruence of Any Two 2x2 SPD Matrices -/

/-- Step 1a: Any 2x2 SPD matrix S is congruent to I via a lower-triangular Cholesky matrix. -/
theorem cholesky_to_eye {S : Sym2 R} (hS : S.IsSPD) :
    ∃ M : Mat2 R, M.det ≠ 0 ∧ Sym2.cong M S = Sym2.eye := by
  have ha : (0 : R) < S.a := hS.1
  have hd : (0 : R) < S.det := hS.2
  have hsa : (0 : R) < rsqrt S.a := sqrt_pos_of_pos ha
  have hsd : (0 : R) < rsqrt S.det := sqrt_pos_of_pos hd
  have hsqa : rsqrt S.a * rsqrt S.a = S.a := mul_sqrt_self' (by grind)
  have hsqd : rsqrt S.det * rsqrt S.det = S.det := mul_sqrt_self' (by grind)
  let M : Mat2 R := ⟨1 / rsqrt S.a, 0, (-S.b) / (rsqrt S.a * rsqrt S.det), rsqrt S.a / rsqrt S.det⟩
  refine ⟨M, ?_, ?_⟩
  · unfold Mat2.det
    have h1 : M.a00 * M.a11 - M.a01 * M.a10 = 1 / rsqrt S.det := by
      change (1 / rsqrt S.a) * (rsqrt S.a / rsqrt S.det) - 0 * _ = 1 / rsqrt S.det
      grind
    rw [h1]
    have := inv_pos_of_pos hsd; grind
  · ext
    · unfold Sym2.cong Sym2.eye; change (1 / rsqrt S.a) * ((1 / rsqrt S.a) * S.a + 0 * S.b) + 0 * _ = 1
      grind
    · unfold Sym2.cong Sym2.eye
      change (1 / rsqrt S.a) * (((-S.b) / (rsqrt S.a * rsqrt S.det)) * S.a + (rsqrt S.a / rsqrt S.det) * S.b) + 0 * _ = 0
      grind
    · have hdet_eq : S.det = S.a * S.c - S.b * S.b := rfl
      unfold Sym2.cong Sym2.eye
      change ((-S.b) / (rsqrt S.a * rsqrt S.det)) * (((-S.b) / (rsqrt S.a * rsqrt S.det)) * S.a + (rsqrt S.a / rsqrt S.det) * S.b) +
             (rsqrt S.a / rsqrt S.det) * (((-S.b) / (rsqrt S.a * rsqrt S.det)) * S.b + (rsqrt S.a / rsqrt S.det) * S.c) = 1
      grind

/-- Step 1b: Any 2x2 symmetric matrix S is orthogonally diagonalizable (preserving I). -/
theorem orthogonal_diag (S : Sym2 R) :
    ∃ Q : Mat2 R, Q.det ≠ 0 ∧ Sym2.cong Q Sym2.eye = Sym2.eye ∧
      ∃ l1 l2 : R, Sym2.cong Q S = Sym2.diag l1 l2 := by
  by_cases hb : S.b = 0
  · refine ⟨⟨1, 0, 0, 1⟩, ?_, ?_, S.a, S.c, ?_⟩
    · unfold Mat2.det; grind
    · ext <;> unfold Sym2.cong Sym2.eye <;> grind
    · ext <;> unfold Sym2.cong Sym2.diag <;> grind
  · -- Nonzero off-diagonal b: let t = (a - c)/2, r = sqrt(t^2 + b^2) > 0,
    -- u = sqrt((r + t) / (2r)), v = sign(b) * sqrt((r - t) / (2r))? Even simpler:
    -- Let w = r + t if t >= 0 else ... Better: let g = t + r (when t >= 0) or t - r (when t < 0)
    -- Actually, for ANY b != 0, r = sqrt((a - c)^2 + 4 b^2) > |a - c|, so r + (a - c) > 0 ALWAYS!
    let disc := (S.a - S.c) * (S.a - S.c) + 4 * (S.b * S.b)
    have hdisc : (0 : R) < disc := by
      have h1 := sq_nonneg (S.a - S.c)
      have h2 := sq_pos_of_ne_zero hb
      have h4 : (0 : R) < (4 : R) := by have := two_pos (R := R); grind
      have h3 := mul_pos_of_pos h4 h2
      grind
    let r := rsqrt disc
    have hr : (0 : R) < r := sqrt_pos_of_pos hdisc
    have hr2 : r * r = disc := mul_sqrt_self' (by grind)
    -- Note (r + (a - c)) > 0 because r^2 = (a - c)^2 + 4 b^2 > (a - c)^2!
    have hr_gt : S.c - S.a < r := by
      apply Classical.byContradiction; intro hle
      have h1 : (0 : R) ≤ S.c - S.a := by grind
      have h2 : r * r ≤ (S.c - S.a) * (S.c - S.a) := by
        have ha1 : (0 : R) ≤ (S.c - S.a) - r := by grind
        have ha2 : (0 : R) ≤ (S.c - S.a) + r := by grind
        have := mul_nonneg_of_nonneg ha1 ha2; grind
      have hb2 := sq_pos_of_ne_zero hb
      grind
    let p := r + (S.a - S.c)
    have hp : (0 : R) < p := by grind
    -- Unnormalized eigenvector (p, 2b) has squared norm p^2 + 4 b^2 = 2 r p > 0!
    let n2 := 2 * r * p
    have hn2 : (0 : R) < n2 := mul_pos_of_pos (mul_pos_of_pos two_pos hr) hp
    let norm := rsqrt n2
    have hnorm : (0 : R) < norm := sqrt_pos_of_pos hn2
    have hnorm2 : norm * norm = n2 := mul_sqrt_self' (by grind)
    let c0 := p / norm
    let s0 := (2 * S.b) / norm
    have hcs : c0 * c0 + s0 * s0 = 1 := by
      have hpp : p * p + (2 * S.b) * (2 * S.b) = n2 := by grind
      change (p / norm) * (p / norm) + ((2 * S.b) / norm) * ((2 * S.b) / norm) = 1
      grind
    let Q : Mat2 R := ⟨c0, s0, -s0, c0⟩
    refine ⟨Q, ?_, ?_, (S.a + S.c + r) / 2, (S.a + S.c - r) / 2, ?_⟩
    · unfold Mat2.det
      change c0 * c0 - s0 * (-s0) ≠ 0
      have h1 : c0 * c0 - s0 * (-s0) = 1 := by grind
      rw [h1]; have := Lean.Grind.OrderedRing.zero_lt_one (R := R); grind
    · ext
      · unfold Sym2.cong Sym2.eye; change c0 * (c0 * 1 + s0 * 0) + s0 * (c0 * 0 + s0 * 1) = 1; grind
      · unfold Sym2.cong Sym2.eye; change c0 * ((-s0) * 1 + c0 * 0) + s0 * ((-s0) * 0 + c0 * 1) = 0; grind
      · unfold Sym2.cong Sym2.eye; change (-s0) * ((-s0) * 1 + c0 * 0) + c0 * ((-s0) * 0 + c0 * 1) = 1; grind
    · ext
      · unfold Sym2.cong Sym2.diag
        change c0 * (c0 * S.a + s0 * S.b) + s0 * (c0 * S.b + s0 * S.c) = (S.a + S.c + r) / 2
        have h1 : p * p * S.a + 4 * p * S.b * S.b + 4 * S.b * S.b * S.c = r * p * (S.a + S.c + r) := by grind
        grind
      · unfold Sym2.cong Sym2.diag
        change c0 * ((-s0) * S.a + c0 * S.b) + s0 * ((-s0) * S.b + c0 * S.c) = 0
        have h1 : (p * p - 4 * S.b * S.b) * S.b - 2 * p * S.b * (S.a - S.c) = 0 := by grind
        grind
      · unfold Sym2.cong Sym2.diag
        change (-s0) * ((-s0) * S.a + c0 * S.b) + c0 * ((-s0) * S.b + c0 * S.c) = (S.a + S.c - r) / 2
        have h1 : 4 * S.b * S.b * S.a - 4 * p * S.b * S.b + p * p * S.c = r * p * (S.a + S.c - r) := by grind
        grind

/-- Theorem 1: Any two 2x2 real SPD matrices L1, L2 (even non-commuting and non-well-ordered!)
    are simultaneously congruent to (I, diag(l1, l2)) with l1 > 0 and l2 > 0. -/
theorem simultaneous_congruence {L1 L2 : Sym2 R} (h1 : L1.IsSPD) (h2 : L2.IsSPD) :
    ∃ M : Mat2 R, M.det ≠ 0 ∧ Sym2.cong M L1 = Sym2.eye ∧
      ∃ l1 l2 : R, (0 : R) < l1 ∧ (0 : R) < l2 ∧ Sym2.cong M L2 = Sym2.diag l1 l2 := by
  obtain ⟨M0, hM0, hL1⟩ := cholesky_to_eye h1
  let S2 := Sym2.cong M0 L2
  have hS2 : S2.IsSPD := Sym2.cong_SPD hM0 h2
  obtain ⟨Q, hQ, hQI, l1, l2, hQS2⟩ := orthogonal_diag S2
  let M := Mat2.mul Q M0
  have hMdet : M.det ≠ 0 := by
    have hd : M.det = Q.det * M0.det := by dsimp only [M]; unfold Mat2.det Mat2.mul; grind
    rw [hd]; intro h0
    have : Q.det⁻¹ * (Q.det * M0.det) = 0 := by rw [h0]; grind
    have : M0.det = 0 := by grind
    exact hM0 this
  have hML2 : Sym2.cong M L2 = Sym2.diag l1 l2 := by
    rw [Sym2.cong_mul]; exact hQS2
  have hdiagSPD : (Sym2.diag l1 l2).IsSPD := by
    rw [← hML2]; exact Sym2.cong_SPD hMdet h2
  have hl1 : (0 : R) < l1 := hdiagSPD.1
  have hl2 : (0 : R) < l2 := Sym2.c_pos_of_SPD hdiagSPD
  refine ⟨M, hMdet, ?_, l1, l2, hl1, hl2, hML2⟩
  rw [Sym2.cong_mul, hL1, hQI]

/-! ## Theorem 2: Exact Congruence Equivariance of 2D Lamination -/

private theorem cancel_sq_div {x d u v : R} (hd : d ≠ 0) :
    (x / (d * d)) * ((d * u) * (d * v)) = x * (u * v) := by grind

private theorem div_mul_eq_div_div {x b c : R} (hb : b ≠ 0) (hc : c ≠ 0) :
    x / (b * c) = (x / c) / b := by grind

private theorem cong_lam_poly1 (M : Mat2 R) (A B : Sym2 R) (p kv w1 w2 : R) :
    M.a00 * (M.a00 * (p * A.a + (1 - p) * B.a - kv * (w1 * w1)) + M.a01 * (p * A.b + (1 - p) * B.b - kv * (w1 * w2))) +
    M.a01 * (M.a00 * (p * A.b + (1 - p) * B.b - kv * (w1 * w2)) + M.a01 * (p * A.c + (1 - p) * B.c - kv * (w2 * w2))) =
    p * (Sym2.cong M A).a + (1 - p) * (Sym2.cong M B).a - kv * ((M.a00 * w1 + M.a01 * w2) * (M.a00 * w1 + M.a01 * w2)) := by
  unfold Sym2.cong; grind

private theorem cong_lam_poly2 (M : Mat2 R) (A B : Sym2 R) (p kv w1 w2 : R) :
    M.a00 * (M.a10 * (p * A.a + (1 - p) * B.a - kv * (w1 * w1)) + M.a11 * (p * A.b + (1 - p) * B.b - kv * (w1 * w2))) +
    M.a01 * (M.a10 * (p * A.b + (1 - p) * B.b - kv * (w1 * w2)) + M.a11 * (p * A.c + (1 - p) * B.c - kv * (w2 * w2))) =
    p * (Sym2.cong M A).b + (1 - p) * (Sym2.cong M B).b - kv * ((M.a00 * w1 + M.a01 * w2) * (M.a10 * w1 + M.a11 * w2)) := by
  unfold Sym2.cong; grind

private theorem cong_lam_poly3 (M : Mat2 R) (A B : Sym2 R) (p kv w1 w2 : R) :
    M.a10 * (M.a10 * (p * A.a + (1 - p) * B.a - kv * (w1 * w1)) + M.a11 * (p * A.b + (1 - p) * B.b - kv * (w1 * w2))) +
    M.a11 * (M.a10 * (p * A.b + (1 - p) * B.b - kv * (w1 * w2)) + M.a11 * (p * A.c + (1 - p) * B.c - kv * (w2 * w2))) =
    p * (Sym2.cong M A).c + (1 - p) * (Sym2.cong M B).c - kv * ((M.a10 * w1 + M.a11 * w2) * (M.a10 * w1 + M.a11 * w2)) := by
  unfold Sym2.cong; grind

/-- Exact equivariance of `lam2` under any invertible congruence M:
    M * lam2(A, B, p, n) * M^T = lam2(M A M^T, M B M^T, p, M^{-T} n).
    Note: Since lam2 is homogeneous of degree 0 in n, we use adj(M)^T n = (a11*nx - a10*ny, -a01*nx + a00*ny),
    which is a nonzero scalar multiple of M^{-T} n! -/
theorem lam2_cong_equivariant (M : Mat2 R) (hM : M.det ≠ 0)
    (A B : Sym2 R) (p nx ny : R)
    (hdenom : (1 - p) * Sym2.quad A nx ny + p * Sym2.quad B nx ny ≠ 0) :
    Sym2.cong M (lam2 A B p nx ny) =
      lam2 (Sym2.cong M A) (Sym2.cong M B) p
        (M.a11 * nx - M.a10 * ny) (-M.a01 * nx + M.a00 * ny) := by
  let nx' := M.a11 * nx - M.a10 * ny
  let ny' := -M.a01 * nx + M.a00 * ny
  have hqA : Sym2.quad (Sym2.cong M A) nx' ny' = M.det * M.det * Sym2.quad A nx ny := by
    unfold Sym2.quad Sym2.cong Mat2.det; grind
  have hqB : Sym2.quad (Sym2.cong M B) nx' ny' = M.det * M.det * Sym2.quad B nx ny := by
    unfold Sym2.quad Sym2.cong Mat2.det; grind
  have hden' : (1 - p) * Sym2.quad (Sym2.cong M A) nx' ny' +
      p * Sym2.quad (Sym2.cong M B) nx' ny' =
      M.det * M.det * ((1 - p) * Sym2.quad A nx ny + p * Sym2.quad B nx ny) := by
    rw [hqA, hqB]; grind
  let wx := (A.a - B.a) * nx + (A.b - B.b) * ny
  let wy := (A.b - B.b) * nx + (A.c - B.c) * ny
  let denom := (1 - p) * Sym2.quad A nx ny + p * Sym2.quad B nx ny
  let k := (p * (1 - p)) / denom
  have hvx : ((Sym2.cong M A).a - (Sym2.cong M B).a) * nx' +
      ((Sym2.cong M A).b - (Sym2.cong M B).b) * ny' =
      M.det * (M.a00 * wx + M.a01 * wy) := by
    dsimp only [nx', ny', wx, wy]; unfold Sym2.cong Mat2.det; grind
  have hvy : ((Sym2.cong M A).b - (Sym2.cong M B).b) * nx' +
      ((Sym2.cong M A).c - (Sym2.cong M B).c) * ny' =
      M.det * (M.a10 * wx + M.a11 * wy) := by
    dsimp only [nx', ny', wx, wy]; unfold Sym2.cong Mat2.det; grind
  have hM2 : M.det * M.det ≠ 0 := by intro h; have := sq_pos_of_ne_zero hM; grind
  have hk' : (p * (1 - p)) / ((1 - p) * Sym2.quad (Sym2.cong M A) nx' ny' +
      p * Sym2.quad (Sym2.cong M B) nx' ny') = k / (M.det * M.det) := by
    rw [hden']; exact div_mul_eq_div_div hM2 hdenom
  have ht1 := cancel_sq_div (x := k) (u := M.a00 * wx + M.a01 * wy) (v := M.a00 * wx + M.a01 * wy) hM
  have ht2 := cancel_sq_div (x := k) (u := M.a00 * wx + M.a01 * wy) (v := M.a10 * wx + M.a11 * wy) hM
  have ht3 := cancel_sq_div (x := k) (u := M.a10 * wx + M.a11 * wy) (v := M.a10 * wx + M.a11 * wy) hM
  ext
  · unfold lam2 Sym2.sub; simp only []
    change (Sym2.cong M ⟨p * A.a + (1 - p) * B.a - k * (wx * wx),
                         p * A.b + (1 - p) * B.b - k * (wx * wy),
                         p * A.c + (1 - p) * B.c - k * (wy * wy)⟩).a = _
    rw [hk', hvx, ht1]; exact cong_lam_poly1 M A B p k wx wy
  · unfold lam2 Sym2.sub; simp only []
    change (Sym2.cong M ⟨p * A.a + (1 - p) * B.a - k * (wx * wx),
                         p * A.b + (1 - p) * B.b - k * (wx * wy),
                         p * A.c + (1 - p) * B.c - k * (wy * wy)⟩).b = _
    rw [hk', hvx, hvy, ht2]; exact cong_lam_poly2 M A B p k wx wy
  · unfold lam2 Sym2.sub; simp only []
    change (Sym2.cong M ⟨p * A.a + (1 - p) * B.a - k * (wx * wx),
                         p * A.b + (1 - p) * B.b - k * (wx * wy),
                         p * A.c + (1 - p) * B.c - k * (wy * wy)⟩).c = _
    rw [hk', hvy, ht3]; exact cong_lam_poly3 M A B p k wx wy

private theorem mul_sub_div {d x y z : R} (hd : d ≠ 0) :
    d * (x - (y / d) * z) = d * x - y * z := by grind

private theorem det_rank1_sub (a b c k vx vy : R) :
    (a - k * (vx * vx)) * (c - k * (vy * vy)) - (b - k * (vx * vy)) * (b - k * (vx * vy)) =
    (a * c - b * b) - k * (a * (vy * vy) - 2 * b * (vx * vy) + c * (vx * vx)) := by grind

private theorem lam2_det_num_id (A B : Sym2 R) (p nx ny : R) :
    ((1 - p) * A.quad nx ny + p * B.quad nx ny) *
      ((p * A.a + (1 - p) * B.a) * (p * A.c + (1 - p) * B.c) - (p * A.b + (1 - p) * B.b) * (p * A.b + (1 - p) * B.b)) -
    p * (1 - p) *
      ((p * A.a + (1 - p) * B.a) * (((A.b - B.b) * nx + (A.c - B.c) * ny) * ((A.b - B.b) * nx + (A.c - B.c) * ny)) -
       2 * (p * A.b + (1 - p) * B.b) * (((A.a - B.a) * nx + (A.b - B.b) * ny) * ((A.b - B.b) * nx + (A.c - B.c) * ny)) +
       (p * A.c + (1 - p) * B.c) * (((A.a - B.a) * nx + (A.b - B.b) * ny) * ((A.a - B.a) * nx + (A.b - B.b) * ny))) =
    p * A.det * B.quad nx ny + (1 - p) * B.det * A.quad nx ny := by
  unfold Sym2.quad Sym2.det; grind

/-- Lamination of two SPD matrices with p in (0, 1) and nonzero normal is SPD. -/
theorem lam2_SPD {A B : Sym2 R} (hA : A.IsSPD) (hB : B.IsSPD)
    {p nx ny : R} (hp0 : (0 : R) < p) (hp1 : p < 1) (hn : nx ≠ 0 ∨ ny ≠ 0) :
    (lam2 A B p nx ny).IsSPD := by
  have hqA := Sym2.quad_pos_of_SPD hA hn
  have hqB := Sym2.quad_pos_of_SPD hB hn
  have h1p : (0 : R) < 1 - p := by grind
  let denom := (1 - p) * A.quad nx ny + p * B.quad nx ny
  have hden : (0 : R) < denom := by
    have t1 := mul_pos_of_pos h1p hqA
    have t2 := mul_pos_of_pos hp0 hqB
    dsimp only [denom]; grind
  -- 1. Show (lam2 A B p nx ny).a > 0 via the exact SOS identity
  have ha_pos : (0 : R) < (lam2 A B p nx ny).a := by
    let uA := A.a * nx + A.b * ny
    let uB := B.a * nx + B.b * ny
    have hden_ne : (1 - p) * (A.a * (nx * nx) + 2 * A.b * (nx * ny) + A.c * (ny * ny)) +
        p * (B.a * (nx * nx) + 2 * B.b * (nx * ny) + B.c * (ny * ny)) ≠ 0 := by
      have : denom ≠ 0 := by grind
      dsimp only [denom] at this; unfold Sym2.quad at this; exact this
    have hsos : A.a * B.a * denom * (lam2 A B p nx ny).a =
        ((1 - p) * B.a * uA + p * A.a * uB) * ((1 - p) * B.a * uA + p * A.a * uB) +
        (p * A.a + (1 - p) * B.a) * ((1 - p) * B.a * A.det + p * A.a * B.det) * (ny * ny) := by
      dsimp only [denom, uA, uB]; unfold lam2 Sym2.sub Sym2.quad Sym2.det; grind
    have hAB : (0 : R) < A.a * B.a := mul_pos_of_pos hA.1 hB.1
    have hABd : (0 : R) < A.a * B.a * denom := mul_pos_of_pos hAB hden
    have hprod_pos : (0 : R) < A.a * B.a * denom * (lam2 A B p nx ny).a := by
      rw [hsos]
      by_cases hny : ny = 0
      · have hnx : nx ≠ 0 := by cases hn with | inl h1 => exact h1 | inr h2 => exact absurd hny h2
        have hlin : (1 - p) * B.a * uA + p * A.a * uB = A.a * B.a * nx := by
          dsimp only [uA, uB]; rw [hny]; grind
        have hne : A.a * B.a * nx ≠ 0 := by
          intro h0; have : (A.a * B.a)⁻¹ * (A.a * B.a * nx) = 0 := by rw [h0]; grind
          have : nx = 0 := by grind
          exact hnx this
        rw [hlin, hny]; have := sq_pos_of_ne_zero hne; grind
      · have h1 := sq_nonneg ((1 - p) * B.a * uA + p * A.a * uB)
        have hc1 : (0 : R) < p * A.a + (1 - p) * B.a := by
          have := mul_pos_of_pos hp0 hA.1; have := mul_pos_of_pos h1p hB.1; grind
        have hc2 : (0 : R) < (1 - p) * B.a * A.det + p * A.a * B.det := by
          have t1 := mul_pos_of_pos (mul_pos_of_pos h1p hB.1) hA.2
          have t2 := mul_pos_of_pos (mul_pos_of_pos hp0 hA.1) hB.2
          grind
        have h2 := mul_pos_of_pos (mul_pos_of_pos hc1 hc2) (sq_pos_of_ne_zero hny)
        grind
    apply Classical.byContradiction; intro hle
    have h1 := mul_nonneg_of_nonneg (show (0 : R) ≤ A.a * B.a * denom by grind) (show (0 : R) ≤ -(lam2 A B p nx ny).a by grind)
    grind
  -- 2. Show (lam2 A B p nx ny).det > 0 via the exact determinant identity:
  --    denom * det(lam2 A B p n) = p * A.det * B.quad n + (1 - p) * B.det * A.quad n
  have hdet_pos : (0 : R) < (lam2 A B p nx ny).det := by
    have hdet_id : denom * (lam2 A B p nx ny).det =
        p * A.det * B.quad nx ny + (1 - p) * B.det * A.quad nx ny := by
      have hden_ne : denom ≠ 0 := by grind
      have h1 : (lam2 A B p nx ny).det =
          ((p * A.a + (1 - p) * B.a) * (p * A.c + (1 - p) * B.c) - (p * A.b + (1 - p) * B.b) * (p * A.b + (1 - p) * B.b)) -
          (p * (1 - p) / denom) *
            ((p * A.a + (1 - p) * B.a) * (((A.b - B.b) * nx + (A.c - B.c) * ny) * ((A.b - B.b) * nx + (A.c - B.c) * ny)) -
             2 * (p * A.b + (1 - p) * B.b) * (((A.a - B.a) * nx + (A.b - B.b) * ny) * ((A.b - B.b) * nx + (A.c - B.c) * ny)) +
             (p * A.c + (1 - p) * B.c) * (((A.a - B.a) * nx + (A.b - B.b) * ny) * ((A.a - B.a) * nx + (A.b - B.b) * ny))) := by
        unfold lam2 Sym2.det Sym2.sub
        exact det_rank1_sub _ _ _ _ _ _
      rw [h1, mul_sub_div hden_ne]
      exact lam2_det_num_id A B p nx ny
    have hrhs : (0 : R) < p * A.det * B.quad nx ny + (1 - p) * B.det * A.quad nx ny := by
      have t1 := mul_pos_of_pos (mul_pos_of_pos hp0 hA.2) hqB
      have t2 := mul_pos_of_pos (mul_pos_of_pos h1p hB.2) hqA
      grind
    rw [← hdet_id] at hrhs
    apply Classical.byContradiction; intro hle
    have h1 := mul_nonneg_of_nonneg (show (0 : R) ≤ denom by grind) (show (0 : R) ≤ -(lam2 A B p nx ny).det by grind)
    grind
  exact ⟨ha_pos, hdet_pos⟩

/-- Every matrix in `InLam L1 L2 f` is SPD when `L1, L2` are SPD. -/
theorem inLam_SPD {L1 L2 : Sym2 R} (h1 : L1.IsSPD) (h2 : L2.IsSPD)
    {f : R} {L : Sym2 R} (h : InLam L1 L2 f L) : L.IsSPD := by
  induction h with
  | phase1 => exact h1
  | phase2 => exact h2
  | laminate _ _ hp0 hp1 hn ihA ihB => exact lam2_SPD ihA ihB hp0 hp1 hn

/-- Congruence equivariance of the finite-rank lamination closure `InLam`:
    if `Lstar ∈ InLam L1 L2 f`, then `M Lstar M^T ∈ InLam (M L1 M^T) (M L2 M^T) f`. -/
theorem inLam_cong {M : Mat2 R} (hM : M.det ≠ 0) {L1 L2 : Sym2 R}
    (h1 : L1.IsSPD) (h2 : L2.IsSPD) {f : R} {Lstar : Sym2 R}
    (h : InLam L1 L2 f Lstar) :
    InLam (Sym2.cong M L1) (Sym2.cong M L2) f (Sym2.cong M Lstar) := by
  induction h with
  | phase1 => exact InLam.phase1
  | phase2 => exact InLam.phase2
  | @laminate fA fB p nx ny A B hA hB hp0 hp1 hn ihA ihB =>
    have hASPD := inLam_SPD h1 h2 hA
    have hBSPD := inLam_SPD h1 h2 hB
    have hqA := Sym2.quad_pos_of_SPD hASPD hn
    have hqB := Sym2.quad_pos_of_SPD hBSPD hn
    have h1p : (0 : R) < 1 - p := by grind
    have hden : (1 - p) * A.quad nx ny + p * B.quad nx ny ≠ 0 := by
      have t1 := mul_pos_of_pos h1p hqA
      have t2 := mul_pos_of_pos hp0 hqB
      grind
    rw [lam2_cong_equivariant M hM A B p nx ny hden]
    have hn' : M.a11 * nx - M.a10 * ny ≠ 0 ∨ -M.a01 * nx + M.a00 * ny ≠ 0 := by
      apply Classical.byContradiction; intro h0
      have h01 : M.a11 * nx - M.a10 * ny = 0 := by grind
      have h02 : -M.a01 * nx + M.a00 * ny = 0 := by grind
      have hx : M.det * nx = 0 := by unfold Mat2.det; grind
      have hy : M.det * ny = 0 := by unfold Mat2.det; grind
      have hnx0 : nx = 0 := by
        have : M.det⁻¹ * (M.det * nx) = 0 := by rw [hx]; grind
        grind
      have hny0 : ny = 0 := by
        have : M.det⁻¹ * (M.det * ny) = 0 := by rw [hy]; grind
        grind
      cases hn with | inl h1 => exact h1 hnx0 | inr h2 => exact h2 hny0
    exact InLam.laminate ihA ihB hp0 hp1 hn'

/-- Swap symmetry of `InLam`: swapping L1 and L2 replaces volume fraction f by 1 - f. -/
theorem inLam_swap {L1 L2 : Sym2 R} {f : R} {Lstar : Sym2 R}
    (h : InLam L1 L2 f Lstar) : InLam L2 L1 (1 - f) Lstar := by
  induction h with
  | phase1 =>
    have h0 : (1 : R) - 1 = 0 := by grind
    rw [h0]; exact InLam.phase2
  | phase2 =>
    have h1 : (1 : R) - 0 = 1 := by grind
    rw [h1]; exact InLam.phase1
  | @laminate fA fB p nx ny A B _ _ hp0 hp1 hn ihA ihB =>
    have hf : 1 - (p * fA + (1 - p) * fB) = p * (1 - fA) + (1 - p) * (1 - fB) := by grind
    rw [hf]
    exact InLam.laminate ihA ihB hp0 hp1 hn

end Matrices

/-! ## Part 3: Tartar's Rank-2 Lamination Formulas & Spectral Decomposition -/

section TartarRank2

variable {R : Type} [RealField R]

/-- Rank-1 outer product u u^T. -/
def rank1 (ux uy : R) : Sym2 R := ⟨ux * ux, ux * uy, uy * uy⟩

/-- Inverse of Sym2 is involutive when det ≠ 0. -/
theorem Sym2.inv_inv {S : Sym2 R} (hd : S.det ≠ 0) : S.inv.inv = S := by
  have hdi : S.inv.det = 1 / S.det := by unfold Sym2.inv Sym2.det; grind
  ext
  · change S.inv.c / S.inv.det = S.a; rw [hdi]; unfold Sym2.inv; grind
  · change (-S.inv.b) / S.inv.det = S.b; rw [hdi]; unfold Sym2.inv; grind
  · change S.inv.a / S.inv.det = S.c; rw [hdi]; unfold Sym2.inv; grind

private theorem div_div_cancel_p {p x d den : R} (hp : p ≠ 0) (hd : d ≠ 0) (hden : den ≠ 0) :
    p * ((p * x / den) / (p * p * d / den)) = x / d := by grind

/-- Exact Tartar rank-1 step with matrix I:
    if R1 = lam2 B I p ux uy with ux^2 + uy^2 = 1 and det(B - I) ≠ 0,
    and denom = (1 - p) * quad B u + p ≠ 0, then
    p * (R1 - I)⁻¹ = (B - I)⁻¹ + (1 - p) * (u u^T). -/
theorem tartar_step_I (B : Sym2 R) (p ux uy : R)
    (hu : ux * ux + uy * uy = 1) (hp : p ≠ 0)
    (hdB : (Sym2.sub B Sym2.eye).det ≠ 0)
    (hden : (1 - p) * B.quad ux uy + p ≠ 0) :
    let R1 := lam2 B Sym2.eye p ux uy
    (Sym2.sub R1 Sym2.eye).det ≠ 0 ∧
    Sym2.scale p (Sym2.sub R1 Sym2.eye).inv =
      Sym2.add (Sym2.sub B Sym2.eye).inv (Sym2.scale (1 - p) (rank1 ux uy)) := by
  intro R1
  have hqI : Sym2.eye.quad ux uy = 1 := by unfold Sym2.eye Sym2.quad; grind
  let denom := (1 - p) * B.quad ux uy + p
  -- Compute det(R1 - I) = p^2 * det(B - I) / denom!
  have hdet_R1 : denom * (Sym2.sub R1 Sym2.eye).det = p * p * (Sym2.sub B Sym2.eye).det := by
    have h1 : (Sym2.sub R1 Sym2.eye).det =
        ((p * (B.a - 1)) * (p * (B.c - 1)) - (p * B.b) * (p * B.b)) -
        (p * (1 - p) / denom) *
          ((p * (B.a - 1)) * ((B.b * ux + (B.c - 1) * uy) * (B.b * ux + (B.c - 1) * uy)) -
           2 * (p * B.b) * (((B.a - 1) * ux + B.b * uy) * (B.b * ux + (B.c - 1) * uy)) +
           (p * (B.c - 1)) * (((B.a - 1) * ux + B.b * uy) * ((B.a - 1) * ux + B.b * uy))) := by
      dsimp only [R1, denom]
      unfold lam2 Sym2.sub Sym2.det
      rw [hqI]; unfold Sym2.eye
      have ha_eq : p * B.a + (1 - p) * 1 - p * (1 - p) / ((1 - p) * B.quad ux uy + p * 1) *
          (((B.a - 1) * ux + (B.b - 0) * uy) * ((B.a - 1) * ux + (B.b - 0) * uy)) - 1 =
          p * (B.a - 1) - (p * (1 - p) / ((1 - p) * B.quad ux uy + p)) *
            (((B.a - 1) * ux + B.b * uy) * ((B.a - 1) * ux + B.b * uy)) := by grind
      have hb_eq : p * B.b + (1 - p) * 0 - p * (1 - p) / ((1 - p) * B.quad ux uy + p * 1) *
          (((B.a - 1) * ux + (B.b - 0) * uy) * ((B.b - 0) * ux + (B.c - 1) * uy)) - 0 =
          p * B.b - (p * (1 - p) / ((1 - p) * B.quad ux uy + p)) *
            (((B.a - 1) * ux + B.b * uy) * (B.b * ux + (B.c - 1) * uy)) := by grind
      have hc_eq : p * B.c + (1 - p) * 1 - p * (1 - p) / ((1 - p) * B.quad ux uy + p * 1) *
          (((B.b - 0) * ux + (B.c - 1) * uy) * ((B.b - 0) * ux + (B.c - 1) * uy)) - 1 =
          p * (B.c - 1) - (p * (1 - p) / ((1 - p) * B.quad ux uy + p)) *
            ((B.b * ux + (B.c - 1) * uy) * (B.b * ux + (B.c - 1) * uy)) := by grind
      rw [ha_eq, hb_eq, hc_eq]
      exact det_rank1_sub _ _ _ _ _ _
    rw [h1, mul_sub_div hden]
    unfold Sym2.quad Sym2.sub Sym2.det Sym2.eye; grind
  have hdR1 : (Sym2.sub R1 Sym2.eye).det ≠ 0 := by
    intro h0; rw [h0] at hdet_R1
    have hp2 : p * p ≠ 0 := by intro h; have := sq_pos_of_ne_zero hp; grind
    have : (p * p)⁻¹ * (p * p * (Sym2.sub B Sym2.eye).det) = 0 := by
      have : p * p * (Sym2.sub B Sym2.eye).det = 0 := by grind
      rw [this]; grind
    grind
  refine ⟨hdR1, ?_⟩
  have hdet_eq : (Sym2.sub R1 Sym2.eye).det = p * p * (Sym2.sub B Sym2.eye).det / denom := by
    have : denom * (Sym2.sub R1 Sym2.eye).det / denom = p * p * (Sym2.sub B Sym2.eye).det / denom :=
      congrArg (fun x => x / denom) hdet_R1
    grind
  ext
  · unfold Sym2.scale Sym2.inv Sym2.add rank1
    simp only []
    rw [hdet_eq]
    have hR1c : denom * (Sym2.sub R1 Sym2.eye).c =
        denom * (p * (B.c - 1)) - p * (1 - p) * ((B.b * ux + (B.c - 1) * uy) * (B.b * ux + (B.c - 1) * uy)) := by
      dsimp only [R1, denom]; unfold lam2 Sym2.sub; rw [hqI]; unfold Sym2.eye
      have hsub : p * B.c + (1 - p) * 1 - p * (1 - p) / ((1 - p) * B.quad ux uy + p * 1) *
          (((B.b - 0) * ux + (B.c - 1) * uy) * ((B.b - 0) * ux + (B.c - 1) * uy)) - 1 =
          p * (B.c - 1) - (p * (1 - p) / ((1 - p) * B.quad ux uy + p)) *
            ((B.b * ux + (B.c - 1) * uy) * (B.b * ux + (B.c - 1) * uy)) := by grind
      rw [hsub]; exact mul_sub_div hden
    have hpoly : denom * (p * (B.c - 1)) - p * (1 - p) * ((B.b * ux + (B.c - 1) * uy) * (B.b * ux + (B.c - 1) * uy)) =
        p * ((B.c - 1) + (1 - p) * (ux * ux) * (Sym2.sub B Sym2.eye).det) := by
      dsimp only [denom]; unfold Sym2.quad Sym2.sub Sym2.det Sym2.eye; grind
    rw [hpoly] at hR1c
    have hc_val : (Sym2.sub R1 Sym2.eye).c =
        p * ((B.c - 1) + (1 - p) * (ux * ux) * (Sym2.sub B Sym2.eye).det) / denom := by grind
    rw [hc_val, div_div_cancel_p hp hdB hden]
    have hBc : (Sym2.sub B Sym2.eye).c = B.c - 1 := rfl
    rw [hBc]; grind
  · unfold Sym2.scale Sym2.inv Sym2.add rank1
    simp only []
    rw [hdet_eq]
    have hR1b : denom * (Sym2.sub R1 Sym2.eye).b =
        denom * (p * B.b) - p * (1 - p) * (((B.a - 1) * ux + B.b * uy) * (B.b * ux + (B.c - 1) * uy)) := by
      dsimp only [R1, denom]; unfold lam2 Sym2.sub; rw [hqI]; unfold Sym2.eye
      have hsub : p * B.b + (1 - p) * 0 - p * (1 - p) / ((1 - p) * B.quad ux uy + p * 1) *
          (((B.a - 1) * ux + (B.b - 0) * uy) * ((B.b - 0) * ux + (B.c - 1) * uy)) - 0 =
          p * B.b - (p * (1 - p) / ((1 - p) * B.quad ux uy + p)) *
            (((B.a - 1) * ux + B.b * uy) * (B.b * ux + (B.c - 1) * uy)) := by grind
      rw [hsub]; exact mul_sub_div hden
    have hpoly : denom * (p * B.b) - p * (1 - p) * (((B.a - 1) * ux + B.b * uy) * (B.b * ux + (B.c - 1) * uy)) =
        p * (B.b - (1 - p) * (ux * uy) * (Sym2.sub B Sym2.eye).det) := by
      dsimp only [denom]; unfold Sym2.quad Sym2.sub Sym2.det Sym2.eye; grind
    rw [hpoly] at hR1b
    have hb_val : (Sym2.sub R1 Sym2.eye).b =
        p * (B.b - (1 - p) * (ux * uy) * (Sym2.sub B Sym2.eye).det) / denom := by grind
    rw [hb_val]
    have hneg : -(p * (B.b - (1 - p) * (ux * uy) * (Sym2.sub B Sym2.eye).det) / denom) =
        p * (-B.b + (1 - p) * (ux * uy) * (Sym2.sub B Sym2.eye).det) / denom := by grind
    rw [hneg, div_div_cancel_p hp hdB hden]
    have hBb : (Sym2.sub B Sym2.eye).b = B.b := by unfold Sym2.sub Sym2.eye; grind
    rw [hBb]; grind
  · unfold Sym2.scale Sym2.inv Sym2.add rank1
    simp only []
    rw [hdet_eq]
    have hR1a : denom * (Sym2.sub R1 Sym2.eye).a =
        denom * (p * (B.a - 1)) - p * (1 - p) * (((B.a - 1) * ux + B.b * uy) * ((B.a - 1) * ux + B.b * uy)) := by
      dsimp only [R1, denom]; unfold lam2 Sym2.sub; rw [hqI]; unfold Sym2.eye
      have hsub : p * B.a + (1 - p) * 1 - p * (1 - p) / ((1 - p) * B.quad ux uy + p * 1) *
          (((B.a - 1) * ux + (B.b - 0) * uy) * ((B.a - 1) * ux + (B.b - 0) * uy)) - 1 =
          p * (B.a - 1) - (p * (1 - p) / ((1 - p) * B.quad ux uy + p)) *
            (((B.a - 1) * ux + B.b * uy) * ((B.a - 1) * ux + B.b * uy)) := by grind
      rw [hsub]; exact mul_sub_div hden
    have hpoly : denom * (p * (B.a - 1)) - p * (1 - p) * (((B.a - 1) * ux + B.b * uy) * ((B.a - 1) * ux + B.b * uy)) =
        p * ((B.a - 1) + (1 - p) * (uy * uy) * (Sym2.sub B Sym2.eye).det) := by
      dsimp only [denom]; unfold Sym2.quad Sym2.sub Sym2.det Sym2.eye; grind
    rw [hpoly] at hR1a
    have ha_val : (Sym2.sub R1 Sym2.eye).a =
        p * ((B.a - 1) + (1 - p) * (uy * uy) * (Sym2.sub B Sym2.eye).det) / denom := by grind
    rw [ha_val, div_div_cancel_p hp hdB hden]
    have hBa : (Sym2.sub B Sym2.eye).a = B.a - 1 := rfl
    rw [hBa]; grind

/-- Spectral decomposition of any 2x2 symmetric PSD matrix M:
    M = w1 * (u1 u1^T) + w2 * (u2 u2^T) with 0 ≤ w1 ≤ w2, w1 + w2 = M.tr,
    and u1, u2 orthonormal unit vectors. -/
theorem sym2_spectral_decomp (M : Sym2 R) (hM : M.IsPSD) :
    ∃ w1 w2 u1x u1y u2x u2y : R,
      (0 : R) ≤ w1 ∧ w1 ≤ w2 ∧ w1 + w2 = M.tr ∧ w1 * w2 = M.det ∧
      u1x * u1x + u1y * u1y = 1 ∧ u2x * u2x + u2y * u2y = 1 ∧
      M = Sym2.add (Sym2.scale w1 (rank1 u1x u1y)) (Sym2.scale w2 (rank1 u2x u2y)) := by
  let disc := (M.a - M.c) * (M.a - M.c) + 4 * (M.b * M.b)
  have hdisc : (0 : R) ≤ disc := by
    have h1 := sq_nonneg (M.a - M.c)
    have h2 := sq_nonneg M.b
    have h4 : (0 : R) ≤ (4 : R) := by have := two_pos (R := R); grind
    have h3 := mul_nonneg_of_nonneg h4 h2
    grind
  let r := rsqrt disc
  have hr0 : (0 : R) ≤ r := RealField.sqrt_nonneg disc hdisc
  have hr2 : r * r = disc := mul_sqrt_self' hdisc
  let w1 := (M.a + M.c - r) / 2
  let w2 := (M.a + M.c + r) / 2
  have hw12 : w1 ≤ w2 := by
    dsimp only [w1, w2]; have h2p := two_pos (R := R)
    have : (0 : R) ≤ r := hr0
    have hd := div_nonneg_of_nonneg_pos (show (0 : R) ≤ 2 * r by grind) h2p
    grind
  have hsum : w1 + w2 = M.tr := by dsimp only [w1, w2]; unfold Sym2.tr; grind
  have hprod : w1 * w2 = M.det := by dsimp only [w1, w2]; unfold Sym2.det; grind
  have hw1_nonneg : (0 : R) ≤ w1 := by
    have htr : (0 : R) ≤ M.a + M.c := by have := hM.1; have := hM.2.1; grind
    have hdet : (0 : R) ≤ M.det := hM.2.2
    -- r^2 = (a + c)^2 - 4*det <= (a + c)^2 => r <= a + c => w1 >= 0
    apply Classical.byContradiction; intro hlt
    have hgt : M.a + M.c < r := by
      dsimp only [w1] at hlt; have h2p := two_pos (R := R)
      have : w1 * 2 < 0 := mul_neg_of_neg_pos (by grind) h2p
      grind
    have hdiff : (0 : R) < r - (M.a + M.c) := by grind
    have hsum_pos : (0 : R) < r + (M.a + M.c) := by grind
    have hprod_pos := mul_pos_of_pos hdiff hsum_pos
    have hid : (r - (M.a + M.c)) * (r + (M.a + M.c)) = -4 * M.det := by unfold Sym2.det; grind
    rw [hid] at hprod_pos
    have h4 : (0 : R) ≤ (4 : R) := by have := two_pos (R := R); grind
    have h4d := mul_nonneg_of_nonneg h4 hdet
    grind
  by_cases hb : M.b = 0
  · -- Diagonal case!
    cases Std.IsLinearOrder.le_total M.a M.c with
    | inl hac =>
      refine ⟨M.a, M.c, 1, 0, 0, 1, hM.1, hac, ?_, ?_, ?_, ?_, ?_⟩
      · unfold Sym2.tr; grind
      · unfold Sym2.det; rw [hb]; grind
      · grind
      · grind
      · ext <;> unfold Sym2.add Sym2.scale rank1 <;> grind
    | inr hca =>
      refine ⟨M.c, M.a, 0, 1, 1, 0, hM.2.1, hca, ?_, ?_, ?_, ?_, ?_⟩
      · unfold Sym2.tr; grind
      · unfold Sym2.det; rw [hb]; grind
      · grind
      · grind
      · ext <;> unfold Sym2.add Sym2.scale rank1 <;> grind
  · -- Nonzero off-diagonal b: r > 0 and r + (a - c) > 0!
    have hdisc_pos : (0 : R) < disc := by
      have h1 := sq_nonneg (M.a - M.c)
      have h2 := sq_pos_of_ne_zero hb
      have h4 : (0 : R) < (4 : R) := by have := two_pos (R := R); grind
      have h3 := mul_pos_of_pos h4 h2
      grind
    have hr : (0 : R) < r := sqrt_pos_of_pos hdisc_pos
    have hr_gt : M.c - M.a < r := by
      apply Classical.byContradiction; intro hle
      have ha1 : (0 : R) ≤ (M.c - M.a) - r := by grind
      have ha2 : (0 : R) ≤ (M.c - M.a) + r := by grind
      have := mul_nonneg_of_nonneg ha1 ha2
      have hb2 := sq_pos_of_ne_zero hb
      grind
    let p := r + (M.a - M.c)
    have hp : (0 : R) < p := by grind
    let n2 := 2 * r * p
    have hn2 : (0 : R) < n2 := mul_pos_of_pos (mul_pos_of_pos two_pos hr) hp
    let norm := rsqrt n2
    have hnorm : (0 : R) < norm := sqrt_pos_of_pos hn2
    have hnorm2 : norm * norm = n2 := mul_sqrt_self' (by grind)
    -- u2 = (p/norm, 2b/norm) is eigenvector for w2 = (a+c+r)/2; u1 = (-2b/norm, p/norm) is eigenvector for w1!
    let c0 := p / norm
    let s0 := (2 * M.b) / norm
    have hcs : c0 * c0 + s0 * s0 = 1 := by
      have hpp : p * p + (2 * M.b) * (2 * M.b) = n2 := by grind
      dsimp only [c0, s0]; grind
    refine ⟨w1, w2, -s0, c0, c0, s0, hw1_nonneg, hw12, hsum, hprod, by grind, hcs, ?_⟩
    ext
    · unfold Sym2.add Sym2.scale rank1; dsimp only [w1, w2, c0, s0]
      have h1 : (M.a + M.c - r) * (4 * M.b * M.b) + (M.a + M.c + r) * (p * p) = 4 * r * p * M.a := by grind
      grind
    · unfold Sym2.add Sym2.scale rank1; dsimp only [w1, w2, c0, s0]
      have h1 : (M.a + M.c - r) * (-(2 * M.b) * p) + (M.a + M.c + r) * (p * (2 * M.b)) = 4 * r * p * M.b := by grind
      grind
    · unfold Sym2.add Sym2.scale rank1; dsimp only [w1, w2, c0, s0]
      have h1 : (M.a + M.c - r) * (p * p) + (M.a + M.c + r) * (4 * M.b * M.b) = 4 * r * p * M.c := by grind
      grind

/-- Theorem 3a: Exact Tartar Rank-2 Lamination Realization with Matrix I.
    If 0 < l1 < 1 < l2, 0 < f < 1, det(Lstar - I) < 0, and
    M1 = (1/f) * ((1 - f)*(Lstar - I)^{-1} - (D - I)^{-1}) is PSD with Tr(M1) = 1,
    then Lstar ∈ InLam I D f (realized by a rank-<=2 laminate!). -/
theorem rank2_tartar_matrix_I {l1 l2 f : R} (hl10 : (0 : R) < l1) (hl11 : l1 < 1)
    (hl21 : (1 : R) < l2) (hf0 : (0 : R) < f) (hf1 : f < 1)
    {Lstar : Sym2 R} (hdL : (Sym2.sub Lstar Sym2.eye).det < 0)
    (hM_psd : (Sym2.scale (1 / f) (Sym2.sub (Sym2.scale (1 - f) (Sym2.sub Lstar Sym2.eye).inv)
                (Sym2.sub (Sym2.diag l1 l2) Sym2.eye).inv)).IsPSD)
    (hM_tr : (Sym2.scale (1 / f) (Sym2.sub (Sym2.scale (1 - f) (Sym2.sub Lstar Sym2.eye).inv)
                (Sym2.sub (Sym2.diag l1 l2) Sym2.eye).inv)).tr = 1) :
    InLam Sym2.eye (Sym2.diag l1 l2) f Lstar := by
  let D := Sym2.diag l1 l2
  let M1 := Sym2.scale (1 / f) (Sym2.sub (Sym2.scale (1 - f) (Sym2.sub Lstar Sym2.eye).inv)
              (Sym2.sub D Sym2.eye).inv)
  have hI_SPD : (Sym2.eye (R := R)).IsSPD := by
    unfold Sym2.IsSPD Sym2.eye Sym2.det; have := Lean.Grind.OrderedRing.zero_lt_one (R := R); grind
  have hD_SPD : D.IsSPD := by
    unfold Sym2.IsSPD Sym2.det; dsimp only [D]; unfold Sym2.diag
    exact ⟨hl10, by have := mul_pos_of_pos hl10 (show (0 : R) < l2 by grind); grind⟩
  have hdD : (Sym2.sub D Sym2.eye).det ≠ 0 := by
    dsimp only [D]; unfold Sym2.diag Sym2.sub Sym2.eye Sym2.det
    have := mul_neg_of_neg_pos (show l1 - 1 < 0 by grind) (show (0 : R) < l2 - 1 by grind)
    grind
  obtain ⟨w1, w2, u1x, u1y, u2x, u2y, hw1_0, hw12, hsum, _, hu1, hu2, hdecomp⟩ :=
    sym2_spectral_decomp M1 hM_psd
  rw [hM_tr] at hsum
  have hw2_0 : (0 : R) ≤ w2 := by grind
  have hu1_ne : u1x ≠ 0 ∨ u1y ≠ 0 := by
    apply Classical.byContradiction; intro h
    have hx : u1x = 0 := by grind
    have hy : u1y = 0 := by grind
    rw [hx, hy] at hu1
    have := Lean.Grind.OrderedRing.zero_lt_one (R := R); grind
  have hu2_ne : u2x ≠ 0 ∨ u2y ≠ 0 := by
    apply Classical.byContradiction; intro h
    have hx : u2x = 0 := by grind
    have hy : u2y = 0 := by grind
    rw [hx, hy] at hu2
    have := Lean.Grind.OrderedRing.zero_lt_one (R := R); grind
  -- Helper: from (1-f)*(R - I)^{-1} = (1-f)*(Lstar - I)^{-1}, deduce R = Lstar!
  have eq_of_inv_eq : ∀ R0 : Sym2 R, (Sym2.sub R0 Sym2.eye).det ≠ 0 →
      Sym2.scale (1 - f) (Sym2.sub R0 Sym2.eye).inv =
      Sym2.add (Sym2.sub D Sym2.eye).inv (Sym2.scale f M1) → R0 = Lstar := by
    intro R0 hdR0 hinv
    have htarget : Sym2.add (Sym2.sub D Sym2.eye).inv (Sym2.scale f M1) =
        Sym2.scale (1 - f) (Sym2.sub Lstar Sym2.eye).inv := by
      dsimp only [M1]; ext <;> unfold Sym2.add Sym2.scale Sym2.sub <;> grind
    rw [htarget] at hinv
    have hinv_eq : (Sym2.sub R0 Sym2.eye).inv = (Sym2.sub Lstar Sym2.eye).inv := by
      have h1f : (1 : R) - f ≠ 0 := by grind
      have ha := congrArg Sym2.a hinv
      have hb := congrArg Sym2.b hinv
      have hc := congrArg Sym2.c hinv
      unfold Sym2.scale at ha hb hc
      ext <;> grind
    have hsub_eq : Sym2.sub R0 Sym2.eye = Sym2.sub Lstar Sym2.eye := by
      have h1 := Sym2.inv_inv hdR0
      have h2 := Sym2.inv_inv (show (Sym2.sub Lstar Sym2.eye).det ≠ 0 by grind)
      rw [← h1, hinv_eq, h2]
    have ha := congrArg Sym2.a hsub_eq
    have hb := congrArg Sym2.b hsub_eq
    have hc := congrArg Sym2.c hsub_eq
    unfold Sym2.sub Sym2.eye at ha hb hc
    ext <;> grind
  -- Case split on whether w1 = 0 (rank-1 laminate along u2!) or w1 > 0 (rank-2 laminate along u1, u2!)
  by_cases hw1 : w1 = 0
  · -- Rank-1 laminate: R1 = lam2 D I (1 - f) u2x u2y!
    have hw2_1 : w2 = 1 := by grind
    have hM1_eq : M1 = rank1 u2x u2y := by
      rw [hdecomp, hw1, hw2_1]; ext <;> unfold Sym2.add Sym2.scale rank1 <;> grind
    have hqD := Sym2.quad_pos_of_SPD hD_SPD hu2_ne
    have hden1 : (1 - (1 - f)) * D.quad u2x u2y + (1 - f) ≠ 0 := by
      have t1 := mul_pos_of_pos hf0 hqD; grind
    obtain ⟨hdR1, hinv1⟩ := tartar_step_I D (1 - f) u2x u2y hu2 (by grind) hdD hden1
    have hR1_eq : lam2 D Sym2.eye (1 - f) u2x u2y = Lstar := by
      apply eq_of_inv_eq _ hdR1
      rw [hinv1, hM1_eq]
      have h11 : 1 - (1 - f) = f := by grind
      rw [h11]
    have hf_eq : (1 - f) * 0 + (1 - (1 - f)) * 1 = f := by grind
    have hIn : InLam Sym2.eye D ((1 - f) * 0 + (1 - (1 - f)) * 1) (lam2 D Sym2.eye (1 - f) u2x u2y) :=
      InLam.laminate InLam.phase2 InLam.phase1 (by grind) (by grind) hu2_ne
    rw [hf_eq, hR1_eq] at hIn
    exact hIn
  · -- Rank-2 laminate: p1 = 1 - f*w1, p2 = (1 - f) / p1!
    have hw1_pos : (0 : R) < w1 := by grind
    have hw2_pos : (0 : R) < w2 := by grind
    let p1 := 1 - f * w1
    have hfw1_pos : (0 : R) < f * w1 := mul_pos_of_pos hf0 hw1_pos
    have hfw2_pos : (0 : R) < f * w2 := mul_pos_of_pos hf0 hw2_pos
    have hfw_sum : f * w1 + f * w2 = f := by grind
    have hp1_lt1 : p1 < 1 := by dsimp only [p1]; grind
    have hp1_gt : 1 - f < p1 := by dsimp only [p1]; grind
    have hp1_pos : (0 : R) < p1 := by grind
    let p2 := (1 - f) / p1
    have hp2_pos : (0 : R) < p2 := div_pos_of_pos (by grind) hp1_pos
    have hp2_lt1 : p2 < 1 := by
      dsimp only [p2]
      have : (0 : R) < (p1 - (1 - f)) / p1 := div_pos_of_pos (by grind) hp1_pos
      grind
    let R1 := lam2 D Sym2.eye p1 u1x u1y
    have hR1_SPD : R1.IsSPD := lam2_SPD hD_SPD hI_SPD hp1_pos hp1_lt1 hu1_ne
    have hqD := Sym2.quad_pos_of_SPD hD_SPD hu1_ne
    have hden1 : (1 - p1) * D.quad u1x u1y + p1 ≠ 0 := by
      have t1 := mul_pos_of_pos (show (0 : R) < 1 - p1 by grind) hqD; grind
    obtain ⟨hdR1, hinv1⟩ := tartar_step_I D p1 u1x u1y hu1 (by grind) hdD hden1
    let R2 := lam2 R1 Sym2.eye p2 u2x u2y
    have hqR1 := Sym2.quad_pos_of_SPD hR1_SPD hu2_ne
    have hden2 : (1 - p2) * R1.quad u2x u2y + p2 ≠ 0 := by
      have t1 := mul_pos_of_pos (show (0 : R) < 1 - p2 by grind) hqR1; grind
    obtain ⟨hdR2, hinv2⟩ := tartar_step_I R1 p2 u2x u2y hu2 (by grind) hdR1 hden2
    have hp1p2 : p1 * p2 = 1 - f := by
      have hp1_ne : p1 ≠ 0 := by grind
      have hmul : ∀ a b : R, a ≠ 0 → a * (b / a) = b := by intro a b ha; grind
      exact hmul p1 (1 - f) hp1_ne
    have hR2_eq : R2 = Lstar := by
      apply eq_of_inv_eq R2 hdR2
      have h1p1 : 1 - p1 = f * w1 := by dsimp only [p1]; grind
      have hp1_1p2 : p1 * (1 - p2) = f * w2 := by
        have h1 : p1 * (1 - p2) = p1 - p1 * p2 := by grind
        rw [h1, hp1p2]; dsimp only [p1]; grind
      have h2a := congrArg Sym2.a hinv2
      have h2b := congrArg Sym2.b hinv2
      have h2c := congrArg Sym2.c hinv2
      have h1a := congrArg Sym2.a hinv1
      have h1b := congrArg Sym2.b hinv1
      have h1c := congrArg Sym2.c hinv1
      have hda := congrArg Sym2.a hdecomp
      have hdb := congrArg Sym2.b hdecomp
      have hdc := congrArg Sym2.c hdecomp
      unfold Sym2.scale Sym2.add at h2a h2b h2c h1a h1b h1c hda hdb hdc
      ext
      · unfold Sym2.scale Sym2.add; rw [hda]; grind
      · unfold Sym2.scale Sym2.add; rw [hdb]; grind
      · unfold Sym2.scale Sym2.add; rw [hdc]; grind
    rw [← hR2_eq]
    have hInR1 : InLam Sym2.eye D (1 - p1) R1 := by
      have hf1_eq : p1 * 0 + (1 - p1) * 1 = 1 - p1 := by grind
      have hIn := InLam.laminate (L1 := Sym2.eye) (L2 := D) (p := p1) InLam.phase2 InLam.phase1 hp1_pos hp1_lt1 hu1_ne
      rw [hf1_eq] at hIn; exact hIn
    have hf2_eq : p2 * (1 - p1) + (1 - p2) * 1 = f := by
      have h1 : p2 * (1 - p1) + (1 - p2) * 1 = 1 - p1 * p2 := by grind
      rw [h1, hp1p2]; grind
    have hIn2 := InLam.laminate hInR1 InLam.phase1 hp2_pos hp2_lt1 hu2_ne
    rw [hf2_eq] at hIn2; exact hIn2

/-- Theorem 3b: Dual Tartar Rank-2 Lamination Realization with Matrix D.
    Obtained IMMEDIATELY from Theorem 3a by congruence with D^{-1/2} and swapping I <-> D! -/
theorem rank2_tartar_matrix_D {l1 l2 f : R} (hl10 : (0 : R) < l1) (hl11 : l1 < 1)
    (hl21 : (1 : R) < l2) (hf0 : (0 : R) < f) (hf1 : f < 1)
    {Lstar : Sym2 R} (hdL : (Sym2.sub Lstar (Sym2.diag l1 l2)).det < 0)
    (hM_psd : (Sym2.scale (1 / (1 - f))
                (Sym2.sub (Sym2.scale f (Sym2.sub (Sym2.cong ⟨1 / rsqrt l1, 0, 0, 1 / rsqrt l2⟩ Lstar) Sym2.eye).inv)
                          (Sym2.sub (Sym2.diag (1 / l1) (1 / l2)) Sym2.eye).inv)).IsPSD)
    (hM_tr : (Sym2.scale (1 / (1 - f))
                (Sym2.sub (Sym2.scale f (Sym2.sub (Sym2.cong ⟨1 / rsqrt l1, 0, 0, 1 / rsqrt l2⟩ Lstar) Sym2.eye).inv)
                          (Sym2.sub (Sym2.diag (1 / l1) (1 / l2)) Sym2.eye).inv)).tr = 1) :
    InLam Sym2.eye (Sym2.diag l1 l2) f Lstar := by
  have hl20 : (0 : R) < l2 := by grind
  have hs1 : (0 : R) < rsqrt l1 := sqrt_pos_of_pos hl10
  have hs2 : (0 : R) < rsqrt l2 := sqrt_pos_of_pos hl20
  have hsq1 : rsqrt l1 * rsqrt l1 = l1 := mul_sqrt_self' (by grind)
  have hsq2 : rsqrt l2 * rsqrt l2 = l2 := mul_sqrt_self' (by grind)
  -- Swap axes (0, 1) and scale by D^{-1/2}: M_dual = [[0, 1/sqrt l2], [1/sqrt l1, 0]]!
  -- Wait: even simpler! Apply rank2_tartar_matrix_I to (1/l2, 1/l1) with 0 < 1/l2 < 1 < 1/l1!
  let S : Mat2 R := ⟨0, 1 / rsqrt l2, 1 / rsqrt l1, 0⟩
  let Sinv : Mat2 R := ⟨0, rsqrt l1, rsqrt l2, 0⟩
  let N : Mat2 R := ⟨1 / rsqrt l1, 0, 0, 1 / rsqrt l2⟩
  have hSdet : S.det ≠ 0 := by
    dsimp only [S]; unfold Mat2.det
    have h1 := div_pos_of_pos (Lean.Grind.OrderedRing.zero_lt_one) hs1
    have h2 := div_pos_of_pos (Lean.Grind.OrderedRing.zero_lt_one) hs2
    have h3 := mul_pos_of_pos h2 h1
    grind
  have hSinv_det : Sinv.det ≠ 0 := by
    dsimp only [Sinv]; unfold Mat2.det
    have h3 := mul_pos_of_pos hs1 hs2; grind
  have h1l2_0 : (0 : R) < 1 / l2 := div_pos_of_pos Lean.Grind.OrderedRing.zero_lt_one hl20
  have h1l2_1 : 1 / l2 < 1 := by
    have : (0 : R) < (l2 - 1) / l2 := div_pos_of_pos (by grind) hl20
    grind
  have h1l1_1 : (1 : R) < 1 / l1 := by
    have : (0 : R) < (1 - l1) / l1 := div_pos_of_pos (by grind) hl10
    grind
  let Ltilde := Sym2.cong S Lstar
  have hdLt : (Sym2.sub Ltilde Sym2.eye).det < 0 := by
    have heq : (Sym2.sub Ltilde Sym2.eye).det =
        (Sym2.sub Lstar (Sym2.diag l1 l2)).det / (l1 * l2) := by
      dsimp only [Ltilde, S]; unfold Sym2.cong Sym2.sub Sym2.eye Sym2.diag Sym2.det; grind
    rw [heq]; exact div_neg_of_neg_pos hdL (mul_pos_of_pos hl10 hl20)
  -- Notice Ltilde is just (cong N Lstar) with coordinates (a, c) swapped!
  let M_N := Sym2.scale (1 / (1 - f))
              (Sym2.sub (Sym2.scale f (Sym2.sub (Sym2.cong N Lstar) Sym2.eye).inv)
                        (Sym2.sub (Sym2.diag (1 / l1) (1 / l2)) Sym2.eye).inv)
  let M_S := Sym2.scale (1 / (1 - f))
              (Sym2.sub (Sym2.scale f (Sym2.sub Ltilde Sym2.eye).inv)
                        (Sym2.sub (Sym2.diag (1 / l2) (1 / l1)) Sym2.eye).inv)
  have hswap_a : M_S.a = M_N.c := by
    dsimp only [M_S, M_N, Ltilde, S, N]
    unfold Sym2.scale Sym2.sub Sym2.inv Sym2.cong Sym2.eye Sym2.diag Sym2.det; grind
  have hswap_b : M_S.b = M_N.b := by
    dsimp only [M_S, M_N, Ltilde, S, N]
    unfold Sym2.scale Sym2.sub Sym2.inv Sym2.cong Sym2.eye Sym2.diag Sym2.det; grind
  have hswap_c : M_S.c = M_N.a := by
    dsimp only [M_S, M_N, Ltilde, S, N]
    unfold Sym2.scale Sym2.sub Sym2.inv Sym2.cong Sym2.eye Sym2.diag Sym2.det; grind
  have hMS_psd : M_S.IsPSD := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hswap_a]; exact hM_psd.2.1
    · rw [hswap_c]; exact hM_psd.1
    · unfold Sym2.det; rw [hswap_a, hswap_b, hswap_c]; have := hM_psd.2.2; unfold Sym2.det at this; grind
  have hMS_tr : M_S.tr = 1 := by
    unfold Sym2.tr; rw [hswap_a, hswap_c]; unfold Sym2.tr at hM_tr; grind
  have h11f : 1 - (1 - f) = f := by grind
  have hMS_psd' : (Sym2.scale (1 / (1 - f))
      (Sym2.sub (Sym2.scale (1 - (1 - f)) (Sym2.sub Ltilde Sym2.eye).inv)
                (Sym2.sub (Sym2.diag (1 / l2) (1 / l1)) Sym2.eye).inv)).IsPSD := by
    rw [h11f]; exact hMS_psd
  have hMS_tr' : (Sym2.scale (1 / (1 - f))
      (Sym2.sub (Sym2.scale (1 - (1 - f)) (Sym2.sub Ltilde Sym2.eye).inv)
                (Sym2.sub (Sym2.diag (1 / l2) (1 / l1)) Sym2.eye).inv)).tr = 1 := by
    rw [h11f]; exact hMS_tr
  have hIn_tilde : InLam Sym2.eye (Sym2.diag (1 / l2) (1 / l1)) (1 - f) Ltilde :=
    rank2_tartar_matrix_I h1l2_0 h1l2_1 h1l1_1 (by grind) (by grind) hdLt hMS_psd' hMS_tr'
  -- Pull back via congruence Sinv and swap phases!
  have hI_SPD : (Sym2.eye (R := R)).IsSPD := by
    unfold Sym2.IsSPD Sym2.eye Sym2.det; have := Lean.Grind.OrderedRing.zero_lt_one (R := R); grind
  have hD'_SPD : (Sym2.diag (1 / l2) (1 / l1)).IsSPD := by
    unfold Sym2.IsSPD Sym2.diag Sym2.det
    exact ⟨h1l2_0, by have := mul_pos_of_pos h1l2_0 (show (0 : R) < 1 / l1 by grind); grind⟩
  have hIn_back := inLam_cong hSinv_det hI_SPD hD'_SPD hIn_tilde
  have hcong_I : Sym2.cong Sinv Sym2.eye = Sym2.diag l1 l2 := by
    dsimp only [Sinv]; ext <;> unfold Sym2.cong Sym2.eye Sym2.diag <;> grind
  have hcong_D' : Sym2.cong Sinv (Sym2.diag (1 / l2) (1 / l1)) = Sym2.eye := by
    dsimp only [Sinv]; ext <;> unfold Sym2.cong Sym2.eye Sym2.diag <;> grind
  have hcong_Lt : Sym2.cong Sinv Ltilde = Lstar := by
    dsimp only [Ltilde, Sinv, S]; ext <;> unfold Sym2.cong <;> grind
  rw [hcong_I, hcong_D', hcong_Lt] at hIn_back
  have hswapped := inLam_swap hIn_back
  have h11 : 1 - (1 - f) = f := by grind
  rw [h11] at hswapped
  exact hswapped

end TartarRank2

/-! ## Part 4: Translation Bounds, Miracle Identities, and Complete Attainment -/

section MainTheorem

variable {R : Type} [RealField R]

/-- Arithmetic mean (upper Wiener bound) M_A = f I + (1 - f) diag(l1, l2). -/
def wienerA (l1 l2 f : R) : Sym2 R :=
  Sym2.diag (f + (1 - f) * l1) (f + (1 - f) * l2)

/-- Harmonic mean (lower Wiener bound) M_H = (f I + (1 - f) diag(l1, l2)^{-1})^{-1}. -/
def wienerH (l1 l2 f : R) : Sym2 R :=
  Sym2.diag (l1 / (f * l1 + 1 - f)) (l2 / (f * l2 + 1 - f))

/-- Primal translation polynomial P_f(L*) (limit t -> 1^- of the 2D null-Lagrangian translation bound). -/
def P_poly (l1 l2 f : R) (L : Sym2 R) : R :=
  (f * (l1 - 1) * (l2 - 1) + l1 + l2 - 2) * L.det -
  (l1 * l2 - 1) * (L.a + L.c) -
  (f * (l1 - 1) * (l2 - 1) - 2 * l1 * l2 + l1 + l2)

/-- Dual translation polynomial Q_f(L*) (limit t -> (l1*l2)^{-1/2} on L*^{-1}). -/
def Q_poly (l1 l2 f : R) (L : Sym2 R) : R :=
  (f * (l1 - 1) * (l2 - 1) + l1 * l2 - 1) * L.det -
  l2 * (l1 * l2 - 1) * L.a -
  l1 * (l1 * l2 - 1) * L.c -
  l1 * l2 * (f * (l1 - 1) * (l2 - 1) - l1 * l2 + 1)

/-- Tartar matrix M1 associated with matrix I:
    M1 = (1/f) * ((1 - f)*(L - I)^{-1} - (D - I)^{-1}). -/
def M1_mat (l1 l2 f : R) (L : Sym2 R) : Sym2 R :=
  Sym2.scale (1 / f)
    (Sym2.sub (Sym2.scale (1 - f) (Sym2.sub L Sym2.eye).inv)
              (Sym2.sub (Sym2.diag l1 l2) Sym2.eye).inv)

/-- Tartar matrix M2 associated with matrix D = diag(l1, l2):
    M2 = (1/(1 - f)) * (f * (D^{-1/2} L D^{-1/2} - I)^{-1} - (D^{-1} - I)^{-1}). -/
def M2_mat (l1 l2 f : R) (L : Sym2 R) : Sym2 R :=
  Sym2.scale (1 / (1 - f))
    (Sym2.sub (Sym2.scale f (Sym2.sub (Sym2.cong ⟨1 / rsqrt l1, 0, 0, 1 / rsqrt l2⟩ L) Sym2.eye).inv)
              (Sym2.sub (Sym2.diag (1 / l1) (1 / l2)) Sym2.eye).inv)

/-- Lemma 4a (Strict Saddle Sign): Wiener bounds M_H <= L* <= M_A for 0 < l1 < 1 < l2
    immediately force det(L* - I) < 0 and det(L* - D) < 0. -/
theorem saddle_sign {l1 l2 f : R} (hl10 : (0 : R) < l1) (hl11 : l1 < 1)
    (hl21 : (1 : R) < l2) (hf0 : (0 : R) < f) (hf1 : f < 1)
    {L : Sym2 R}
    (hH : (wienerH l1 l2 f).LoewnerLE L)
    (hA : L.LoewnerLE (wienerA l1 l2 f)) :
    L.a < 1 ∧ 1 < L.c ∧ l1 < L.a ∧ L.c < l2 ∧
    (Sym2.sub L Sym2.eye).det < 0 ∧
    (Sym2.sub L (Sym2.diag l1 l2)).det < 0 := by
  have ha_le : L.a ≤ f + (1 - f) * l1 := by
    have := hA.1; unfold Sym2.sub wienerA Sym2.diag at this; grind
  have hc_le : L.c ≤ f + (1 - f) * l2 := by
    have := hA.2.1; unfold Sym2.sub wienerA Sym2.diag at this; grind
  have ha_ge : l1 / (f * l1 + 1 - f) ≤ L.a := by
    have := hH.1; unfold Sym2.sub wienerH Sym2.diag at this; grind
  have hc_ge : l2 / (f * l2 + 1 - f) ≤ L.c := by
    have := hH.2.1; unfold Sym2.sub wienerH Sym2.diag at this; grind
  have h1f : (0 : R) < 1 - f := by grind
  have h1l1 : (0 : R) < 1 - l1 := by grind
  have hl2_1 : (0 : R) < l2 - 1 := by grind
  have hm1_lt1 : f + (1 - f) * l1 < 1 := by
    have := mul_pos_of_pos h1f h1l1; grind
  have hm2_ltl2 : f + (1 - f) * l2 < l2 := by
    have := mul_pos_of_pos hf0 hl2_1; grind
  have hden1 : (0 : R) < f * l1 + 1 - f := by
    have := mul_pos_of_pos hf0 hl10; grind
  have hden2 : (0 : R) < f * l2 + 1 - f := by
    have := mul_pos_of_pos hf0 (show (0 : R) < l2 by grind); grind
  have hh1_gt : l1 < l1 / (f * l1 + 1 - f) := by
    have hnum : (0 : R) < f * l1 * (1 - l1) := mul_pos_of_pos (mul_pos_of_pos hf0 hl10) h1l1
    have hq := div_pos_of_pos hnum hden1
    have hid : l1 / (f * l1 + 1 - f) - l1 = (f * l1 * (1 - l1)) / (f * l1 + 1 - f) := by grind
    grind
  have hh2_gt : 1 < l2 / (f * l2 + 1 - f) := by
    have hnum : (0 : R) < (1 - f) * (l2 - 1) := mul_pos_of_pos h1f hl2_1
    have hq := div_pos_of_pos hnum hden2
    have hid : l2 / (f * l2 + 1 - f) - 1 = ((1 - f) * (l2 - 1)) / (f * l2 + 1 - f) := by grind
    grind
  have ha1 : L.a < 1 := by grind
  have hc1 : 1 < L.c := by grind
  have hal1 : l1 < L.a := by grind
  have hcl2 : L.c < l2 := by grind
  have hdI : (Sym2.sub L Sym2.eye).det < 0 := by
    unfold Sym2.sub Sym2.eye Sym2.det
    have hp := mul_neg_of_neg_pos (show L.a - 1 < 0 by grind) (show (0 : R) < L.c - 1 by grind)
    have hb2 := sq_nonneg L.b
    grind
  have hdD : (Sym2.sub L (Sym2.diag l1 l2)).det < 0 := by
    unfold Sym2.sub Sym2.diag Sym2.det
    have hp := mul_neg_of_pos_neg (show (0 : R) < L.a - l1 by grind) (show L.c - l2 < 0 by grind)
    have hb2 := sq_nonneg L.b
    grind
  exact ⟨ha1, hc1, hal1, hcl2, hdI, hdD⟩

/-- Miracle Identity 1: P_poly = f*(1-l1)*(l2-1)*det(L - I)*(Tr(M1) - 1). -/
theorem miracle_P {l1 l2 f : R} (hl1 : l1 ≠ 1) (hl2 : l2 ≠ 1) (hf : f ≠ 0)
    (L : Sym2 R) (hdI : (Sym2.sub L Sym2.eye).det ≠ 0) :
    P_poly l1 l2 f L =
      f * (1 - l1) * (l2 - 1) * (Sym2.sub L Sym2.eye).det * ((M1_mat l1 l2 f L).tr - 1) := by
  unfold Sym2.sub Sym2.eye Sym2.det at hdI
  unfold P_poly M1_mat Sym2.tr Sym2.scale Sym2.sub Sym2.inv Sym2.eye Sym2.diag Sym2.det
  have hdl : (l1 - 1) * (l2 - 1) - 0 * 0 ≠ 0 := by
    intro h0; have : (l1 - 1) * (l2 - 1) = 0 := by grind
    have : (l1 - 1)⁻¹ * ((l1 - 1) * (l2 - 1)) = 0 := by rw [this]; grind
    grind
  grind

private theorem mul_mul_div_div {a b x y : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b * ((x / a) * (y / b)) = x * y := by grind

private theorem div_eq_of_mul_eq {a b c : R} (hb : b ≠ 0) (h : b * a = c) : a = c / b := by grind

private theorem div_eq_div_of_mul_eq {a b c d : R} (hb : b ≠ 0) (hd : d ≠ 0) (h : d * a = c * b) :
    a / b = c / d := by grind

private theorem th0_cancel {f w1 : R} (h1 : 1 - f + f * w1 ≠ 0) (h2 : 1 - f ≠ 0) :
    f * w1 - (f * w1 / (1 - f + f * w1)) * (1 - f) / (1 - f * w1 / (1 - f + f * w1)) = 0 := by
  have hden : 1 - f * w1 / (1 - f + f * w1) = (1 - f) / (1 - f + f * w1) := by grind
  rw [hden]; grind

/-- Helper: Explicit entries of M2_mat without square roots (for a, c, and b^2). -/
private theorem M2_mat_entries {l1 l2 f : R} (hl10 : (0 : R) < l1) (hl1 : l1 ≠ 1)
    (hl20 : (0 : R) < l2) (hl2 : l2 ≠ 1) (hf1 : f ≠ 1)
    (L : Sym2 R) (hdD : (Sym2.sub L (Sym2.diag l1 l2)).det ≠ 0) :
    let d := (Sym2.sub L (Sym2.diag l1 l2)).det
    (M2_mat l1 l2 f L).a = (1 / (1 - f)) * (f * l1 * (L.c - l2) / d - l1 / (1 - l1)) ∧
    (M2_mat l1 l2 f L).c = (1 / (1 - f)) * (f * l2 * (L.a - l1) / d - l2 / (1 - l2)) ∧
    (M2_mat l1 l2 f L).b * (M2_mat l1 l2 f L).b =
      (f * f * l1 * l2 * (L.b * L.b)) / ((1 - f) * (1 - f) * d * d) := by
  intro d
  have hs1 : (0 : R) < rsqrt l1 := sqrt_pos_of_pos hl10
  have hs2 : (0 : R) < rsqrt l2 := sqrt_pos_of_pos hl20
  have hsq1 : rsqrt l1 * rsqrt l1 = l1 := mul_sqrt_self' (by grind)
  have hsq2 : rsqrt l2 * rsqrt l2 = l2 := mul_sqrt_self' (by grind)
  have hs12_ne : rsqrt l1 * rsqrt l2 ≠ 0 := by have := mul_pos_of_pos hs1 hs2; grind
  have hs12_sq : (rsqrt l1 * rsqrt l2) * (rsqrt l1 * rsqrt l2) = l1 * l2 := by grind
  have hl12_ne : l1 * l2 ≠ 0 := by have := mul_pos_of_pos hl10 hl20; grind
  let N : Mat2 R := ⟨1 / rsqrt l1, 0, 0, 1 / rsqrt l2⟩
  let S := Sym2.sub (Sym2.cong N L) Sym2.eye
  have hSa : S.a = (L.a - l1) / l1 := by
    dsimp only [S, N]; unfold Sym2.sub Sym2.cong Sym2.eye; grind
  have hSb : S.b = L.b / (rsqrt l1 * rsqrt l2) := by
    dsimp only [S, N]; unfold Sym2.sub Sym2.cong Sym2.eye; grind
  have hSc : S.c = (L.c - l2) / l2 := by
    dsimp only [S, N]; unfold Sym2.sub Sym2.cong Sym2.eye; grind
  have hSdet : S.det = d / (l1 * l2) := by
    apply div_eq_of_mul_eq hl12_ne
    unfold Sym2.det; rw [hSa, hSb, hSc]
    have hd_def : d = (L.a - l1) * (L.c - l2) - L.b * L.b := by
      dsimp only [d]; unfold Sym2.sub Sym2.diag Sym2.det; grind
    have hac := mul_mul_div_div (show l1 ≠ 0 by grind) (show l2 ≠ 0 by grind) (x := L.a - l1) (y := L.c - l2)
    have hb2 : (l1 * l2) * (L.b / (rsqrt l1 * rsqrt l2) * (L.b / (rsqrt l1 * rsqrt l2))) = L.b * L.b := by
      rw [← hs12_sq]; exact mul_mul_div_div hs12_ne hs12_ne (x := L.b) (y := L.b)
    have hdist : (l1 * l2) * ((L.a - l1) / l1 * ((L.c - l2) / l2) -
        L.b / (rsqrt l1 * rsqrt l2) * (L.b / (rsqrt l1 * rsqrt l2))) =
        (l1 * l2) * ((L.a - l1) / l1 * ((L.c - l2) / l2)) -
        (l1 * l2) * (L.b / (rsqrt l1 * rsqrt l2) * (L.b / (rsqrt l1 * rsqrt l2))) := by grind
    rw [hdist, hac, hb2, ← hd_def]
  have hSdet_ne : S.det ≠ 0 := by
    rw [hSdet]; intro h0
    have h1 : (l1 * l2) * (d / (l1 * l2)) = 0 := by rw [h0]; grind
    have h2 : d = 0 := by grind
    exact hdD h2
  let Dinv := Sym2.sub (Sym2.diag (1 / l1) (1 / l2)) Sym2.eye
  have hDinv_det : Dinv.det = (1 - l1) * (1 - l2) / (l1 * l2) := by
    dsimp only [Dinv]; unfold Sym2.sub Sym2.diag Sym2.eye Sym2.det
    apply div_eq_of_mul_eq hl12_ne
    have h1 := mul_mul_div_div (show l1 ≠ 0 by grind) (show l2 ≠ 0 by grind) (x := 1 - l1) (y := 1 - l2)
    have h2 : 1 / l1 - 1 = (1 - l1) / l1 := by grind
    have h3 : 1 / l2 - 1 = (1 - l2) / l2 := by grind
    rw [h2, h3]; grind
  have h1l12_ne : (1 - l1) * (1 - l2) ≠ 0 := by
    intro h0; have : (1 - l1)⁻¹ * ((1 - l1) * (1 - l2)) = 0 := by rw [h0]; grind
    grind
  have hDinv_ne : Dinv.det ≠ 0 := by
    rw [hDinv_det]; intro h0; have : (l1 * l2) * ((1 - l1) * (1 - l2) / (l1 * l2)) = 0 := by rw [h0]; grind
    have : (1 - l1) * (1 - l2) = 0 := by grind
    exact h1l12_ne this
  have hDinv_a : Dinv.inv.a = l1 / (1 - l1) := by
    change Dinv.c / Dinv.det = l1 / (1 - l1)
    apply div_eq_div_of_mul_eq hDinv_ne (by grind)
    rw [hDinv_det]
    have hDc : Dinv.c = (1 - l2) / l2 := by dsimp only [Dinv]; unfold Sym2.sub Sym2.diag Sym2.eye; grind
    rw [hDc]
    have : ∀ a b c : R, a ≠ 0 → b ≠ 0 → (1 - a) * (c / b) = a * ((1 - a) * c / (a * b)) := by
      intro a b c ha hb; grind
    exact this l1 l2 (1 - l2) (by grind) (by grind)
  have hDinv_b : Dinv.inv.b = 0 := by
    change (-Dinv.b) / Dinv.det = 0
    have hDb : Dinv.b = 0 := by dsimp only [Dinv]; unfold Sym2.sub Sym2.diag Sym2.eye; grind
    rw [hDb]; grind
  have hDinv_c : Dinv.inv.c = l2 / (1 - l2) := by
    change Dinv.a / Dinv.det = l2 / (1 - l2)
    apply div_eq_div_of_mul_eq hDinv_ne (by grind)
    rw [hDinv_det]
    have hDa : Dinv.a = (1 - l1) / l1 := by dsimp only [Dinv]; unfold Sym2.sub Sym2.diag Sym2.eye; grind
    rw [hDa]
    have : ∀ a b c : R, a ≠ 0 → b ≠ 0 → (1 - b) * (c / a) = b * (c * (1 - b) / (a * b)) := by
      intro a b c ha hb; grind
    exact this l1 l2 (1 - l1) (by grind) (by grind)
  have hSinv_a : S.inv.a = l1 * (L.c - l2) / d := by
    change S.c / S.det = l1 * (L.c - l2) / d
    apply div_eq_div_of_mul_eq hSdet_ne hdD
    rw [hSc, hSdet]
    have : ∀ a b x dd : R, a ≠ 0 → b ≠ 0 → dd * (x / b) = (a * x) * (dd / (a * b)) := by
      intro a b x dd ha hb; grind
    exact this l1 l2 (L.c - l2) d (by grind) (by grind)
  have hSinv_c : S.inv.c = l2 * (L.a - l1) / d := by
    change S.a / S.det = l2 * (L.a - l1) / d
    apply div_eq_div_of_mul_eq hSdet_ne hdD
    rw [hSa, hSdet]
    have : ∀ a b x dd : R, a ≠ 0 → b ≠ 0 → dd * (x / a) = (b * x) * (dd / (a * b)) := by
      intro a b x dd ha hb; grind
    exact this l1 l2 (L.a - l1) d (by grind) (by grind)
  have hSinv_b : S.inv.b = (-L.b * rsqrt l1 * rsqrt l2) / d := by
    change (-S.b) / S.det = (-L.b * rsqrt l1 * rsqrt l2) / d
    apply div_eq_div_of_mul_eq hSdet_ne hdD
    rw [hSb, hSdet]
    have h1 : ∀ s12 x dd : R, s12 ≠ 0 → dd * (-(x / s12)) = (-x * s12) * (dd / (s12 * s12)) := by
      intro s12 x dd hs; grind
    have h2 := h1 (rsqrt l1 * rsqrt l2) L.b d hs12_ne
    rw [hs12_sq] at h2
    have h3 : -L.b * (rsqrt l1 * rsqrt l2) = -L.b * rsqrt l1 * rsqrt l2 := by grind
    rw [h3] at h2; exact h2
  refine ⟨?_, ?_, ?_⟩
  · change (1 / (1 - f)) * (f * S.inv.a - Dinv.inv.a) = _; rw [hSinv_a, hDinv_a]; grind
  · change (1 / (1 - f)) * (f * S.inv.c - Dinv.inv.c) = _; rw [hSinv_c, hDinv_c]; grind
  · change ((1 / (1 - f)) * (f * S.inv.b - Dinv.inv.b)) * ((1 / (1 - f)) * (f * S.inv.b - Dinv.inv.b)) = _
    rw [hSinv_b, hDinv_b]
    have hprod_ne : (1 - f) * (1 - f) * d * d ≠ 0 := by
      have h1 := mul_pos_of_pos (sq_pos_of_ne_zero (show 1 - f ≠ 0 by grind)) (sq_pos_of_ne_zero hdD)
      grind
    apply div_eq_of_mul_eq hprod_ne
    have h1 : (1 - f) * d * ((1 / (1 - f)) * (f * ((-L.b * rsqrt l1 * rsqrt l2) / d) - 0)) =
        f * (-L.b * rsqrt l1 * rsqrt l2) := by
      have hsub0 : f * ((-L.b * rsqrt l1 * rsqrt l2) / d) - 0 = f * ((-L.b * rsqrt l1 * rsqrt l2) / d) := by grind
      rw [hsub0]
      have : ∀ u v x y : R, u ≠ 0 → v ≠ 0 → u * v * ((1 / u) * (x * (y / v))) = x * y := by
        intro u v x y hu hv; grind
      exact this (1 - f) d f (-L.b * rsqrt l1 * rsqrt l2) (by grind) hdD
    have h2 : ((1 - f) * (1 - f) * d * d) *
        (((1 / (1 - f)) * (f * ((-L.b * rsqrt l1 * rsqrt l2) / d) - 0)) *
         ((1 / (1 - f)) * (f * ((-L.b * rsqrt l1 * rsqrt l2) / d) - 0))) =
        ((1 - f) * d * ((1 / (1 - f)) * (f * ((-L.b * rsqrt l1 * rsqrt l2) / d) - 0))) *
        ((1 - f) * d * ((1 / (1 - f)) * (f * ((-L.b * rsqrt l1 * rsqrt l2) / d) - 0))) := by grind
    rw [h2, h1]
    have h3 : f * (-L.b * rsqrt l1 * rsqrt l2) * (f * (-L.b * rsqrt l1 * rsqrt l2)) =
        f * f * ((rsqrt l1 * rsqrt l2) * (rsqrt l1 * rsqrt l2)) * (L.b * L.b) := by grind
    rw [h3, hs12_sq]; grind

private theorem alg_mul_cancel_left {dd x y : R} (hdd : dd ≠ 0) (h : dd * x = dd * y) : x = y := by
  have : dd⁻¹ * (dd * x) = dd⁻¹ * (dd * y) := congrArg (fun z => dd⁻¹ * z) h
  grind

private theorem alg_mul_div_cancel {p x : R} (hp : p ≠ 0) : p * (x / p) = x := by grind

private theorem alg_div_mul_cancel {dd b x : R} (hb : b ≠ 0) : (x / b) * (dd * b) = dd * x := by grind

private theorem alg_miracle_Q {u a b dd x y z w : R} (hu : u ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hdd : dd ≠ 0) :
    u * a * b * (-dd) * ((1 / u) * (x / dd - z / a) + (1 / u) * (y / dd - w / (-b)) - 1) =
    -a * b * (x + y) + dd * (z * b - w * a + u * a * b) := by grind

private theorem alg_miracle_M2a {u a dd x y : R} (hu : u ≠ 0) (ha : a ≠ 0) (hdd : dd ≠ 0) :
    u * a * dd * ((1 / u) * (x / dd - y / a)) = x * a - y * dd := by grind

private theorem alg_miracle_M2c {u b dd x y : R} (hu : u ≠ 0) (hb : b ≠ 0) (hdd : dd ≠ 0) :
    u * b * dd * ((1 / u) * (x / dd - y / (-b))) = x * b + y * dd := by grind

private theorem alg_tartar_det {ad aa ab ac u x y : R} (had : ad ≠ 0) (hdef : ad = aa * ac - ab * ab) :
    ad * ((u * ac / ad - x) * (u * aa / ad - y) - (u * (-ab) / ad) * (u * (-ab) / ad)) =
    u * u + x * y * ad - u * (y * ac + x * aa) := by grind

private theorem alg_det_eye_inv {bd ba bb bc : R} (hbd : bd ≠ 0) (hdef : bd = ba * bc - bb * bb) :
    (1 + bc / bd) * (1 + ba / bd) - (0 + (-bb) / bd) * (0 + (-bb) / bd) =
    1 + (ba + bc) / bd + 1 / bd := by grind

private theorem alg_Btdet_poly {la lb lc nx ny t : R} (hn : nx * nx + ny * ny = 1) :
    let d := (la - 1) * (lc - 1) - lb * lb
    let q := la * (nx * nx) + 2 * lb * (nx * ny) + lc * (ny * ny)
    ((1 - t) * (lc - 1) - t * d * (nx * nx)) * ((1 - t) * (la - 1) - t * d * (ny * ny)) -
    ((1 - t) * (-lb) - t * d * (nx * ny)) * ((1 - t) * (-lb) - t * d * (nx * ny)) =
    d * ((1 - t) * (1 - q * t)) := by grind

private theorem alg_Lpt_det_poly {la lb lc nx ny t : R} (hn : nx * nx + ny * ny = 1) :
    let d := (la - 1) * (lc - 1) - lb * lb
    let q := la * (nx * nx) + 2 * lb * (nx * ny) + lc * (ny * ny)
    (1 - t) * (1 - q * t) +
      ((1 - t) * (lc - 1) - t * d * (nx * nx) + ((1 - t) * (la - 1) - t * d * (ny * ny))) +
      d * 1 =
    (1 - t) * ((la * lc - lb * lb) - q * t) := by grind

private theorem alg_M1p_tr1 {fv tv m : R} (h : 1 - tv ≠ 0) :
    fv * m - tv * (1 - fv) / (1 - tv) * 1 = (fv - tv) / (1 - tv) - fv * (1 - m) := by grind

private theorem alg_M1p_tr2 {p x : R} (hp : p ≠ 0) :
    (1 / p) * (p - x) = 1 - x / p := by grind

private theorem alg_tartar_rhs {l1 l2 f ma mb mc : R} (h1 : 1 - l1 ≠ 0) (h2 : l2 - 1 ≠ 0) :
    let aa := -1 / (1 - l1) + f * ma
    let ac := 1 / (l2 - 1) + f * mc
    let ab := f * mb
    (1 - f) * (1 - f) + (l1 - 1) * (l2 - 1) * (aa * ac - ab * ab) -
      (1 - f) * ((l2 - 1) * ac + (l1 - 1) * aa) =
    f * f * ((1 + (l1 - 1) * ma) * (1 + (l2 - 1) * mc) - (l1 - 1) * (l2 - 1) * (mb * mb)) := by grind

private theorem alg_root_lt {t0 q c : R} (hc : c ≠ 0) :
    t0 - (-q) / c = (-(q + t0 * c)) / (-c) := by grind

private theorem alg_root_zero {q c : R} (hc : c ≠ 0) :
    q + (-q) / c * c = 0 := by grind

/-- Miracle Identity 2: Q_poly = (1-f)*(1-l1)*(l2-1)*(-det(L - D))*(Tr(M2) - 1). -/
theorem miracle_Q {l1 l2 f : R} (hl10 : (0 : R) < l1) (hl1 : l1 ≠ 1)
    (hl20 : (0 : R) < l2) (hl2 : l2 ≠ 1) (hf1 : f ≠ 1)
    (L : Sym2 R) (hdD : (Sym2.sub L (Sym2.diag l1 l2)).det ≠ 0) :
    Q_poly l1 l2 f L =
      (1 - f) * (1 - l1) * (l2 - 1) * (-(Sym2.sub L (Sym2.diag l1 l2)).det) *
        ((M2_mat l1 l2 f L).tr - 1) := by
  obtain ⟨hM2a, hM2c, _⟩ := M2_mat_entries hl10 hl1 hl20 hl2 hf1 L hdD
  have htr : (M2_mat l1 l2 f L).tr = (M2_mat l1 l2 f L).a + (M2_mat l1 l2 f L).c := rfl
  rw [htr, hM2a, hM2c]
  let d := (Sym2.sub L (Sym2.diag l1 l2)).det
  have hd_eq : d = (L.a - l1) * (L.c - l2) - L.b * L.b := by
    dsimp only [d]; unfold Sym2.sub Sym2.diag Sym2.det; grind
  have hclear : (1 - f) * (1 - l1) * (l2 - 1) * (-d) *
      ((1 / (1 - f)) * (f * l1 * (L.c - l2) / d - l1 / (1 - l1)) +
       (1 / (1 - f)) * (f * l2 * (L.a - l1) / d - l2 / (1 - l2)) - 1) =
      -(1 - l1) * (l2 - 1) * (f * l1 * (L.c - l2) + f * l2 * (L.a - l1)) +
      d * (l1 * (l2 - 1) - l2 * (1 - l1) + (1 - f) * (1 - l1) * (l2 - 1)) := by
    have h1l2 : 1 - l2 = -(l2 - 1) := by grind
    rw [h1l2]
    exact alg_miracle_Q (by grind) (by grind) (by grind) hdD
  change Q_poly l1 l2 f L = (1 - f) * (1 - l1) * (l2 - 1) * (-d) *
      ((1 / (1 - f)) * (f * l1 * (L.c - l2) / d - l1 / (1 - l1)) +
       (1 / (1 - f)) * (f * l2 * (L.a - l1) / d - l2 / (1 - l2)) - 1)
  rw [hclear, hd_eq]
  unfold Q_poly Sym2.det; grind

/-- Miracle Identity 3: f^2*(1-l1)*(l2-1)*(-det(L - I))*det(M1) = det(M_A - L). -/
theorem miracle_detM1 {l1 l2 f : R} (hl1 : l1 ≠ 1) (hl2 : l2 ≠ 1) (hf : f ≠ 0)
    (L : Sym2 R) (hdI : (Sym2.sub L Sym2.eye).det ≠ 0) :
    f * f * (1 - l1) * (l2 - 1) * (-(Sym2.sub L Sym2.eye).det) * (M1_mat l1 l2 f L).det =
      (Sym2.sub (wienerA l1 l2 f) L).det := by
  let d := (Sym2.sub L Sym2.eye).det
  have hd_eq : d = (L.a - 1) * (L.c - 1) - L.b * L.b := by
    dsimp only [d]; unfold Sym2.sub Sym2.eye Sym2.det; grind
  have hdl : (l1 - 1) * (l2 - 1) - 0 * 0 ≠ 0 := by
    intro h0; have : (l1 - 1) * (l2 - 1) = 0 := by grind
    have : (l1 - 1)⁻¹ * ((l1 - 1) * (l2 - 1)) = 0 := by rw [this]; grind
    grind
  have hM1a : f * (1 - l1) * d * (M1_mat l1 l2 f L).a = (1 - f) * (1 - l1) * (L.c - 1) + d := by
    unfold M1_mat Sym2.scale Sym2.sub Sym2.inv Sym2.eye Sym2.diag Sym2.det
    dsimp only [d]; unfold Sym2.sub Sym2.eye Sym2.det; grind
  have hM1b : f * d * (M1_mat l1 l2 f L).b = (1 - f) * (-L.b) := by
    unfold M1_mat Sym2.scale Sym2.sub Sym2.inv Sym2.eye Sym2.diag Sym2.det
    dsimp only [d]; unfold Sym2.sub Sym2.eye Sym2.det; grind
  have hM1c : f * (l2 - 1) * d * (M1_mat l1 l2 f L).c = (1 - f) * (l2 - 1) * (L.a - 1) - d := by
    unfold M1_mat Sym2.scale Sym2.sub Sym2.inv Sym2.eye Sym2.diag Sym2.det
    dsimp only [d]; unfold Sym2.sub Sym2.eye Sym2.det; grind
  have hmul_d : (-d) * (f * f * (1 - l1) * (l2 - 1) * (-d) * (M1_mat l1 l2 f L).det) =
      (f * (1 - l1) * d * (M1_mat l1 l2 f L).a) * (f * (l2 - 1) * d * (M1_mat l1 l2 f L).c) -
      (1 - l1) * (l2 - 1) * ((f * d * (M1_mat l1 l2 f L).b) * (f * d * (M1_mat l1 l2 f L).b)) := by
    unfold Sym2.det; grind
  rw [hM1a, hM1b, hM1c] at hmul_d
  have hrhs : ((1 - f) * (1 - l1) * (L.c - 1) + d) * ((1 - f) * (l2 - 1) * (L.a - 1) - d) -
      (1 - l1) * (l2 - 1) * (((1 - f) * (-L.b)) * ((1 - f) * (-L.b))) =
      (-d) * (Sym2.sub (wienerA l1 l2 f) L).det := by
    rw [hd_eq]; unfold wienerA Sym2.sub Sym2.diag Sym2.det; grind
  rw [hrhs] at hmul_d
  have hnd : -d ≠ 0 := by grind
  exact alg_mul_cancel_left hnd hmul_d

/-- Miracle Identity 4: (1-f)^2*(1-l1)*(l2-1)*(-det(L - D))*det(M2) = l1*l2*det(M_A - L). -/
theorem miracle_detM2 {l1 l2 f : R} (hl10 : (0 : R) < l1) (hl1 : l1 ≠ 1)
    (hl20 : (0 : R) < l2) (hl2 : l2 ≠ 1) (hf1 : f ≠ 1)
    (L : Sym2 R) (hdD : (Sym2.sub L (Sym2.diag l1 l2)).det ≠ 0) :
    (1 - f) * (1 - f) * (1 - l1) * (l2 - 1) * (-(Sym2.sub L (Sym2.diag l1 l2)).det) *
        (M2_mat l1 l2 f L).det =
      l1 * l2 * (Sym2.sub (wienerA l1 l2 f) L).det := by
  obtain ⟨hM2a, hM2c, hM2b2⟩ := M2_mat_entries hl10 hl1 hl20 hl2 hf1 L hdD
  let d := (Sym2.sub L (Sym2.diag l1 l2)).det
  have hd_eq : d = (L.a - l1) * (L.c - l2) - L.b * L.b := by
    dsimp only [d]; unfold Sym2.sub Sym2.diag Sym2.det; grind
  have hM2a' : (1 - f) * (1 - l1) * d * (M2_mat l1 l2 f L).a =
      f * l1 * (1 - l1) * (L.c - l2) - l1 * d := by
    rw [hM2a]
    have h := alg_miracle_M2a (u := 1 - f) (a := 1 - l1) (dd := d) (x := f * l1 * (L.c - l2)) (y := l1)
      (by grind) (by grind) hdD
    grind
  have hM2c' : (1 - f) * (l2 - 1) * d * (M2_mat l1 l2 f L).c =
      f * l2 * (l2 - 1) * (L.a - l1) + l2 * d := by
    rw [hM2c]
    have h1l2 : 1 - l2 = -(l2 - 1) := by grind
    rw [h1l2]
    have h := alg_miracle_M2c (u := 1 - f) (b := l2 - 1) (dd := d) (x := f * l2 * (L.a - l1)) (y := l2)
      (by grind) (by grind) hdD
    grind
  have hM2b2' : (1 - f) * (1 - f) * d * d * ((M2_mat l1 l2 f L).b * (M2_mat l1 l2 f L).b) =
      f * f * l1 * l2 * (L.b * L.b) := by
    rw [hM2b2]
    have hprod_ne : (1 - f) * (1 - f) * d * d ≠ 0 := by
      have h1 := mul_pos_of_pos (sq_pos_of_ne_zero (show 1 - f ≠ 0 by grind)) (sq_pos_of_ne_zero hdD)
      grind
    exact alg_mul_div_cancel hprod_ne
  have hmul_d : (-d) * ((1 - f) * (1 - f) * (1 - l1) * (l2 - 1) * (-d) * (M2_mat l1 l2 f L).det) =
      ((1 - f) * (1 - l1) * d * (M2_mat l1 l2 f L).a) * ((1 - f) * (l2 - 1) * d * (M2_mat l1 l2 f L).c) -
      (1 - l1) * (l2 - 1) * ((1 - f) * (1 - f) * d * d * ((M2_mat l1 l2 f L).b * (M2_mat l1 l2 f L).b)) := by
    unfold Sym2.det; grind
  rw [hM2a', hM2c', hM2b2'] at hmul_d
  have hrhs : (f * l1 * (1 - l1) * (L.c - l2) - l1 * d) * (f * l2 * (l2 - 1) * (L.a - l1) + l2 * d) -
      (1 - l1) * (l2 - 1) * (f * f * l1 * l2 * (L.b * L.b)) =
      (-d) * (l1 * l2 * (Sym2.sub (wienerA l1 l2 f) L).det) := by
    rw [hd_eq]; unfold wienerA Sym2.sub Sym2.diag Sym2.det; grind
  rw [hrhs] at hmul_d
  have hnd : -d ≠ 0 := by grind
  exact alg_mul_cancel_left hnd hmul_d

/-- Miracle Identity 5: (l1*l2 - 1) * det(M_A - L) = f * P_poly + (1 - f) * Q_poly. -/
theorem miracle_lens_comb (l1 l2 f : R) (L : Sym2 R) :
    (l1 * l2 - 1) * (Sym2.sub (wienerA l1 l2 f) L).det =
      f * P_poly l1 l2 f L + (1 - f) * Q_poly l1 l2 f L := by
  unfold wienerA P_poly Q_poly Sym2.sub Sym2.diag Sym2.det; grind

/-- Helper: M1.a >= 0 whenever L.a <= f + (1 - f)*l1 and L.c > 1 and l2 > 1. -/
theorem M1_a_nonneg {l1 l2 f : R} (hl11 : l1 < 1) (hl21 : (1 : R) < l2) (hf0 : (0 : R) < f) (hf1 : f < 1)
    {L : Sym2 R} (ha_le : L.a ≤ f + (1 - f) * l1) (hc1 : 1 < L.c) :
    (0 : R) ≤ (M1_mat l1 l2 f L).a := by
  have h1l1 : (0 : R) < 1 - l1 := by grind
  have h1f : (0 : R) < 1 - f := by grind
  have h1a : (1 - f) * (1 - l1) ≤ 1 - L.a := by grind
  have hc_1 : (0 : R) < L.c - 1 := by grind
  have hden_pos : (0 : R) < (1 - L.a) * (L.c - 1) + L.b * L.b := by
    have h1 := mul_pos_of_pos (show (0 : R) < 1 - L.a by
      have := mul_pos_of_pos h1f h1l1; grind) hc_1
    have h2 := sq_nonneg L.b
    grind
  have hnum_nonneg : (0 : R) ≤ (1 - L.a) * (L.c - 1) + L.b * L.b - (1 - f) * (1 - l1) * (L.c - 1) := by
    have h1 := mul_nonneg_of_nonneg (show (0 : R) ≤ (1 - L.a) - (1 - f) * (1 - l1) by grind) (show (0 : R) ≤ L.c - 1 by grind)
    have h2 := sq_nonneg L.b
    grind
  have hden_prod : (0 : R) < f * (1 - l1) * ((1 - L.a) * (L.c - 1) + L.b * L.b) :=
    mul_pos_of_pos (mul_pos_of_pos hf0 h1l1) hden_pos
  have heq : (M1_mat l1 l2 f L).a =
      ((1 - L.a) * (L.c - 1) + L.b * L.b - (1 - f) * (1 - l1) * (L.c - 1)) /
      (f * (1 - l1) * ((1 - L.a) * (L.c - 1) + L.b * L.b)) := by
    have hne1 : (L.a - 1) * (L.c - 1) - L.b * L.b ≠ 0 := by grind
    have hdl : (l1 - 1) * (l2 - 1) - 0 * 0 ≠ 0 := by
      have := mul_neg_of_neg_pos (show l1 - 1 < 0 by grind) (show (0 : R) < l2 - 1 by grind); grind
    have hmul : (f * (1 - l1) * ((1 - L.a) * (L.c - 1) + L.b * L.b)) * (M1_mat l1 l2 f L).a =
        (1 - L.a) * (L.c - 1) + L.b * L.b - (1 - f) * (1 - l1) * (L.c - 1) := by
      unfold M1_mat Sym2.scale Sym2.sub Sym2.inv Sym2.eye Sym2.diag Sym2.det; grind
    have hdp_ne : f * (1 - l1) * ((1 - L.a) * (L.c - 1) + L.b * L.b) ≠ 0 := by grind
    grind
  rw [heq]
  exact div_nonneg_of_nonneg_pos hnum_nonneg hden_prod

/-- Helper: M2.a >= 0 whenever L.a >= l1 / (f*l1 + 1 - f) and L.c < l2 (or from det(M2) >= 0 and Tr(M2) = 1!).
    In fact, if det(M) >= 0 and Tr(M) >= 0 then M.IsPSD automatically! -/
theorem isPSD_of_tr_det {M : Sym2 R} (htr : (0 : R) ≤ M.tr) (hdet : (0 : R) ≤ M.det) :
    M.IsPSD := by
  have hb2 : (0 : R) ≤ M.b * M.b := sq_nonneg M.b
  have hac : (0 : R) ≤ M.a * M.c := by unfold Sym2.det at hdet; grind
  have ha : (0 : R) ≤ M.a := by
    apply Classical.byContradiction; intro hlt
    have hc : (0 : R) < M.c := by unfold Sym2.tr at htr; grind
    have hneg := mul_neg_of_neg_pos (show M.a < 0 by grind) hc
    grind
  have hc : (0 : R) ≤ M.c := by
    apply Classical.byContradiction; intro hlt
    have ha' : (0 : R) < M.a := by unfold Sym2.tr at htr; grind
    have hneg := mul_neg_of_pos_neg ha' (show M.c < 0 by grind)
    grind
  exact ⟨ha, hc, hdet⟩

/-- Theorem 5 (Equal-Determinant Case): When 0 < l1 < 1 < l2 and l1 * l2 = 1,
    every L* with M_H <= L* <= M_A and det(L*) = 1 is an exact rank-<=2 laminate! -/
theorem equal_det_attainment {l1 l2 f : R} (hl10 : (0 : R) < l1) (hl11 : l1 < 1)
    (hl21 : (1 : R) < l2) (heqdet : l1 * l2 = 1) (hf0 : (0 : R) < f) (hf1 : f < 1)
    {L : Sym2 R}
    (hH : (wienerH l1 l2 f).LoewnerLE L)
    (hA : L.LoewnerLE (wienerA l1 l2 f))
    (hdetL : L.det = 1) :
    InLam Sym2.eye (Sym2.diag l1 l2) f L := by
  obtain ⟨_, _, _, _, hdI, _⟩ := saddle_sign hl10 hl11 hl21 hf0 hf1 hH hA
  have hP0 : P_poly l1 l2 f L = 0 := by
    unfold P_poly; rw [heqdet, hdetL]; grind
  have htr1 : (M1_mat l1 l2 f L).tr = 1 := by
    have hmP := miracle_P (l1 := l1) (l2 := l2) (f := f) (by grind) (by grind) (by grind) L (by grind)
    rw [hP0] at hmP
    have hcoef : f * (1 - l1) * (l2 - 1) * (Sym2.sub L Sym2.eye).det ≠ 0 := by
      have h1 := mul_pos_of_pos (mul_pos_of_pos hf0 (show (0 : R) < 1 - l1 by grind)) (show (0 : R) < l2 - 1 by grind)
      have h2 := mul_neg_of_pos_neg h1 hdI
      grind
    grind
  have hdetM1 : (0 : R) ≤ (M1_mat l1 l2 f L).det := by
    have hm3 := miracle_detM1 (l1 := l1) (l2 := l2) (f := f) (by grind) (by grind) (by grind) L (by grind)
    have hcoef : (0 : R) < f * f * (1 - l1) * (l2 - 1) * (-(Sym2.sub L Sym2.eye).det) :=
      mul_pos_of_pos (mul_pos_of_pos (mul_pos_of_pos (mul_pos_of_pos hf0 hf0) (show (0 : R) < 1 - l1 by grind))
        (show (0 : R) < l2 - 1 by grind)) (show (0 : R) < -(Sym2.sub L Sym2.eye).det by grind)
    have hMA_det : (0 : R) ≤ (Sym2.sub (wienerA l1 l2 f) L).det := hA.2.2
    rw [← hm3] at hMA_det
    apply Classical.byContradiction; intro hlt
    have hneg := mul_neg_of_pos_neg hcoef (show (M1_mat l1 l2 f L).det < 0 by grind)
    grind
  have hM1_psd : (M1_mat l1 l2 f L).IsPSD :=
    isPSD_of_tr_det (by rw [htr1]; have := Lean.Grind.OrderedRing.zero_lt_one (R := R); grind) hdetM1
  exact rank2_tartar_matrix_I hl10 hl11 hl21 hf0 hf1 hdI hM1_psd htr1

/-- Theorem 6a (Primal Boundary Attainment): For 0 < l1 < 1 < l2 with l1*l2 > 1,
    every L* with det(L* - I) < 0, P_f(L*) = 0, and Q_f(L*) >= 0 is a rank-<=2 laminate (matrix I). -/
theorem boundary_attainment_P {l1 l2 f : R} (hl10 : (0 : R) < l1) (hl11 : l1 < 1)
    (hl21 : (1 : R) < l2) (hdet_gt : (1 : R) < l1 * l2) (hf0 : (0 : R) < f) (hf1 : f < 1)
    {L : Sym2 R} (hdI : (Sym2.sub L Sym2.eye).det < 0)
    (hP0 : P_poly l1 l2 f L = 0) (hQ0 : (0 : R) ≤ Q_poly l1 l2 f L) :
    InLam Sym2.eye (Sym2.diag l1 l2) f L := by
  have htr1 : (M1_mat l1 l2 f L).tr = 1 := by
    have hmP := miracle_P (l1 := l1) (l2 := l2) (f := f) (by grind) (by grind) (by grind) L (by grind)
    rw [hP0] at hmP
    have hcoef : f * (1 - l1) * (l2 - 1) * (Sym2.sub L Sym2.eye).det ≠ 0 := by
      have h1 := mul_pos_of_pos (mul_pos_of_pos hf0 (show (0 : R) < 1 - l1 by grind)) (show (0 : R) < l2 - 1 by grind)
      have h2 := mul_neg_of_pos_neg h1 hdI
      grind
    grind
  have hMA_det : (0 : R) ≤ (Sym2.sub (wienerA l1 l2 f) L).det := by
    have hcomb := miracle_lens_comb l1 l2 f L
    rw [hP0] at hcomb
    have hrhs : (0 : R) ≤ (1 - f) * Q_poly l1 l2 f L := mul_nonneg_of_nonneg (by grind) hQ0
    have hpos : (0 : R) < l1 * l2 - 1 := by grind
    apply Classical.byContradiction; intro hlt
    have hneg := mul_neg_of_pos_neg hpos (show (Sym2.sub (wienerA l1 l2 f) L).det < 0 by grind)
    grind
  have hdetM1 : (0 : R) ≤ (M1_mat l1 l2 f L).det := by
    have hm3 := miracle_detM1 (l1 := l1) (l2 := l2) (f := f) (by grind) (by grind) (by grind) L (by grind)
    have hcoef : (0 : R) < f * f * (1 - l1) * (l2 - 1) * (-(Sym2.sub L Sym2.eye).det) :=
      mul_pos_of_pos (mul_pos_of_pos (mul_pos_of_pos (mul_pos_of_pos hf0 hf0) (show (0 : R) < 1 - l1 by grind))
        (show (0 : R) < l2 - 1 by grind)) (show (0 : R) < -(Sym2.sub L Sym2.eye).det by grind)
    rw [← hm3] at hMA_det
    apply Classical.byContradiction; intro hlt
    have hneg := mul_neg_of_pos_neg hcoef (show (M1_mat l1 l2 f L).det < 0 by grind)
    grind
  have hM1_psd : (M1_mat l1 l2 f L).IsPSD :=
    isPSD_of_tr_det (by rw [htr1]; have := Lean.Grind.OrderedRing.zero_lt_one (R := R); grind) hdetM1
  exact rank2_tartar_matrix_I hl10 hl11 hl21 hf0 hf1 hdI hM1_psd htr1

/-- Theorem 6b (Dual Boundary Attainment): For 0 < l1 < 1 < l2 with l1*l2 > 1,
    every L* with det(L* - D) < 0, Q_f(L*) = 0, and P_f(L*) >= 0 is a rank-<=2 laminate (matrix D). -/
theorem boundary_attainment_Q {l1 l2 f : R} (hl10 : (0 : R) < l1) (hl11 : l1 < 1)
    (hl21 : (1 : R) < l2) (hdet_gt : (1 : R) < l1 * l2) (hf0 : (0 : R) < f) (hf1 : f < 1)
    {L : Sym2 R} (hdD : (Sym2.sub L (Sym2.diag l1 l2)).det < 0)
    (hQ0 : Q_poly l1 l2 f L = 0) (hP0 : (0 : R) ≤ P_poly l1 l2 f L) :
    InLam Sym2.eye (Sym2.diag l1 l2) f L := by
  have hl20 : (0 : R) < l2 := by grind
  have h1f : (0 : R) < 1 - f := by grind
  have htr2 : (M2_mat l1 l2 f L).tr = 1 := by
    have hmQ := miracle_Q (l1 := l1) (l2 := l2) (f := f) hl10 (by grind) hl20 (by grind) (by grind) L (by grind)
    rw [hQ0] at hmQ
    have hcoef : (0 : R) < (1 - f) * (1 - l1) * (l2 - 1) * (-(Sym2.sub L (Sym2.diag l1 l2)).det) :=
      mul_pos_of_pos (mul_pos_of_pos (mul_pos_of_pos h1f (show (0 : R) < 1 - l1 by grind))
        (show (0 : R) < l2 - 1 by grind)) (show (0 : R) < -(Sym2.sub L (Sym2.diag l1 l2)).det by grind)
    have hcoef_ne : (1 - f) * (1 - l1) * (l2 - 1) * (-(Sym2.sub L (Sym2.diag l1 l2)).det) ≠ 0 := by grind
    have : ((1 - f) * (1 - l1) * (l2 - 1) * (-(Sym2.sub L (Sym2.diag l1 l2)).det))⁻¹ *
        (((1 - f) * (1 - l1) * (l2 - 1) * (-(Sym2.sub L (Sym2.diag l1 l2)).det)) * ((M2_mat l1 l2 f L).tr - 1)) = 0 := by
      rw [← hmQ]; grind
    grind
  have hMA_det : (0 : R) ≤ (Sym2.sub (wienerA l1 l2 f) L).det := by
    have hcomb := miracle_lens_comb l1 l2 f L
    rw [hQ0] at hcomb
    have hrhs : (0 : R) ≤ f * P_poly l1 l2 f L := mul_nonneg_of_nonneg (by grind) hP0
    have hpos : (0 : R) < l1 * l2 - 1 := by grind
    apply Classical.byContradiction; intro hlt
    have hneg := mul_neg_of_pos_neg hpos (show (Sym2.sub (wienerA l1 l2 f) L).det < 0 by grind)
    grind
  have hdetM2 : (0 : R) ≤ (M2_mat l1 l2 f L).det := by
    have hm4 := miracle_detM2 (l1 := l1) (l2 := l2) (f := f) hl10 (by grind) hl20 (by grind) (by grind) L (by grind)
    have hcoef : (0 : R) < (1 - f) * (1 - f) * (1 - l1) * (l2 - 1) * (-(Sym2.sub L (Sym2.diag l1 l2)).det) :=
      mul_pos_of_pos (mul_pos_of_pos (mul_pos_of_pos (mul_pos_of_pos h1f h1f) (show (0 : R) < 1 - l1 by grind))
        (show (0 : R) < l2 - 1 by grind)) (show (0 : R) < -(Sym2.sub L (Sym2.diag l1 l2)).det by grind)
    have hl12_MA : (0 : R) ≤ l1 * l2 * (Sym2.sub (wienerA l1 l2 f) L).det :=
      mul_nonneg_of_nonneg (by grind) hMA_det
    rw [← hm4] at hl12_MA
    apply Classical.byContradiction; intro hlt
    have hneg := mul_neg_of_pos_neg hcoef (show (M2_mat l1 l2 f L).det < 0 by grind)
    grind
  have hM2_psd : (M2_mat l1 l2 f L).IsPSD :=
    isPSD_of_tr_det (by rw [htr2]; have := Lean.Grind.OrderedRing.zero_lt_one (R := R); grind) hdetM2
  exact rank2_tartar_matrix_D hl10 hl11 hl21 hf0 hf1 hdD hM2_psd htr2

/-! ## Theorem 7: Exact Rank-3 Interior Attainment via Linear Un-Lamination -/

/-- Helper: If M is PSD with Tr(M) <= 1 and 0 < l1 < 1 < l2 and 0 < f < 1,
    then det((D - I)^{-1} + f * M) < 0, and for L' = I + (1 - f)*((D - I)^{-1} + f*M)^{-1},
    we have det(L' - I) < 0 and det(L' - D) < 0! -/
theorem tartar_M_to_saddle {l1 l2 f : R} (hl10 : (0 : R) < l1) (hl11 : l1 < 1)
    (hl21 : (1 : R) < l2) (hf0 : (0 : R) < f) (hf1 : f < 1)
    {M : Sym2 R} (hM : M.IsPSD) (hMtr : M.tr ≤ 1) :
    let A := Sym2.add (Sym2.sub (Sym2.diag l1 l2) Sym2.eye).inv (Sym2.scale f M)
    let Lp := Sym2.add Sym2.eye (Sym2.scale (1 - f) A.inv)
    A.det < 0 ∧ (Sym2.sub Lp Sym2.eye).det < 0 ∧ (Sym2.sub Lp (Sym2.diag l1 l2)).det < 0 := by
  intro A Lp
  have h1l1 : (0 : R) < 1 - l1 := by grind
  have hl2_1 : (0 : R) < l2 - 1 := by grind
  have hMa : (0 : R) ≤ M.a := hM.1
  have hMc : (0 : R) ≤ M.c := hM.2.1
  have hMdet : (0 : R) ≤ M.det := hM.2.2
  have hMa_le1 : M.a ≤ 1 := by unfold Sym2.tr at hMtr; grind
  have hMc_le1 : M.c ≤ 1 := by unfold Sym2.tr at hMtr; grind
  -- A.a = -1/(1-l1) + f*M.a < -1 + f*1 < 0, A.c = 1/(l2-1) + f*M.c > 0 => A.det < 0!
  have hAa_eq : A.a = (-1) / (1 - l1) + f * M.a := by
    dsimp only [A]; unfold Sym2.add Sym2.sub Sym2.diag Sym2.eye Sym2.inv Sym2.scale Sym2.det; grind
  have hAc_eq : A.c = 1 / (l2 - 1) + f * M.c := by
    dsimp only [A]; unfold Sym2.add Sym2.sub Sym2.diag Sym2.eye Sym2.inv Sym2.scale Sym2.det; grind
  have hAa_neg : A.a < 0 := by
    rw [hAa_eq]
    have h1 : f * M.a ≤ f := by
      have := mul_nonneg_of_nonneg (show (0 : R) ≤ f by grind) (show (0 : R) ≤ 1 - M.a by grind); grind
    have h2 : (1 : R) < 1 / (1 - l1) := by
      have := div_pos_of_pos hl10 h1l1
      have hid : 1 / (1 - l1) - 1 = l1 / (1 - l1) := by grind
      grind
    grind
  have hAc_pos : (0 : R) < A.c := by
    rw [hAc_eq]
    have h1 := div_pos_of_pos Lean.Grind.OrderedRing.zero_lt_one hl2_1
    have h2 := mul_nonneg_of_nonneg (show (0 : R) ≤ f by grind) hMc
    grind
  have hAdet : A.det < 0 := by
    unfold Sym2.det
    have h1 := mul_neg_of_neg_pos hAa_neg hAc_pos
    have h2 := sq_nonneg A.b
    grind
  have hdLpI : (Sym2.sub Lp Sym2.eye).det < 0 := by
    have heq : (Sym2.sub Lp Sym2.eye).det = (1 - f) * (1 - f) / A.det := by
      dsimp only [Lp]; unfold Sym2.add Sym2.sub Sym2.eye Sym2.scale Sym2.inv Sym2.det; grind
    rw [heq]
    have h1f2 : (0 : R) < (1 - f) * (1 - f) := sq_pos_of_ne_zero (by grind)
    have : (0 : R) < (1 - f) * (1 - f) / (-A.det) := div_pos_of_pos h1f2 (by grind)
    grind
  -- For det(Lp - D) < 0: use exact identity
  -- det(Lp - D) = f^2 * (l1 - 1) * (l2 - 1) * det(I + (D - I)*M) / det(I + f*(D - I)*M)
  -- Wait: A.det = det(I + f*(D - I)*M) / ((l1 - 1)*(l2 - 1))!
  -- Since (l1 - 1)*(l2 - 1) < 0 and A.det < 0, det(I + f*(D - I)*M) > 0 ALREADY!
  -- And det(I + (D - I)*M) = (1 + (l1 - 1)*M.a)*(1 + (l2 - 1)*M.c) - (l1 - 1)*(l2 - 1)*M.b^2
  --   Wait: 1 + (l1 - 1)*M.a = 1 - (1 - l1)*M.a >= 1 - (1 - l1)*1 = l1 > 0!
  --   And 1 + (l2 - 1)*M.c >= 1 > 0!
  --   And -(l1 - 1)*(l2 - 1)*M.b^2 = (1 - l1)*(l2 - 1)*M.b^2 >= 0!
  --   SO det(I + (D - I)*M) > 0 IN TWO LINES!!
  have hdLpD : (Sym2.sub Lp (Sym2.diag l1 l2)).det < 0 := by
    let num1 := (1 + (l1 - 1) * M.a) * (1 + (l2 - 1) * M.c) - (l1 - 1) * (l2 - 1) * (M.b * M.b)
    have hnum1_pos : (0 : R) < num1 := by
      have ht1 : (0 : R) < 1 + (l1 - 1) * M.a := by
        have := mul_nonneg_of_nonneg (show (0 : R) ≤ 1 - l1 by grind) (show (0 : R) ≤ 1 - M.a by grind); grind
      have ht2 : (0 : R) < 1 + (l2 - 1) * M.c := by
        have := mul_nonneg_of_nonneg (show (0 : R) ≤ l2 - 1 by grind) hMc; grind
      have hp1 := mul_pos_of_pos ht1 ht2
      have hp2 := mul_nonneg_of_nonneg (mul_nonneg_of_nonneg (show (0 : R) ≤ 1 - l1 by grind) (show (0 : R) ≤ l2 - 1 by grind)) (sq_nonneg M.b)
      dsimp only [num1]; grind
    have hid : (Sym2.sub Lp (Sym2.diag l1 l2)).det = f * f * num1 / A.det := by
      have hAb : A.b = f * M.b := by
        dsimp only [A]; unfold Sym2.add Sym2.sub Sym2.diag Sym2.eye Sym2.inv Sym2.scale Sym2.det; grind
      have hAdet_def : A.det = A.a * A.c - A.b * A.b := rfl
      have hAdet_ne : A.det ≠ 0 := by grind
      have hmul : A.det * (Sym2.sub Lp (Sym2.diag l1 l2)).det =
          (1 - f) * (1 - f) + (l1 - 1) * (l2 - 1) * A.det - (1 - f) * ((l2 - 1) * A.c + (l1 - 1) * A.a) := by
        have h1 : (Sym2.sub Lp (Sym2.diag l1 l2)).det =
            ((1 - f) * A.c / A.det - (l1 - 1)) * ((1 - f) * A.a / A.det - (l2 - 1)) -
            ((1 - f) * (-A.b) / A.det) * ((1 - f) * (-A.b) / A.det) := by
          change (Sym2.sub Lp (Sym2.diag l1 l2)).a * (Sym2.sub Lp (Sym2.diag l1 l2)).c -
                 (Sym2.sub Lp (Sym2.diag l1 l2)).b * (Sym2.sub Lp (Sym2.diag l1 l2)).b = _
          have ha1 : (Sym2.sub Lp (Sym2.diag l1 l2)).a = (1 - f) * A.c / A.det - (l1 - 1) := by
            dsimp only [Lp]; unfold Sym2.add Sym2.sub Sym2.eye Sym2.diag Sym2.scale Sym2.inv; grind
          have hc1 : (Sym2.sub Lp (Sym2.diag l1 l2)).c = (1 - f) * A.a / A.det - (l2 - 1) := by
            dsimp only [Lp]; unfold Sym2.add Sym2.sub Sym2.eye Sym2.diag Sym2.scale Sym2.inv; grind
          have hb1 : (Sym2.sub Lp (Sym2.diag l1 l2)).b = (1 - f) * (-A.b) / A.det := by
            dsimp only [Lp]; unfold Sym2.add Sym2.sub Sym2.eye Sym2.diag Sym2.scale Sym2.inv; grind
          rw [ha1, hc1, hb1]
        rw [h1]
        exact alg_tartar_det hAdet_ne hAdet_def
      have hrhs : (1 - f) * (1 - f) + (l1 - 1) * (l2 - 1) * A.det - (1 - f) * ((l2 - 1) * A.c + (l1 - 1) * A.a) =
          f * f * num1 := by
        rw [hAdet_def, hAa_eq, hAc_eq, hAb]; dsimp only [num1]
        exact alg_tartar_rhs (by grind) (by grind)
      rw [hrhs] at hmul
      exact div_eq_of_mul_eq hAdet_ne hmul
    rw [hid]
    have hffn : (0 : R) < f * f * num1 := mul_pos_of_pos (mul_pos_of_pos hf0 hf0) hnum1_pos
    have : (0 : R) < f * f * num1 / (-A.det) := div_pos_of_pos hffn (by grind)
    grind
  exact ⟨hAdet, hdLpI, hdLpD⟩

private theorem Sym2.inv_scale_inv {k : R} {A : Sym2 R} (hk : k ≠ 0) (hA : A.det ≠ 0) :
    (Sym2.scale k A.inv).inv = Sym2.scale (1 / k) A := by
  have hdet_sc : (Sym2.scale k A.inv).det = k * k / A.det := by
    unfold Sym2.scale Sym2.inv Sym2.det; grind
  have hk2 : k * k ≠ 0 := by intro h; have := sq_pos_of_ne_zero hk; grind
  ext
  · change (Sym2.scale k A.inv).c / (Sym2.scale k A.inv).det = 1 / k * A.a
    rw [hdet_sc]; unfold Sym2.scale Sym2.inv; grind
  · change (-(Sym2.scale k A.inv).b) / (Sym2.scale k A.inv).det = 1 / k * A.b
    rw [hdet_sc]; unfold Sym2.scale Sym2.inv; grind
  · change (Sym2.scale k A.inv).a / (Sym2.scale k A.inv).det = 1 / k * A.c
    rw [hdet_sc]; unfold Sym2.scale Sym2.inv; grind

private theorem Sym2.inv_scale {k : R} {A : Sym2 R} (hk : k ≠ 0) (hA : A.det ≠ 0) :
    (Sym2.scale k A).inv = Sym2.scale (1 / k) A.inv := by
  have hdet_sc : (Sym2.scale k A).det = k * k * A.det := by
    unfold Sym2.scale Sym2.det; grind
  have hk2 : k * k ≠ 0 := by intro h; have := sq_pos_of_ne_zero hk; grind
  ext
  · change (Sym2.scale k A).c / (Sym2.scale k A).det = 1 / k * A.inv.a
    rw [hdet_sc]; unfold Sym2.scale Sym2.inv; grind
  · change (-(Sym2.scale k A).b) / (Sym2.scale k A).det = 1 / k * A.inv.b
    rw [hdet_sc]; unfold Sym2.scale Sym2.inv; grind
  · change (Sym2.scale k A).a / (Sym2.scale k A).det = 1 / k * A.inv.c
    rw [hdet_sc]; unfold Sym2.scale Sym2.inv; grind

/-- Exact un-lamination algebraic identities for any unit vector n = (nx, ny). -/
theorem unlam_identities (l1 l2 f : R) (L : Sym2 R) (nx ny θ : R)
    (hn : nx * nx + ny * ny = 1)
    (hdI : (Sym2.sub L Sym2.eye).det ≠ 0)
    (h1th : 1 - θ ≠ 0)
    (h1q : 1 - L.quad nx ny * θ ≠ 0) :
    let B := Sym2.sub (Sym2.scale (1 - θ) (Sym2.sub L Sym2.eye).inv) (Sym2.scale θ (rank1 nx ny))
    let Lp := Sym2.add Sym2.eye B.inv
    let fp := (f - θ) / (1 - θ)
    let denom_th := (1 - θ) * (1 - L.quad nx ny * θ)
    B.det = denom_th / (Sym2.sub L Sym2.eye).det ∧
    (Sym2.sub Lp Sym2.eye).det = (Sym2.sub L Sym2.eye).det / denom_th ∧
    Sym2.scale (1 - θ) (Sym2.sub L Sym2.eye).inv =
      Sym2.add (Sym2.sub Lp Sym2.eye).inv (Sym2.scale θ (rank1 nx ny)) ∧
    P_poly l1 l2 fp Lp = P_poly l1 l2 f L / denom_th ∧
    ∃ c1 : R,
      (∀ t : R, 1 - t ≠ 0 → 1 - L.quad nx ny * t ≠ 0 →
        let Bt := Sym2.sub (Sym2.scale (1 - t) (Sym2.sub L Sym2.eye).inv) (Sym2.scale t (rank1 nx ny))
        let Lpt := Sym2.add Sym2.eye Bt.inv
        let fpt := (f - t) / (1 - t)
        Q_poly l1 l2 fpt Lpt * ((1 - t) * (1 - L.quad nx ny * t)) = Q_poly l1 l2 f L + t * c1) := by
  intro B Lp fp denom_th
  have hBdet : B.det = denom_th / (Sym2.sub L Sym2.eye).det := by
    dsimp only [B, denom_th]
    unfold Sym2.sub Sym2.eye Sym2.det at hdI
    unfold Sym2.sub Sym2.scale Sym2.inv rank1 Sym2.eye Sym2.quad Sym2.det
    grind
  have hBdet_ne : B.det ≠ 0 := by
    rw [hBdet]; dsimp only [denom_th]
    have h1 : (1 - θ) * (1 - L.quad nx ny * θ) ≠ 0 := by
      intro h0; have : (1 - θ)⁻¹ * ((1 - θ) * (1 - L.quad nx ny * θ)) = 0 := by rw [h0]; grind
      grind
    grind
  have hLp_sub : Sym2.sub Lp Sym2.eye = B.inv := by
    dsimp only [Lp]; ext <;> unfold Sym2.add Sym2.sub Sym2.eye <;> grind
  have hdLp : (Sym2.sub Lp Sym2.eye).det = (Sym2.sub L Sym2.eye).det / denom_th := by
    rw [hLp_sub]
    have hdi : B.inv.det = 1 / B.det := by unfold Sym2.inv Sym2.det; grind
    rw [hdi, hBdet]; dsimp only [denom_th]; grind
  have hinv_rel : Sym2.scale (1 - θ) (Sym2.sub L Sym2.eye).inv =
      Sym2.add (Sym2.sub Lp Sym2.eye).inv (Sym2.scale θ (rank1 nx ny)) := by
    rw [hLp_sub, Sym2.inv_inv hBdet_ne]
    dsimp only [B]; ext <;> unfold Sym2.add Sym2.sub Sym2.scale <;> grind
  have hclean : ∀ t : R, 1 - t ≠ 0 → 1 - L.quad nx ny * t ≠ 0 →
      let Bt := Sym2.sub (Sym2.scale (1 - t) (Sym2.sub L Sym2.eye).inv) (Sym2.scale t (rank1 nx ny))
      let Lpt := Sym2.add Sym2.eye Bt.inv
      let den := (1 - t) * (1 - L.quad nx ny * t)
      Lpt.a * den = (1 - t) * (L.a - L.quad nx ny * t) - t * (Sym2.sub L Sym2.eye).det * (ny * ny) ∧
      Lpt.c * den = (1 - t) * (L.c - L.quad nx ny * t) - t * (Sym2.sub L Sym2.eye).det * (nx * nx) ∧
      Lpt.det * den = (1 - t) * (L.det - L.quad nx ny * t) := by
    intro t h1t h1qt Bt Lpt den
    let d := (Sym2.sub L Sym2.eye).det
    have hd_eq : d = (L.a - 1) * (L.c - 1) - L.b * L.b := by
      dsimp only [d]; unfold Sym2.sub Sym2.eye Sym2.det; grind
    have hq_eq : L.quad nx ny = L.a * (nx * nx) + 2 * L.b * (nx * ny) + L.c * (ny * ny) := by
      unfold Sym2.quad; grind
    have hden_ne : den ≠ 0 := by
      dsimp only [den]
      intro h0; have : (1 - t)⁻¹ * ((1 - t) * (1 - L.quad nx ny * t)) = 0 := by rw [h0]; grind
      grind
    have hBta : d * Bt.a = (1 - t) * (L.c - 1) - t * d * (nx * nx) := by
      have h1 : Bt.a = (1 - t) * ((L.c - 1) / d) - t * (nx * nx) := by
        dsimp only [Bt, d]; unfold Sym2.sub Sym2.scale Sym2.inv rank1 Sym2.eye; rfl
      rw [h1]
      have halg : ∀ dd u x y : R, dd ≠ 0 → dd * (u * (x / dd) - y) = u * x - dd * y := by
        intro dd u x y hdd; grind
      rw [halg d (1 - t) (L.c - 1) (t * (nx * nx)) hdI]; grind
    have hBtb : d * Bt.b = (1 - t) * (-L.b) - t * d * (nx * ny) := by
      have h1 : Bt.b = (1 - t) * ((-L.b) / d) - t * (nx * ny) := by
        dsimp only [Bt, d]; unfold Sym2.sub Sym2.scale Sym2.inv rank1 Sym2.eye
        have : -(L.b - 0) = -L.b := by grind
        rw [this]
      rw [h1]
      have halg : ∀ dd u x y : R, dd ≠ 0 → dd * (u * (x / dd) - y) = u * x - dd * y := by
        intro dd u x y hdd; grind
      rw [halg d (1 - t) (-L.b) (t * (nx * ny)) hdI]; grind
    have hBtc : d * Bt.c = (1 - t) * (L.a - 1) - t * d * (ny * ny) := by
      have h1 : Bt.c = (1 - t) * ((L.a - 1) / d) - t * (ny * ny) := by
        dsimp only [Bt, d]; unfold Sym2.sub Sym2.scale Sym2.inv rank1 Sym2.eye; rfl
      rw [h1]
      have halg : ∀ dd u x y : R, dd ≠ 0 → dd * (u * (x / dd) - y) = u * x - dd * y := by
        intro dd u x y hdd; grind
      rw [halg d (1 - t) (L.a - 1) (t * (ny * ny)) hdI]; grind
    have hBtdet : d * Bt.det = den := by
      have h1 : d * (d * Bt.det) = (d * Bt.a) * (d * Bt.c) - (d * Bt.b) * (d * Bt.b) := by
        unfold Sym2.det; grind
      rw [hBta, hBtb, hBtc] at h1
      have h2 : ((1 - t) * (L.c - 1) - t * d * (nx * nx)) * ((1 - t) * (L.a - 1) - t * d * (ny * ny)) -
          ((1 - t) * (-L.b) - t * d * (nx * ny)) * ((1 - t) * (-L.b) - t * d * (nx * ny)) =
          d * den := by
        dsimp only [den]; rw [hq_eq, hd_eq]
        exact alg_Btdet_poly (la := L.a) (lb := L.b) (lc := L.c) (t := t) hn
      rw [h2] at h1
      exact alg_mul_cancel_left hdI h1
    have hBtdet_ne : Bt.det ≠ 0 := by
      intro h0; rw [h0] at hBtdet; grind
    have hdiv_d : ∀ x : R, (x / Bt.det) * den = d * x := by
      intro x; rw [← hBtdet]
      exact alg_div_mul_cancel hBtdet_ne
    refine ⟨?_, ?_, ?_⟩
    · have h1 : Lpt.a = 1 + Bt.c / Bt.det := by dsimp only [Lpt]; unfold Sym2.add Sym2.eye Sym2.inv; rfl
      rw [h1]
      have h2 : (1 + Bt.c / Bt.det) * den = den + (Bt.c / Bt.det) * den := by grind
      rw [h2, hdiv_d Bt.c, hBtc]; dsimp only [den, d]; grind
    · have h1 : Lpt.c = 1 + Bt.a / Bt.det := by dsimp only [Lpt]; unfold Sym2.add Sym2.eye Sym2.inv; rfl
      rw [h1]
      have h2 : (1 + Bt.a / Bt.det) * den = den + (Bt.a / Bt.det) * den := by grind
      rw [h2, hdiv_d Bt.a, hBta]; dsimp only [den, d]; grind
    · have hdet_inv : Lpt.det = 1 + (Bt.a + Bt.c) / Bt.det + 1 / Bt.det := by
        dsimp only [Lpt]
        have hBdet_def : Bt.det = Bt.a * Bt.c - Bt.b * Bt.b := rfl
        have h1 : (Sym2.add Sym2.eye Bt.inv).det =
            (1 + Bt.c / Bt.det) * (1 + Bt.a / Bt.det) - (0 + (-Bt.b) / Bt.det) * (0 + (-Bt.b) / Bt.det) := by
          unfold Sym2.add Sym2.eye Sym2.inv Sym2.det; rfl
        rw [h1]
        exact alg_det_eye_inv hBtdet_ne hBdet_def
      rw [hdet_inv]
      have h2 : (1 + (Bt.a + Bt.c) / Bt.det + 1 / Bt.det) * den =
          den + ((Bt.a + Bt.c) / Bt.det) * den + (1 / Bt.det) * den := by grind
      rw [h2, hdiv_d (Bt.a + Bt.c), hdiv_d 1]
      have hsum : d * (Bt.a + Bt.c) = d * Bt.a + d * Bt.c := by grind
      rw [hsum, hBta, hBtc]; dsimp only [den]; rw [hq_eq, hd_eq]; unfold Sym2.det
      exact alg_Lpt_det_poly (la := L.a) (lb := L.b) (lc := L.c) (t := t) hn
  have hP_eq : P_poly l1 l2 fp Lp = P_poly l1 l2 f L / denom_th := by
    obtain ⟨ha, hc, hdet⟩ := hclean θ h1th h1q
    have hden_ne : denom_th ≠ 0 := by
      dsimp only [denom_th]
      intro h0; have : (1 - θ)⁻¹ * ((1 - θ) * (1 - L.quad nx ny * θ)) = 0 := by rw [h0]; grind
      grind
    have hmul : P_poly l1 l2 fp Lp * denom_th = P_poly l1 l2 f L := by
      dsimp only [fp, denom_th]
      unfold P_poly
      have h1 : ((f - θ) / (1 - θ) * (l1 - 1) * (l2 - 1) + l1 + l2 - 2) * Lp.det * ((1 - θ) * (1 - L.quad nx ny * θ)) =
          ((f - θ) * (l1 - 1) * (l2 - 1) + (1 - θ) * (l1 + l2 - 2)) * (L.det - L.quad nx ny * θ) := by
        have hdet' : Lp.det * ((1 - θ) * (1 - L.quad nx ny * θ)) = (1 - θ) * (L.det - L.quad nx ny * θ) := hdet
        have hmul1 : ((f - θ) / (1 - θ) * (l1 - 1) * (l2 - 1) + l1 + l2 - 2) * (1 - θ) =
            (f - θ) * (l1 - 1) * (l2 - 1) + (1 - θ) * (l1 + l2 - 2) := by
          have halg : ∀ u a b c : R, u ≠ 0 → (a / u * b + c) * u = a * b + u * c := by intro u a b c hu; grind
          have h := halg (1 - θ) (f - θ) ((l1 - 1) * (l2 - 1)) (l1 + l2 - 2) h1th
          grind
        rw [show ((f - θ) / (1 - θ) * (l1 - 1) * (l2 - 1) + l1 + l2 - 2) * Lp.det * ((1 - θ) * (1 - L.quad nx ny * θ)) =
            ((f - θ) / (1 - θ) * (l1 - 1) * (l2 - 1) + l1 + l2 - 2) * (Lp.det * ((1 - θ) * (1 - L.quad nx ny * θ))) by grind,
            hdet',
            show ((f - θ) / (1 - θ) * (l1 - 1) * (l2 - 1) + l1 + l2 - 2) * ((1 - θ) * (L.det - L.quad nx ny * θ)) =
            (((f - θ) / (1 - θ) * (l1 - 1) * (l2 - 1) + l1 + l2 - 2) * (1 - θ)) * (L.det - L.quad nx ny * θ) by grind,
            hmul1]
      have h2 : (l1 * l2 - 1) * (Lp.a + Lp.c) * ((1 - θ) * (1 - L.quad nx ny * θ)) =
          (l1 * l2 - 1) * ((1 - θ) * (L.a + L.c - 2 * L.quad nx ny * θ) - θ * (Sym2.sub L Sym2.eye).det) := by
        have hsum : (Lp.a + Lp.c) * ((1 - θ) * (1 - L.quad nx ny * θ)) =
            (1 - θ) * (L.a + L.c - 2 * L.quad nx ny * θ) - θ * (Sym2.sub L Sym2.eye).det := by
          have : Lp.a * ((1 - θ) * (1 - L.quad nx ny * θ)) + Lp.c * ((1 - θ) * (1 - L.quad nx ny * θ)) =
              (Lp.a + Lp.c) * ((1 - θ) * (1 - L.quad nx ny * θ)) := by grind
          rw [← this, ha, hc]; grind
        rw [show (l1 * l2 - 1) * (Lp.a + Lp.c) * ((1 - θ) * (1 - L.quad nx ny * θ)) =
            (l1 * l2 - 1) * ((Lp.a + Lp.c) * ((1 - θ) * (1 - L.quad nx ny * θ))) by grind, hsum]
      have h3 : ((f - θ) / (1 - θ) * (l1 - 1) * (l2 - 1) - 2 * l1 * l2 + l1 + l2) * ((1 - θ) * (1 - L.quad nx ny * θ)) =
          ((f - θ) * (l1 - 1) * (l2 - 1) + (1 - θ) * (-2 * l1 * l2 + l1 + l2)) * (1 - L.quad nx ny * θ) := by
        have hmul3 : ((f - θ) / (1 - θ) * (l1 - 1) * (l2 - 1) - 2 * l1 * l2 + l1 + l2) * (1 - θ) =
            (f - θ) * (l1 - 1) * (l2 - 1) + (1 - θ) * (-2 * l1 * l2 + l1 + l2) := by
          have halg : ∀ u a b c : R, u ≠ 0 → (a / u * b + c) * u = a * b + u * c := by intro u a b c hu; grind
          have h := halg (1 - θ) (f - θ) ((l1 - 1) * (l2 - 1)) (-2 * l1 * l2 + l1 + l2) h1th
          grind
        rw [show ((f - θ) / (1 - θ) * (l1 - 1) * (l2 - 1) - 2 * l1 * l2 + l1 + l2) * ((1 - θ) * (1 - L.quad nx ny * θ)) =
            (((f - θ) / (1 - θ) * (l1 - 1) * (l2 - 1) - 2 * l1 * l2 + l1 + l2) * (1 - θ)) * (1 - L.quad nx ny * θ) by grind,
            hmul3]
      have hexpand : (((f - θ) / (1 - θ) * (l1 - 1) * (l2 - 1) + l1 + l2 - 2) * Lp.det -
          (l1 * l2 - 1) * (Lp.a + Lp.c) -
          ((f - θ) / (1 - θ) * (l1 - 1) * (l2 - 1) - 2 * l1 * l2 + l1 + l2)) * ((1 - θ) * (1 - L.quad nx ny * θ)) =
          ((f - θ) / (1 - θ) * (l1 - 1) * (l2 - 1) + l1 + l2 - 2) * Lp.det * ((1 - θ) * (1 - L.quad nx ny * θ)) -
          (l1 * l2 - 1) * (Lp.a + Lp.c) * ((1 - θ) * (1 - L.quad nx ny * θ)) -
          ((f - θ) / (1 - θ) * (l1 - 1) * (l2 - 1) - 2 * l1 * l2 + l1 + l2) * ((1 - θ) * (1 - L.quad nx ny * θ)) := by grind
      rw [hexpand, h1, h2, h3]
      unfold Sym2.sub Sym2.eye Sym2.det; grind
    grind
  -- Finally, prove Q_poly(fpt, Lpt) * ((1-t)*(1-qL*t)) = Q_poly(f, L) + t * c1!
  let c1 :=
    (l1 * l2 - 1) * ((f - 1) * (l1 - 1) * (l2 - 1) * L.quad nx ny +
      l2 * (Sym2.sub L Sym2.eye).det * (ny * ny) + l1 * (Sym2.sub L Sym2.eye).det * (nx * nx) +
      l2 * L.a + l1 * L.c - (l1 + l2) * L.quad nx ny - l1 * l2 * (1 - L.quad nx ny)) +
    (-(l1 - 1) * (l2 - 1) - (l1 * l2 - 1)) * L.det -
    (f * (l1 - 1) * (l2 - 1) + l1 * l2 - 1) * L.quad nx ny +
    l1 * l2 * ((l1 - 1) * (l2 - 1) + (f * (l1 - 1) * (l2 - 1) - l1 * l2 + 1) * (1 + L.quad nx ny) -
      (l1 * l2 - 1) * (L.quad nx ny - 1))
  -- Wait: let's compute the EXACT slope c1 directly by plugging in the 3 terms of Q_poly!
  -- Term 1: ((f-t)*(l1-1)*(l2-1) + (1-t)*(l1*l2-1)) * (L.det - qL*t)
  -- Term 2: -l2*(l1*l2-1) * ((1-t)*(L.a - qL*t) - t*d*ny^2)
  -- Term 3: -l1*(l1*l2-1) * ((1-t)*(L.c - qL*t) - t*d*nx^2)
  -- Term 4: -l1*l2 * ((f-t)*(l1-1)*(l2-1) + (1-t)*(1 - l1*l2)) * (1 - qL*t)
  -- Check coeff of t^2 in Term 1 + Term 2 + Term 3 + Term 4:
  --   Term 1 t^2: qL * ((l1-1)*(l2-1) + (l1*l2-1))
  --   Term 2 t^2: -l2*(l1*l2-1)*qL
  --   Term 3 t^2: -l1*(l1*l2-1)*qL
  --   Term 4 t^2: -l1*l2*qL*((l1-1)*(l2-1) + (1 - l1*l2))
  --   SUM OF t^2 COEFFICIENTS:
  --   qL * [ (l1-1)*(l2-1)*(1 - l1*l2) + (l1*l2-1)*(1 - l2 - l1 + l1*l2) ]
  --   = qL * [ -(l1*l2-1)*(l1-1)*(l2-1) + (l1*l2-1)*(l1-1)*(l2-1) ] = 0!!
  -- OH!! WHAT AN INSANELY CLEAN CANCELLATION!!
  let c1_exact :=
    (-(l1 - 1) * (l2 - 1) - (l1 * l2 - 1)) * L.det -
    (f * (l1 - 1) * (l2 - 1) + (l1 * l2 - 1)) * L.quad nx ny +
    l2 * (l1 * l2 - 1) * (L.a + L.quad nx ny + (Sym2.sub L Sym2.eye).det * (ny * ny)) +
    l1 * (l1 * l2 - 1) * (L.c + L.quad nx ny + (Sym2.sub L Sym2.eye).det * (nx * nx)) -
    l1 * l2 * (-(l1 - 1) * (l2 - 1) - (1 - l1 * l2) -
      (f * (l1 - 1) * (l2 - 1) + (1 - l1 * l2)) * L.quad nx ny)
  refine ⟨hBdet, hdLp, hinv_rel, hP_eq, c1_exact, ?_⟩
  intro t h1t h1qt Bt Lpt fpt
  obtain ⟨ha, hc, hdet⟩ := hclean t h1t h1qt
  dsimp only [fpt, c1_exact]
  unfold Q_poly
  have h1 : ((f - t) / (1 - t) * (l1 - 1) * (l2 - 1) + l1 * l2 - 1) * Lpt.det * ((1 - t) * (1 - L.quad nx ny * t)) =
      ((f - t) * (l1 - 1) * (l2 - 1) + (1 - t) * (l1 * l2 - 1)) * (L.det - L.quad nx ny * t) := by
    have hdet' : Lpt.det * ((1 - t) * (1 - L.quad nx ny * t)) = (1 - t) * (L.det - L.quad nx ny * t) := hdet
    have hmul1 : ((f - t) / (1 - t) * (l1 - 1) * (l2 - 1) + l1 * l2 - 1) * (1 - t) =
        (f - t) * (l1 - 1) * (l2 - 1) + (1 - t) * (l1 * l2 - 1) := by
      have halg : ∀ u a b c : R, u ≠ 0 → (a / u * b + c) * u = a * b + u * c := by intro u a b c hu; grind
      have h := halg (1 - t) (f - t) ((l1 - 1) * (l2 - 1)) (l1 * l2 - 1) h1t
      grind
    rw [show ((f - t) / (1 - t) * (l1 - 1) * (l2 - 1) + l1 * l2 - 1) * Lpt.det * ((1 - t) * (1 - L.quad nx ny * t)) =
        ((f - t) / (1 - t) * (l1 - 1) * (l2 - 1) + l1 * l2 - 1) * (Lpt.det * ((1 - t) * (1 - L.quad nx ny * t))) by grind,
        hdet',
        show ((f - t) / (1 - t) * (l1 - 1) * (l2 - 1) + l1 * l2 - 1) * ((1 - t) * (L.det - L.quad nx ny * t)) =
        (((f - t) / (1 - t) * (l1 - 1) * (l2 - 1) + l1 * l2 - 1) * (1 - t)) * (L.det - L.quad nx ny * t) by grind,
        hmul1]
  have h2 : l2 * (l1 * l2 - 1) * Lpt.a * ((1 - t) * (1 - L.quad nx ny * t)) =
      l2 * (l1 * l2 - 1) * ((1 - t) * (L.a - L.quad nx ny * t) - t * (Sym2.sub L Sym2.eye).det * (ny * ny)) := by
    rw [show l2 * (l1 * l2 - 1) * Lpt.a * ((1 - t) * (1 - L.quad nx ny * t)) =
        l2 * (l1 * l2 - 1) * (Lpt.a * ((1 - t) * (1 - L.quad nx ny * t))) by grind, ha]
  have h3 : l1 * (l1 * l2 - 1) * Lpt.c * ((1 - t) * (1 - L.quad nx ny * t)) =
      l1 * (l1 * l2 - 1) * ((1 - t) * (L.c - L.quad nx ny * t) - t * (Sym2.sub L Sym2.eye).det * (nx * nx)) := by
    rw [show l1 * (l1 * l2 - 1) * Lpt.c * ((1 - t) * (1 - L.quad nx ny * t)) =
        l1 * (l1 * l2 - 1) * (Lpt.c * ((1 - t) * (1 - L.quad nx ny * t))) by grind, hc]
  have h4 : l1 * l2 * ((f - t) / (1 - t) * (l1 - 1) * (l2 - 1) - l1 * l2 + 1) * ((1 - t) * (1 - L.quad nx ny * t)) =
      l1 * l2 * ((f - t) * (l1 - 1) * (l2 - 1) + (1 - t) * (1 - l1 * l2)) * (1 - L.quad nx ny * t) := by
    have hmul4 : ((f - t) / (1 - t) * (l1 - 1) * (l2 - 1) - l1 * l2 + 1) * (1 - t) =
        (f - t) * (l1 - 1) * (l2 - 1) + (1 - t) * (1 - l1 * l2) := by
      have halg : ∀ u a b c : R, u ≠ 0 → (a / u * b + c) * u = a * b + u * c := by intro u a b c hu; grind
      have h := halg (1 - t) (f - t) ((l1 - 1) * (l2 - 1)) (1 - l1 * l2) h1t
      grind
    rw [show l1 * l2 * ((f - t) / (1 - t) * (l1 - 1) * (l2 - 1) - l1 * l2 + 1) * ((1 - t) * (1 - L.quad nx ny * t)) =
        l1 * l2 * (((f - t) / (1 - t) * (l1 - 1) * (l2 - 1) - l1 * l2 + 1) * (1 - t)) * (1 - L.quad nx ny * t) by grind,
        hmul4]
  have hexpand : (((f - t) / (1 - t) * (l1 - 1) * (l2 - 1) + l1 * l2 - 1) * Lpt.det -
      l2 * (l1 * l2 - 1) * Lpt.a - l1 * (l1 * l2 - 1) * Lpt.c -
      l1 * l2 * ((f - t) / (1 - t) * (l1 - 1) * (l2 - 1) - l1 * l2 + 1)) * ((1 - t) * (1 - L.quad nx ny * t)) =
      ((f - t) / (1 - t) * (l1 - 1) * (l2 - 1) + l1 * l2 - 1) * Lpt.det * ((1 - t) * (1 - L.quad nx ny * t)) -
      l2 * (l1 * l2 - 1) * Lpt.a * ((1 - t) * (1 - L.quad nx ny * t)) -
      l1 * (l1 * l2 - 1) * Lpt.c * ((1 - t) * (1 - L.quad nx ny * t)) -
      l1 * l2 * ((f - t) / (1 - t) * (l1 - 1) * (l2 - 1) - l1 * l2 + 1) * ((1 - t) * (1 - L.quad nx ny * t)) := by grind
  rw [hexpand, h1, h2, h3, h4]
  grind

private theorem unlam_valid_step {l1 l2 f w1 w2 nx ny u2x u2y t : R} {L : Sym2 R}
    (hl10 : (0 : R) < l1) (hl11 : l1 < 1) (hl21 : (1 : R) < l2)
    (hf0 : (0 : R) < f) (hf1 : f < 1)
    (hdI : (Sym2.sub L Sym2.eye).det < 0)
    (htr_lt1 : (M1_mat l1 l2 f L).tr < 1)
    (hw1_pos : (0 : R) < w1) (hw2_pos : (0 : R) < w2)
    (hn : nx * nx + ny * ny = 1)
    (hdecomp : M1_mat l1 l2 f L = Sym2.add (Sym2.scale w1 (rank1 nx ny)) (Sym2.scale w2 (rank1 u2x u2y)))
    (ht0 : (0 : R) < t) (ht_le : t ≤ f * w1 / (1 - f + f * w1)) (ht_lt_f : t < f) :
    let fp := (f - t) / (1 - t)
    let M1p := Sym2.scale (1 / fp) (Sym2.sub (Sym2.scale f (M1_mat l1 l2 f L)) (Sym2.scale (t * (1 - f) / (1 - t)) (rank1 nx ny)))
    let Bt := Sym2.sub (Sym2.scale (1 - t) (Sym2.sub L Sym2.eye).inv) (Sym2.scale t (rank1 nx ny))
    let Lpt := Sym2.add Sym2.eye Bt.inv
    (0 : R) < fp ∧ fp < 1 ∧ (0 : R) < 1 - L.quad nx ny * t ∧
    M1p.IsPSD ∧ M1p.tr < 1 ∧
    (Sym2.sub Lpt Sym2.eye).det < 0 ∧ (Sym2.sub Lpt (Sym2.diag l1 l2)).det < 0 ∧
    M1_mat l1 l2 fp Lpt = M1p := by
  intro fp M1p Bt Lpt
  let M1 := M1_mat l1 l2 f L
  let θ0 := f * w1 / (1 - f + f * w1)
  have h1f : (0 : R) < 1 - f := by grind
  have h1t : (0 : R) < 1 - t := by grind
  have hft : (0 : R) < f - t := by grind
  have hfp0 : (0 : R) < fp := div_pos_of_pos hft h1t
  have hfp1 : fp < 1 := by
    have : (0 : R) < (1 - f) / (1 - t) := div_pos_of_pos h1f h1t
    dsimp only [fp]; grind
  have hden0_pos : (0 : R) < 1 - f + f * w1 := by
    have := mul_pos_of_pos hf0 hw1_pos; grind
  have hcoef_w1 : (0 : R) ≤ f * w1 - t * (1 - f) / (1 - t) := by
    have hnum : (0 : R) ≤ f * w1 * (1 - t) - t * (1 - f) := by
      have h1 : f * w1 * (1 - t) - t * (1 - f) = (1 - f + f * w1) * (θ0 - t) := by
        dsimp only [θ0]; grind
      rw [h1]; exact mul_nonneg_of_nonneg (by grind) (by grind)
    have hq := div_nonneg_of_nonneg_pos hnum h1t
    have hid : f * w1 - t * (1 - f) / (1 - t) = (f * w1 * (1 - t) - t * (1 - f)) / (1 - t) := by grind
    rw [hid]; exact hq
  let c1p := (f * w1 - t * (1 - f) / (1 - t)) / fp
  let c2p := (f * w2) / fp
  have hc1p : (0 : R) ≤ c1p := div_nonneg_of_nonneg_pos hcoef_w1 hfp0
  have hc2p : (0 : R) ≤ c2p := div_nonneg_of_nonneg_pos (mul_nonneg_of_nonneg (by grind) (by grind)) hfp0
  have hM1p_eq : M1p = Sym2.add (Sym2.scale c1p (rank1 nx ny)) (Sym2.scale c2p (rank1 u2x u2y)) := by
    dsimp only [M1p, c1p, c2p]
    rw [hdecomp]
    ext <;> unfold Sym2.scale Sym2.sub Sym2.add rank1 <;> grind
  have hM1p_psd : M1p.IsPSD := by
    rw [hM1p_eq]
    refine ⟨?_, ?_, ?_⟩
    · unfold Sym2.add Sym2.scale rank1
      have t1 := mul_nonneg_of_nonneg hc1p (sq_nonneg nx)
      have t2 := mul_nonneg_of_nonneg hc2p (sq_nonneg u2x)
      grind
    · unfold Sym2.add Sym2.scale rank1
      have t1 := mul_nonneg_of_nonneg hc1p (sq_nonneg ny)
      have t2 := mul_nonneg_of_nonneg hc2p (sq_nonneg u2y)
      grind
    · unfold Sym2.add Sym2.scale rank1 Sym2.det
      have hid : (c1p * (nx * nx) + c2p * (u2x * u2x)) * (c1p * (ny * ny) + c2p * (u2y * u2y)) -
          (c1p * (nx * ny) + c2p * (u2x * u2y)) * (c1p * (nx * ny) + c2p * (u2x * u2y)) =
          c1p * c2p * ((nx * u2y - ny * u2x) * (nx * u2y - ny * u2x)) := by grind
      rw [hid]
      exact mul_nonneg_of_nonneg (mul_nonneg_of_nonneg hc1p hc2p) (sq_nonneg _)
  have hM1p_tr : M1p.tr < 1 := by
    have htr_eq : M1p.tr = 1 - f * (1 - M1.tr) / fp := by
      have htr_r1 : (rank1 nx ny).tr = 1 := by unfold rank1 Sym2.tr; exact hn
      have h1 : M1p.tr = (1 / fp) * (f * M1.tr - (t * (1 - f) / (1 - t)) * (rank1 nx ny).tr) := by
        dsimp only [M1p, M1]; unfold Sym2.tr Sym2.scale Sym2.sub; grind
      rw [h1, htr_r1]
      have h2 : f * M1.tr - t * (1 - f) / (1 - t) * 1 = fp - f * (1 - M1.tr) := by
        dsimp only [fp]; exact alg_M1p_tr1 (by grind)
      rw [h2]
      exact alg_M1p_tr2 (by grind)
    rw [htr_eq]
    have h1m : (0 : R) < 1 - M1.tr := by dsimp only [M1]; grind
    have := div_pos_of_pos (mul_pos_of_pos hf0 h1m) hfp0
    grind
  let At := Sym2.add (Sym2.sub (Sym2.diag l1 l2) Sym2.eye).inv (Sym2.scale fp M1p)
  have hBt_eq : Bt = Sym2.scale ((1 - t) / (1 - f)) At := by
    dsimp only [Bt, At, M1p, fp]
    unfold M1_mat
    ext <;> unfold Sym2.sub Sym2.scale Sym2.add <;> grind
  obtain ⟨hAt_det, hdLpt_I', hdLpt_D'⟩ := tartar_M_to_saddle hl10 hl11 hl21 hfp0 hfp1 hM1p_psd (by grind)
  have hLpt_eq : Lpt = Sym2.add Sym2.eye (Sym2.scale (1 - fp) At.inv) := by
    have h1fp : 1 - fp = (1 - f) / (1 - t) := by dsimp only [fp]; grind
    rw [h1fp]
    dsimp only [Lpt]; rw [hBt_eq]
    have hk_ne : (1 - t) / (1 - f) ≠ 0 := by have := div_pos_of_pos h1t h1f; grind
    rw [Sym2.inv_scale hk_ne (by grind)]
    have hrec : 1 / ((1 - t) / (1 - f)) = (1 - f) / (1 - t) := by grind
    rw [hrec]
  have hBtdet_neg : Bt.det < 0 := by
    rw [hBt_eq]
    have hsc : (Sym2.scale ((1 - t) / (1 - f)) At).det =
        ((1 - t) / (1 - f)) * ((1 - t) / (1 - f)) * At.det := by
      unfold Sym2.scale Sym2.det; grind
    rw [hsc]
    have hpos := sq_pos_of_ne_zero (show (1 - t) / (1 - f) ≠ 0 by
      have := div_pos_of_pos h1t h1f; grind)
    exact mul_neg_of_pos_neg hpos hAt_det
  have hBtdet_id : Bt.det = (1 - t) * (1 - L.quad nx ny * t) / (Sym2.sub L Sym2.eye).det := by
    dsimp only [Bt]; unfold Sym2.sub Sym2.eye Sym2.det at hdI
    unfold Sym2.sub Sym2.scale Sym2.inv rank1 Sym2.eye Sym2.quad Sym2.det; grind
  have h1qt : (0 : R) < 1 - L.quad nx ny * t := by
    rw [hBtdet_id] at hBtdet_neg
    have hprod : (0 : R) < (1 - t) * (1 - L.quad nx ny * t) := by
      have h1 := mul_pos_of_neg_neg hBtdet_neg hdI
      have h2 : (1 - t) * (1 - L.quad nx ny * t) / (Sym2.sub L Sym2.eye).det * (Sym2.sub L Sym2.eye).det =
          (1 - t) * (1 - L.quad nx ny * t) := by grind
      grind
    apply Classical.byContradiction; intro hle
    have h1 := mul_nonneg_of_nonneg (show (0 : R) ≤ 1 - t by grind) (show (0 : R) ≤ -(1 - L.quad nx ny * t) by grind)
    grind
  have hM1_Lpt : M1_mat l1 l2 fp Lpt = M1p := by
    rw [hLpt_eq]
    have hsub_eq : Sym2.sub (Sym2.add Sym2.eye (Sym2.scale (1 - fp) At.inv)) Sym2.eye =
        Sym2.scale (1 - fp) At.inv := by
      ext <;> unfold Sym2.sub Sym2.add Sym2.eye <;> grind
    unfold M1_mat; rw [hsub_eq]
    have hinv_sc : Sym2.scale (1 - fp) (Sym2.scale (1 - fp) At.inv).inv = At := by
      have h1fp_ne : 1 - fp ≠ 0 := by grind
      rw [Sym2.inv_scale_inv h1fp_ne (by grind)]
      ext <;> unfold Sym2.scale <;> grind
    rw [hinv_sc]
    dsimp only [At]; ext <;> unfold Sym2.scale Sym2.sub Sym2.add <;> grind
  rw [← hLpt_eq] at hdLpt_I' hdLpt_D'
  exact ⟨hfp0, hfp1, h1qt, hM1p_psd, hM1p_tr, hdLpt_I', hdLpt_D', hM1_Lpt⟩

private theorem unlam_reconstruct_I {Ls L : Sym2 R} {θ nx ny : R}
    (hn : nx * nx + ny * ny = 1) (hn_ne : nx ≠ 0 ∨ ny ≠ 0)
    (hθ0 : (0 : R) < θ) (hθ1 : θ < 1)
    (hLs_SPD : Ls.IsSPD)
    (hdLs_I : (Sym2.sub Ls Sym2.eye).det ≠ 0)
    (hdL_I : (Sym2.sub L Sym2.eye).det ≠ 0)
    (hinv_s : Sym2.scale (1 - θ) (Sym2.sub L Sym2.eye).inv =
      Sym2.add (Sym2.sub Ls Sym2.eye).inv (Sym2.scale θ (rank1 nx ny))) :
    lam2 Ls Sym2.eye (1 - θ) nx ny = L := by
  have hqLs := Sym2.quad_pos_of_SPD hLs_SPD hn_ne
  have hden_lam : (1 - (1 - θ)) * Ls.quad nx ny + (1 - θ) ≠ 0 := by
    have t1 := mul_pos_of_pos hθ0 hqLs; grind
  obtain ⟨hdR, hinv_R⟩ := tartar_step_I Ls (1 - θ) nx ny hn (by grind) hdLs_I hden_lam
  have h11 : 1 - (1 - θ) = θ := by grind
  rw [h11] at hinv_R
  rw [← hinv_s] at hinv_R
  have hinv_eq : (Sym2.sub (lam2 Ls Sym2.eye (1 - θ) nx ny) Sym2.eye).inv = (Sym2.sub L Sym2.eye).inv := by
    have h1th_ne : 1 - θ ≠ 0 := by grind
    have ha := congrArg Sym2.a hinv_R
    have hb := congrArg Sym2.b hinv_R
    have hc := congrArg Sym2.c hinv_R
    unfold Sym2.scale at ha hb hc
    ext <;> exact alg_mul_cancel_left h1th_ne (by assumption)
  have hsub_eq : Sym2.sub (lam2 Ls Sym2.eye (1 - θ) nx ny) Sym2.eye = Sym2.sub L Sym2.eye := by
    have h1 := Sym2.inv_inv hdR
    have h2 := Sym2.inv_inv hdL_I
    rw [← h1, hinv_eq, h2]
  have ha := congrArg Sym2.a hsub_eq
  have hb := congrArg Sym2.b hsub_eq
  have hc := congrArg Sym2.c hsub_eq
  unfold Sym2.sub at ha hb hc
  ext <;> grind

private theorem alg_f_reconstruct {f θ : R} (h1 : 1 - θ ≠ 0) :
    (1 - θ) * ((f - θ) / (1 - θ)) + (1 - (1 - θ)) * 1 = f := by grind

private theorem alg_bounds_of_lt {a b : R} (ha : (0 : R) < a) (hab : a < b) (hb : b < 1) :
    (0 : R) < 1 - a ∧ 1 - a < 1 ∧ 1 - a ≠ 0 ∧ a < 1 := by grind

private theorem alg_ne_of_lt0 {x : R} (h : x < 0) : x ≠ 0 := by grind

private theorem alg_le_of_lt {x y : R} (h : x < y) : x ≤ y := by grind

/-- Theorem 7 (Exact Rank-3 Interior Attainment):
    For 0 < l1 < 1 < l2 with l1*l2 > 1 and 0 < f < 1, EVERY interior point L*
    with M_H <= L* <= M_A, P_f(L*) > 0, and Q_f(L*) > 0 is realized by an explicit
    rank-3 laminate `lam2 I L' θ* n`! -/
theorem interior_attainment_rank3 {l1 l2 f : R} (hl10 : (0 : R) < l1) (hl11 : l1 < 1)
    (hl21 : (1 : R) < l2) (hdet_gt : (1 : R) < l1 * l2) (hf0 : (0 : R) < f) (hf1 : f < 1)
    {L : Sym2 R}
    (hH : (wienerH l1 l2 f).LoewnerLE L)
    (hA : L.LoewnerLE (wienerA l1 l2 f))
    (hP_pos : (0 : R) < P_poly l1 l2 f L)
    (hQ_pos : (0 : R) < Q_poly l1 l2 f L) :
    InLam Sym2.eye (Sym2.diag l1 l2) f L := by
  obtain ⟨ha1, hc1, hal1, hcl2, hdI, hdD⟩ := saddle_sign hl10 hl11 hl21 hf0 hf1 hH hA
  let M1 := M1_mat l1 l2 f L
  have h1l1 : (0 : R) < 1 - l1 := by grind
  have hl2_1 : (0 : R) < l2 - 1 := by grind
  have h1f : (0 : R) < 1 - f := by grind
  -- 1. Show M1 is PD with 0 < M1.tr < 1
  have htr_lt1 : M1.tr < 1 := by
    have hmP := miracle_P (l1 := l1) (l2 := l2) (f := f) (by grind) (by grind) (by grind) L (by grind)
    have hcoef_neg : f * (1 - l1) * (l2 - 1) * (Sym2.sub L Sym2.eye).det < 0 :=
      mul_neg_of_pos_neg (mul_pos_of_pos (mul_pos_of_pos hf0 h1l1) hl2_1) hdI
    apply Classical.byContradiction; intro hge
    have hle : f * (1 - l1) * (l2 - 1) * (Sym2.sub L Sym2.eye).det * (M1.tr - 1) ≤ 0 := by
      have h1 := mul_nonneg_of_nonneg (show (0 : R) ≤ -(f * (1 - l1) * (l2 - 1) * (Sym2.sub L Sym2.eye).det) by grind)
        (show (0 : R) ≤ M1.tr - 1 by grind)
      grind
    grind
  have hMA_det_pos : (0 : R) < (Sym2.sub (wienerA l1 l2 f) L).det := by
    have hcomb := miracle_lens_comb l1 l2 f L
    have hrhs : (0 : R) < f * P_poly l1 l2 f L + (1 - f) * Q_poly l1 l2 f L := by
      have t1 := mul_pos_of_pos hf0 hP_pos
      have t2 := mul_pos_of_pos h1f hQ_pos
      grind
    have hpos : (0 : R) < l1 * l2 - 1 := by grind
    apply Classical.byContradiction; intro hle
    have h1 := mul_nonneg_of_nonneg (show (0 : R) ≤ l1 * l2 - 1 by grind)
      (show (0 : R) ≤ -(Sym2.sub (wienerA l1 l2 f) L).det by grind)
    grind
  have hdetM1_pos : (0 : R) < M1.det := by
    have hm3 := miracle_detM1 (l1 := l1) (l2 := l2) (f := f) (by grind) (by grind) (by grind) L (by grind)
    have hcoef : (0 : R) < f * f * (1 - l1) * (l2 - 1) * (-(Sym2.sub L Sym2.eye).det) :=
      mul_pos_of_pos (mul_pos_of_pos (mul_pos_of_pos (mul_pos_of_pos hf0 hf0) h1l1) hl2_1)
        (show (0 : R) < -(Sym2.sub L Sym2.eye).det by grind)
    rw [← hm3] at hMA_det_pos
    apply Classical.byContradiction; intro hle
    have h1 := mul_nonneg_of_nonneg (show (0 : R) ≤ f * f * (1 - l1) * (l2 - 1) * (-(Sym2.sub L Sym2.eye).det) by grind)
      (show (0 : R) ≤ -M1.det by grind)
    grind
  have hM1a_nonneg : (0 : R) ≤ M1.a := by
    have ha_le : L.a ≤ f + (1 - f) * l1 := by
      have := hA.1; unfold Sym2.sub wienerA Sym2.diag at this; grind
    exact M1_a_nonneg hl11 hl21 hf0 hf1 ha_le hc1
  have hM1_psd : M1.IsPSD := by
    have hb2 := sq_nonneg M1.b
    have hac : (0 : R) < M1.a * M1.c := by unfold Sym2.det at hdetM1_pos; grind
    have hM1c_pos : (0 : R) < M1.c := by
      apply Classical.byContradiction; intro hle
      have h1 := mul_nonneg_of_nonneg hM1a_nonneg (show (0 : R) ≤ -M1.c by grind)
      grind
    exact ⟨hM1a_nonneg, by grind, by grind⟩
  -- 2. Spectral decomposition of M1: smaller eigenvalue w1 > 0, unit eigenvector n = (u1x, u1y)
  obtain ⟨w1, w2, nx, ny, u2x, u2y, hw1_0, hw12, hsum, hprod, hn, hu2, hdecomp⟩ :=
    sym2_spectral_decomp M1 hM1_psd
  have hw1_pos : (0 : R) < w1 := by
    apply Classical.byContradiction; intro hle
    have h0 : w1 = 0 := by grind
    rw [h0] at hprod; grind
  have hw2_pos : (0 : R) < w2 := by grind
  have hw1_lt1 : w1 < 1 := by grind
  have hn_ne : nx ≠ 0 ∨ ny ≠ 0 := by
    apply Classical.byContradiction; intro h
    have hx : nx = 0 := by grind
    have hy : ny = 0 := by grind
    rw [hx, hy] at hn; have := Lean.Grind.OrderedRing.zero_lt_one (R := R); grind
  -- 3. Un-lamination parameter θ0 = f*w1 / (1 - f + f*w1) ∈ (0, f)
  let θ0 := (f * w1) / (1 - f + f * w1)
  have hfw1_pos : (0 : R) < f * w1 := mul_pos_of_pos hf0 hw1_pos
  have hden0_pos : (0 : R) < 1 - f + f * w1 := by grind
  have hθ0_pos : (0 : R) < θ0 := div_pos_of_pos hfw1_pos hden0_pos
  have hθ0_ltf : θ0 < f := by
    have hnum : (0 : R) < f * (1 - f) * (1 - w1) := mul_pos_of_pos (mul_pos_of_pos hf0 h1f) (by grind)
    have hq := div_pos_of_pos hnum hden0_pos
    have hid : f - θ0 = (f * (1 - f) * (1 - w1)) / (1 - f + f * w1) := by dsimp only [θ0]; grind
    grind
  have hθ0_lt1 : θ0 < 1 := by grind
  -- Key property for ANY t ∈ [0, θ0]:
  --   f'(t) = (f - t)/(1 - t) ∈ (0, f],
  --   M1'(t) = (1/f'(t)) * (f * M1 - (t*(1-f)/(1-t)) * (n n^T)) is PSD with Tr(M1'(t)) < 1,
  --   AND B(t) = (1 - t)*(L - I)^{-1} - t*(n n^T) = (1 - t)/(1 - f) * ((D - I)^{-1} + f'(t)*M1'(t))!
  --   Hence by tartar_M_to_saddle, B(t).det < 0, which gives 1 - L.quad nx ny * t > 0!
  have hvalid_t : ∀ t : R, (0 : R) < t → t ≤ θ0 →
      let fp := (f - t) / (1 - t)
      let M1p := Sym2.scale (1 / fp) (Sym2.sub (Sym2.scale f M1) (Sym2.scale (t * (1 - f) / (1 - t)) (rank1 nx ny)))
      let Bt := Sym2.sub (Sym2.scale (1 - t) (Sym2.sub L Sym2.eye).inv) (Sym2.scale t (rank1 nx ny))
      let Lpt := Sym2.add Sym2.eye Bt.inv
      (0 : R) < fp ∧ fp < 1 ∧ (0 : R) < 1 - L.quad nx ny * t ∧
      M1p.IsPSD ∧ M1p.tr < 1 ∧
      (Sym2.sub Lpt Sym2.eye).det < 0 ∧ (Sym2.sub Lpt (Sym2.diag l1 l2)).det < 0 ∧
      M1_mat l1 l2 fp Lpt = M1p := fun t ht0 ht1 =>
    unlam_valid_step hl10 hl11 hl21 hf0 hf1 hdI htr_lt1 hw1_pos hw2_pos hn hdecomp ht0 ht1 (by grind)
  -- 4. Evaluate at t = θ0: M1p(θ0) has det = 0, hence Q(L'(θ0), f'(θ0)) < 0!
  obtain ⟨hfp0_0, hfp0_1, h1q0, _, _, hdL0_I, _, hM1_L0⟩ := hvalid_t θ0 (by grind) (by grind)
  obtain ⟨_, _, _, hP_at_0, c1, hQ_lin⟩ := unlam_identities l1 l2 f L nx ny θ0 hn (by grind) (by grind) (by grind)
  let fp0 := (f - θ0) / (1 - θ0)
  let B0 := Sym2.sub (Sym2.scale (1 - θ0) (Sym2.sub L Sym2.eye).inv) (Sym2.scale θ0 (rank1 nx ny))
  let L0 := Sym2.add Sym2.eye B0.inv
  let den0 := (1 - θ0) * (1 - L.quad nx ny * θ0)
  have hden0_pos' : (0 : R) < den0 := mul_pos_of_pos (by grind) h1q0
  have hM1_0_det : (M1_mat l1 l2 fp0 L0).det = 0 := by
    rw [hM1_L0]
    have hzero : f * w1 - θ0 * (1 - f) / (1 - θ0) = 0 := by
      dsimp only [θ0]; exact th0_cancel (by grind) (by grind)
    rw [hdecomp]
    unfold Sym2.scale Sym2.sub Sym2.add rank1 Sym2.det
    have h1 : f * (w1 * (nx * nx) + w2 * (u2x * u2x)) - θ0 * (1 - f) / (1 - θ0) * (nx * nx) =
        f * w2 * (u2x * u2x) := by
      have : f * w1 - θ0 * (1 - f) / (1 - θ0) = 0 := hzero; grind
    have h2 : f * (w1 * (nx * ny) + w2 * (u2x * u2y)) - θ0 * (1 - f) / (1 - θ0) * (nx * ny) =
        f * w2 * (u2x * u2y) := by
      have : f * w1 - θ0 * (1 - f) / (1 - θ0) = 0 := hzero; grind
    have h3 : f * (w1 * (ny * ny) + w2 * (u2y * u2y)) - θ0 * (1 - f) / (1 - θ0) * (ny * ny) =
        f * w2 * (u2y * u2y) := by
      have : f * w1 - θ0 * (1 - f) / (1 - θ0) = 0 := hzero; grind
    rw [h1, h2, h3]; grind
  have hMA0_det : (Sym2.sub (wienerA l1 l2 fp0) L0).det = 0 := by
    have hm3 := miracle_detM1 (l1 := l1) (l2 := l2) (f := fp0) (by grind) (by grind) (by grind) L0 (by grind)
    rw [hM1_0_det] at hm3; grind
  have hP0_pos : (0 : R) < P_poly l1 l2 fp0 L0 := by
    rw [hP_at_0]; exact div_pos_of_pos hP_pos hden0_pos'
  have hQ0_neg : Q_poly l1 l2 fp0 L0 < 0 := by
    have hcomb := miracle_lens_comb l1 l2 fp0 L0
    rw [hMA0_det] at hcomb
    have hfpP : (0 : R) < fp0 * P_poly l1 l2 fp0 L0 := mul_pos_of_pos hfp0_0 hP0_pos
    have h1fp0 : (0 : R) < 1 - fp0 := by grind
    apply Classical.byContradiction; intro hge
    have h1 := mul_nonneg_of_nonneg (show (0 : R) ≤ 1 - fp0 by grind) (show (0 : R) ≤ Q_poly l1 l2 fp0 L0 by grind)
    grind
  -- 5. Exact linear root θ* ∈ (0, θ0) of Q_poly(L'(t), f'(t)) * den(t) = q0 + t * c1!
  let q0 := Q_poly l1 l2 f L
  let q1 := Q_poly l1 l2 fp0 L0 * den0
  have hq1_neg : q1 < 0 := mul_neg_of_neg_pos hQ0_neg hden0_pos'
  have hq1_eq : q1 = q0 + θ0 * c1 := hQ_lin θ0 (by grind) (by grind)
  have hc1_neg : c1 < 0 := by
    apply Classical.byContradiction; intro hge
    have := mul_nonneg_of_nonneg (show (0 : R) ≤ θ0 by grind) (show (0 : R) ≤ c1 by grind)
    grind
  let θstar := (-q0) / c1
  have hθstar_pos : (0 : R) < θstar := div_pos_of_neg_neg (by grind) hc1_neg
  have hθstar_lt : θstar < θ0 := by
    have hnum : (0 : R) < -(q0 + θ0 * c1) := by grind
    have hid : θ0 - θstar = (-(q0 + θ0 * c1)) / (-c1) := alg_root_lt (by grind)
    have hpos := div_pos_of_pos hnum (show (0 : R) < -c1 by grind)
    grind
  -- 6. At θstar ∈ (0, θ0): Q_poly(L'(θstar), f'(θstar)) = 0, P_poly > 0, det(L' - D) < 0!
  obtain ⟨hfp_s0, hfp_s1, h1q_s, _, _, hdLs_I, hdLs_D, _⟩ := hvalid_t θstar (by grind) (by grind)
  obtain ⟨_, _, hinv_s, hP_at_s, _, _⟩ :=
    unlam_identities l1 l2 f L nx ny θstar hn (by grind) (by grind) (by grind)
  let fps := (f - θstar) / (1 - θstar)
  let Bs := Sym2.sub (Sym2.scale (1 - θstar) (Sym2.sub L Sym2.eye).inv) (Sym2.scale θstar (rank1 nx ny))
  let Ls := Sym2.add Sym2.eye Bs.inv
  let dens := (1 - θstar) * (1 - L.quad nx ny * θstar)
  have hdens_pos : (0 : R) < dens := mul_pos_of_pos (by grind) h1q_s
  have hQs_0 : Q_poly l1 l2 fps Ls = 0 := by
    have hlin := hQ_lin θstar (by grind) (by grind)
    have h0 : q0 + θstar * c1 = 0 := alg_root_zero (by grind)
    rw [h0] at hlin
    have hne : dens ≠ 0 := by grind
    dsimp only [dens] at hne
    have hmul0 : ((1 - θstar) * (1 - L.quad nx ny * θstar)) * Q_poly l1 l2 fps Ls =
        ((1 - θstar) * (1 - L.quad nx ny * θstar)) * 0 := by
      have hcomm : ((1 - θstar) * (1 - L.quad nx ny * θstar)) * Q_poly l1 l2 fps Ls =
          Q_poly l1 l2 fps Ls * ((1 - θstar) * (1 - L.quad nx ny * θstar)) := by grind
      rw [hcomm, hlin]; grind
    exact alg_mul_cancel_left hne hmul0
  have hPs_pos : (0 : R) < P_poly l1 l2 fps Ls := by
    rw [hP_at_s]; exact div_pos_of_pos hP_pos hdens_pos
  -- By Theorem 6b, Ls ∈ InLam I D fps (rank-<=2 laminate with matrix D)!
  have hIn_Ls : InLam Sym2.eye (Sym2.diag l1 l2) fps Ls :=
    boundary_attainment_Q hl10 hl11 hl21 hdet_gt hfp_s0 hfp_s1 hdLs_D hQs_0 (alg_le_of_lt hPs_pos)
  -- 7. Finally, L = lam2 Ls I (1 - θstar) nx ny (exact rank-3 laminate at volume fraction f)!
  have hI_SPD : (Sym2.eye (R := R)).IsSPD := by
    unfold Sym2.IsSPD Sym2.eye Sym2.det; have := Lean.Grind.OrderedRing.zero_lt_one (R := R); grind
  have hD_SPD : (Sym2.diag l1 l2).IsSPD := by
    unfold Sym2.IsSPD Sym2.diag Sym2.det
    exact ⟨hl10, by have := mul_pos_of_pos hl10 (show (0 : R) < l2 by grind); grind⟩
  have hLs_SPD : Ls.IsSPD := inLam_SPD hI_SPD hD_SPD hIn_Ls
  obtain ⟨h1s_pos, h1s_lt1, h1s_ne, hs_lt1⟩ := alg_bounds_of_lt hθstar_pos hθstar_lt hθ0_lt1
  have hR_eq : lam2 Ls Sym2.eye (1 - θstar) nx ny = L :=
    unlam_reconstruct_I hn hn_ne hθstar_pos hs_lt1 hLs_SPD (alg_ne_of_lt0 hdLs_I) (alg_ne_of_lt0 hdI) hinv_s
  have hf_eq : (1 - θstar) * fps + (1 - (1 - θstar)) * 1 = f :=
    alg_f_reconstruct h1s_ne
  have hIn_L := InLam.laminate hIn_Ls InLam.phase1 (p := 1 - θstar) h1s_pos h1s_lt1 hn_ne
  rw [hf_eq, hR_eq] at hIn_L
  exact hIn_L

/-- Theorem 8a (Complete Non-Well-Ordered Diagonal Attainment):
    For ALL 0 < l1 < 1 < l2 with l1 * l2 >= 1 and ALL f ∈ (0, 1), EVERY L* satisfying
    the Wiener bounds M_H <= L* <= M_A and the primal/dual translation bounds
    (P_f(L*) >= 0 and Q_f(L*) >= 0 when l1*l2 > 1; det(L*) = 1 when l1*l2 = 1)
    belongs to the finite-rank lamination closure `InLam I (diag l1 l2) f`
    (in fact achieved by a rank-<=3 laminate!). -/
theorem non_well_ordered_diag_attainment {l1 l2 f : R}
    (hl10 : (0 : R) < l1) (hl11 : l1 < 1) (hl21 : (1 : R) < l2)
    (hdet_ge : (1 : R) ≤ l1 * l2) (hf0 : (0 : R) < f) (hf1 : f < 1)
    {L : Sym2 R}
    (hH : (wienerH l1 l2 f).LoewnerLE L)
    (hA : L.LoewnerLE (wienerA l1 l2 f))
    (hP : (0 : R) ≤ P_poly l1 l2 f L)
    (hQ : (0 : R) ≤ Q_poly l1 l2 f L)
    (heq : l1 * l2 = 1 → L.det = 1) :
    InLam Sym2.eye (Sym2.diag l1 l2) f L := by
  by_cases hdet1 : l1 * l2 = 1
  · exact equal_det_attainment hl10 hl11 hl21 hdet1 hf0 hf1 hH hA (heq hdet1)
  · have hdet_gt : (1 : R) < l1 * l2 := by grind
    obtain ⟨_, _, _, _, hdI, hdD⟩ := saddle_sign hl10 hl11 hl21 hf0 hf1 hH hA
    by_cases hP0 : P_poly l1 l2 f L = 0
    · exact boundary_attainment_P hl10 hl11 hl21 hdet_gt hf0 hf1 hdI hP0 hQ
    · by_cases hQ0 : Q_poly l1 l2 f L = 0
      · exact boundary_attainment_Q hl10 hl11 hl21 hdet_gt hf0 hf1 hdD hQ0 hP
      · exact interior_attainment_rank3 hl10 hl11 hl21 hdet_gt hf0 hf1 hH hA (by grind) (by grind)

/-- Main Theorem (Complete Resolution of Remark 2.1, arXiv:2008.03394v1, lines 470-473):
    For ANY two 2x2 real SPD conductivity tensors L1, L2 (in particular, when L1 and L2
    do NOT commute and L1 - L2 is indefinite) and ANY volume fraction f ∈ (0, 1):
    There exists an invertible congruence M ∈ GL_2(R) simultaneously diagonalizing
    (L1, L2) to (I, diag(l1, l2)) with l1, l2 > 0; and in the non-well-ordered regime
    0 < l1 < 1 < l2 (WLOG l1*l2 >= 1 by swapping phases if l1*l2 < 1), EVERY effective
    tensor L* whose congruent image M L* M^T satisfies the Wiener and primal/dual
    translation bounds belongs to the finite-rank lamination closure `InLam L1 L2 f`
    (explicitly realized by a rank-<=3 laminate of L1 and L2!). -/
theorem non_commuting_non_well_ordered_G_closure {L1 L2 : Sym2 R}
    (_h1 : L1.IsSPD) (_h2 : L2.IsSPD) {f : R} (hf0 : (0 : R) < f) (hf1 : f < 1)
    {M : Mat2 R} (hM : M.det ≠ 0) {l1 l2 : R}
    (hML1 : Sym2.cong M L1 = Sym2.eye)
    (hML2 : Sym2.cong M L2 = Sym2.diag l1 l2)
    (hl10 : (0 : R) < l1) (hl11 : l1 < 1) (hl21 : (1 : R) < l2)
    (hdet_ge : (1 : R) ≤ l1 * l2)
    {Lstar : Sym2 R}
    (hH : (wienerH l1 l2 f).LoewnerLE (Sym2.cong M Lstar))
    (hA : (Sym2.cong M Lstar).LoewnerLE (wienerA l1 l2 f))
    (hP : (0 : R) ≤ P_poly l1 l2 f (Sym2.cong M Lstar))
    (hQ : (0 : R) ≤ Q_poly l1 l2 f (Sym2.cong M Lstar))
    (heq : l1 * l2 = 1 → (Sym2.cong M Lstar).det = 1) :
    InLam L1 L2 f Lstar := by
  have hIn_diag : InLam Sym2.eye (Sym2.diag l1 l2) f (Sym2.cong M Lstar) :=
    non_well_ordered_diag_attainment hl10 hl11 hl21 hdet_ge hf0 hf1 hH hA hP hQ heq
  -- Pull back via M^{-1}!
  let Minv : Mat2 R := ⟨M.a11 / M.det, (-M.a01) / M.det, (-M.a10) / M.det, M.a00 / M.det⟩
  have hMinv_det : Minv.det ≠ 0 := by
    have hd : Minv.det = 1 / M.det := by dsimp only [Minv]; unfold Mat2.det; grind
    rw [hd]; grind
  have hI_SPD : (Sym2.eye (R := R)).IsSPD := by
    unfold Sym2.IsSPD Sym2.eye Sym2.det; have := Lean.Grind.OrderedRing.zero_lt_one (R := R); grind
  have hD_SPD : (Sym2.diag l1 l2).IsSPD := by
    unfold Sym2.IsSPD Sym2.diag Sym2.det
    exact ⟨hl10, by have := mul_pos_of_pos hl10 (show (0 : R) < l2 by grind); grind⟩
  have hpull := inLam_cong hMinv_det hI_SPD hD_SPD hIn_diag
  have hcancel : ∀ S : Sym2 R, Sym2.cong Minv (Sym2.cong M S) = S := by
    intro S
    rw [← Sym2.cong_mul]
    have hdet_def : M.det = M.a00 * M.a11 - M.a01 * M.a10 := rfl
    have hmulI : Mat2.mul Minv M = ⟨1, 0, 0, 1⟩ := by
      dsimp only [Minv]; unfold Mat2.mul
      congr 1 <;> grind
    rw [hmulI]; ext <;> unfold Sym2.cong <;> grind
  rw [← hML1, ← hML2, hcancel L1, hcancel L2, hcancel Lstar] at hpull
  exact hpull

end MainTheorem

end NonCommutingGClosure2D

