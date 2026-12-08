#!/usr/bin/env python3
"""
Independent verification suite for the resolution of Milton's Remark 2.1
(arXiv:2008.03394v1, Section 2, lines 470-473):
  G_f(L_1, L_2) = G_f^L(L_1, L_2) for all 2x2 real SPD matrices L_1, L_2
  (including non-commuting, non-well-ordered pairs) and all f in (0, 1),
  attained by explicit rank-<=3 laminates.

Uses only the Python standard library.
"""

from __future__ import annotations

import math
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LEAN_FILE = ROOT / "NonCommutingGClosure2D.lean"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

MAIN_EXPORTED_THEOREMS = [
    "simultaneous_congruence",
    "lam2_cong_equivariant",
    "lam2_SPD",
    "inLam_SPD",
    "inLam_cong",
    "inLam_swap",
    "tartar_step_I",
    "sym2_spectral_decomp",
    "rank2_tartar_matrix_I",
    "rank2_tartar_matrix_D",
    "saddle_sign",
    "miracle_P",
    "miracle_Q",
    "miracle_detM1",
    "miracle_detM2",
    "miracle_lens_comb",
    "equal_det_attainment",
    "boundary_attainment_P",
    "boundary_attainment_Q",
    "tartar_M_to_saddle",
    "unlam_identities",
    "interior_attainment_rank3",
    "non_well_ordered_diag_attainment",
    "non_commuting_non_well_ordered_G_closure",
]


def find_lean_binary() -> str:
    env_bin = os.environ.get("LEAN_BIN")
    if env_bin and Path(env_bin).is_file():
        return env_bin
    home = Path.home()
    candidates = [
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe",
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean",
    ]
    for c in candidates:
        if c.is_file():
            return str(c)
    on_path = shutil.which("lean")
    if on_path:
        return on_path
    raise RuntimeError("Could not locate Lean 4 binary. Set LEAN_BIN or install Lean 4.36.0.")


# =============================================================================
# Stage 1: Hygiene Audit
# =============================================================================
def stage1_hygiene_audit() -> None:
    print("[Stage 1] Hygiene audit on NonCommutingGClosure2D.lean ...")
    text = LEAN_FILE.read_text(encoding="utf-8")
    lines = text.splitlines()

    # Check zero external imports
    for idx, line in enumerate(lines, 1):
        if re.match(r"^\s*import\b", line):
            raise AssertionError(f"Forbidden import at line {idx}: {line}")

    # Check zero interactive eval or custom axiom declarations or banned tokens
    banned_words = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "ax" + "iom",
        "#ev" + "al",
        "uns" + "afe",
        "implemented_" + "by",
        "ext" + "ern",
    ]
    for word in banned_words:
        pattern = re.escape(word) if word.startswith("#") else rf"\b{re.escape(word)}\b"
        m = re.search(pattern, text)
        if m:
            line_no = text[: m.start()].count("\n") + 1
            raise AssertionError(f"Disallowed token '{word}' found at line {line_no}")

    print(f"  PASS: {len(lines)} lines, 0 imports, 0 disallowed tokens.")


# =============================================================================
# Stage 2: Lean 4.36.0 Compilation & Axiom Audit
# =============================================================================
def stage2_lean_and_axioms() -> None:
    print("[Stage 2] Compiling NonCommutingGClosure2D.lean and auditing axioms ...")
    lean_bin = find_lean_binary()
    ver = subprocess.run([lean_bin, "--version"], capture_output=True, text=True, check=True)
    print(f"  Lean binary: {ver.stdout.strip()}")

    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = Path(tmpdir)
        olean = tmp / "NonCommutingGClosure2D.olean"

        t0 = time.perf_counter()
        proc = subprocess.run(
            [lean_bin, "-o", str(olean), str(LEAN_FILE)],
            capture_output=True,
            text=True,
        )
        dt = time.perf_counter() - t0
        if proc.returncode != 0:
            print(proc.stdout)
            print(proc.stderr)
            raise AssertionError(f"Lean compilation failed (exit {proc.returncode})")
        if proc.stdout.strip() or proc.stderr.strip():
            raise AssertionError(
                f"Lean compilation emitted unexpected warnings/output:\n{proc.stdout}\n{proc.stderr}"
            )
        print(f"  PASS: Compiled with 0 errors and 0 warnings in {dt:.2f}s.")

        # Audit axioms for all exported theorems
        audit_src = ["import NonCommutingGClosure2D"]
        for thm in MAIN_EXPORTED_THEOREMS:
            audit_src.append(f"#print axioms NonCommutingGClosure2D.{thm}")
        audit_file = tmp / "AuditAxioms.lean"
        audit_file.write_text("\n".join(audit_src) + "\n", encoding="utf-8")

        env = os.environ.copy()
        existing_lp = env.get("LEAN_PATH", "")
        env["LEAN_PATH"] = str(tmp) + (os.pathsep + existing_lp if existing_lp else "")

        proc2 = subprocess.run(
            [lean_bin, str(audit_file)],
            capture_output=True,
            text=True,
            env=env,
        )
        if proc2.returncode != 0:
            print(proc2.stdout)
            print(proc2.stderr)
            raise AssertionError(f"Axiom audit failed (exit {proc2.returncode})")

        flat = re.sub(r"\s+", " ", proc2.stdout).strip()
        pattern = re.compile(
            r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])"
        )
        matches = list(pattern.finditer(flat))
        if len(matches) != len(MAIN_EXPORTED_THEOREMS):
            raise AssertionError(
                f"Expected {len(MAIN_EXPORTED_THEOREMS)} axiom reports, got {len(matches)}\n"
                f"Output:\n{proc2.stdout}"
            )
        for m in matches:
            thm_name = m.group(1)
            ax_str = m.group(2)
            if ax_str is not None:
                axioms = {a.strip() for a in ax_str.split(",") if a.strip()}
                extra = axioms - ALLOWED_AXIOMS
                if extra:
                    raise AssertionError(f"Theorem {thm_name} uses disallowed axioms: {extra}")
        print(
            f"  PASS: All {len(matches)} exported theorems depend only on subsets of "
            f"{sorted(ALLOWED_AXIOMS)}."
        )


# =============================================================================
# Stage 3: Exact Rational Verification of Algebraic Identities
# =============================================================================
def sym_det(A):
    return A[0] * A[2] - A[1] * A[1]


def sym_tr(A):
    return A[0] + A[2]


def sym_sub(A, B):
    return (A[0] - B[0], A[1] - B[1], A[2] - B[2])


def sym_add(A, B):
    return (A[0] + B[0], A[1] + B[1], A[2] + B[2])


def sym_scale(k, A):
    return (k * A[0], k * A[1], k * A[2])


def sym_inv(A):
    d = sym_det(A)
    return (A[2] / d, -A[1] / d, A[0] / d)


def sym_quad(A, nx, ny):
    return A[0] * nx * nx + 2 * A[1] * nx * ny + A[2] * ny * ny


def sym_cong(M, A):
    m00, m01, m10, m11 = M
    a, b, c = A
    return (
        m00 * (a * m00 + b * m01) + m01 * (b * m00 + c * m01),
        m00 * (a * m10 + b * m11) + m01 * (b * m10 + c * m11),
        m10 * (a * m10 + b * m11) + m11 * (b * m10 + c * m11),
    )


def lam2(A, B, p, nx, ny):
    a1, b1, c1 = A
    a2, b2, c2 = B
    qA = sym_quad(A, nx, ny)
    qB = sym_quad(B, nx, ny)
    den = (1 - p) * qA + p * qB
    tx = (a1 - a2) * nx + (b1 - b2) * ny
    ty = (b1 - b2) * nx + (c1 - c2) * ny
    coef = p * (1 - p) / den
    return (
        p * a1 + (1 - p) * a2 - coef * tx * tx,
        p * b1 + (1 - p) * b2 - coef * tx * ty,
        p * c1 + (1 - p) * c2 - coef * ty * ty,
    )


def P_poly(l1, l2, f, L):
    return (
        (f * (l1 - 1) * (l2 - 1) + l1 + l2 - 2) * sym_det(L)
        - (l1 * l2 - 1) * (L[0] + L[2])
        - (f * (l1 - 1) * (l2 - 1) - 2 * l1 * l2 + l1 + l2)
    )


def Q_poly(l1, l2, f, L):
    return (
        (f * (l1 - 1) * (l2 - 1) + l1 * l2 - 1) * sym_det(L)
        - l2 * (l1 * l2 - 1) * L[0]
        - l1 * (l1 * l2 - 1) * L[2]
        - l1 * l2 * (f * (l1 - 1) * (l2 - 1) - l1 * l2 + 1)
    )


def stage3_exact_rational_identities() -> None:
    print("[Stage 3] Exact rational verification of equivariance and 5 Miracle Identities ...")
    rng = random.Random(20261208)

    # 3a. Congruence equivariance of lam2
    for _ in range(30):
        A = (Fraction(rng.randint(2, 9)), Fraction(rng.randint(-1, 1)), Fraction(rng.randint(2, 9)))
        B = (Fraction(rng.randint(2, 9)), Fraction(rng.randint(-1, 1)), Fraction(rng.randint(2, 9)))
        M = (Fraction(2), Fraction(1), Fraction(-1), Fraction(3))
        detM = M[0] * M[3] - M[1] * M[2]
        p = Fraction(rng.randint(1, 5), 7)
        nx, ny = Fraction(rng.randint(1, 4)), Fraction(rng.randint(-3, 3))
        if nx == 0 and ny == 0:
            nx = Fraction(1)
        # m = M^{-T} n
        mx = (M[3] * nx - M[2] * ny) / detM
        my = (-M[1] * nx + M[0] * ny) / detM
        lhs = sym_cong(M, lam2(A, B, p, nx, ny))
        rhs = lam2(sym_cong(M, A), sym_cong(M, B), p, mx, my)
        assert lhs == rhs, f"Equivariance mismatch: {lhs} != {rhs}"

    # 3b. Five Miracle Identities (exact Fraction arithmetic)
    eye = (Fraction(1), Fraction(0), Fraction(1))
    for _ in range(100):
        l1 = Fraction(rng.randint(1, 4), 5)  # in (0, 1)
        l2 = Fraction(rng.randint(6, 15), 5)  # > 1
        f = Fraction(rng.randint(1, 7), 8)
        D = (l1, Fraction(0), l2)
        MA = (f + (1 - f) * l1, Fraction(0), f + (1 - f) * l2)
        L = (
            Fraction(rng.randint(1, 9), 10),
            Fraction(rng.randint(-3, 3), 10),
            Fraction(rng.randint(11, 25), 10),
        )
        dI = sym_det(sym_sub(L, eye))
        dD = sym_det(sym_sub(L, D))
        if dI == 0 or dD == 0:
            continue

        # M1 = (1/f) * ((1-f)*(L - I)^{-1} - (D - I)^{-1})
        M1 = sym_scale(
            Fraction(1) / f,
            sym_sub(sym_scale(1 - f, sym_inv(sym_sub(L, eye))), sym_inv(sym_sub(D, eye))),
        )
        # M2 entries directly (no sqrt needed for tr and det)
        m2a = (Fraction(1) / (1 - f)) * (f * l1 * (L[2] - l2) / dD - l1 / (1 - l1))
        m2c = (Fraction(1) / (1 - f)) * (f * l2 * (L[0] - l1) / dD - l2 / (1 - l2))
        m2b_sq = f * f * l1 * l2 * L[1] * L[1] / ((1 - f) * (1 - f) * dD * dD)
        trM2 = m2a + m2c
        detM2 = m2a * m2c - m2b_sq

        P = P_poly(l1, l2, f, L)
        Q = Q_poly(l1, l2, f, L)
        detMA = sym_det(sym_sub(MA, L))

        # Miracle 1: P = f*(1-l1)*(l2-1)*dI*(Tr(M1) - 1)
        assert P == f * (1 - l1) * (l2 - 1) * dI * (sym_tr(M1) - 1)
        # Miracle 2: Q = (1-f)*(1-l1)*(l2-1)*(-dD)*(Tr(M2) - 1)
        assert Q == (1 - f) * (1 - l1) * (l2 - 1) * (-dD) * (trM2 - 1)
        # Miracle 3: f^2*(1-l1)*(l2-1)*(-dI)*det(M1) = det(M_A - L)
        assert f * f * (1 - l1) * (l2 - 1) * (-dI) * sym_det(M1) == detMA
        # Miracle 4: (1-f)^2*(1-l1)*(l2-1)*(-dD)*det(M2) = l1*l2*det(M_A - L)
        assert (1 - f) * (1 - f) * (1 - l1) * (l2 - 1) * (-dD) * detM2 == l1 * l2 * detMA
        # Miracle 5: (l1*l2 - 1)*det(M_A - L) = f*P + (1-f)*Q
        assert (l1 * l2 - 1) * detMA == f * P + (1 - f) * Q

        # 3c. Un-lamination affine law for Q along a rational Pythagorean unit vector (3/5, 4/5)
        nx, ny = Fraction(3, 5), Fraction(4, 5)
        r1 = (nx * nx, nx * ny, ny * ny)
        qL = sym_quad(L, nx, ny)
        vals = []
        ts = [Fraction(1, 17), Fraction(2, 17), Fraction(3, 17)]
        for t in ts:
            den_t = (1 - t) * (1 - qL * t)
            if den_t == 0:
                break
            Bt = sym_sub(sym_scale(1 - t, sym_inv(sym_sub(L, eye))), sym_scale(t, r1))
            Lpt = sym_add(eye, sym_inv(Bt))
            fpt = (f - t) / (1 - t)
            assert P_poly(l1, l2, fpt, Lpt) * den_t == P
            vals.append(Q_poly(l1, l2, fpt, Lpt) * den_t)
        if len(vals) == 3:
            # Second difference of an affine function at equally spaced points is identically 0
            assert (vals[2] - vals[1]) == (vals[1] - vals[0])
            assert vals[0] - (vals[1] - vals[0]) == Q

    print("  PASS: All exact rational identities (equivariance, 5 Miracles, un-lamination) verified to 0.")


# =============================================================================
# Stage 4: Full Constructive Non-Commuting Rank-<=3 Reconstruction Stress Test
# =============================================================================
def mat2_mul(A, B):
    return (
        A[0] * B[0] + A[1] * B[2],
        A[0] * B[1] + A[1] * B[3],
        A[2] * B[0] + A[3] * B[2],
        A[2] * B[1] + A[3] * B[3],
    )


def mat2_inv(M):
    d = M[0] * M[3] - M[1] * M[2]
    return (M[3] / d, -M[1] / d, -M[2] / d, M[0] / d)


def simultaneous_congruence_float(L1, L2):
    """Returns M in GL_2(R) and (l1, l2) with M L1 M^T = I and M L2 M^T = diag(l1, l2), l1 <= l2."""
    a, b, c = L1
    d = a * c - b * b
    sa = math.sqrt(a)
    sd = math.sqrt(d)
    # Cholesky-like C with C L1 C^T = I
    C = (1.0 / sa, 0.0, -b / (sa * sd), sa / sd)
    S = sym_cong(C, L2)
    # Orthogonal diagonalization of S = (sa_, sb_, sc_)
    sa_, sb_, sc_ = S
    tr = sa_ + sc_
    diff = sa_ - sc_
    disc = math.sqrt(diff * diff + 4.0 * sb_ * sb_)
    l1 = 0.5 * (tr - disc)
    l2 = 0.5 * (tr + disc)
    if abs(sb_) < 1e-15:
        if sa_ <= sc_:
            Q = (1.0, 0.0, 0.0, 1.0)
        else:
            Q = (0.0, 1.0, -1.0, 0.0)
    else:
        vx, vy = sb_, l1 - sa_
        vn = math.hypot(vx, vy)
        ux, uy = vx / vn, vy / vn
        Q = (ux, uy, -uy, ux)
    M = mat2_mul(Q, C)
    return M, l1, l2


def spectral_decomp_2x2(M):
    a, b, c = M
    tr = a + c
    diff = a - c
    disc = math.sqrt(max(0.0, diff * diff + 4.0 * b * b))
    w1 = 0.5 * (tr - disc)
    w2 = 0.5 * (tr + disc)
    if abs(b) < 1e-15:
        if a <= c:
            u1, u2 = (1.0, 0.0), (0.0, 1.0)
        else:
            u1, u2 = (0.0, 1.0), (1.0, 0.0)
    else:
        vx, vy = b, w1 - a
        vn = math.hypot(vx, vy)
        u1 = (vx / vn, vy / vn)
        u2 = (-u1[1], u1[0])
    return w1, w2, u1, u2


def rank2_matrix_I(D, f, M1):
    w1, w2, u1, u2 = spectral_decomp_2x2(M1)
    p2 = 1.0 - f * w2
    p1 = (1.0 - f) / p2
    eye = (1.0, 0.0, 1.0)
    R1 = lam2(D, eye, p2, u2[0], u2[1])
    R2 = lam2(R1, eye, p1, u1[0], u1[1])
    return R2


def rank2_matrix_D(l1, l2, f, M2):
    D = (l1, 0.0, l2)
    w1, w2, u1, u2 = spectral_decomp_2x2(M2)
    p2 = 1.0 - (1.0 - f) * w2
    p1 = f / p2
    # Map unit directions through D^{-1/2}
    s1, s2 = math.sqrt(l1), math.sqrt(l2)
    n2 = (u2[0] / s1, u2[1] / s2)
    n1 = (u1[0] / s1, u1[1] / s2)
    eye = (1.0, 0.0, 1.0)
    R1 = lam2(eye, D, p2, n2[0], n2[1])
    R2 = lam2(R1, D, p1, n1[0], n1[1])
    return R2


def reconstruct_diag(l1, l2, f, L):
    """Exact rank-<=3 laminate reconstruction for 0 < l1 < 1 < l2, l1*l2 >= 1."""
    eye = (1.0, 0.0, 1.0)
    D = (l1, 0.0, l2)
    M1 = sym_scale(1.0 / f, sym_sub(sym_scale(1.0 - f, sym_inv(sym_sub(L, eye))), sym_inv(sym_sub(D, eye))))

    if abs(l1 * l2 - 1.0) < 1e-12 or abs(P_poly(l1, l2, f, L)) < 1e-11:
        return rank2_matrix_I(D, f, M1), 2

    def build_M2(f_, L_):
        s1, s2 = math.sqrt(l1), math.sqrt(l2)
        N = (1.0 / s1, 0.0, 0.0, 1.0 / s2)
        S = sym_sub(sym_cong(N, L_), eye)
        Dinv = sym_sub((1.0 / l1, 0.0, 1.0 / l2), eye)
        return sym_scale(1.0 / (1.0 - f_), sym_sub(sym_scale(f_, sym_inv(S)), sym_inv(Dinv)))

    if abs(Q_poly(l1, l2, f, L)) < 1e-11:
        return rank2_matrix_D(l1, l2, f, build_M2(f, L)), 2

    # Strict interior: rank-3 un-lamination along smaller eigenvector of M1
    w1, _, u1, _ = spectral_decomp_2x2(M1)
    nx, ny = u1
    r1 = (nx * nx, nx * ny, ny * ny)
    th0 = (f * w1) / (1.0 - f + f * w1)
    q0 = Q_poly(l1, l2, f, L)
    qL = sym_quad(L, nx, ny)
    B0 = sym_sub(sym_scale(1.0 - th0, sym_inv(sym_sub(L, eye))), sym_scale(th0, r1))
    L0 = sym_add(eye, sym_inv(B0))
    fp0 = (f - th0) / (1.0 - th0)
    den0 = (1.0 - th0) * (1.0 - qL * th0)
    q1 = Q_poly(l1, l2, fp0, L0) * den0
    c1 = (q1 - q0) / th0
    th_star = -q0 / c1
    assert 0.0 < th_star < th0, f"Root out of range: {th_star} not in (0, {th0})"

    Bs = sym_sub(sym_scale(1.0 - th_star, sym_inv(sym_sub(L, eye))), sym_scale(th_star, r1))
    Ls = sym_add(eye, sym_inv(Bs))
    fps = (f - th_star) / (1.0 - th_star)
    Ls_recon = rank2_matrix_D(l1, l2, fps, build_M2(fps, Ls))
    L_recon = lam2(Ls_recon, eye, 1.0 - th_star, nx, ny)
    return L_recon, 3


def stage4_noncommuting_stress_test() -> None:
    print("[Stage 4] Stress-testing non-commuting, non-well-ordered rank-<=3 reconstruction ...")
    rng = random.Random(20261209)
    max_err = 0.0
    tested = 0

    for idx in range(300):
        # Generate genuinely non-commuting, non-well-ordered SPD pair (L1, L2)
        # First pick eigenvalues 0 < l1 < 1 < l2 (mix of l1*l2 > 1, < 1, and = 1)
        l1 = rng.uniform(0.15, 0.85)
        if idx % 10 == 0:
            l2 = 1.0 / l1  # equal determinant
        elif idx % 3 == 0:
            l2 = rng.uniform(1.05, min(1.0 / l1 - 0.02, 1.9)) if 1.0 / l1 > 1.1 else rng.uniform(1.2, 4.0)
        else:
            l2 = rng.uniform(max(1.2, 1.0 / l1 + 0.1), 5.0)
        f = rng.uniform(0.15, 0.85)

        # Apply a random non-orthogonal congruence M_orig^{-1} so L1 and L2 do NOT commute
        ang = rng.uniform(0.2, 1.3)
        ca, sa = math.cos(ang), math.sin(ang)
        shear = rng.uniform(0.4, 1.5)
        scale1, scale2 = rng.uniform(0.7, 1.8), rng.uniform(0.7, 1.8)
        Minv = (
            scale1 * ca,
            scale1 * sa + shear * scale2 * (-sa),
            scale2 * (-sa),
            scale2 * ca,
        )
        L1 = sym_cong(Minv, (1.0, 0.0, 1.0))
        L2 = sym_cong(Minv, (l1, 0.0, l2))

        # Verify L1 and L2 do NOT commute and L1 - L2 is indefinite (non-well-ordered)
        comm_01 = (L1[0] * L2[1] + L1[1] * L2[2]) - (L2[0] * L1[1] + L2[1] * L1[2])
        assert abs(comm_01) > 1e-6, "Generated pair unexpectedly commuted"
        assert sym_det(sym_sub(L1, L2)) < 0.0, "Generated pair is not non-well-ordered"

        # Simultaneously diagonalize via Theorem 1
        M, lam1, lam2_ = simultaneous_congruence_float(L1, L2)
        M_inv = mat2_inv(M)
        assert 0.0 < lam1 < 1.0 < lam2_

        # If lam1 * lam2_ < 1, swap L1 <-> L2 and f <-> 1 - f
        swapped = False
        if lam1 * lam2_ < 1.0 - 1e-12:
            swapped = True
            M, lam1, lam2_ = simultaneous_congruence_float(L2, L1)
            M_inv = mat2_inv(M)
            f_eff = 1.0 - f
        else:
            f_eff = f

        # Sample a valid target L_diag in the translation-Wiener lens
        if abs(lam1 * lam2_ - 1.0) < 1e-12:
            # Equal det: sample rank-2 with matrix I
            w1 = rng.uniform(0.1, 0.9)
            phi = rng.uniform(0.0, math.pi)
            nx, ny = math.cos(phi), math.sin(phi)
            M1_s = (w1 * nx * nx + (1 - w1) * ny * ny, (2 * w1 - 1) * nx * ny, w1 * ny * ny + (1 - w1) * nx * nx)
            L_diag = rank2_matrix_I((lam1, 0.0, lam2_), f_eff, M1_s)
        else:
            # Sample strictly inside the lens by laminating a boundary point or random rank-3
            t_b = rng.uniform(0.15, 0.85)
            a_lo = 1.0 / (f_eff + (1.0 - f_eff) / lam1)
            a_hi = f_eff + (1.0 - f_eff) * lam1
            c_lo = 1.0 / (f_eff + (1.0 - f_eff) / lam2_)
            c_hi = f_eff + (1.0 - f_eff) * lam2_
            # Build a guaranteed interior point via a random rank-3 laminate, then forget its construction!
            w1 = rng.uniform(0.1, 0.9)
            phi1 = rng.uniform(0.0, math.pi)
            phi2 = rng.uniform(0.0, math.pi)
            th = rng.uniform(0.05, 0.5 * f_eff)
            fp = (f_eff - th) / (1.0 - th)
            n1x, n1y = math.cos(phi1), math.sin(phi1)
            M2_s = (w1 * n1x * n1x + (1 - w1) * n1y * n1y, (2 * w1 - 1) * n1x * n1y, w1 * n1y * n1y + (1 - w1) * n1x * n1x)
            L_b = rank2_matrix_D(lam1, lam2_, fp, M2_s)
            L_diag = lam2(L_b, (1.0, 0.0, 1.0), 1.0 - th, math.cos(phi2), math.sin(phi2))
            assert a_lo - 1e-12 <= L_diag[0] <= a_hi + 1e-12
            assert c_lo - 1e-12 <= L_diag[2] <= c_hi + 1e-12
            assert P_poly(lam1, lam2_, f_eff, L_diag) >= -1e-12
            assert Q_poly(lam1, lam2_, f_eff, L_diag) >= -1e-12

        # Target in the original non-commuting basis:
        L_star_orig = sym_cong(M_inv, L_diag)

        # Reconstruct from scratch using ONLY (L1, L2, f, L_star_orig)
        L_recon_diag, rank = reconstruct_diag(lam1, lam2_, f_eff, L_diag)
        L_recon_orig = sym_cong(M_inv, L_recon_diag)
        err = max(abs(L_recon_orig[k] - L_star_orig[k]) for k in range(3))
        max_err = max(max_err, err)
        assert err < 1e-9, f"Case {idx} (swapped={swapped}, rank={rank}) error too large: {err}"
        tested += 1

    print(f"  PASS: {tested} non-commuting, non-well-ordered instances reconstructed (max err = {max_err:.3e}).")


def main() -> int:
    t_start = time.perf_counter()
    stage1_hygiene_audit()
    stage2_lean_and_axioms()
    stage3_exact_rational_identities()
    stage4_noncommuting_stress_test()
    print(f"\nALL VERIFICATION STAGES PASSED in {time.perf_counter() - t_start:.2f}s.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
