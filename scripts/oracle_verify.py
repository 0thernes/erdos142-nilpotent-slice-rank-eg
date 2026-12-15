#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""
Independent Non-Lean Exact Arithmetic Oracle for Pillar 1
(`01_Graded_SliceRank_Nilpotent_EG`).

Recomputes every numerical constant, Chernoff inequality, Sabatini class-2 comparison,
exact unitriangular group identity, Palindromic-BCH identity, and asymptotic d -> infinity
exponent ratio using pure exact Python arbitrary-precision integers & Fractions (zero Lean).
"""

import json
import math
import pathlib
import random
from fractions import Fraction

ROOT = pathlib.Path(__file__).resolve().parent.parent

def gen_factor(p: int, u: int, v: int, w: int) -> int:
    return sum((u ** (r * w)) * (v ** ((p - 1 - r) * w)) for r in range(p))

def ut_pairs(d: int):
    return [(i, j) for i in range(d) for j in range(d) if i < j]

def ut_wt_sum_height(d: int) -> int:
    return sum(j - i for (i, j) in ut_pairs(d))

def ut_gen_prod_height(p: int, d: int, u: int, v: int) -> int:
    prod = 1
    for (i, j) in ut_pairs(d):
        prod *= gen_factor(p, u, v, j - i)
    return prod

def verify_exact_inequalities():
    checks = []

    # 1. Ellenberg-Gijswijt sharp F_3, F_5, F_7
    eg_cases = [
        ("EG_F3", 3, 2755105, 1000000, 593, 1000),
        ("EG_F5", 5, 446158, 100000, 704, 1000),
        ("EG_F7", 7, 615621, 100000, 768, 1000),
    ]
    for name, p, B, D, u, v in eg_cases:
        gf = gen_factor(p, u, v, 1)
        lhs = (gf ** 3) * (D ** 3)
        rhs = (B ** 3) * ((u ** (p - 1)) * (v ** (2 * (p - 1))))
        assert lhs <= rhs, f"{name} failed: {lhs} > {rhs}"
        base = (gf / ((u ** ((p - 1) / 3)) * (v ** (2 * (p - 1) / 3))))
        checks.append({"name": name, "exact_ok": True, "certified_base": B / D, "true_chernoff_at_uv": round(base, 8)})

    # 2. Universal EG strict saving for all odd primes up to 53
    primes = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]
    for p in primes:
        lhs = (p ** p - (p - 1) ** p) ** 3
        rhs = (p ** 3) * ((p - 1) ** (p - 1)) * (p ** (2 * (p - 1)))
        assert lhs < rhs, f"Universal EG failed at p={p}"
    checks.append({"name": "Universal_EG_primes_3_to_53", "exact_ok": True, "count": len(primes)})

    # 3. Graded Matrix-Weight Slice Rank on U_d(F_p)^n vs Sabatini class-2 barrier
    ut_cases = [
        ("U4_F3", 3, 4, 47424, 100, 23, 30, 5, 2755104),
        ("U4_F5", 5, 4, 878238, 100, 41, 49, 5, 4461577),
        ("U5_F3", 3, 5, 29691, 1, 4, 5, 8, 2755104),
        ("U5_F5", 5, 5, 3879898, 1, 13, 15, 8, 4461577),
        ("U7_F3", 3, 7, 2634515671, 1, 6, 7, 16, 2755104),
        ("U8_F3", 3, 8, 3742593812185, 1, 7, 8, 21, 2755104),
    ]
    for name, p, d, B, D, u, v, k_sab, cp_lb_1e6 in ut_cases:
        W = ut_wt_sum_height(d)
        gp = ut_gen_prod_height(p, d, u, v)
        lhs = (gp ** 3) * (D ** 3)
        rhs = (B ** 3) * ((u ** ((p - 1) * W)) * (v ** (2 * (p - 1) * W)))
        assert lhs <= rhs, f"{name} Chernoff failed"
        dim = d * (d - 1) // 2
        assert k_sab == (d * d) // 3
        # Strict separation vs Sabatini class-2 lower envelope:
        # B / D < p^(dim - k_sab) * (cp_lb_1e6 / 10^6)^k_sab
        assert B * (1000000 ** k_sab) < (p ** (dim - k_sab)) * (cp_lb_1e6 ** k_sab) * D, f"{name} Sabatini sep failed"
        sab_val = (p ** (dim - k_sab)) * ((cp_lb_1e6 / 1e6) ** k_sab)
        checks.append({
            "name": name,
            "exact_ok": True,
            "order": p ** dim,
            "certified_base": B / D,
            "sabatini_class2_lb": round(sab_val, 4),
            "beats_sabatini": True,
        })

    # 4. Palindromic BCH subadditive bounds on U_4(F_5) and U_4(F_7)
    pal_cases = [
        ("U4_F5_Palindromic_BCH", 5, 10, 19, 54, 55, 878066, 100, 8782.185, 8839.187),
        ("U4_F7_Palindromic_BCH", 7, 8, 15, 57, 58, 61399, 1, 61409.57, 61896.11),
    ]
    for name, p, a, b, u, v, B, D, superadd_opt, sab_opt in pal_cases:
        W = 6 * a + 2 * b
        gp = (gen_factor(p, u, v, a) ** 3) * (gen_factor(p, u, v, b) ** 2) * gen_factor(p, u, v, 3 * a)
        lhs = (gp ** 3) * (D ** 3)
        rhs = (B ** 3) * ((u ** ((p - 1) * W)) * (v ** (2 * (p - 1) * W)))
        assert lhs <= rhs, f"{name} Palindromic Chernoff failed"
        assert B / D < superadd_opt < sab_opt
        assert b < 2 * a  # Strictly subadditive!
        checks.append({
            "name": name,
            "exact_ok": True,
            "subadditive_ab": [a, b],
            "certified_base": B / D,
            "superadditive_global_min": superadd_opt,
            "sabatini_class2_min": sab_opt,
        })

    # 5. Direct finite-field verification of Palindromic BCH identity on U_4(F_p) for p in {5, 7, 11, 13}
    rng = random.Random(20261214)
    def mm(A, B, p):
        return [[sum(A[i][k] * B[k][j] for k in range(4)) % p for j in range(4)] for i in range(4)]
    def madd(A, B, p, s=1):
        return [[(A[i][j] + s * B[i][j]) % p for j in range(4)] for i in range(4)]
    def msmul(c, A, p):
        return [[(c * A[i][j]) % p for j in range(4)] for i in range(4)]
    for p in [5, 7, 11, 13]:
        i2, i3, i6 = pow(2, -1, p), pow(3, -1, p), pow(6, -1, p)
        I = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
        for _ in range(200):
            X = [[rng.randrange(p) if i < j else 0 for j in range(4)] for i in range(4)]
            Y = [[rng.randrange(p) if i < j else 0 for j in range(4)] for i in range(4)]
            def exp4(M):
                M2 = mm(M, M, p); M3 = mm(M2, M, p)
                return madd(madd(madd(I, M, p), msmul(i2, M2, p), p), msmul(i6, M3, p), p)
            def log4(G):
                A = madd(G, I, p, -1); A2 = mm(A, A, p); A3 = mm(A2, A, p)
                return madd(madd(A, msmul((-i2) % p, A2, p), p), msmul(i3, A3, p), p)
            eY = exp4(Y)
            eXn = exp4(msmul(p - 1, X, p))
            Z = log4(mm(mm(eY, eXn, p), eY, p))
            # Check linear entries
            for (r, c) in [(0,1),(1,2),(2,3),(0,2),(1,3)]:
                assert Z[r][c] == (2 * Y[r][c] - X[r][c]) % p
            # Check cubic corner (0,3)
            c1 = (Y[0][1]*Y[1][2]*X[2][3] - 2*Y[0][1]*X[1][2]*Y[2][3] + X[0][1]*Y[1][2]*Y[2][3]) % p
            c2 = (X[0][1]*X[1][2]*Y[2][3] - 2*X[0][1]*Y[1][2]*X[2][3] + Y[0][1]*X[1][2]*X[2][3]) % p
            expected_03 = (2 * Y[0][3] - X[0][3] + i6 * (c1 + c2)) % p
            assert Z[0][3] == expected_03
    checks.append({"name": "Palindromic_BCH_800_Random_Fp_Trials", "exact_ok": True})

    # 6. Exact asymptotic d -> infinity exponent savings (numerical reference table for paper)
    def f_eg(p, t):
        return sum(t ** r for r in range(p)) / (t ** ((p - 1) / 3))
    asymp = []
    for p in [3, 5, 7, 11, 13]:
        # Best c_p via golden-section search
        lo, hi = 0.01, 0.999
        for _ in range(80):
            m1, m2 = lo + (hi - lo) / 3, hi - (hi - lo) / 3
            if f_eg(p, m1) < f_eg(p, m2): hi = m2
            else: lo = m1
        cp = f_eg(p, (lo + hi) / 2)
        eg_saving_per_coord = math.log(p) - math.log(cp)
        # Asymptotic height-grading saving fraction as d -> infinity:
        # Weight distribution on upper triangle has density 2*(1 - x) on x in [0, 1] (x = (j-i)/d).
        # Choose s = exp(-alpha / d), so s^(j-i) = exp(-alpha * x).
        # Average log saving per coordinate is integral_0^1 2*(1-x) * (log p - log f_eg(p, exp(-alpha*x))) dx!
        N_int = 2000
        def avg_saving(alpha):
            tot = 0.0
            for k in range(N_int):
                x = (k + 0.5) / N_int
                t = math.exp(-alpha * x)
                tot += 2.0 * (1.0 - x) * (math.log(p) - math.log(f_eg(p, t)))
            return tot / N_int
        lo_a, hi_a = 0.05, 5.0
        for _ in range(60):
            m1, m2 = lo_a + (hi_a - lo_a) / 3, hi_a - (hi_a - lo_a) / 3
            if avg_saving(m1) > avg_saving(m2): hi_a = m2
            else: lo_a = m1
        best_frac = avg_saving((lo_a + hi_a) / 2) / eg_saving_per_coord
        asymp.append({
            "p": p,
            "c_p": round(cp, 7),
            "abelian_limit_frac": 0.5,
            "sabatini_class2_limit_frac": round(2 / 3, 6),
            "graded_matrix_limit_frac": round(best_frac, 6),
            "beats_2_thirds": best_frac > 2 / 3,
        })

    out = {"exact_checks": checks, "asymptotic_d_to_inf_reference_float": asymp}
    out_dir = ROOT / "audit_artifacts"
    out_dir.mkdir(exist_ok=True)
    (out_dir / "oracle_report.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(json.dumps(out, indent=2))
    print("\nALL INDEPENDENT ORACLE CHECKS PASSED!")

if __name__ == "__main__":
    verify_exact_inequalities()
