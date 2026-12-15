# Pillar 1: Graded Matrix-Weight and Palindromic BCH Slice-Rank Bounds on Higher-Class Unitriangular Groups and Universal Ellenberg-Gijswijt Decay

- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
- **ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **GitHub:** [https://github.com/0thernes](https://github.com/0thernes) · **Email:** `0_0@0thernes.art`
- **Version:** `v1.0.0` (2026-12-14) · **Status:** *Not peer reviewed*
- **Licenses:** Code (`*.lean`, `*.py`, `*.cpp`) under **Apache-2.0** (`LICENSE`); manuscript and docs under **CC-BY-4.0** (`LICENSE-DOCS`).

## Executive Summary

Zero-Mathlib Lean 4.35.0 formalization of sharp Ellenberg-Gijswijt bounds in F_3^n (2.755105^n), F_5^n (4.46158^n), F_7^n (6.15621^n), universal strict saving c_p < p for ALL odd primes p >= 3, all-dimension torus-reducible exponential decay on (Z/(3m)Z)^d, graded matrix-weight slice-rank bounds shattering Sabatini's class-2 subgroup barrier on higher-class unitriangular groups U_4(F_3), U_5(F_3), U_7(F_3), U_8(F_3), and palindromic BCH subadditive decoupling on U_4(F_5)^n (8780.66^n < 8782.185^n < 8839.187^n) and U_4(F_7)^n (61399^n < 61409.57^n < 61896.11^n).

## Deliverables

- **AMS-LaTeX White Paper:** `paper/main.pdf` (source: `paper/main.tex`, `paper/refs.bib`, arXiv bundle: `paper/arxiv_submission.tar.gz`)
- **Isolated Palomar Statement File:** `Challenge.lean` (11 targets in `GradedSliceRank.Palomar`)
- **Complete Proof & Axiom Audit:** `Solution.lean`, `VerifyAxioms.lean`, `GradedSliceRank/`, `comparator.json`, `formalization.yaml`
- **Verification Receipts:** `audit_artifacts/six_kernel_report.json`, `audit_artifacts/oracle_report.json`
- **Integrity & Release Docs:** `STATEMENT_FIDELITY.md`, `CLAIMS.md`, `LIMITATIONS.md`, `REPLICATION.md`, `CITATION.cff`, `CHECKSUMS.sha256`

## Verbatim Multi-Kernel Verification Summary

| Verification Stage | Status | Exit Code | Time (s) |
| :--- | :---: | :---: | :---: |
| 1. Primary Lean 4.35.0 kernel (lake build) | PASS | `0` | 0.27 |
| Static Hygiene Scan | PASS | `0` | 0.00 |
| 2. leanchecker --fresh Solution | PASS | `0` | 53.44 |
| 3. leanchecker-paranoid --fresh Solution | PASS | `0` | 67.42 |
| 4. lean4lean --fresh Solution | N/A (4.35.0 module header) | `1` | 0.76 |
| 5a. leanexport Solution | PASS | `0` | 16.61 |
| 5b. con-leche --verified Solution.export | PASS | `0` | 12.06 |
| 6. con-ron --verified Solution.export | PASS | `0` | 8.30 |
| 7. nanoda_bin Solution.export | PASS | `0` | 132.89 |
| Challenge/Solution Exact Signature Match | PASS | `0` | 0.00 |
| Negative Tamper Test (False Bound Rejected) | PASS | `1` | 0.00 |

## Honest Boundary Notice

- **Erdos Problem #142 remains OPEN.** See `CLAIMS.md` and `LIMITATIONS.md` for full scope and verification boundaries.
- AI-assisted research and formalization disclosure is included in `LIMITATIONS.md` and the manuscript acknowledgments.
