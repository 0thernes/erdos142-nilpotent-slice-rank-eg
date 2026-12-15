# Honest Verification Boundaries and Limitations — Pillar 1 (`01_Graded_SliceRank_Nilpotent_EG`)

- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA, ORCID [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648))
- **Peer Review Status:** *Not peer reviewed.*

## Technical Boundaries

- All 11 Palomar targets are completely unconditional in Lean 4.35.0; asymptotic `d -> infinity` limit fractions (`~0.6754` vs Sabatini's `2/3`) in the paper are marked clearly as numerical reference projections.
- Erdos Problem #142 (asymptotic formula for integer `r_k(N)`) remains open; finite-group cap-set / unitriangular bounds do not resolve integer `r_k(N)`.
- Bundled `lean4lean` fails with `incompatible header` on Lean 4.35.0 `module` `.olean` files and is reported honestly as `N/A`; all five other independent kernel verifiers pass.

## AI-Assistance Disclosure

Large language models assisted in proof engineering, computational verification scripting,
Lean 4 coding, and AMS-LaTeX typesetting. Every formal Lean theorem was checked by the
Lean 4.35.0 kernel and four additional independent kernel verifiers (`leanchecker`,
`leanchecker-paranoid`, `con-leche --verified`, `con-ron --verified`, and `nanoda_bin`),
and independently cross-checked by exact computational oracle scripts.
