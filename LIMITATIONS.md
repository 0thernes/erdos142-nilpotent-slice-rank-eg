# Honest Verification Boundaries and Limitations — Pillar 1 (`01_Graded_SliceRank_Nilpotent_EG`)

- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA, ORCID [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648))
- **Peer Review Status:** *Not peer reviewed.*

## Technical Boundaries

- All 11 Palomar targets are completely unconditional in Lean 4.35.0; asymptotic `d -> infinity` limit fractions (`~0.6754` vs Sabatini's `2/3`) in the paper are marked clearly as numerical reference projections.
- Erdos Problem #142 (asymptotic formula for integer `r_k(N)`) remains open; finite-group cap-set / unitriangular bounds do not resolve integer `r_k(N)`.
- The [historical report](audit_artifacts/six_kernel_report.json) records three Lean tool invocations and three separate external checkers. The additional `lean4lean` invocation failed with an incompatible header. No successful check is inferred from that failure.
- The historical tamper test checked only for a nonzero status. The current control proves the true comparison and then requires the precise diagnostic for its false reversal. This checks the environment and the chosen arithmetic example. It does not establish equivalence of all statements.
- The finite Lean inequalities retain their constants. The paper separately explains how Cartesian powers remove a fixed prefactor. Floating-point projections for large matrix dimensions are numerical illustrations.

## AI assistance

Large language models assisted with mathematical research, Lean source, verification scripts and manuscript preparation. This repository records the checks and their limitations. It has not undergone independent peer review.
