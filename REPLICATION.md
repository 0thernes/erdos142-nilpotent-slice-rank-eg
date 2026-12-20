# Reproduce the checks

[CITATION.cff](CITATION.cff) and [VERSION](VERSION) identify the original 1.0.0 edition. The subsequent [software release v1.0.1](https://github.com/0thernes/erdos142-nilpotent-slice-rank-eg/releases/tag/v1.0.1) points to [commit 26f18aa7ae](https://github.com/0thernes/erdos142-nilpotent-slice-rank-eg/tree/26f18aa7ae23cd5576eda9f2f85a84908d1af149). The revised paper and replay checks on this branch postdate those tags. Include the commit you actually verified when reporting results.

## Standard verification

Use Python 3.11 or later and the Lean version pinned in `lean-toolchain`. Run these commands at the repository root. Linux CI checks the full tracked-file manifest before building.

```sh
python3 -B scripts/test_dependencies.py
python3 -B -O scripts/test_replay.py
python3 -B scripts/oracle_verify.py
python3 -B scripts/verify_six_kernels.py --core
```

The numerical checker uses Python assertions and refuses optimized mode. The separate regression tests run in optimized mode to make sure the Lean driver still enforces all required checks. The numerical output goes to `.lake/verification/oracle_report.json`. The finite Lean inequalities retain their constants. The paper separately explains how Cartesian powers remove a fixed prefactor. Floating-point projections for large matrix dimensions are numerical illustrations.

The core command screens source text, compares target headers, builds the project, checks named dependencies and runs a paired test. Both snippets import `GradedSliceRank`. Lean must prove the true comparison before it rejects the reversed comparison with the expected `decide` diagnostic. Finally the script runs `leanchecker --fresh` on `GradedSliceRank` and `Solution`. A tool error fails the run.

## Additional tools

For the extended run, install compatible versions of `leanchecker-paranoid`, `leanexport`, `con-leche`, `con-ron` and `nanoda_bin` on the PATH available to `lake env`.

```sh
python3 -B scripts/verify_six_kernels.py
```

The filename is historical. The Lean build, `leanchecker` and `leanchecker-paranoid` use the Lean kernel. The extended run also sends a newly generated export to the three external programs. NanoDa is configured to reject unpermitted axioms. Adding `--lean4lean` explicitly requires an additional successful run of that checker. A missing requested program, a timeout or a failed check is a failure.

Use the command exit status and the steps in `.lake/verification/replay.json`. The file starts with `passed` set to false and only changes to true after all requested checks have run. Logs under `audit_artifacts/` describe historical experiments. The archived `lean4lean` failure and the old nonzero-exit tamper result do not count as successful independent verification.

## Paper

The revised [paper](paper/main.pdf) and [source archive](paper/arxiv_submission.tar.gz) are provided together. To rebuild in an isolated working copy with Tectonic and the required TeX resources, run the following in `paper/`.

```sh
tectonic --keep-intermediates --keep-logs main.tex
```

The PDF build can vary by TeX distribution and timestamps. Compare content and layout separately from the integrity check on the distributed files.

## Verify the tracked tree

Use a clean Linux checkout of the revision you intend to test. Run these commands from the repository root before rebuilding any artifacts.

```bash
set -euo pipefail
git ls-files -z -- ':!CHECKSUMS.sha256' | LC_ALL=C sort -z | xargs -0 -r sha256sum -- | diff -u CHECKSUMS.sha256 -
```

The comparison includes every tracked file except `CHECKSUMS.sha256` itself. A missing, duplicate, extra or altered entry changes the output. An empty diff and exit code zero mean that the contents agree. Verify the commit independently to establish provenance.
