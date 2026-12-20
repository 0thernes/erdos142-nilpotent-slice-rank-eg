# SPDX-License-Identifier: Apache-2.0
"""After lake build, check the exact dependencies of the named declarations."""

import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PERMITTED = {"Classical.choice", "Quot.sound", "propext"}
# Each tuple is sorted. Empty tuples denote declarations with no axioms.
EXPECTED = {
    "GradedSliceRank.tao_slice_rank_diag": ('Classical.choice', 'Quot.sound', 'propext'),
    "GradedSliceRank.wtdPoly_diag_chernoff_cube": ('Classical.choice', 'Quot.sound', 'propext'),
    "GradedSliceRank.tricolored_sum_free_chernoff": ('Classical.choice', 'Quot.sound', 'propext'),
    "GradedSliceRank.ellenberg_gijswijt_F3_sharp": ('Classical.choice', 'Quot.sound', 'propext'),
    "GradedSliceRank.ellenberg_gijswijt_F5_sharp": ('Classical.choice', 'Quot.sound', 'propext'),
    "GradedSliceRank.ellenberg_gijswijt_F7_sharp": ('Classical.choice', 'Quot.sound', 'propext'),
    "GradedSliceRank.ellenberg_gijswijt_universal_saving": ('Classical.choice', 'Quot.sound', 'propext'),
    "GradedSliceRank.torus_reducible_all_dim_exp_decay": ('Classical.choice', 'Quot.sound', 'propext'),
    "GradedSliceRank.ut_no_order_two": ('Classical.choice', 'Quot.sound', 'propext'),
    "GradedSliceRank.unitriangular_graded_chernoff": ('Classical.choice', 'Quot.sound', 'propext'),
    "GradedSliceRank.unitriangular_graded_chernoff_distinct_endpoints": ('Classical.choice', 'Quot.sound', 'propext'),
    "GradedSliceRank.unitriangular_U4_F3_beats_sabatini": ('Classical.choice', 'Quot.sound', 'propext'),
    "GradedSliceRank.unitriangular_U4_F5_beats_sabatini": ('Classical.choice', 'Quot.sound', 'propext'),
    "GradedSliceRank.unitriangular_U5_F3_beats_sabatini": ('Classical.choice', 'Quot.sound', 'propext'),
    "GradedSliceRank.unitriangular_U5_F5_beats_sabatini": ('Classical.choice', 'Quot.sound', 'propext'),
    "GradedSliceRank.unitriangular_U7_F3_beats_sabatini": ('Classical.choice', 'Quot.sound', 'propext'),
    "GradedSliceRank.unitriangular_U8_F3_beats_sabatini": ('Classical.choice', 'Quot.sound', 'propext'),
    "GradedSliceRank.strict_separation_vs_sabatini_class2": (),
    "GradedSliceRank.ut4_palindromic_bch": ('Classical.choice', 'Quot.sound', 'propext'),
    "GradedSliceRank.unitriangular_U4_palindromic_chernoff": ('Classical.choice', 'Quot.sound', 'propext'),
    "GradedSliceRank.unitriangular_U4_F5_palindromic_878066": ('Classical.choice', 'Quot.sound', 'propext'),
    "GradedSliceRank.unitriangular_U4_F7_palindromic_61399": ('Classical.choice', 'Quot.sound', 'propext'),
    "GradedSliceRank.cap9_F3_3_3apFree": ('Classical.choice', 'Quot.sound', 'propext'),
    "GradedSliceRank.ut4_witness_F3_3apFree": ('Classical.choice', 'Quot.sound', 'propext'),
    "GradedSliceRank.ut4_witness_F5_3apFree": ('Classical.choice', 'Quot.sound', 'propext'),
    "GradedSliceRank.order_two_exists_in_U4_F2": ('Classical.choice', 'Quot.sound', 'propext'),
    "GradedSliceRank.ut4_F3_class3_witness": ('Quot.sound', 'propext'),
    "GradedSliceRank.palWt_10_19_not_superadditive": ('Quot.sound', 'propext'),
    "GradedSliceRank.Palomar.ellenberg_gijswijt_F3_sharp": ('Classical.choice', 'Quot.sound', 'propext'),
    "GradedSliceRank.Palomar.ellenberg_gijswijt_F5_sharp": ('Classical.choice', 'Quot.sound', 'propext'),
    "GradedSliceRank.Palomar.ellenberg_gijswijt_F7_sharp": ('Classical.choice', 'Quot.sound', 'propext'),
    "GradedSliceRank.Palomar.ellenberg_gijswijt_universal_saving": ('Classical.choice', 'Quot.sound', 'propext'),
    "GradedSliceRank.Palomar.torus_reducible_all_dim_exp_decay": ('Classical.choice', 'Quot.sound', 'propext'),
    "GradedSliceRank.Palomar.unitriangular_U4_F3_beats_sabatini": ('Classical.choice', 'Quot.sound', 'propext'),
    "GradedSliceRank.Palomar.unitriangular_U5_F3_beats_sabatini": ('Classical.choice', 'Quot.sound', 'propext'),
    "GradedSliceRank.Palomar.unitriangular_U7_F3_beats_sabatini": ('Classical.choice', 'Quot.sound', 'propext'),
    "GradedSliceRank.Palomar.unitriangular_U8_F3_beats_sabatini": ('Classical.choice', 'Quot.sound', 'propext'),
    "GradedSliceRank.Palomar.unitriangular_U4_F5_palindromic_878066": ('Classical.choice', 'Quot.sound', 'propext'),
    "GradedSliceRank.Palomar.unitriangular_U4_F7_palindromic_61399": ('Classical.choice', 'Quot.sound', 'propext'),
}
TARGETS = (
    "GradedSliceRank.Palomar.ellenberg_gijswijt_F3_sharp",
    "GradedSliceRank.Palomar.ellenberg_gijswijt_F5_sharp",
    "GradedSliceRank.Palomar.ellenberg_gijswijt_F7_sharp",
    "GradedSliceRank.Palomar.ellenberg_gijswijt_universal_saving",
    "GradedSliceRank.Palomar.torus_reducible_all_dim_exp_decay",
    "GradedSliceRank.Palomar.unitriangular_U4_F3_beats_sabatini",
    "GradedSliceRank.Palomar.unitriangular_U5_F3_beats_sabatini",
    "GradedSliceRank.Palomar.unitriangular_U7_F3_beats_sabatini",
    "GradedSliceRank.Palomar.unitriangular_U8_F3_beats_sabatini",
    "GradedSliceRank.Palomar.unitriangular_U4_F5_palindromic_878066",
    "GradedSliceRank.Palomar.unitriangular_U4_F7_palindromic_61399",
)
REPORT = re.compile(
    r"'([A-Za-z0-9_.]+)'\s+(?:depends\s+on\s+axioms:\s*\[([^\]]+)\]"
    r"|does\s+not\s+depend\s+on\s+any\s+axioms)"
)


def verify(text):
    """Reject unknown, missing, repeated or malformed reports, including wrapped lines."""
    seen = set()
    end = 0
    for match in REPORT.finditer(text):
        if text[end:match.start()].strip():
            raise ValueError(f"unexpected output near {text[end:end+100]!r}")
        end = match.end()
        name, deps = match.groups()
        if name not in EXPECTED or name in seen:
            raise ValueError(f"unexpected or repeated declaration {name}")
        actual = tuple(sorted(a.strip() for a in deps.split(","))) if deps else ()
        if set(actual) - PERMITTED or actual != EXPECTED[name]:
            raise ValueError(f"{name} expected {EXPECTED[name]}, got {actual}")
        seen.add(name)
    if text[end:].strip():
        raise ValueError(f"unexpected output near {text[end:end+100]!r}")
    if seen != EXPECTED.keys():
        raise ValueError(f"missing reports for {sorted(EXPECTED.keys() - seen)}")


def main():
    config = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    if sorted(config["theorem_names"]) != sorted(TARGETS) or not set(TARGETS) <= EXPECTED.keys():
        raise ValueError("comparator target list changed")
    if sorted(config["permitted_axioms"]) != sorted(PERMITTED):
        raise ValueError("comparator axiom policy changed")
    source = (ROOT / "VerifyAxioms.lean").read_text(encoding="utf-8")
    commands = re.findall(r"^#print axioms (\S+)", source, re.MULTILINE)
    if sorted(commands) != sorted(EXPECTED):
        raise ValueError("VerifyAxioms.lean declaration list changed")
    run = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "VerifyAxioms.lean"],
        cwd=ROOT, stdout=subprocess.PIPE, encoding="utf-8",
    )
    print(run.stdout, end="")
    run.check_returncode()
    verify(run.stdout)
    print(f"Verified {len(EXPECTED)} exact dependency reports including {len(TARGETS)} comparator targets.")


if __name__ == "__main__":
    main()
