#!/usr/bin/env python3
"""Bounded exact diagnostics for the elementary reset proof in reader §4.1.

This script checks algebra, finite reset schedules, and source preservation.
It does not simulate a distribution or establish the infinite-process proof.
Only its JSON result is written; paper/ and source/ are read-only inputs.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import platform
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path
from zipfile import ZipFile

import sympy as sp


REVIEW = Path(__file__).resolve().parent
ROOT = REVIEW.parent.parent
RESULT = REVIEW / "reset_algebra_results.json"
PARSER = argparse.ArgumentParser(description=__doc__)
PARSER.add_argument("--skip-preservation", action="store_true", help="Run algebra and reset enumeration only; mark source preservation as not rerun.")
ARGS = PARSER.parse_args()


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


checks: list[dict] = []


def check(group: str, name: str, passed: bool, **details) -> None:
    checks.append({"group": group, "name": name, "passed": bool(passed), **details})


def identity(group: str, name: str, left, right) -> None:
    difference = left - right
    if isinstance(difference, sp.MatrixBase):
        residuals = [sp.simplify(entry) for entry in difference]
    else:
        residuals = [sp.simplify(difference)]
    check(
        group,
        name,
        all(entry == 0 for entry in residuals),
        left=str(left),
        right=str(right),
        scalar_equations=len(residuals),
        exact_residuals=[str(entry) for entry in residuals],
    )


sqrt5 = sp.sqrt(5)
beta = (1 + sqrt5) / 2
q = sp.simplify(1 / beta)
r = -q
D = sp.Matrix([[1, 1], [1, 0]])
M = sp.Matrix([[2, 1], [1, 1]])
P = sp.Matrix([[q, q**2], [1, 0]])
pi = sp.Matrix([[1 / (1 + q**2), q**2 / (1 + q**2)]])
H = sp.Matrix([[beta, -r], [1, -1]]) / sqrt5

check("quadratic_field", "q is strictly between zero and one", bool(q > 0) and bool(q < 1))
check("quadratic_field", "beta > 1 and r < 0", bool(beta > 1) and bool(r < 0))
identity("quadratic_field", "q + q^2 = 1", q + q**2, sp.Integer(1))
identity("quadratic_field", "beta q = 1", beta * q, sp.Integer(1))
identity("quadratic_field", "1 - q = q^2", 1 - q, q**2)
identity("quadratic_field", "beta = 1 + q", beta, 1 + q)
identity("quadratic_field", "D^2 = M", D**2, M)

reset_P = sp.Matrix([[q, 1 - q], [q + (1 - q), 0]])
identity("markov_chain", "reset rule has the stated transition matrix", reset_P, P)
identity("markov_chain", "P has unit row sums", P * sp.ones(2, 1), sp.ones(2, 1))
identity("markov_chain", "stationary weights sum to one", sum(pi), sp.Integer(1))
identity("markov_chain", "pi P = pi", pi * P, pi)
identity("markov_chain", "detailed balance", sp.diag(*pi) * P, P.T * sp.diag(*pi))
identity("markov_chain", "pi_0 q^2 = pi_1", pi[0] * q**2, pi[1])

identity("linear_map", "H(1,1) = (1,0)", H * sp.ones(2, 1), sp.Matrix([1, 0]))
identity("linear_map", "H diag(beta,r) = D H", H * sp.diag(beta, r), D * H)
identity("linear_map", "det H = -1/sqrt(5)", H.det(), -1 / sqrt5)
identity("linear_map", "abs(det H) = 1/sqrt(5)", sp.Abs(H.det()), 1 / sqrt5)
identity(
    "linear_map",
    "observable row (1,2) H(x,-u) has coefficients (beta,q)",
    sp.Matrix([[1, 2]]) * H * sp.diag(1, -1),
    sp.Matrix([[beta, q]]),
)
x, z, digit = sp.symbols("x z digit", real=True)
identity(
    "linear_map",
    "coordinate recurrences give the torus orbit modulo an integer vector",
    H * sp.Matrix([beta * x - digit, r * z - digit]),
    D * H * sp.Matrix([x, z]) - digit * sp.Matrix([1, 0]),
)

# Every endpoint calculation below is exact in Q(sqrt(5)).  Multiplication
# by r < 0 reverses interval endpoints.
I0 = sp.Matrix([0, q])
I1 = sp.Matrix([q, 1])
U0 = sp.Matrix([-1, beta])
U1 = sp.Matrix([-1, q])


def length(interval):
    return sp.simplify(interval[1] - interval[0])


def affine_interval(interval, scale, offset=0):
    if bool(scale < 0):
        return sp.Matrix([offset + scale * interval[1], offset + scale * interval[0]])
    return sp.Matrix([offset + scale * interval[0], offset + scale * interval[1]])


qI0 = affine_interval(I0, q)
qI1 = affine_interval(I1, q)
q1I0 = affine_interval(I0, q, q)
rU0 = affine_interval(U0, r)
one_rU1 = affine_interval(U1, r, 1)
identity("interval_recurrences", "q I0 endpoints", qI0, sp.Matrix([0, q**2]))
identity("interval_recurrences", "q I1 endpoints", qI1, sp.Matrix([q**2, q]))
identity("interval_recurrences", "q I0 and q I1 meet at a shared endpoint", qI0[1], qI1[0])
identity("interval_recurrences", "q I0 union q I1 covers I0 endpoints", sp.Matrix([qI0[0], qI1[1]]), I0)
identity("interval_recurrences", "q(1 + I0) = I1 endpoints", q1I0, I1)
identity("interval_recurrences", "q I0 weight in I0 = q", length(qI0) / length(I0), q)
identity("interval_recurrences", "q I1 weight in I0 = q^2", length(qI1) / length(I0), q**2)
identity("interval_recurrences", "q(1+I0) weight in I1 = 1", length(q1I0) / length(I1), sp.Integer(1))
identity("interval_recurrences", "r U0 endpoints", rU0, sp.Matrix([-1, q]))
identity("interval_recurrences", "1 + r U1 endpoints", one_rU1, sp.Matrix([q, beta]))
identity("interval_recurrences", "r U0 and 1+r U1 meet at a shared endpoint", rU0[1], one_rU1[0])
identity("interval_recurrences", "r U0 union (1+r U1) covers U0 endpoints", sp.Matrix([rU0[0], one_rU1[1]]), U0)
identity("interval_recurrences", "r U0 = U1 endpoints", rU0, U1)
identity("interval_recurrences", "r U0 weight in U0 = q", length(rU0) / length(U0), q)
identity("interval_recurrences", "1+r U1 weight in U0 = q^2", length(one_rU1) / length(U0), q**2)
identity("interval_recurrences", "r U0 weight in U1 = 1", length(rU0) / length(U1), sp.Integer(1))

areas = [length(I0) * length(U0), length(I1) * length(U1)]
identity("rectangle_weights", "rectangle zero has area beta", areas[0], beta)
identity("rectangle_weights", "rectangle one has area q", areas[1], q)
identity("rectangle_weights", "total rectangle area = sqrt(5)", sum(areas), sqrt5)
identity("rectangle_weights", "pi_0 / area_0 = 1/sqrt(5)", pi[0] / areas[0], 1 / sqrt5)
identity("rectangle_weights", "pi_1 / area_1 = 1/sqrt(5)", pi[1] / areas[1], 1 / sqrt5)
identity("rectangle_weights", "stationary weights equal normalized rectangle areas", pi, sp.Matrix([[areas[0] / sqrt5, areas[1] / sqrt5]]))

# Check the numerical coefficient in the displayed deterministic error bound;
# this is not a verification of conditional expectations or probability tails.
identity(
    "error_coefficients",
    "geometric-tail and sine coefficient = 4*pi*beta after factoring q^m",
    2 * sp.pi * (beta * q**2 + q) / (1 - q),
    4 * sp.pi * beta,
)
for m in (1, 2, 3):
    identity("error_coefficients", f"(1-q)^m = q^(2m) for m={m}", (1 - q) ** m, q ** (2 * m))


def run_chain(initial_digit: int, positions: list[int], schedule: tuple[int, ...]) -> dict[int, int]:
    current = initial_digit
    values = {}
    for position, reset in zip(positions, schedule, strict=True):
        current = 0 if reset else 1 - current
        values[position] = current
    return values


enumerations = []
for m in (1, 2, 3):
    # n=0 is a representative index; the finite recurrence depends only on
    # offsets.  No inference about the stationary distribution is made.
    n = 0
    positions = list(range(n - 2 * m, n + 2 * m + 2))
    retained = list(range(n - m, n + m + 1))
    paired_positions = [a for i in range(-m, m + 1) for a in (2 * i, 2 * i + 1)]
    schedule_count = 0
    early_reset_count = 0
    starting_digit_cases = 0
    checked_digit_cases = 0
    retained_comparisons = 0
    violations = []
    for schedule in itertools.product((0, 1), repeat=len(positions)):
        schedule_count += 1
        early_reset = any(schedule[:m])
        early_reset_count += int(early_reset)
        provisional = run_chain(0, positions, schedule)
        for initial_digit in (0, 1):
            starting_digit_cases += 1
            original = run_chain(initial_digit, positions, schedule)
            if early_reset:
                checked_digit_cases += 1
                for index in retained:
                    retained_comparisons += 1
                    if original[index] != provisional[index]:
                        violations.append({"schedule": schedule, "initial_digit": initial_digit, "index": index})
    expected_schedule_count = 2 ** (4 * m + 2)
    expected_early_reset_count = (2**m - 1) * 2 ** (3 * m + 2)
    data = {
        "m": m,
        "n": n,
        "window_indices": positions,
        "early_reset_indices": positions[:m],
        "retained_indices": retained,
        "schedule_count": schedule_count,
        "expected_schedule_count": expected_schedule_count,
        "early_reset_schedule_count": early_reset_count,
        "expected_early_reset_schedule_count": expected_early_reset_count,
        "no_early_reset_schedule_count": schedule_count - early_reset_count,
        "starting_digit_cases": starting_digit_cases,
        "early_reset_starting_digit_cases_checked": checked_digit_cases,
        "retained_index_comparisons": retained_comparisons,
        "violation_count": len(violations),
        "first_violations": violations[:5],
    }
    enumerations.append(data)
    check("reset_enumeration", f"m={m}: paired window and retained index coverage", positions == paired_positions and set(retained) <= set(positions))
    check("reset_enumeration", f"m={m}: all schedules and both starting digits enumerated", schedule_count == expected_schedule_count and starting_digit_cases == 2 * expected_schedule_count)
    check("reset_enumeration", f"m={m}: early reset event counted exactly", early_reset_count == expected_early_reset_count)
    check("reset_enumeration", f"m={m}: every retained digit agrees on early-reset event", not violations)

def run_preservation() -> dict:
    manifest_path = REVIEW / "before_hashes.json"
    archive_path = REVIEW / "before.zip"
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    preservation = {"manifest_count": len(manifest), "archive_sha256": digest(archive_path.read_bytes()), "manifest_sha256": digest(manifest_path.read_bytes())}
    with ZipFile(archive_path) as archive:
        names = [name for name in archive.namelist() if not name.endswith("/")]
        archived = {name: archive.read(name) for name in names}
        archive_manifest_mismatches = [name for name, data in archived.items() if manifest.get(name) != digest(data)]
        check("preservation", "every archived snapshot file matches its before manifest hash", not archive_manifest_mismatches)
        preservation["archive_file_count"] = len(names)
        preservation["archive_manifest_mismatches"] = archive_manifest_mismatches
        archive_current_comparison = []
        for name, before in archived.items():
            path = ROOT / name
            current = path.read_bytes() if path.is_file() else None
            archive_current_comparison.append({"path": name, "status": "missing" if current is None else "unchanged" if current == before else "changed", "before_sha256": digest(before), "current_sha256": digest(current) if current is not None else None})
        preservation["archive_current_comparison"] = archive_current_comparison

        strong_name = "paper/sections/strong_approximation.tex"
        strong_before = archived[strong_name]
        strong_current = (ROOT / strong_name).read_bytes()
        lemma_marker = br"\begin{lemma}[Finite windows on a common space]\label{sa:window}"
        lemma_end = br"\end{lemma}"
        suffix_marker = br"\subsection{The independent-sum theorem and its uniform scale}"

        def lemma_block(data: bytes) -> bytes:
            start = data.index(lemma_marker)
            end = data.index(lemma_end, start) + len(lemma_end)
            return data[start:end]

        regions = {
            "finite_window_lemma_statement_and_labels": (lemma_block(strong_before), lemma_block(strong_current)),
            "entire_suffix_from_independent_sum_subsection": (strong_before[strong_before.index(suffix_marker):], strong_current[strong_current.index(suffix_marker):]),
        }
        preservation["strong_approximation_regions"] = {}
        for name, (before, current) in regions.items():
            check("preservation", f"{name}: byte-for-byte unchanged", before == current)
            preservation["strong_approximation_regions"][name] = {"unchanged": before == current, "before_bytes": len(before), "current_bytes": len(current), "before_sha256": digest(before), "current_sha256": digest(current)}

        sections_5_to_8 = ["path_comparison.tex", "reference_fluctuations.tex", "mean_response.tex", "final_bridge.tex"]
        preservation["sections_5_to_8"] = []
        for filename in sections_5_to_8:
            name = f"paper/sections/{filename}"
            before = archived[name]
            current = (ROOT / name).read_bytes()
            same = before == current
            check("preservation", f"sections 5-8: {filename} byte-for-byte unchanged", same)
            preservation["sections_5_to_8"].append({"path": name, "unchanged": same, "sha256": digest(current)})

    source_manifest = {name: sha for name, sha in manifest.items() if name.startswith("source/")}
    current_source = {path.relative_to(ROOT).as_posix(): digest(path.read_bytes()) for path in (ROOT / "source").rglob("*") if path.is_file()}
    missing = sorted(set(source_manifest) - set(current_source))
    added = sorted(set(current_source) - set(source_manifest))
    changed = sorted(name for name in set(source_manifest) & set(current_source) if source_manifest[name] != current_source[name])
    matched = len(set(source_manifest) & set(current_source)) - len(changed)
    check("preservation", "334 source files exist in baseline and current tree", len(source_manifest) == 334 and len(current_source) == 334)
    check("preservation", "source file path set is unchanged", not missing and not added)
    check("preservation", "all source file SHA-256 hashes are unchanged", not missing and not added and not changed)
    preservation["source_tree"] = {"baseline_file_count": len(source_manifest), "current_file_count": len(current_source), "matching_file_count": matched, "missing_files": missing, "added_files": added, "changed_files": changed, "comparison_method": "Current SHA-256 hashes against before_hashes.json; source files are not included in before.zip."}
    preservation["status"] = "checked"
    return preservation


missing_preservation_inputs = [name for name in ("before.zip", "before_hashes.json") if not (REVIEW / name).is_file()]
if ARGS.skip_preservation or missing_preservation_inputs:
    preservation = {
        "status": "not_rerun",
        "reason": "--skip-preservation requested" if ARGS.skip_preservation else "Snapshot inputs are not included alongside this script",
        "missing_inputs": missing_preservation_inputs,
    }
else:
    preservation = run_preservation()

group_counts = Counter(item["group"] for item in checks)
failed = [item for item in checks if not item["passed"]]
results = {
    "title": "Exact bounded diagnostics for the elementary reset finite-window construction",
    "checked_at_utc": datetime.now(timezone.utc).isoformat(),
    "python_version": platform.python_version(),
    "sympy_version": sp.__version__,
    "script_sha256": digest(Path(__file__).read_bytes()),
    "scope": "Exact algebra, exhaustive binary reset schedules for m=1,2,3, and source-preservation comparisons. No simulation or distributional inference.",
    "summary": {"passed": not failed, "preservation_status": preservation["status"], "check_count": len(checks), "passed_check_count": len(checks) - len(failed), "failed_check_count": len(failed), "check_counts_by_group": dict(group_counts), "exact_scalar_equation_count": sum(item.get("scalar_equations", 0) for item in checks), "reset_schedules_enumerated": sum(item["schedule_count"] for item in enumerations), "starting_digit_cases_enumerated": sum(item["starting_digit_cases"] for item in enumerations), "early_reset_starting_digit_cases_checked": sum(item["early_reset_starting_digit_cases_checked"] for item in enumerations), "retained_index_comparisons": sum(item["retained_index_comparisons"] for item in enumerations), "reset_violations": sum(item["violation_count"] for item in enumerations)},
    "checks": checks,
    "reset_enumerations": enumerations,
    "preservation": preservation,
    "limitations": [
        "The finite enumeration checks only m=1,2,3 at representative index n=0 and both possible preceding digits. It is not a proof for all widths or of a stationary two-sided process.",
        "The symbolic identities and interval weights do not prove conditional uniform laws, uniqueness of the conditional distribution recurrences, Haar pushforward, or the Riemann-Lebesgue argument.",
        "Measurability, simultaneous conditional-expectation versions, Fubini, and the general exponential L1 bound require the written proof; they are not certified by this script.",
        "The error-coefficient check verifies the displayed algebraic constant only, not the probability argument around it.",
        "Preservation checks concern the bytes or SHA-256 hashes read at this run; they do not reverify the preserved mathematics, compile Lean, or rebuild PDFs.",
        "The source tree is checked against before_hashes.json; source contents need not be included in before.zip.",
        "If the snapshot inputs are absent or --skip-preservation is requested, preservation is marked not_rerun and successful algebra checks make no preservation claim.",
    ],
}
RESULT.write_text(json.dumps(results, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
print(json.dumps({"result_path": str(RESULT), "summary": results["summary"], "source_tree": preservation.get("source_tree"), "archive_status_counts": dict(Counter(item["status"] for item in preservation.get("archive_current_comparison", []))), "failed_checks": failed}, ensure_ascii=False, indent=2))
raise SystemExit(1 if failed else 0)
