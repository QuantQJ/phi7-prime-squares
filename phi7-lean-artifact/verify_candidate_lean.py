#!/usr/bin/env python3
"""Compile candidate proof components and reject unexpected axiom dependencies.

This verifies only the named components, not the full Phi_7 counting theorem.
Paths default to the existing local Lean 4.35/mathlib environment.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path,
                        default=Path.home() / "kerr-lean-v435")
    parser.add_argument("--toolchain", type=Path,
                        default=Path.home() / "lean-toolchains/lean-4.35.0-darwin_aarch64/bin")
    parser.add_argument("--modules", nargs="+", help="Compile only selected modules, in order")
    parser.add_argument("--jobs", type=int, default=2, help="Independent Lean compilers (default 2)")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    env = dict(os.environ)
    env["PATH"] = str(args.toolchain) + os.pathsep + env.get("PATH", "")
    build = root / ".candidate-build"
    build.mkdir(exist_ok=True)
    env["LEAN_PATH"] = str(build) + os.pathsep + env.get("LEAN_PATH", "")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    expected = {"CandidateArithmetic": 11, "CandidateDimension": 7,
                "CandidateHomogeneous": 14, "CandidateEvaluation": 3,
                "CandidateDenominator": 3, "CandidateMinors": 7,
                "CandidateGrid": 5, "CandidateCone": 7, "CandidateTaylorFinite": 5,
                "CandidateAnalyticRemainder": 2, "CandidateTaylorPolynomial": 6,
                "CandidateTaylorMatrix": 3, "CandidateMultiplicityElementary": 6,
                "CandidateUniformVanishing": 3,
                "CandidateAuxiliaries": 5, "CandidateHomogeneousGrid": 2,
                "CandidateUniformAuxiliaries": 1, "CandidateNormalization": 4,
                "CandidateWeightSelection": 12, "CandidateChartAuxiliaries": 1,
                "CandidateTarget": 3, "CandidateWeightedDeterminant": 3,
                "CandidateDeterminantPerturbation": 1,
                "CandidateLocalAnalyticDeterminant": 2,
                "CandidateProjectiveAuxiliaries": 7,
                "CandidateCoefficientDenominators": 4,
                "CandidateRationalChartAnalytic": 4,
                "CandidatePolynomialTranslation": 8,
                "CandidateCompactDenominator": 2,
                "CandidateCompactCoefficientDeterminant": 5,
                "CandidateFixedSupportEvaluation": 3,
                "CandidateRationalDeterminant": 1,
                "CandidateCompactPolynomialDeterminant": 1,
                "CandidateCompactRationalDeterminant": 1,
                "CandidateCompactRationalSelections": 1,
                "CandidateChartCenterTransfer": 6,
                "CandidateHomogeneousRationalColumns": 3,
                "CandidateChartArithmeticCoordinates": 3,
                "CandidateChartUniformSize": 3,
                "CandidateCyclotomicChartFormulas": 10,
                "CandidateCyclotomicChartInstantiation": 7,
                "CandidateCyclotomicArithmeticChartBridge": 5,
                "CandidateCyclotomicUniformCharts": 1,
                "CandidateCyclotomicChartEvaluation": 7,
                "CandidateCyclotomicArithmeticDeterminant": 1,
                "CandidateCyclotomicPowerBasis": 11,
                "CandidatePowerBasisMatrix": 6,
                "CandidateRationalChartCoordinates": 7,
                "CandidateCyclotomicFieldReduction": 5,
                "CandidateCyclotomicNormalizedReduction": 4,
                "CandidateCyclotomicArithmeticPoint": 5,
                "CandidateUnitBalancing": 2,
                "CandidateEmbeddingCoefficientBound": 1,
                "CandidateBalancedCoefficients": 3,
                "CandidateBalancedNormRegion": 5,
                "CandidateCyclotomicFieldStructure": 7,
                "CandidateCyclotomicSevenPID": 4,
                "CandidateCyclotomicIdealGenerator": 3,
                "CandidateCyclotomicPrimeIdeal": 12,
                "CandidateCyclotomicSquareDivisibility": 5,
                "CandidateCyclotomicBalancedFactorization": 2,
                "CandidateCyclotomicFreyFactorization": 2,
                "CandidatePrimeSquareChartReduction": 1}
    selected = args.modules or list(expected)
    for stem in selected:
        if stem not in expected:
            raise SystemExit(f"Unknown module: {stem}")
    if args.jobs < 1:
        raise SystemExit("--jobs must be positive")
    if len(set(selected)) != len(selected):
        raise SystemExit("Duplicate module selection")
    dependencies = {}
    for stem in selected:
        imports = re.findall(r"^import\s+(\w+)", (root / f"{stem}.lean").read_text(), re.M)
        dependencies[stem] = set(imports) & set(selected)

    def compile_one(stem):
        count = expected[stem]
        source = root / f"{stem}.lean"
        before = hashlib.sha256(source.read_bytes()).hexdigest()
        command = [str(args.toolchain / "lake"), "env", "lean",
                   f"--root={root}", "-o", str(build / f"{stem}.olean"),
                   str(source)]
        result = subprocess.run(command, cwd=args.project, env=env,
                                capture_output=True, text=True)
        output = result.stdout + result.stderr
        (root / f"{stem}.audit.txt").write_text(output)
        if result.returncode or "warning:" in output or "error:" in output:
            print(output, end="")
            raise RuntimeError(f"FAIL: {stem}: compiler exit {result.returncode}; inspect audit")
        reports = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", output)
        if len(reports) != count or len({name for name, _ in reports}) != count:
            raise RuntimeError(f"FAIL: {stem}: expected {count} distinct axiom reports, got {len(reports)}")
        for name, dependencies in reports:
            used = {a.strip() for a in dependencies.split(",") if a.strip()}
            if not name.startswith(stem + ".") or used - allowed:
                raise RuntimeError(f"FAIL: {name}: unexpected dependencies {used - allowed}")
        if before != hashlib.sha256(source.read_bytes()).hexdigest():
            raise RuntimeError(f"FAIL: {stem}: source changed during compilation")
        print(f"PASS: {stem}: compiled; {count} axiom reports; only standard axioms", flush=True)
        return {"module": stem, "sha256": before, "axiom_reports": count,
                "declarations": [name for name, _ in reports], "compiler_exit": result.returncode}

    pending = set(selected)
    completed = set()
    results = []
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        running = {}
        while pending or running:
            ready = [name for name in selected if name in pending and dependencies[name] <= completed]
            for stem in ready[:max(0, args.jobs - len(running))]:
                pending.remove(stem)
                running[pool.submit(compile_one, stem)] = stem
            if not running:
                raise SystemExit(f"Cyclic local imports: {sorted(pending)}")
            finished, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in finished:
                stem = running.pop(future)
                results.append(future.result())
                completed.add(stem)
    manifest = {"complete_suite": args.modules is None, "modules": results,
                "project": str(args.project), "toolchain": str(args.toolchain),
                "scope": "component verification; not the full counting theorem"}
    manifest_name = "candidate_lean_manifest.json" if args.modules is None else "candidate_lean_partial_manifest.json"
    (root / manifest_name).write_text(json.dumps(manifest, indent=2) + "\n")
    print(f"Verified {sum(expected[name] for name in selected)} component declarations. "
          "This is not full verification of the candidate counting theorem.")


if __name__ == "__main__":
    try:
        main()
    except RuntimeError as exc:
        raise SystemExit(str(exc)) from None
