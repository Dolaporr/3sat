#!/usr/bin/env python3
"""Build the native DIMACS carry proof in an isolated Lean 4.19.0 Lake package."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SOURCES = (
    "LangtonsAntArithRefinement", "NativeBandWidthSimulation",
    "SixSlotZeroMarkerCarry", "SixSlotNativeCarryBridge",
    "SixSlotNativeCarryWitness", "SixSlotNativeDIMACS", "SixSlotNativeCarryRAM",
)
FINAL = "SixSlotNativeCarry.NativeRAM.noPolynomialNativeDIMACS"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake", help="Lean 4.19.0 Lake executable")
    args = parser.parse_args()
    verify(args.lake)


def verify(lake, extra_sources=(), required_reports=()):
    """Build the shared proof and optional modules and return the audited reports."""
    lake = Path(shutil.which(lake) or lake).absolute()
    sources = [(module, ROOT / "lean" / (module + ".lean")) for module in SOURCES]
    sources.extend(extra_sources)
    env = dict(os.environ)
    env.pop("LEAN_PATH", None)
    env["PATH"] = str(lake.parent) + os.pathsep + env.get("PATH", "")
    with tempfile.TemporaryDirectory(prefix="six-slot-native-carry-") as tmp:
        build = Path(tmp)
        (build / "lean-toolchain").write_text("leanprover/lean4:v4.19.0\n")
        for module, source in sources:
            if module.startswith("SixSlot") and re.search(r"\b(?:sorry|admit|native_decide|ofReduceBool|extern)\b|^\s*axiom\s",
                         source.read_text(), re.MULTILINE):
                raise SystemExit(f"Forbidden proof construct in {source}")
            target = build.joinpath(*module.split(".")).with_suffix(".lean")
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, target)
        (build / "lakefile.toml").write_text(
            'name = "SixSlotNativeCarry"\ndefaultTargets = ["Carry"]\n'
            '[[lean_lib]]\nname = "Carry"\nroots = ' + json.dumps([module for module, _ in sources])
            + '\nleanOptions = { warningAsError = true }\n'
        )
        version = subprocess.check_output([lake, "env", "lean", "--version"],
                                          cwd=build, env=env, text=True)
        if "(version 4.19.0," not in version:
            raise SystemExit(f"Expected Lean 4.19.0, found {version.strip()}")
        print(version, end="")
        result = subprocess.run([lake, "build"], cwd=build, env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(result.stdout, end="")
        if result.returncode:
            raise SystemExit(result.returncode)
        reports = {name: deps.replace("\n", "").split(",")
                   for name, deps in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", result.stdout)}
        reports.update({name: [] for name in re.findall(
            r"'([^']+)' does not depend on any axioms", result.stdout)})
        reports = {name: [dep.strip() for dep in deps if dep.strip()] for name, deps in reports.items()}
        for name, deps in reports.items():
            if not set(deps) <= ALLOWED:
                raise SystemExit(f"Unexpected axiom dependency for {name}: {deps}")
        if set(reports.get(FINAL, ())) != ALLOWED:
            raise SystemExit("Final theorem axiom report missing or unexpected")
        if missing := set(required_reports) - reports.keys():
            raise SystemExit(f"Missing axiom reports: {sorted(missing)}")
        print("Verified final theorem and checked all reported axiom dependencies.")
        return version.strip(), reports


if __name__ == "__main__":
    main()
