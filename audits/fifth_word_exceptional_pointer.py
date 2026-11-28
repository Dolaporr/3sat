"""Exhaust two-ALU, two-guard paths that read the fifth cell on the sentinel."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
SOURCE = "two_alu_indirect_leaf_census.cpp"
PATCHES = (
    "five-bit-aligned-native-censuses.patch",
    "five-bit-optional-conflicts-pointer.patch",
    "fifth-word-exceptional-pointer.patch",
)
# First-operation tables on the full original physical suite by direct-load mask.
FIRST = {3: 943, 5: 866, 6: 866, 7: 1353, 9: 1094, 10: 1094, 11: 1593,
         12: 1022, 13: 1515, 14: 1515}
RECEIPT = re.compile(
    r"EXHAUSTED direct (\d+) access (\d+) first range 0\.\.(\d+) of (\d+), "
    r"(\d+) fresh first tables, (\d+) second tables, (\d+) noncached, "
    r"(\d+) full predicates, (\d+) lazy blocks"
)


def build(work, args):
    for name in (SOURCE, "five_bit_native_planes.hpp"):
        shutil.copyfile(HERE / name, work / name)
    for name in PATCHES:
        sections = re.split(r"(?=^--- a/)", (HERE / name).read_text(), flags=re.M)
        part, = (s for s in sections if s.startswith(f"--- a/{SOURCE}\n"))
        subprocess.run(["patch", "--silent", "--fuzz=0", "-p1"], cwd=work,
                       input=part, text=True, check=True)
    source = work / SOURCE
    original = source.read_text()
    assert original.count("gen(73533011)") == 1
    source.write_text(original.replace("gen(73533011)", f"gen({args.seed})"))
    compiler = shlex.split(args.compiler)
    subprocess.run([*compiler, "-std=c++20", args.opt, "-DPAD_TENTH_VARIABLE",
                    "-c", SOURCE, "-o", "kernel.o"], cwd=work, check=True)
    subprocess.run([*shlex.split(args.linker or args.compiler), "kernel.o", "-o",
                    "kernel"], cwd=work, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", default="c++")
    parser.add_argument("--linker")
    parser.add_argument("--opt", choices=("-O2", "-O3"), default="-O3")
    parser.add_argument("--seed", type=int, default=73533011)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    assert args.jobs > 0 and 0 <= args.seed < 2**32
    layouts = [(direct, access) for access in (1, 2, 3) for direct in range(16)
               if direct.bit_count() + access.bit_count() == 4]
    assert len(layouts) == 14

    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        build(work, args)

        def exhaust(layout):
            direct, access = layout
            outcome = subprocess.run([work / "kernel", str(direct), str(access),
                                      "0", str(FIRST[direct])], capture_output=True,
                                     text=True)
            if outcome.returncode:
                raise RuntimeError(outcome.stdout + outcome.stderr)
            line = outcome.stdout.strip()
            match = RECEIPT.fullmatch(line)
            assert match, line
            fields = tuple(map(int, match.groups()))
            assert fields[:4] == (direct, access, FIRST[direct], FIRST[direct])
            return line, fields[3:]

        with ThreadPoolExecutor(args.jobs) as pool:
            receipts = list(pool.map(exhaust, layouts))
        for line, _ in receipts:
            print(line)
        totals = tuple(map(sum, zip(*(counts for _, counts in receipts))))
        assert totals[0] == 17_837
        print("Totals (first, fresh, second, noncached, full predicates, lazy blocks)", totals)


if __name__ == "__main__":
    main()
