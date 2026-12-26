#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Replay the public finite checks. The analytic transfer is outside this test."""
import argparse
import hashlib
import io
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
LEAN = ROOT / "lean"
TARGETS = (
    "Solution.t1_sigma_surplus",
    "Solution.t2_sigma_case1_and_case2",
    "Solution.t3_no_high_branch_and_children",
    "Solution.t4_midpoint_carry_and_height_gap",
    "Solution.t5_world_record_conversion",
    "Solution.t6_geometry_and_disjointness",
    "Behrend4cV2.CertParams.zInvLam_exact",
    "Behrend4cV2.CertParams.lnInvLam_tail_denom_ok",
)
GRID = ("GridBoundary.coarse", "GridBoundary.missed", "GridBoundary.counterexample")


def run(*cmd, cwd=ROOT, capture=False):
    return subprocess.run(cmd, cwd=cwd, check=True, stdout=subprocess.PIPE if capture else None).stdout


def inventory():
    files = {}
    objects = {}
    items = run("git", "ls-tree", "-rz", "HEAD", capture=True)
    for row in items.rstrip(b"\0").split(b"\0"):
        meta, name = row.split(b"\t", 1)
        mode, kind, oid = meta.split()
        if kind != b"blob" or mode not in (b"100644", b"100755"):
            raise ValueError(f"Unexpected Git object {name!r}")
        path = name.decode("utf-8")
        if "\n" in path or "\r" in path:
            raise ValueError("Ambiguous path")
        objects[path] = oid
    # Batch the object reads so validation takes two Git calls even on Windows.
    request = b"".join(oid + b"\n" for oid in objects.values())
    stream = io.BytesIO(subprocess.check_output(["git", "cat-file", "--batch"], input=request, cwd=ROOT))
    for path, oid in objects.items():
        actual, kind, size = stream.readline().split()
        if actual != oid or kind != b"blob":
            raise ValueError(f"Unexpected object for {path}")
        files[path] = stream.read(int(size))
        if len(files[path]) != int(size) or stream.read(1) != b"\n":
            raise ValueError(f"Truncated object for {path}")
    manifest = files.pop("CHECKSUMS.sha256")
    expected = "".join(f"{hashlib.sha256(files[k]).hexdigest()}  {k}\n" for k in sorted(files))
    if manifest != expected.encode():
        raise SystemExit("Manifest mismatch. Check missing, extra, duplicated or modified entries.")
    # The LF checkout must be the checkout whose bytes were audited.
    for name, content in {**files, "CHECKSUMS.sha256": manifest}.items():
        if (ROOT / name).read_bytes() != content:
            raise SystemExit(f"Local checkout differs from HEAD at {name}")
    print(f"Verified all {len(files)} payloads and the manifest.", flush=True)


def validate(lines, names, suffix):
    reports = lines.decode("utf-8").splitlines()
    expected = [f"'{name}' {suffix}" for name in names]
    if reports != expected:
        raise ValueError(f"Expected the exact declaration list and dependencies, received {reports!r}")
    print("\n".join(reports), flush=True)


def test_failures():
    suffix = "depends on axioms: [propext, Quot.sound]"
    ok = "\n".join(f"'{n}' {suffix}" for n in TARGETS).encode()
    for bad in (b"", ok.split(b"\n", 1)[1], ok + b"\n" + ok, ok.replace(b"propext", b"sorryAx"),
                ok.replace(b"Quot.sound", b"Classical.choice"), ok.replace(b"Solution.", b"Other.")):
        try:
            validate(bad, TARGETS, suffix)
        except ValueError:
            continue
        raise ValueError("Corrupt report accepted")
    print("Rejected six altered dependency reports.", flush=True)


def kernel():
    test_failures()
    run("lake", "build", cwd=LEAN)
    expected = "\n".join(f"'{n}' depends on axioms: [propext, Quot.sound]" for n in TARGETS) + "\n"
    if (LEAN / "AXIOMS.txt").read_bytes() != expected.encode():
        raise ValueError("Dependency reference differs from the named contract")
    validate(run("lake", "env", "lean", "-DwarningAsError=true", "VerifyAxioms.lean", cwd=LEAN, capture=True),
             TARGETS, "depends on axioms: [propext, Quot.sound]")
    validate(run("lean", "-DwarningAsError=true", "GridBoundary.lean", cwd=LEAN, capture=True),
             GRID, "does not depend on any axioms")
    run("lake", "env", "leanchecker", "--fresh", "Solution", cwd=LEAN)


def arithmetic():
    run(sys.executable, "-I", "-B", "test_controls.py")
    run(sys.executable, "-I", "-B", "-O", "mark_grid/test_replay.py")
    with tempfile.TemporaryDirectory() as work:
        nodes = str(Path(work) / "nodes.txt")
        run(sys.executable, "-I", "-B", "-X", "utf8", "verify.py", "--controls", "--witness-out", nodes)
        run(sys.executable, "-I", "-B", "-O", "interpolation/check.py", nodes)
        run(sys.executable, "-I", "-B", "-O", "interpolation/simpson.py", nodes,
            "--compare", "mark_grid/replay.py")
        for program in ("replay.py", "compare.py"):
            run(sys.executable, "-I", "-B", "-O", "mark_grid/" + program, nodes)
    run(sys.executable, "-I", "-B", "-X", "utf8", "verify_independent.py")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("part", choices=("all", "inventory", "kernel", "arithmetic"),
                        default="all", nargs="?")
    which = parser.parse_args().part
    for f in (inventory, kernel, arithmetic):
        if which in ("all", f.__name__):
            f()
