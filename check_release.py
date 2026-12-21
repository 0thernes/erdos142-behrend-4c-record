# SPDX-License-Identifier: Apache-2.0
"""Compare every tracked file except this manifest with its SHA-256 digest."""
import hashlib
from pathlib import Path
import subprocess
import tomllib

ROOT = Path(__file__).resolve().parent


def expected_manifest():
    paths = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT)
    names = (x.decode("utf-8") for x in paths.split(bytes([0])) if x)
    lines = []
    for name in sorted(names):
        if name == "CHECKSUMS.sha256":
            continue
        path = ROOT / name
        if not path.is_file() or path.is_symlink():
            raise ValueError(name)
        lines.append(hashlib.sha256(path.read_bytes()).hexdigest() + "  " + name)
    return chr(10).join(lines) + chr(10)


def check_metadata():
    """Catch divergence between the package, citation and reader instructions."""
    with (ROOT / "lean/lakefile.toml").open("rb") as stream:
        version = tomllib.load(stream)["version"]
    citation = (ROOT / "CITATION.cff").read_text(encoding="utf8").splitlines()
    versions = [line for line in citation if line.startswith("version:")]
    heading = (ROOT / "README.md").read_text(encoding="utf8").splitlines()[0]
    if versions != [f'version: "{version}"'] or not heading.endswith(f" v{version}"):
        raise SystemExit("Version mismatch between Lake, CITATION.cff and README.md")


if __name__ == "__main__":
    check_metadata()
    expected = expected_manifest()
    actual = (ROOT / "CHECKSUMS.sha256").read_bytes()
    if actual != expected.encode("utf8"):
        raise SystemExit("Tracked file list or SHA-256 mismatch")
    print("Tracked file digests matched:", len(expected.splitlines()))
