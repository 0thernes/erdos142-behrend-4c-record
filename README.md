# Marked Behrend tower · v1.2.0

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Six Lean statements](lean/Challenge.lean) · [Solutions](lean/Solution.lean) · [CI runs](https://github.com/0thernes/erdos142-behrend-4c-record/actions/workflows/replay.yml)

**The candidate integer bound is conditional.** For the marked tower at
λ = 72,564,801 / 125,000,000 = 0.580518408, the finite checks pass.
For the fixed marked integral, the [paper](interpolation/Marked.pdf)
proves that the surplus and the ratio each have their unique minimum
at the right endpoint. The optimal affine lower bound touches the
surplus at normalized times 1/20 and 1. Its endpoint value exceeds
3.076380659810094 × 10⁻¹⁰. The new [Lean theorem](interpolation/MarkedChord.lean)
checks the exact table comparisons, all 20 intervals and both extrema
given the regularity, curvature, interpolation and sample identities.
The [study guide](interpolation/README.md) identifies what remains to be reviewed.
The derivation of the operators from the proposed tower, the geometry and
the transfer to integer sets still require justification. Erdős #142 remains open.

The proposed base-two coefficient is below 2.505332361 if the required continuous
and transfer estimates hold. The number comes from evaluating
√(8 log₂(1/λ)). The numerical comparison alone does not establish a bound for
progression-free subsets of the integers.

## What changed in v1.2.0

[Theorem 5](interpolation/Marked.pdf) determines the minimum for the frozen
operator. The [Lean proof](interpolation/MarkedChord.lean) verifies the
best affine coefficient and uniqueness of both minima, conditional on the
analytic inputs and sample identities. The [cellwise evaluator](interpolation/simpson.py)
independently integrates the same model at all 41 grid points. A separate
[Lean calculation](interpolation/WeakBudget.lean) checks the scalar estimates
for a local lower bound on the witness in place of the original plateau.
See [the exact hypotheses and replay commands](interpolation/README.md).

## Earlier editions

The [v1.0.2 release](https://github.com/0thernes/erdos142-behrend-4c-record/releases/tag/v1.0.2) established finite
grid checks and documented the gap between samples. The
[v1.1.0 source revision](https://github.com/0thernes/erdos142-behrend-4c-record/tree/f971acf466a2c67bcda2fe23a418a1aaa206e5c8)
corrected the ordinary ramp estimate and derived a curvature bound
for the displayed integral. Its Lean theorem applied to one interval.
Version 1.2.0 adds the reduction over all twenty intervals and checks
the exact rational values used in the formal comparison.

## A test the coarse grid misses

The [Lean counterexample](lean/GridBoundary.lean) uses the integer sites
0 through 320. On the 41 sites spaced eight units apart, every second
difference is −2048. At 0, 1 and 2 the scores are 0, 33 and 80. Their
second difference is +14, so the midpoint inequality fails. This
refutes the sampling rule alone. Section 4 of the paper explains why the additional
calculus in the companion study is necessary.

## Changes since the first two tags

The [first two tags](https://github.com/0thernes/erdos142-behrend-4c-record/commit/ddf509d49c37c1edd5a45745e604007babb6fd5e)
point to the same source. That edition overstated the independence of the
second checker and the interpretation of its 41 samples. It also used
floating-point division for a local density test. The revised test computes
the quotient as a fraction and checks its type. The same witness passes with
positive slack. The six negative controls now require their expected rejection
reasons. The historical Lean declaration names remain available to existing
consumers of the [comparator](lean/comparator.json).

## How to evaluate the evidence

Section 3 of the [paper](paper/main.pdf) adapts the
[Atlas chord argument](https://github.com/0thernes/erdos-142-atlas/blob/4beb96c1adeff6d0e4584f47be1ac38ed585bc6b/lab/behrend_4c_world_record/paper/main.tex)
to the shifted model with two ramps. It extends the **ordinary row
formula** from 45,278 nodes to the whole ordinary interval. Its hypotheses
include bounds on the witness and on the derivative of the auxiliary
primitive at the cap. The earlier estimate of less than 0.000005 for a
ramp jump was false. At −0.28 the jump equals 0.000007493321472.
The cap crossings and ramp corners occupy six different cells, so the
allowance of 1/4300 per cell still suffices. Python checks the scalar
bounds and cell separation. The interpolation proof is on paper.
The reduction from the tower to this formula remains a separate question.

| Evidence | Coverage | Limit |
|---|---|---|
| [Lean 4.35.0](lean/VerifyAxioms.lean) | T1–T4 give integer identities and conditional carry implications. T5–T6 check rational comparisons. Eight declarations have [recorded dependencies](lean/AXIOMS.txt). | The logarithm argument, the real geometry and the transfer to integers lie outside these statements. |
| [Primary checker](verify.py) | Generates a 65,537-entry witness and tests all 45,278 ordinary rows, 1,329 proxy points, 21 marked knots, slope and density bounds. | Correctness of the operator as a model of the construction is a separate question. |
| [Second checker](verify_independent.py) | Recomputes every ordinary inequality by direct integration. Tests 1,000 carry examples, a 30-term log estimate and all 20 marked midpoints. | It reuses the primary witness generator and marked integral routine. |
| [Marked grid](mark_grid/README.md) | Integrates the marked rows by rational moments. Compares all 41 values against the primary calculation as exact fractions. | It shares the input witness and the model. Finite differences only constrain the sampled values. |
| [Marked paper, Theorem 5](interpolation/Marked.pdf) | Sharp affine lower bound and two unique minima. The [second integration](interpolation/simpson.py) reproduces all 41 marked fractions cell by cell. | The operator uses the original λ throughout. The contact value cannot be substituted back into the operator without a new proof. |
| [Formal verification](interpolation/README.md) | Two Lean files check the conditional extrema and the scalar calculations in Lemma 4. | The calculus, its application to the integral and the identification of the samples are described in the paper. |
| [Paper, section 4](paper/main.pdf) | Gives a sufficient marked interpolation condition and an explicit perturbation invisible to the samples. | The 39 second differences cannot certify pointwise curvature. |

The two ordinary-row implementations use different numerical formulas for the
same proposed operator. Both pin the SHA-256 of the ASCII witness entries joined by
a single LF, without a final LF, to
`f0d1b3825cad5c373cdcde764e452715c7c2307f8b5b36baf2e7369bb2e520a2`.

## Reproduce the checks

For the finite checks and original Lean suite run `python3 -I -B audit.py` in a clean checkout.
The `inventory` option checks Git blobs, the manifest and working files.
The `kernel` option checks the eight recorded dependency reports, three
axiom-free declarations and six malformed reports. The `arithmetic` option
runs the rational checkers, rejection tests, two methods of integration
and the comparisons to the Lean tables. The [supplementary replays](interpolation/README.md)
check 30 Mathlib declarations and six core Lean declarations.

Use a clean Git checkout with Python 3.12, Git, elan and the toolchain specified
in [lean-toolchain](lean/lean-toolchain). The Python replays use only the
standard library. Keep assertions enabled for the second checker. The marked
grid also runs with assertions disabled. The commands below use a POSIX shell.

```bash
set -eu
python3 -I -B check_release.py
python3 -I -B test_controls.py
python3 -I -B -O mark_grid/test_replay.py
witness_dir=$(mktemp -d)
python3 -I -B verify.py --controls --witness-out "$witness_dir/nodes.txt"
python3 -I -B -O mark_grid/replay.py "$witness_dir/nodes.txt"
python3 -I -B -O mark_grid/compare.py "$witness_dir/nodes.txt"
python3 -I -B -O interpolation/check.py "$witness_dir/nodes.txt"
python3 -I -B -O interpolation/simpson.py "$witness_dir/nodes.txt" --compare mark_grid/replay.py
python3 -I -B verify_independent.py
(
  cd lean
  lake build
  lake env lean -DwarningAsError=true VerifyAxioms.lean > "$witness_dir/actual.txt"
  diff -u AXIOMS.txt "$witness_dir/actual.txt"
  lean -DwarningAsError=true GridBoundary.lean
  lake env leanchecker --fresh Solution
)
```

The [workflow](.github/workflows/replay.yml) also compiles both manuscripts in
three passes with pdfLaTeX. To build locally with Tectonic without overwriting
the supplied PDFs, use a separate output directory.

~~~sh
set -eu
build=$(mktemp -d)
tectonic --outdir "$build" paper/main.tex
tectonic --outdir "$build" interpolation/Marked.tex
~~~

Different TeX distributions may
produce different PDF bytes.

[File hashes](CHECKSUMS.sha256) cover all tracked paths except the manifest
itself. They detect differences relative to that manifest. For provenance,
record the Git revision from a separately trusted source and compare it with
`git rev-parse HEAD`. A digest alone does not authenticate an author.

## Review and citation

[Issue 1](https://github.com/0thernes/erdos142-behrend-4c-record/issues/1)
records the exact target. The companion study is open for scrutiny. Independent
readers can check the interface signs in Lemma 2, the two curvature budgets in
Lemma 3, and the agreement of the displayed integral with all three rational evaluations.
The original six statements use Lean without Mathlib. The supplementary
extremum theorems use a pinned Mathlib revision and have a separate replay.
Cite the software version and record the full revision used for a replay.

Alexander Stephen Donahue · [ORCID](https://orcid.org/0009-0006-8168-9648) · [Citation](CITATION.cff) · [Apache 2.0](LICENSE).
This preprint used AI assistance in writing, search, proof engineering and verification.
