# The marked inequality on the full interval

[Paper](Marked.pdf) · [LaTeX](Marked.tex) · [Lean theorem](MarkedChord.lean) · [Rational checks](check.py) · [Review thread](https://github.com/0thernes/erdos142-behrend-4c-record/issues/1)

For the displayed v2 operator and pinned witness, the paper derives the inequality on the whole interval. A change of variables in Lemma 2 removes derivatives of the interpolated witness. The clipping interfaces cancel. The two moving switches leave explicitly bounded terms. Lemma 3 gives separate upper bounds of −64 and +25 in units of one millionth. In the normalized variable u = t/T, the curvature of the weighted operator is below −1/30000. The weighted target has curvature above that threshold on each of the twenty pieces.

## What the sharp result says

Write D(u) = Ĝ(Tu) − λH(u) with λ = 72564801/125000000 fixed inside the operator. For the archived witness, Theorem 5 proves

$$D(u) \ge m + \eta(1-u), \qquad m=D(1), \quad \eta=\frac{20}{19}(D(1/20)-m).$$

The line meets D at 1/20 and 1. Any larger coefficient with the same endpoint value fails at 1/20. Both D and Ĝ(Tu)/H(u) have their unique minimum at 1, and the ratio there is λ + m. The strict bounds on m are 3076380659810094 and 3076380659810095 in units of 10⁻²⁵. This fixes the left side of the comparison. Changing λ in the integrand or deducing an integer result would require more work.

| Source | What is checked |
|---|---|
| [MarkedChord.lean](MarkedChord.lean) | `grid_cover` proves coverage. `marked_twenty` and `marked_tilt` propagate a surplus. `table_tilt` checks all 21 rational comparisons. `sharp_minima` and `tilt_optimal` prove the extremal claims given the analytic and data hypotheses. |
| [WeakBudget.lean](WeakBudget.lean) | Exact scalar tests for Lemma 4, which requires a lower bound on W only on [0.27, 0.284] besides the range and continuity conditions. |
| [check.py](check.py) | Tests the geometry, the witness and the rational bounds, then compares both Lean tables to the regenerated heights and exact integrals. |
| [simpson.py](simpson.py) | Integrates the primitive cell by cell and the remaining polynomials by expansion. It can compare all 41 values with the moment calculation and export the 21 reduced fractions. |

The moving-boundary identity and its estimates are written mathematics. The formal extrema assume that H is the indicated interpolant, that G agrees with the given samples at the knots, and that the weighted G is continuous on the closed interval and twice differentiable with second derivative at most −1/30000 inside. No global smoothness of H is required.

## Reproduce the finite inputs

Run in the repository root. The output path for the witness must be new.

~~~sh
set -eu
work=$(mktemp -d)
python3 -I -B verify.py --witness-out "$work/nodes.txt"
python3 -I -B -O interpolation/check.py "$work/nodes.txt"
python3 -I -B -O mark_grid/compare.py "$work/nodes.txt"
python3 -I -B -O interpolation/simpson.py "$work/nodes.txt" --compare mark_grid/replay.py --knots "$work/knots.json"
~~~

The SHA-256 of the ASCII witness is f0d1b3825cad5c373cdcde764e452715c7c2307f8b5b36baf2e7369bb2e520a2. The checker verifies all node bounds, all 460 segment equalities, the twenty slopes, the operator cut order, the two rational budgets and all 21 knot comparisons. It rejects nine deliberately corrupted inputs even with Python assertions disabled. The floor of the minimum knot surplus times 10^18 must equal 307638065. Two additional tests reject positive values just outside the admissible range, on either side.

The replay also rejects two deliberately altered Lean table entries. The cellwise evaluator tests eleven corrupted inputs and compares its exact values with the moment evaluator. A change in either implementation requires checking the formulas and updating the pinned source digest only after review.

## Replay the exact rational checks in Lean

From the repository root, use the version pinned in lean/lean-toolchain.

~~~sh
set -eu
weak=$(mktemp)
(cd lean && lean -DwarningAsError=true ../interpolation/WeakBudget.lean) > "$weak"
diff -u interpolation/weak-dependencies.txt "$weak"
~~~

## Replay the conditional Lean theorem

Start in the repository root with Git and elan available. The commands fetch a pinned Mathlib checkout in a fresh temporary directory. The pinned compiler is Lean 4.35.0. The original finite Lean project has no Mathlib dependency.

~~~sh
set -eu
root=$PWD
ML=$(mktemp -d)
pin=56a005855ea17e0b0958f73ec801ae140b0a1679
git init -q "$ML"
git -C "$ML" fetch --depth=1 https://github.com/leanprover-community/mathlib4.git "$pin"
git -C "$ML" checkout -q --detach FETCH_HEAD
(
cd "$ML"
test "$(git rev-parse HEAD)" = "$pin"
test "$(cat "$root/lean/lean-toolchain")" = "$(cat lean-toolchain)"
elan toolchain install "$(cat lean-toolchain)"
lake exe cache get Mathlib/Analysis/Convex/Deriv.lean Mathlib/Analysis/Calculus/Deriv/Mul.lean Mathlib/Tactic/Ring.lean Mathlib/Tactic/Linarith.lean
out=$(mktemp)
lake env lean -DwarningAsError=true "$root/interpolation/MarkedChord.lean" > "$out"
diff -u "$root/interpolation/dependencies.txt" "$out"
)
~~~

See [the workflow](../.github/workflows/replay.yml) for clean builds of both papers and all Lean components. To rebuild this note alone from the repository root, run `tectonic --outdir "$(mktemp -d)" interpolation/Marked.tex`. This preserves the tracked PDF. The PDF may vary with fonts and tool versions.

## How to challenge the conclusion

Check that the jump convention is left minus right, that the mixed derivative holds y fixed in the first partial, and that the derivative variable is u rather than t. An exact interior value with D(u) below the displayed line would refute Theorem 5 even if the surplus remained positive. A disagreement between the evaluators would first require checking the operator definitions and normalization.
