# The marked inequality on the full interval

[Paper](Marked.pdf) · [LaTeX](Marked.tex) · [Lean theorem](MarkedChord.lean) · [Rational checks](check.py) · [Review thread](https://github.com/0thernes/erdos142-behrend-4c-record/issues/1)

For the displayed v2 operator and pinned witness, the paper derives the inequality on the whole interval. A change of variables in Lemma 2 removes derivatives of the interpolated witness. The clipping interfaces cancel. The two moving switches leave explicitly bounded terms. Lemma 3 gives separate upper bounds of −64 and +25 in units of one millionth. In the normalized variable u = t/T, the curvature of the weighted operator is below −1/30000. The weighted target has curvature above that threshold on each of the twenty pieces.

The written proof covers the moving-boundary identity and the estimates for the operator. The Lean theorem MarkedChord.marked_piece takes these analytic bounds, positivity, regularity, two endpoint comparisons and slope conditions as hypotheses. It proves the inequality at every point of one interval. The paper applies the theorem to all twenty intervals. The proof of the intended tower construction and its transfer to the integer problem remain separate.

## Reproduce the finite inputs

Run in the repository root. The output path for the witness must be new.

~~~sh
set -eu
work=$(mktemp -d)
python3 -I -B verify.py --witness-out "$work/nodes.txt"
python3 -I -B -O interpolation/check.py "$work/nodes.txt"
python3 -I -B -O mark_grid/compare.py "$work/nodes.txt"
~~~

The SHA-256 of the ASCII witness is f0d1b3825cad5c373cdcde764e452715c7c2307f8b5b36baf2e7369bb2e520a2. The checker verifies all node bounds, all 460 segment equalities, the twenty slopes, the operator cut order, the two rational budgets and all 21 knot comparisons. It rejects nine deliberately corrupted inputs even with Python assertions disabled. The floor of the minimum knot surplus times 10^18 must equal 307638065. Two additional tests reject positive values just outside the admissible range, on either side.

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

See [the workflow](../.github/workflows/replay.yml) for clean builds of both papers and both Lean components. To rebuild this note alone from the repository root, run `tectonic --outdir "$(mktemp -d)" interpolation/Marked.tex`. This preserves the tracked PDF. The PDF may vary with fonts and tool versions.

## How to challenge the conclusion

Check that the jump convention is left minus right, that the mixed derivative holds y fixed in the first partial, and that the derivative variable is u rather than t. An exact interior input with negative surplus for the same operator and witness would refute the conclusion. A disagreement between the two evaluators would first require checking the operator definitions and normalization.
