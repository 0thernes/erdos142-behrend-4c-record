# A second evaluation of the v2 marked integral

This supplement checks a specific part of the 4c calculation. Given the original
65,537 integer nodes of the piecewise linear witness, it evaluates the marked
integral at 21 knots and 20 intervening midpoints. The evaluator imports only the
Python standard library. It shares the formula, rational parameters and witness
with the main calculation. It has its own integration algorithm and subdivision.

## Reproduce the check

From the repository root, supply the original witness as ASCII integers separated
by LF bytes, with no trailing newline. Its SHA-256 from the v2 verification
receipt is `f0d1b3825cad5c373cdcde764e452715c7c2307f8b5b36baf2e7369bb2e520a2`.

If the witness is unavailable, generate it once from the original verifier in a
trusted checkout. This step runs the full upstream computation and creates a new
file. It can take appreciably longer than the grid check.

```sh
python -I -B verify.py --witness-out nodes.txt
```

Run the six algebra and rejection tests, then the standalone evaluator. The last
command is an optional differential test that also imports the primary verifier
and compares all 41 results as exact fractions. All validation runs with
assertion stripping enabled.

```sh
python -I -B -O mark_grid/test_replay.py -v
python -I -B -O mark_grid/replay.py nodes.txt
python -I -B -O mark_grid/compare.py nodes.txt
```

## Calculation

Write $P(z)=\int_L^z W(s)\,ds$ and $M_j(z)=\int_L^z s^j W(s)\,ds$. On a
unit cell in grid coordinates with integer endpoint ordinates $u,v$, the first
three local moments multiplied by 12 are $6(u+v)$, $2u+4v$ and $u+3v$.
After translating to the grid origin, integer prefix sums give all complete
cells. The final partial cell is integrated with rational arithmetic.

Integration by parts gives, for $j=0,1$,

$$
\int_L^z s^j P(s)\,ds =
\frac{z^{j+1}M_0(z)-M_{j+1}(z)}{j+1}.
$$

An affine change of variables therefore supplies both integrals of
$P(a+bx)$ and $xP(a+bx)$, even when the affine map reverses orientation.
The constant case uses direct multiplication. The subdivision includes the
two ramp intervals, the origin, both changes of affine branch and the
intersections of the upper and lower clipped edges with $r$. Between cuts,
the remaining terms are polynomials of degree at most four. Boole's five-point
rule integrates them exactly.

## What a pass means

For $t_i=iT/40$ and $\lambda=72564801/125000000$, the evaluator checks
$\widehat G(t_i)\geq\lambda H(t_i)$ at all 41 points. It checks each
midpoint ordinate of $H$ against its two neighboring knot ordinates and
$\lfloor10^{12}\widehat G(T)\rfloor=580518408307$. For
$F(t)=b(t)\widehat G(t)$ it also checks

$$
\frac{F(t+h)-2F(t)+F(t-h)}{h^2}<-\tfrac12
$$

at the 19 interior points with spacing $h=T/20$ and the 39 interior points
with spacing $h=T/40$.

The checks establish these finite comparisons only. They do not prove
concavity between samples, regenerate the witness independently, establish
the analytic reduction to progression-free sets, or establish priority.
The digest identifies the input bytes. It provides no author authentication.

The [continuous argument](../interpolation/Marked.pdf) uses moving boundaries
in addition to these data. The [cellwise calculation](../interpolation/simpson.py)
provides a separate exact evaluation of the 41 fractions.
