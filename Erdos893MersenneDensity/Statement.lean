import FormalConjectures.ErdosProblems.«893»

/-!
# Large doubling ratios in Erdős #893 have positive lower density: the statement

Let `f(n) = ∑_{1 ≤ k ≤ n} τ(2^k - 1)`, where `τ` counts divisors. For every real `R`, the set of
`n` with `f(2n) ≥ R · f(n)` has positive lower natural density. This is strictly stronger than
formal-conjectures' `erdos_893.variants.unbounded` (Kovač–Luca: `f(2n)/f(n)` is unbounded).

The mathematics is Theorem B of S. Venkat, *Divisors of Mersenne numbers under doubling*,
hexagonmath.org 2611.00366 (2026-11-12), building on V. Kovač and F. Luca, *On the number of
divisors of Mersenne numbers*, arXiv:2506.04883.

The statement reuses google-deepmind/formal-conjectures
`FormalConjectures/ErdosProblems/893.lean` @ 54914c8e4fcb429392af49d784274db329ae9feb for `f`
(`Erdos893.f n = ∑ k ∈ Finset.Icc 1 n, σ 0 (2^k - 1)`) and
`FormalConjecturesForMathlib/Data/Set/Density.lean` (same commit) for `Set.lowerDensity`, the
`liminf` over `b → ∞` of `#(S ∩ [0, b)) / b`.

Edge cases: `f 0 = 0`, so `n = 0` is always in the set (one point does not change a density).
For `R ≤ 0` the set is all of ℕ and the statement is trivially true; the content is for large
`R`. For `n ≥ 1`, `f n ≥ 1`, so the condition is exactly `f(2n)/f(n) ≥ R`.
-/

open Filter

namespace Erdos893MersenneDensity

open Erdos893

def statement : Prop :=
  ∀ R : ℝ, 0 < Set.lowerDensity {n : ℕ | R * (f n : ℝ) ≤ (f (2 * n) : ℝ)}

end Erdos893MersenneDensity
