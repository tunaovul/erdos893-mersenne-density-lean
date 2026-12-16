# Large doubling ratios for divisors of Mersenne numbers have positive density (Erdős #893) in Lean 4

Let $\tau(m)$ be the number of divisors of $m$ and

$$f(n) = \tau(2^1 - 1) + \tau(2^2 - 1) + \dots + \tau(2^n - 1).$$

[Erdős problem #893](https://www.erdosproblems.com/893) asks whether $f(2n)/f(n) \to \infty$. It
is open. V. Kovač and F. Luca proved that $f(2n)/f(n)$ is unbounded. S. Venkat proved more: for
every $C$, the $n$ with $f(2n) > C f(n)$ have positive lower density. This repository contains a
complete Lean 4 proof, checked by Lean's kernel, of Venkat's theorem. The mathematics is not new.
As far as we know, this is its first Lean proof.

## The theorem

**Theorem** (Venkat, Theorem B). For every real $R$, the set of $n$ with $f(2n) \ge R\, f(n)$
has positive lower natural density.

    def statement : Prop :=
      ∀ R : ℝ, 0 < Set.lowerDensity {n : ℕ | R * (f n : ℝ) ≤ (f (2 * n) : ℝ)}

`f` is `Erdos893.f` from
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/54914c8e4fcb429392af49d784274db329ae9feb/FormalConjectures/ErdosProblems/893.lean)
(`f n = ∑ k ∈ Finset.Icc 1 n, σ 0 (2^k - 1)`), and `Set.lowerDensity` is formal-conjectures'
lower density from `FormalConjecturesForMathlib/Data/Set/Density.lean` at the same commit: the
`liminf` over $b \to \infty$ of $\#(S \cap [0, b))/b$.

Points to note:

- $f(0) = 0$, so $n = 0$ is always in the set, which does not change a density. For $n \ge 1$,
  $f(n) \ge 1$, so the condition is exactly $f(2n)/f(n) \ge R$.
- For $R \le 0$ the set is all of ℕ. The content is for large $R$.
- The theorem implies the proposition of formal-conjectures' `erdos_893.variants.unbounded`
  ($f(2n)/f(n)$ is unbounded; the implication is short and not included here). It does not
  imply the open `erdos_893` ($f(2n)/f(n) \to \infty$).
- Venkat's theorem gives an explicit lower bound for the density. The Lean statement only says
  that the density is positive.

## What is known, and what is new here

- V. Kovač and F. Luca, *On the number of divisors of Mersenne numbers*,
  [arXiv:2506.04883](https://arxiv.org/abs/2506.04883): $f(2n)/f(n)$ is unbounded.
- S. Venkat, *Divisors of Mersenne numbers under doubling*, hexagonmath.org 2611.00366
  (2026-11-12), [doi:10.5281/zenodo.24148392](https://doi.org/10.5281/zenodo.24148392). It
  proves the multiplier inequality $f(mn) \ge 2^{\tau(m) - 2} f(n)$ and, as its Theorem B, the
  positive lower density of $\{n : f(2n) > C f(n)\}$, with an explicit constant. This repository
  formalizes that theorem. The preprint describes itself as primarily AI-generated.
- Lean proofs of the unbounded variant exist, among them
  [SimonZakaria/erdos-893-lean](https://github.com/SimonZakaria/erdos-893-lean), whose proof of
  Bang's theorem for base 2 this repository reuses.

A literature search on 2026-12-16 (arXiv, OpenAlex, hexagonmath.org, GitHub code, repositories
and issues, the erdosproblems.com forum) found no Lean proof of the density statement. So what
this repository adds is, as far as we know, the first Lean proof of Venkat's Theorem B. Earlier
references and corrections are welcome.

## The proof

Write $w(k) = \tau(2^k - 1)$.

1. Bang's theorem for base 2 (`Bang2.exists_primitive_prime`). For $m \ge 2$, $m \ne 6$, the
   number $2^m - 1$ has a primitive prime divisor $p_m$: it divides $2^m - 1$ and no
   $2^l - 1$ with $1 \le l < m$.
2. `key`. If $j \mid N$ and $S$ is a set of divisors $d$ of $N$ with $d \nmid j$, $d \ge 2$,
   $d \ne 6$, then the primes $p_d$ are distinct and coprime to $2^j - 1$, so
   $2^{|S|} w(j) \le w(N)$.
3. `w_mul`, `f_mul`. Taking $S = \{j m' : m' \mid m,\ m' \ne 1\} \setminus \{6\}$ gives
   $2^{\tau(m)} w(j) \le 4\, w(mj)$, and summing over $k = mj$ gives
   $2^{\tau(m)} f(x) \le 4 f(mx)$.
4. `f_chain`. With $m = 6^i \le 2^{3i}$ and $\tau(6^i) = (i + 1)^2$,
   $2^{(i+1)^2} f(n) \le 4 f(2^{3i} n)$.
5. `exists_good`. Let $K = 3(3\rho + 2)$. Every $n \ge 1$ has some $t < K$ with
   $2^\rho f(2^t n) \le f(2^{t+1} n)$. Otherwise $f(2^K n) < 2^{\rho K} f(n)$, which contradicts
   step 4.
6. `proof`. Choose $\rho$ with $2^\rho > R$. The map $n \mapsto 2^{t(n)} n$ sends
   $[1, b/2^K]$ into the set of good $n$ below $b$, and each fibre has at most $K$ elements.
   So for $b \ge 2^K$ the proportion of good $n$ below $b$ is at least $1/(K\, 2^{K+1})$.

## Building

Requires [elan](https://github.com/leanprover/elan). The project pins Lean and depends on
formal-conjectures, which brings in Mathlib.

    lake exe cache get
    lake build
    lake env lean Check.lean

`Check.lean` prints the axioms of the proof: exactly `propext`, `Classical.choice` and
`Quot.sound`. CI runs the same steps.

A port to Lean v4.35.0 and Mathlib alone, in the layout of the
[Palomar registry](https://palomar-registry.org/), is in
[erdos893-mersenne-density-palomar](https://github.com/tunaovul/erdos893-mersenne-density-palomar).

Layout: `Erdos893MersenneDensity/Statement.lean` (the statement),
`Erdos893MersenneDensity/Proof.lean` (the proof, about 260 lines) and
`Erdos893MersenneDensity/Bang2.lean` (Bang's theorem for base 2, ported from
SimonZakaria/erdos-893-lean).

## How it was made

An AI agent (Claude Fable 5.2) re-derived the multiplier inequality and the density argument
from a one-page brief on #893. A separate referee session then found Venkat's preprint, which
already contains both, so no new mathematics is claimed. An AI agent drafted the Lean statement,
which I approved before any proving. Bang's theorem was ported from SimonZakaria's repository to
the toolchain used here, with one lifting-the-exponent step rewritten. Two AI agents (Claude
Fable 5.2) then wrote Lean proofs in parallel: one given only the statement (288 lines, about
15 minutes), one given the brief (259 lines, about 20 minutes). Both chose the multiplier $6^i$.
This repository contains the second. Claude Opus 5.5 prepared this repository. All agents were
Claude models (Anthropic) running in Claude Code. No human wrote the mathematics or the Lean
proof. The workflow has four fixed rules:

- An approved statement is locked and never edited during proving.
- A proof counts only when Lean's kernel accepts it.
- The final theorem may use only the three standard axioms.
- Public sources are searched for earlier results before anything is published.

## Credits

- S. Venkat, for the theorem and its proof, and V. Kovač and F. Luca, on whose work it builds.
- Zakaria Simon ([SimonZakaria/erdos-893-lean](https://github.com/SimonZakaria/erdos-893-lean)),
  for the Lean proof of Bang's theorem for base 2 in `Erdos893MersenneDensity/Bang2.lean`.
- [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
  for `Erdos893.f` and `Set.lowerDensity`, and Mathlib.

## References

- A. S. Bang, *Taltheoretiske Undersøgelser*, Tidsskrift for Mathematik (5) 4 (1886), 70–80,
  130–137.
- V. Kovač and F. Luca, *On the number of divisors of Mersenne numbers*, arXiv:2506.04883 (2025).
- S. Venkat, *Divisors of Mersenne numbers under doubling*, hexagonmath.org 2611.00366 (2026),
  doi:10.5281/zenodo.24148392.
- [Erdős problem #893](https://www.erdosproblems.com/893)

## License

Apache-2.0 (`LICENSE`). `Erdos893MersenneDensity/Bang2.lean` is ported from
[SimonZakaria/erdos-893-lean](https://github.com/SimonZakaria/erdos-893-lean) at commit
`8f372359` (Apache-2.0, copyright 2026 Zakaria Simon; licence text in
`Erdos893MersenneDensity/Bang2.LICENSE`). Its header lists the changes made here. The definitions
used by the statement come from formal-conjectures (Apache-2.0, copyright The Formal Conjectures
Authors).
