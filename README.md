# Erdős Problem 243: two Lean-verified one-sided rate variants

**Status: partial results. This does not settle Erdős Problem 243.**
Published 28 November 2026. License: Apache-2.0.

## The problem
Let `a 0 < a 1 < ...` be positive integers with `a n / a (n-1)^2 → 1` and `∑ 1 / a n` rational.
Erdős and Straus (1964) asked whether `a n = a (n-1)^2 - a (n-1) + 1` must hold for all large `n`
(a "Sylvester tail"). See <https://www.erdosproblems.com/243>.

## What is proved here (Lean 4, no `sorry`, standard axioms only)
Both theorems have exactly the hypotheses of `Erdos243.erdos_243` in
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures) plus one extra hypothesis `ha₃`,
and the same conclusion.

1. `S243.erdos_243_of_rate` — extra hypothesis: eventually `(1 - 1/n) * a (n-1)^2 ≤ a n`.
2. `S243.erdos_243_of_harmonic_rate` — extra hypothesis: eventually
   `(n-1) * H (n-1) * a (n-1)^2 ≤ n * H n * a n`, where `H n` is the n-th harmonic number; i.e.
   `a n / a (n-1)^2 ≥ 1 - 1/n - (n-1) / (n^2 * H n)`. This hypothesis is weaker than the one in (1).

```lean
theorem erdos_243_of_harmonic_rate (a : ℕ → ℕ) (ha₀ : StrictMono a)
    (ha₁ : Tendsto (fun n ↦ (a n : ℝ) / a (n - 1) ^ 2) atTop (𝓝 1))
    (ha₂ : Summable ((1 : ℚ) / a ·))
    (ha₃ : ∀ᶠ n : ℕ in atTop,
      ((n - 1 : ℕ) : ℚ) * harmonic (n - 1) * (a (n - 1) : ℚ) ^ 2 ≤
        (n : ℚ) * harmonic n * (a n : ℚ)) :
    ∀ᶠ n in atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1
```

## Idea of the proof
Write the sum as `p/q` and keep the unreduced integer state `D (n+1) = a n * D n`, `C (n+1) = a n * C n - D n`
(`C n = D n * ∑_{k ≥ n} 1 / a k` is a positive integer). A Sylvester tail is the same as `C` being eventually constant.

* `Wall.lean`: if `C (n+1) ≤ C n + B` for all `n`, then `C` is bounded. The gcd chain `gcd (C n) (D n)` stabilises;
  afterwards every prime of every `a n` stays in the denominator, so `B` such primes and the Chinese remainder
  theorem give `B` consecutive values that the numerator can neither take nor jump over.
* `State.lean`: construction of `C`, `D` from a rational sum, positivity, and the bound
  `C (n+1) * a (n+1) ≤ C n * a n ^ 2` for large `n` (geometric tail estimate).
* `Main.lean`: under the rate `1 - 1/n`, `C n / n` is non-increasing, hence the rise is bounded; conclude.
* `Harmonic.lean`: with the weight `w n = n * H n`, `θ n = C n / w n` is non-increasing. Either `θ` drops below 1
  at some point, and then `C n ≤ K * n` with `K < H n` is invariant and the rise is bounded; or `θ ≥ 1` for ever,
  and then each time `θ n * (H n + 1)` crosses a window `[K + 1/4, K + 3/4]` the integrality of the rise costs
  `θ` at least `1 / (16 Θ (K+1))`, which sums to infinity.

## Relation to earlier work (please check before citing this as new)
* The case where the numerator never rises is classical (Erdős–Straus 1964; Badea). Duverney (2001) proved the
  conjecture when `∑ (a (n+1) / a n ^ 2 - 1)` converges.
* The bounded-rise mechanism of `Wall.lean` is **not ours**: a note in the erdosproblems.com discussion thread for
  problem 243 and formal-conjectures issue #5291 (5 September 2026) describe the same statement.
  Theorem 1 is a corollary of it, stated in terms of the sequence only.
* Theorem 2 allows unbounded rises (of order `log n`). We have not found it stated elsewhere, but we could not read
  the whole discussion thread, so we make no priority claim.
* State coordinates as in Koizumi, arXiv:2504.05933.

## How it was made
Mathematics and Lean code: GPT-6.2 Astra (OpenAI), prompted through a command-line client, in two research rounds and
eight Lean-writing calls. Problem choice, reformulation, proof blueprints, statement design, audit of the generated
files and referee: Claude Fable 5.2 (Anthropic). Everything was compiled on the PC of
Faruk Eren Çıracıoğlu (Independent Researcher, Türkiye), who initiated and supervised the project.
One generated file initially contained a local macro that made an ill-typed frozen signature elaborate;
the audit caught it, the signature was corrected (`∀ᶠ n : ℕ in atTop`) and the macro removed.

## Checking it yourself
Lean `v4.27.0`, Mathlib `v4.27.0`. The four files only import Mathlib and each other.
`lake build S243.Harmonic`, then `lake env lean referee/check_243.lean` should print, for both
`referee_statement` and `referee_statement_harmonic`:
`depends on axioms: [propext, Classical.choice, Quot.sound]`.

## Notes that are not formalized
`notes/astra_round1.md` and `notes/astra_round2.md` are the unedited answers of the two research rounds. They contain
further partial results that were checked by reading only, not by Lean: a rate theorem with iterated logarithms,
a "rise at most 2" criterion, a smooth-rate irrationality theorem (`a (n+1) / a n ^ 2 = 1 - C/n + o(n^(-C))`), and a
structural constraint on counterexamples with bounded reduced rise. `notes/blueprint_*.md` are the proof plans given
to the model for the Lean files (the frozen signature in `blueprint_main.md` is the ill-typed first version).

## Layout
`S243/` Lean sources, `referee/check_243.lean` hand-written statements and axiom check, `logs/` referee output.
Standalone Lake project: `lake exe cache get` (optional), `lake build`, `lake env lean referee/check_243.lean`.
