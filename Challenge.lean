module

public import Mathlib

public section

/-!
# Erdős Problem 243 under a one-sided logarithmic rate

## The problem

Let `a 0 < a 1 < ⋯` be positive integers with `a n / a (n-1) ^ 2 → 1` whose reciprocal sum `∑ 1 / a n` is a
rational number. Erdős Problem 243 (<https://www.erdosproblems.com/243>) asks whether
`a n = a (n-1) ^ 2 - a (n-1) + 1` for all large `n`. Sylvester's sequence `2, 3, 7, 43, 1807, …` satisfies this
recurrence at every step, and its reciprocals sum to `1`. The problem is open.

## The result recorded here

Write `γ n = a n ^ 2 / a (n + 1) - 1`. A sequence that eventually follows the Sylvester recurrence has
`γ n ≈ 1 / a n`, which is doubly exponentially small. The theorem below proves the conclusion of the problem
under one extra hypothesis: `γ n ≤ 1/n + 1/(n log n)` for all large `n`. No lower bound on `γ n` is assumed
beyond `γ n → 0`, which is part of the problem. This is a partial result. It does not solve the problem.

For example, for a large enough seed the sequence `a (n+1) = ⌈a n ^ 2 / (1 + 1/n + 1/(n log n))⌉` satisfies the
hypotheses and does not follow the Sylvester recurrence, so its reciprocal sum is irrational.

## How the statement is encoded

The hypotheses `ha₀`, `ha₁`, `ha₂` and the conclusion are those of `Erdos243.erdos_243` in
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/243.lean).
The hypothesis `ha₃` is the only addition.

* The sequence is `a : ℕ → ℕ`, strictly increasing. The types allow `a 0 = 0`; then `1 / a 0 = 0` in Lean.
  This does not matter: `ha₁`, `ha₃` and the conclusion only concern large `n`, and a finite change of the
  sum does not change its rationality.
* `Summable ((1 : ℚ) / a ·)` is summability in `ℚ` with its usual topology. It says that the partial sums
  converge to a rational number. This is how formal-conjectures states that the sum is rational.
* For `n = 0` the expression `a (n - 1)` is `a 0`, and `Real.log 0 = Real.log 1 = 0` with division by zero
  equal to zero. These conventions only affect finitely many `n`.
* In the conclusion, `-` is truncated subtraction of natural numbers. It is exact here because
  `a (n-1) ≤ a (n-1) ^ 2`.
* In `ha₃` the bound is indexed by the smaller term `a n`. A bound indexed by the larger term,
  `1 + 1/(n+1) + 1/((n+1) log (n+1))`, is stronger and implies `ha₃`.

## Relation to earlier work

Will Cook, *Reciprocal Sums and the Sylvester Recurrence* (September 2026,
<https://github.com/wcook04/plectis-erdos/tree/a501de956765730ba4e6c9ad284e6d65855d533a/paper/243>), proves the same
conclusion under `γ n ≤ 1/n + K / n ^ (1 + ε)` (corollary "an inclusive one-sided `1/n` bound"). That paper notes
that its product estimate fails for `γ n = (1 + 1/log n)/n`, where `(∏ j < n, a j) / a n` can grow like `n log n`,
and it does not decide that case. The theorem below covers it. The excess `1/(n log n)` is not summable.
The proof uses a bounded-rise lemma that is Cook's theorem on a bounded negative part; it was proved again here.
As far as we can see, the method does not reach `γ n ≤ 1/n + λ/(n log n)` with `λ > 1`.
The authors of this formalization did not find the theorem below in the literature. The search was made by an
AI model and covered the sources listed in `formalization.yaml`; it did not include the discussion threads on
erdosproblems.com. Novelty is therefore not established beyond that search.

## Who may care

The result belongs to the study of irrationality of reciprocal sums of rapidly growing integer sequences
(Erdős–Straus 1964, Badea 1993, Duverney 2001, Koizumi 2026, Cook 2026). One-sided growth conditions under which
a rational sum forces the Sylvester recurrence have been pushed from `γ n ≤ 0` (classical) to the rate
`1 + o(1/n)` (Koizumi, as reported in Cook's paper), to `limsup n * γ n < 1`, and to `γ n ≤ 1/n` with a summable
excess (Cook). As far as we know, the theorem below is the first such criterion with a non-summable excess over
`1/n`. Its proof also suggests where rounding arguments of this kind stop: at the coefficient `1` of
`1/(n log n)`.

## How it was produced

All mathematics and all Lean code were written by AI models (GPT-6.2 Astra and Claude Fable 5.2) under human
supervision. No human expert has reviewed the argument. See `README.md` and `formalization.yaml`.
The repository is licensed under Apache-2.0.
-/

open Filter
open scoped Topology

namespace Erdos243

/--
**Erdős Problem 243 under a one-sided logarithmic rate.**
Let `a 0 < a 1 < ⋯` be natural numbers with `a n / a (n-1) ^ 2 → 1` and rational reciprocal sum.
If `a n ^ 2 / a (n + 1) ≤ 1 + 1/n + 1/(n log n)` for all large `n`,
then `a n = a (n-1) ^ 2 - a (n-1) + 1` for all large `n`.
-/
theorem sylvester_tail_of_log_rate (a : ℕ → ℕ) (ha₀ : StrictMono a)
    (ha₁ : Tendsto (fun n ↦ (a n : ℝ) / a (n - 1) ^ 2) atTop (𝓝 1))
    (ha₂ : Summable ((1 : ℚ) / a ·))
    (ha₃ : ∀ᶠ n : ℕ in atTop,
      (a n : ℝ) ^ 2 / (a (n + 1) : ℝ) ≤ 1 + 1 / (n : ℝ) + 1 / ((n : ℝ) * Real.log n)) :
    ∀ᶠ n in atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  sorry

end Erdos243
