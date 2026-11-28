module

public import Mathlib

public section

/-!
# Erdős Problem 243 under a one-sided rate with iterated logarithms

## The problem

Let `a 0 < a 1 < ⋯` be positive integers with `a n / a (n-1) ^ 2 → 1` whose reciprocal sum `∑ 1 / a n` is a
rational number. Erdős Problem 243 (<https://www.erdosproblems.com/243>) asks whether
`a n = a (n-1) ^ 2 - a (n-1) + 1` for all large `n`. Sylvester's sequence `2, 3, 7, 43, 1807, …` satisfies this
recurrence at every step, and its reciprocals sum to `1`. The problem is open.

## The result recorded here

Write `γ n = a n ^ 2 / a (n + 1) - 1`, and `log^[j]` for the natural logarithm iterated `j` times. A sequence
that eventually follows the Sylvester recurrence has `γ n ≈ 1 / a n`, which is doubly exponentially small.
For every fixed `k`, the first theorem below proves the conclusion of the problem under one extra hypothesis:

  `γ n ≤ 1/n + 1/(n log n) + 1/(n log n log log n) + ⋯ + 1/(n log n ⋯ log^[k] n)` for all large `n`.

No lower bound on `γ n` is assumed beyond `γ n → 0`, which is part of the problem. This is a partial result. It
does not solve the problem. The second theorem is the case `k = 2`, written out without sums and products.

Every term of the bound is non-summable. For every `k` the bound is eventually below `1/n + λ/(n log n)` for each
fixed `λ > 1`; that rate is not covered, and as far as we can see it is out of reach of the method.
For example, a strictly increasing sequence with `a (n+1) = ⌈a n ^ 2 / (1 + β n)⌉` for all large `n`, `β n` being
the bound above, satisfies the hypotheses and does not follow the Sylvester recurrence, so its reciprocal sum
is irrational.

## How the statement is encoded

The hypotheses `ha₀`, `ha₁`, `ha₂` and the conclusion are those of `Erdos243.erdos_243` in
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/243.lean).
The hypothesis `ha₃` is the only addition.

* The sequence is `a : ℕ → ℕ`, strictly increasing. The types allow `a 0 = 0`; then `1 / a 0 = 0` in Lean.
  This does not matter: `ha₁`, `ha₃` and the conclusion only concern large `n`, and a finite change of the
  sum does not change its rationality.
* `Summable ((1 : ℚ) / a ·)` is summability in `ℚ` with its usual topology. It says that the partial sums
  converge to a rational number. This is how formal-conjectures states that the sum is rational.
* `Real.log^[j]` is `Nat.iterate Real.log j`. In `ha₃` the term `i = 0` of the sum is `1 / n`, the term `i = 1` is
  `1 / (n * log n)`, the term `i = 2` is `1 / (n * log n * log (log n))`, and so on up to `i = k`.
* For small `n` an iterated logarithm can be zero or negative; Lean's `Real.log x` is `log |x|` with
  `Real.log 0 = 0`, and division by zero is zero. For `n = 0` the expression `a (n - 1)` is `a 0`. These
  conventions only affect finitely many `n`, and `ha₃` is only assumed for large `n`.
* In the conclusion, `-` is truncated subtraction of natural numbers. It is exact here because
  `a (n-1) ≤ a (n-1) ^ 2`.
* The bound is indexed by the smaller term `a n`; indexing it by `n + 1` gives a stronger hypothesis.
  An additional loss `O(1/n^2)` in `ha₃` is covered by the theorem with `k + 1` in place of `k`.

## Relation to earlier work

Will Cook, *Reciprocal Sums and the Sylvester Recurrence* (September 2026,
<https://github.com/wcook04/plectis-erdos/tree/a501de956765730ba4e6c9ad284e6d65855d533a/paper/243>), proves the
conclusion under `γ n ≤ 1/n + K / n ^ (1 + ε)`, which contains the case `k = 0`. That paper notes that its product
estimate fails at `γ n = (1 + 1/log n)/n` and does not decide that case. The case `k = 1` is the registry record
PALOMAR-2026-11-28-000101, from this repository (`Challenge.lean`). The theorem below covers every `k`; the cases
`k ≥ 2` were not formalized before. The statement for every depth, with a proof sketch, has been in
`notes/astra_round1.md` of this repository since its first version (28 November 2026).
The proof uses a bounded-rise lemma that is Cook's theorem on a bounded negative part; it was proved again here.
The authors of this formalization did not find the theorem below in the literature. The search was made by an
AI model and covered the sources listed in `formalization.yaml` and the comments on the problem page of
erdosproblems.com as of 29 November 2026 (eight comments, no proof claim). Novelty is not established beyond
that search.

## Who may care

The result belongs to the study of irrationality of reciprocal sums of rapidly growing integer sequences
(Erdős–Straus 1964, Badea 1993, Duverney 2001, Koizumi 2026, Cook 2026). One-sided growth conditions under which
a rational sum forces the Sylvester recurrence have been pushed from `γ n ≤ 0` (classical) to the rate
`1 + o(1/n)` (Koizumi, as reported in Cook's paper), to `limsup n * γ n < 1`, and to `γ n ≤ 1/n` with a summable
excess (Cook). The theorem below allows the non-summable excess `1/(n log n) + ⋯ + 1/(n log n ⋯ log^[k] n)` for
every `k`. What remains between these bounds and `λ/(n log n)`, `λ > 1`, is where rounding arguments of this
kind stop, as far as we can see. On the problem page, Cook asks (11 September 2026) whether the mechanism behind
his bounded-rise theorem can be pushed beyond the growth regimes that his papers control; the theorem below is an
answer in that direction. The library also contains the abstract criterion `S243.core_weight` behind it.

## How it was produced

All mathematics and all Lean code were written by AI models (GPT-6.2 Astra and Claude Fable 5.2) under human
supervision. No human expert has reviewed the argument. See `README.md` and `formalization.yaml`.
The repository is licensed under Apache-2.0.
-/

open Filter
open scoped Topology

namespace Erdos243

/--
**Erdős Problem 243 under a one-sided rate with `k` iterated logarithms.**
Let `a 0 < a 1 < ⋯` be natural numbers with `a n / a (n-1) ^ 2 → 1` and rational reciprocal sum. If, for all
large `n`, `a n ^ 2 / a (n + 1) ≤ 1 + 1/n + 1/(n log n) + ⋯ + 1/(n log n ⋯ log^[k] n)`,
then `a n = a (n-1) ^ 2 - a (n-1) + 1` for all large `n`.
-/
theorem sylvester_tail_of_iterated_log_rate (k : ℕ) (a : ℕ → ℕ) (ha₀ : StrictMono a)
    (ha₁ : Tendsto (fun n ↦ (a n : ℝ) / a (n - 1) ^ 2) atTop (𝓝 1))
    (ha₂ : Summable ((1 : ℚ) / a ·))
    (ha₃ : ∀ᶠ n : ℕ in atTop,
      (a n : ℝ) ^ 2 / (a (n + 1) : ℝ) ≤
        1 + ∑ i ∈ Finset.range (k + 1),
          1 / ∏ j ∈ Finset.range (i + 1), Real.log^[j] (n : ℝ)) :
    ∀ᶠ n in atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  sorry

/--
**The case `k = 2`, written out.** If `a n ^ 2 / a (n + 1) ≤ 1 + 1/n + 1/(n log n) + 1/(n log n log log n)`
for all large `n`, then `a n = a (n-1) ^ 2 - a (n-1) + 1` for all large `n`.
-/
theorem sylvester_tail_of_log_log_rate (a : ℕ → ℕ) (ha₀ : StrictMono a)
    (ha₁ : Tendsto (fun n ↦ (a n : ℝ) / a (n - 1) ^ 2) atTop (𝓝 1))
    (ha₂ : Summable ((1 : ℚ) / a ·))
    (ha₃ : ∀ᶠ n : ℕ in atTop,
      (a n : ℝ) ^ 2 / (a (n + 1) : ℝ) ≤
        1 + 1 / (n : ℝ) + 1 / ((n : ℝ) * Real.log n) +
          1 / ((n : ℝ) * Real.log n * Real.log (Real.log n))) :
    ∀ᶠ n in atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  sorry

end Erdos243
