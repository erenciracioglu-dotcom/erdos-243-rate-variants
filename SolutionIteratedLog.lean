module

public import S243

public section

/-!
# Proved solution for the iterated-logarithm rate

Both theorems have the same statements as their counterparts in `ChallengeIteratedLog.lean`.
The first is `S243.erdos_243_of_iterated_log_depth` (`S243/IterLogDepth.lean`), the second is
`S243.erdos_243_of_iterated_log_rate` (`S243/IterLog.lean`). Both rest on `S243.core_weight`
(`S243/Weight.lean`); the second is proved directly and does not use the first.
-/

open Filter
open scoped Topology

namespace Erdos243

theorem sylvester_tail_of_iterated_log_rate (k : ℕ) (a : ℕ → ℕ) (ha₀ : StrictMono a)
    (ha₁ : Tendsto (fun n ↦ (a n : ℝ) / a (n - 1) ^ 2) atTop (𝓝 1))
    (ha₂ : Summable ((1 : ℚ) / a ·))
    (ha₃ : ∀ᶠ n : ℕ in atTop,
      (a n : ℝ) ^ 2 / (a (n + 1) : ℝ) ≤
        1 + ∑ i ∈ Finset.range (k + 1),
          1 / ∏ j ∈ Finset.range (i + 1), Real.log^[j] (n : ℝ)) :
    ∀ᶠ n in atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  S243.erdos_243_of_iterated_log_depth k a ha₀ ha₁ ha₂ ha₃

theorem sylvester_tail_of_log_log_rate (a : ℕ → ℕ) (ha₀ : StrictMono a)
    (ha₁ : Tendsto (fun n ↦ (a n : ℝ) / a (n - 1) ^ 2) atTop (𝓝 1))
    (ha₂ : Summable ((1 : ℚ) / a ·))
    (ha₃ : ∀ᶠ n : ℕ in atTop,
      (a n : ℝ) ^ 2 / (a (n + 1) : ℝ) ≤
        1 + 1 / (n : ℝ) + 1 / ((n : ℝ) * Real.log n) +
          1 / ((n : ℝ) * Real.log n * Real.log (Real.log n))) :
    ∀ᶠ n in atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  S243.erdos_243_of_iterated_log_rate a ha₀ ha₁ ha₂ ha₃

end Erdos243
