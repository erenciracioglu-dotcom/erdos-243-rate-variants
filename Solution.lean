module

public import S243

public section

/-!
# Proved solution

`Erdos243.sylvester_tail_of_log_rate` has the same statement as its counterpart in `Challenge.lean`.
The proof is `S243.erdos_243_of_log_rate` (`S243/LogRate.lean`).
-/

open Filter
open scoped Topology

namespace Erdos243

theorem sylvester_tail_of_log_rate (a : ℕ → ℕ) (ha₀ : StrictMono a)
    (ha₁ : Tendsto (fun n ↦ (a n : ℝ) / a (n - 1) ^ 2) atTop (𝓝 1))
    (ha₂ : Summable ((1 : ℚ) / a ·))
    (ha₃ : ∀ᶠ n : ℕ in atTop,
      (a n : ℝ) ^ 2 / (a (n + 1) : ℝ) ≤ 1 + 1 / (n : ℝ) + 1 / ((n : ℝ) * Real.log n)) :
    ∀ᶠ n in atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  S243.erdos_243_of_log_rate a ha₀ ha₁ ha₂ ha₃

end Erdos243
