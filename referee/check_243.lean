module

public import S243

public section

/-!
Referee for the Erdős #243 rate variants (kept from the first version of the repository).
The statements below are written by hand: each is formal-conjectures' `Erdos243.erdos_243` with one extra
hypothesis `ha₃`. If this file compiles, the theorems in `S243` prove exactly these statements, and
`#print axioms` shows what they depend on. The registered statement is checked independently by
`lake comparator` (`Challenge.lean` against `Solution.lean`).
-/

open Filter
open scoped Topology

/-- Rate `a n ^ 2 / a (n + 1) ≤ 1 + 1/n + 1/(n log n)` (the main statement). -/
theorem referee_statement_log (a : ℕ → ℕ) (ha₀ : StrictMono a)
    (ha₁ : Tendsto (fun n ↦ (a n : ℝ) / a (n - 1) ^ 2) atTop (𝓝 1))
    (ha₂ : Summable ((1 : ℚ) / a ·))
    (ha₃ : ∀ᶠ n : ℕ in atTop,
      (a n : ℝ) ^ 2 / (a (n + 1) : ℝ) ≤ 1 + 1 / (n : ℝ) + 1 / ((n : ℝ) * Real.log n)) :
    ∀ᶠ n in atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  S243.erdos_243_of_log_rate a ha₀ ha₁ ha₂ ha₃

/-- Rate `a n ≥ (1 - 1/n) * a (n-1)^2`. -/
theorem referee_statement (a : ℕ → ℕ) (ha₀ : StrictMono a)
    (ha₁ : Tendsto (fun n ↦ (a n : ℝ) / a (n - 1) ^ 2) atTop (𝓝 1))
    (ha₂ : Summable ((1 : ℚ) / a ·))
    (ha₃ : ∀ᶠ n : ℕ in atTop, (1 - 1 / (n : ℝ)) * (a (n - 1) : ℝ) ^ 2 ≤ a n) :
    ∀ᶠ n in atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  S243.erdos_243_of_rate a ha₀ ha₁ ha₂ ha₃

/-- Rate `a n * (n * H n) ≥ a (n-1)^2 * ((n-1) * H (n-1))`, `H` the harmonic numbers. -/
theorem referee_statement_harmonic (a : ℕ → ℕ) (ha₀ : StrictMono a)
    (ha₁ : Tendsto (fun n ↦ (a n : ℝ) / a (n - 1) ^ 2) atTop (𝓝 1))
    (ha₂ : Summable ((1 : ℚ) / a ·))
    (ha₃ : ∀ᶠ n : ℕ in atTop,
      ((n - 1 : ℕ) : ℚ) * harmonic (n - 1) * (a (n - 1) : ℚ) ^ 2 ≤
        (n : ℚ) * harmonic n * (a n : ℚ)) :
    ∀ᶠ n in atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  S243.erdos_243_of_harmonic_rate a ha₀ ha₁ ha₂ ha₃

#print axioms referee_statement_log
#print axioms referee_statement
#print axioms referee_statement_harmonic
#print axioms S243.wall
#print axioms S243.bounded_of_bounded_rise
#print axioms S243.exists_state
#print axioms S243.core_harmonic_shift
#print axioms S243.core_harmonic
