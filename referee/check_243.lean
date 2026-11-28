module

public import S243

public section

/-!
Referee for the Erdős #243 rate variants (kept from the first version of the repository).
The statements below are written by hand: each is formal-conjectures' `Erdos243.erdos_243` with one extra
hypothesis `ha₃`. If this file compiles, the theorems in `S243` prove exactly these statements, and
`#print axioms` shows what they depend on. The registered statements are checked independently by
`lake comparator` (`Challenge.lean` against `Solution.lean`, and `ChallengeIteratedLog.lean` against
`SolutionIteratedLog.lean`). `referee_depth_one` and `referee_depth_two` derive the written-out rates from the
general statement, as a check that the sum over iterated logarithms is read as intended.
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

/-- Rate with `k` iterated logarithms, for every `k` (the general statement). -/
theorem referee_statement_depth (k : ℕ) (a : ℕ → ℕ) (ha₀ : StrictMono a)
    (ha₁ : Tendsto (fun n ↦ (a n : ℝ) / a (n - 1) ^ 2) atTop (𝓝 1))
    (ha₂ : Summable ((1 : ℚ) / a ·))
    (ha₃ : ∀ᶠ n : ℕ in atTop,
      (a n : ℝ) ^ 2 / (a (n + 1) : ℝ) ≤
        1 + ∑ i ∈ Finset.range (k + 1),
          1 / ∏ j ∈ Finset.range (i + 1), Real.log^[j] (n : ℝ)) :
    ∀ᶠ n in atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  S243.erdos_243_of_iterated_log_depth k a ha₀ ha₁ ha₂ ha₃

/-- Rate `a n ^ 2 / a (n + 1) ≤ 1 + 1/n + 1/(n log n) + 1/(n log n log log n)`, proved directly. -/
theorem referee_statement_log_log (a : ℕ → ℕ) (ha₀ : StrictMono a)
    (ha₁ : Tendsto (fun n ↦ (a n : ℝ) / a (n - 1) ^ 2) atTop (𝓝 1))
    (ha₂ : Summable ((1 : ℚ) / a ·))
    (ha₃ : ∀ᶠ n : ℕ in atTop,
      (a n : ℝ) ^ 2 / (a (n + 1) : ℝ) ≤
        1 + 1 / (n : ℝ) + 1 / ((n : ℝ) * Real.log n) +
          1 / ((n : ℝ) * Real.log n * Real.log (Real.log n))) :
    ∀ᶠ n in atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  S243.erdos_243_of_iterated_log_rate a ha₀ ha₁ ha₂ ha₃

/-- Reading check: the general statement at `k = 1` is the log-rate statement. -/
theorem referee_depth_one (a : ℕ → ℕ) (ha₀ : StrictMono a)
    (ha₁ : Tendsto (fun n ↦ (a n : ℝ) / a (n - 1) ^ 2) atTop (𝓝 1))
    (ha₂ : Summable ((1 : ℚ) / a ·))
    (ha₃ : ∀ᶠ n : ℕ in atTop,
      (a n : ℝ) ^ 2 / (a (n + 1) : ℝ) ≤ 1 + 1 / (n : ℝ) + 1 / ((n : ℝ) * Real.log n)) :
    ∀ᶠ n in atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  refine referee_statement_depth 1 a ha₀ ha₁ ha₂ ?_
  filter_upwards [ha₃] with n hn
  simpa [Finset.sum_range_succ, Finset.prod_range_succ, add_assoc] using hn

/-- Reading check: the general statement at `k = 2` is the written-out statement. -/
theorem referee_depth_two (a : ℕ → ℕ) (ha₀ : StrictMono a)
    (ha₁ : Tendsto (fun n ↦ (a n : ℝ) / a (n - 1) ^ 2) atTop (𝓝 1))
    (ha₂ : Summable ((1 : ℚ) / a ·))
    (ha₃ : ∀ᶠ n : ℕ in atTop,
      (a n : ℝ) ^ 2 / (a (n + 1) : ℝ) ≤
        1 + 1 / (n : ℝ) + 1 / ((n : ℝ) * Real.log n) +
          1 / ((n : ℝ) * Real.log n * Real.log (Real.log n))) :
    ∀ᶠ n in atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  refine referee_statement_depth 2 a ha₀ ha₁ ha₂ ?_
  filter_upwards [ha₃] with n hn
  simpa [Finset.sum_range_succ, Finset.prod_range_succ, add_assoc] using hn

#print axioms referee_statement_depth
#print axioms referee_statement_log_log
#print axioms referee_depth_one
#print axioms referee_depth_two
#print axioms referee_statement_log
#print axioms referee_statement
#print axioms referee_statement_harmonic
#print axioms S243.wall
#print axioms S243.bounded_of_bounded_rise
#print axioms S243.exists_state
#print axioms S243.core_harmonic_shift
#print axioms S243.core_harmonic
#print axioms S243.core_weight
