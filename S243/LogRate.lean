module

public import Mathlib
public import S243.Harmonic

public section

open Filter
open scoped Topology

set_option autoImplicit false

namespace S243

private theorem hl_mono : Monotone harmonic := by
  apply monotone_nat_of_le_succ
  intro n
  rw [harmonic_succ]
  exact le_add_of_nonneg_right (by positivity)

/-- One step of the comparison between the logarithmic rate and the shifted harmonic weight
`m * (H m - 1)`. The only analytic input is `H m ≤ 1 + log m`. -/
private theorem hl_step (m p q : ℕ) (hm : 4 ≤ m) (hq : 0 < q)
    (h : (p : ℝ) ^ 2 / (q : ℝ) ≤ 1 + 1 / (m : ℝ) + 1 / ((m : ℝ) * Real.log m)) :
    ((m : ℕ) : ℚ) * (harmonic m + (-1)) * (p : ℚ) ^ 2 ≤
      ((m + 1 : ℕ) : ℚ) * (harmonic (m + 1) + (-1)) * (q : ℚ) := by
  have hH4 : (2 : ℚ) ≤ harmonic 4 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hH : (2 : ℚ) ≤ harmonic m := hH4.trans (hl_mono hm)
  have hHr : (2 : ℝ) ≤ ((harmonic m : ℚ) : ℝ) := by exact_mod_cast hH
  have hlog : ((harmonic m : ℚ) : ℝ) ≤ 1 + Real.log m := harmonic_le_one_add_log m
  have hM : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hQ : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hd : (0 : ℝ) < ((harmonic m : ℚ) : ℝ) - 1 := by linarith only [hHr]
  have hw : (0 : ℝ) < (m : ℝ) * (((harmonic m : ℚ) : ℝ) - 1) := mul_pos hM hd
  have h1 : (p : ℝ) ^ 2 ≤
      (1 + 1 / (m : ℝ) + 1 / ((m : ℝ) * Real.log m)) * (q : ℝ) := (div_le_iff₀ hQ).1 h
  have h2 : 1 / ((m : ℝ) * Real.log m) ≤
      1 / ((m : ℝ) * (((harmonic m : ℚ) : ℝ) - 1)) := by
    apply one_div_le_one_div_of_le hw
    exact mul_le_mul_of_nonneg_left (by linarith only [hlog]) hM.le
  have h3 : (p : ℝ) ^ 2 ≤
      (1 + 1 / (m : ℝ) + 1 / ((m : ℝ) * (((harmonic m : ℚ) : ℝ) - 1))) * (q : ℝ) := by
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hQ.le)
    linarith only [h2]
  have e : (m : ℝ) * (((harmonic m : ℚ) : ℝ) - 1) *
      ((1 + 1 / (m : ℝ) + 1 / ((m : ℝ) * (((harmonic m : ℚ) : ℝ) - 1))) * (q : ℝ)) =
      ((m : ℝ) * (((harmonic m : ℚ) : ℝ) - 1) + ((harmonic m : ℚ) : ℝ)) * (q : ℝ) := by
    have hM' : (m : ℝ) ≠ 0 := ne_of_gt hM
    have hd' : ((harmonic m : ℚ) : ℝ) - 1 ≠ 0 := ne_of_gt hd
    field_simp
    ring
  have h4 : (m : ℝ) * (((harmonic m : ℚ) : ℝ) - 1) * (p : ℝ) ^ 2 ≤
      ((m : ℝ) * (((harmonic m : ℚ) : ℝ) - 1) + ((harmonic m : ℚ) : ℝ)) * (q : ℝ) :=
    (mul_le_mul_of_nonneg_left h3 hw.le).trans (le_of_eq e)
  have hs : ((m + 1 : ℕ) : ℚ) * (harmonic (m + 1) + (-1)) =
      (m : ℚ) * (harmonic m - 1) + harmonic m := by
    have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
    rw [harmonic_succ]
    push_cast
    field_simp
    ring
  rw [hs]
  have hcast : (((m : ℚ) * (harmonic m + (-1)) * (p : ℚ) ^ 2 : ℚ) : ℝ) ≤
      ((((m : ℚ) * (harmonic m - 1) + harmonic m) * (q : ℚ) : ℚ) : ℝ) := by
    push_cast
    linarith only [h4]
  exact_mod_cast hcast

/-- Erdős problem 243 under the one-sided rate condition
`a n ^ 2 / a (n + 1) ≤ 1 + 1/n + 1/(n log n)` for all large `n`.

The excess `1/(n log n)` over `1/n` is not summable. With `P n = ∏ j < n, a j` the hypothesis allows
`P n / a n` to grow like `n log n` and its increments like `log n`.
The index of the bound is the index of the smaller term; this is the weakest of the possible
index conventions (a bound in terms of `n + 1` implies it). -/
theorem erdos_243_of_log_rate (a : ℕ → ℕ) (ha₀ : StrictMono a)
    (ha₁ : Tendsto (fun n ↦ (a n : ℝ) / a (n - 1) ^ 2) atTop (𝓝 1))
    (ha₂ : Summable ((1 : ℚ) / a ·))
    (ha₃ : ∀ᶠ n : ℕ in atTop,
      (a n : ℝ) ^ 2 / (a (n + 1) : ℝ) ≤
        1 + 1 / (n : ℝ) + 1 / ((n : ℝ) * Real.log n)) :
    ∀ᶠ n in atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  let b : ℕ → ℕ := fun n => a (n + 4)
  have hidx (n : ℕ) : n ≤ a n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (ha₀ (Nat.lt_succ_self n)))
  have hb (n : ℕ) : 2 ≤ b n :=
    le_trans (by omega : 2 ≤ n + 4) (hidx (n + 4))
  have hbmono : StrictMono b := by
    intro i j hij
    exact ha₀ (show i + 4 < j + 4 by omega)
  have hbs : Summable (fun n => (1 : ℚ) / (b n : ℚ)) :=
    (summable_nat_add_iff 4).2 ha₂
  have hblim : Tendsto (fun n => (b (n + 1) : ℝ) / (b n : ℝ) ^ 2) atTop (𝓝 1) := by
    have h := ha₁.comp (tendsto_add_atTop_nat 5)
    exact h
  have hβ : (1 : ℚ) ≤ harmonic 4 + (-1) := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hbrate : ∀ᶠ n : ℕ in atTop,
      ((n + 4 : ℕ) : ℚ) * (harmonic (n + 4) + (-1)) * (b n : ℚ) ^ 2 ≤
        ((n + 4 + 1 : ℕ) : ℚ) * (harmonic (n + 4 + 1) + (-1)) * (b (n + 1) : ℚ) := by
    filter_upwards [(tendsto_add_atTop_nat 4).eventually ha₃] with n hn
    have hq : 0 < a (n + 4 + 1) := lt_of_lt_of_le (by omega) (hidx (n + 4 + 1))
    exact hl_step (n + 4) (a (n + 4)) (a (n + 4 + 1)) (by omega) hq hn
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (core_harmonic_shift b hb hbmono hbs hblim 4 (by decide) (-1) hβ hbrate)
  refine eventually_atTop.2 ⟨N + 5, ?_⟩
  intro m hm
  have h := hN (m - 5) (by omega)
  change a (m - 5 + 5) = a (m - 5 + 4) ^ 2 - a (m - 5 + 4) + 1 at h
  simpa only [show m - 5 + 5 = m by omega, show m - 5 + 4 = m - 1 by omega] using h

end S243
