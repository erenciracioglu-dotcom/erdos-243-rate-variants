module

public import Mathlib
public import S243.Wall
public import S243.State

public section

open Filter
open scoped Topology

set_option autoImplicit false

namespace S243

private theorem le_of_scaled_le_main {x y d : ℕ} (hd : 0 < d)
    (h : x * d ≤ y * d) : x ≤ y := by
  by_contra! hy
  exact (not_lt_of_ge h) (mul_lt_mul_of_pos_right hy hd)

theorem core (b : ℕ → ℕ) (hb2 : ∀ n, 2 ≤ b n) (hmono : StrictMono b)
    (hsum : Summable (fun n => (1 : ℚ) / (b n : ℚ)))
    (hlim : Tendsto (fun n => (b (n + 1) : ℝ) / (b n : ℝ) ^ 2) atTop (𝓝 1))
    (c : ℕ) (hrate : ∀ᶠ n in atTop, (n + c) * b n ^ 2 ≤ (n + c + 1) * b (n + 1)) :
    ∀ᶠ n in atTop, b (n + 1) = b n ^ 2 - b n + 1 := by
  classical
  obtain ⟨C, D, hD, hC, hCpos, hU⟩ := exists_state b hb2 hmono hsum hlim
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hU.and hrate)
  let N := N₀ + 1
  let K := C N
  have hNpos : 0 < N := by dsimp [N]; omega
  have hstep (n : ℕ) (hn : N ≤ n) :
      C (n + 1) * (n + c) ≤ C n * (n + c + 1) := by
    obtain ⟨hu, hr⟩ := hN₀ n (by dsimp [N] at hn; omega)
    have hp : 0 < b (n + 1) := lt_of_lt_of_le (by decide : 0 < 2) (hb2 _)
    apply le_of_scaled_le_main hp
    calc
      C (n + 1) * (n + c) * b (n + 1) = (C (n + 1) * b (n + 1)) * (n + c) := by ring
      _ ≤ (C n * b n ^ 2) * (n + c) := Nat.mul_le_mul_right _ hu
      _ = C n * ((n + c) * b n ^ 2) := by ring
      _ ≤ C n * ((n + c + 1) * b (n + 1)) := Nat.mul_le_mul_left _ hr
      _ = _ := by ring
  have hlin (j : ℕ) : C (N + j) ≤ K * (N + j + c) := by
    induction j with
    | zero =>
      change K ≤ K * (N + c)
      calc
        K = K * 1 := by simp
        _ ≤ K * (N + c) := Nat.mul_le_mul_left _ (by omega)
    | succ j ih =>
      let n := N + j
      change C n ≤ K * (n + c) at ih
      change C (n + 1) ≤ K * (n + 1 + c)
      have hn : N ≤ n := by dsimp [n]; omega
      apply le_of_scaled_le_main (show 0 < n + c by omega)
      calc
        C (n + 1) * (n + c) ≤ C n * (n + c + 1) := hstep n hn
        _ ≤ (K * (n + c)) * (n + c + 1) := Nat.mul_le_mul_right _ ih
        _ = _ := by ring
  have hrise (j : ℕ) : C (N + (j + 1)) ≤ C (N + j) + K := by
    let n := N + j
    change C (n + 1) ≤ C n + K
    have hn : N ≤ n := by dsimp [n]; omega
    have hl : C n ≤ K * (n + c) := hlin j
    apply le_of_scaled_le_main (show 0 < n + c by omega)
    calc
      C (n + 1) * (n + c) ≤ C n * (n + c + 1) := hstep n hn
      _ = C n * (n + c) + C n := by ring
      _ ≤ C n * (n + c) + K * (n + c) := Nat.add_le_add_left hl _
      _ = _ := by ring
  obtain ⟨M, hM⟩ := bounded_of_bounded_rise
    (fun j => b (N + j)) (fun j => C (N + j)) (fun j => D (N + j)) K
    (fun j => hb2 (N + j)) (fun j => hD (N + j)) (fun j => hC (N + j))
    (fun j => hCpos (N + j)) hrise

  -- Once n + c exceeds the bound on C, the scaled step forbids even a unit rise.
  let T := N + M + 1
  have hdown (n : ℕ) (hn : T ≤ n) : C (n + 1) ≤ C n := by
    have hnN : N ≤ n := by dsimp [T] at hn; omega
    have hmn : M < n + c := by dsimp [T] at hn; omega
    have hbnd : C (N + (n - N)) ≤ M := hM (n - N)
    rw [show N + (n - N) = n by omega] at hbnd
    by_contra! hlt
    have hle : C n * (n + c) + (n + c) ≤ C n * (n + c) + C n := calc
      C n * (n + c) + (n + c) = (C n + 1) * (n + c) := by ring
      _ ≤ C (n + 1) * (n + c) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ C n * (n + c + 1) := hstep n hnN
      _ = _ := by ring
    omega
  have hex : ∃ k : ℕ, ∃ n : ℕ, T ≤ n ∧ C n = k := ⟨C T, T, le_rfl, rfl⟩
  obtain ⟨J, hJT, hJC⟩ := Nat.find_spec hex
  have hmin (n : ℕ) (hn : T ≤ n) : Nat.find hex ≤ C n :=
    Nat.find_min' hex ⟨n, hn, rfl⟩
  have hflat (j : ℕ) : C (J + j) = Nat.find hex := by
    induction j with
    | zero => exact hJC
    | succ j ih =>
      have hle := hdown (J + j) (by omega)
      exact le_antisymm (hle.trans ih.le) (hmin (J + (j + 1)) (by omega))
  have htail (m : ℕ) (hm : J ≤ m) : C m = Nat.find hex := by
    simpa only [show J + (m - J) = m by omega] using hflat (m - J)

  refine eventually_atTop.2 ⟨J, ?_⟩
  intro n hn
  have heq1 : C (n + 1) = C n := (htail _ (by omega)).trans (htail n hn).symm
  have heq2 : C (n + 1 + 1) = C n := (htail _ (by omega)).trans (htail n hn).symm
  have h0 := hC n
  have h1 := hC (n + 1)
  rw [heq1] at h0
  rw [heq2, heq1, hD n] at h1
  have hm : (b n ^ 2 + 1) * C n = (b (n + 1) + b n) * C n := calc
    (b n ^ 2 + 1) * C n = C n + b n * (b n * C n) := by ring
    _ = C n + b n * (C n + D n) := by rw [h0]
    _ = (C n + b n * D n) + b n * C n := by ring
    _ = (b (n + 1) + b n) * C n := by rw [h1]; ring
  have hv : b n ^ 2 + 1 = b (n + 1) + b n :=
    le_antisymm (le_of_scaled_le_main (hCpos n) hm.le)
      (le_of_scaled_le_main (hCpos n) hm.ge)
  have hp := hb2 (n + 1)
  omega

/-- Erdős problem 243 under the one-sided rate condition `a n ≥ (1 - 1/n) * a (n-1)^2`. -/
theorem erdos_243_of_rate (a : ℕ → ℕ) (ha₀ : StrictMono a)
    (ha₁ : Tendsto (fun n ↦ (a n : ℝ) / a (n - 1) ^ 2) atTop (𝓝 1))
    (ha₂ : Summable ((1 : ℚ) / a ·))
    (ha₃ : ∀ᶠ n : ℕ in atTop, (1 - 1 / (n : ℝ)) * (a (n - 1) : ℝ) ^ 2 ≤ a n) :
    ∀ᶠ n in atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  let b : ℕ → ℕ := fun n => a (n + 2)
  have hidx (n : ℕ) : n ≤ a n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (ha₀ (Nat.lt_succ_self n)))
  have hb (n : ℕ) : 2 ≤ b n :=
    le_trans (by omega : 2 ≤ n + 2) (hidx (n + 2))
  have hbmono : StrictMono b := by
    intro i j hij
    exact ha₀ (show i + 2 < j + 2 by omega)
  have hbs : Summable (fun n => (1 : ℚ) / (b n : ℚ)) :=
    (summable_nat_add_iff 2).2 ha₂
  have hblim : Tendsto (fun n => (b (n + 1) : ℝ) / (b n : ℝ) ^ 2) atTop (𝓝 1) := by
    have h := ha₁.comp (tendsto_add_atTop_nat 3)
    exact h
  have hbrate : ∀ᶠ n : ℕ in atTop, (n + 2) * b n ^ 2 ≤ (n + 2 + 1) * b (n + 1) := by
    filter_upwards [(tendsto_add_atTop_nat 3).eventually ha₃] with n hn
    change (1 - 1 / ((n + 3 : ℕ) : ℝ)) * (a (n + 2) : ℝ) ^ 2 ≤ (a (n + 3) : ℝ) at hn
    change (n + 2) * a (n + 2) ^ 2 ≤ (n + 3) * a (n + 3)
    push_cast at hn
    have hp : 0 < (n : ℝ) + 3 := by positivity
    have hh := mul_le_mul_of_nonneg_left hn hp.le
    have haux : ((n : ℝ) + 3) * (1 - 1 / ((n : ℝ) + 3)) = (n : ℝ) + 2 := by
      field_simp [ne_of_gt hp] <;> ring
    rw [← mul_assoc, haux] at hh
    exact_mod_cast hh
  obtain ⟨N, hN⟩ := eventually_atTop.1 (core b hb hbmono hbs hblim 2 hbrate)
  refine eventually_atTop.2 ⟨N + 3, ?_⟩
  intro m hm
  have h := hN (m - 3) (by omega)
  change a (m - 3 + 3) = a (m - 3 + 2) ^ 2 - a (m - 3 + 2) + 1 at h
  simpa only [show m - 3 + 3 = m by omega, show m - 3 + 2 = m - 1 by omega] using h

end S243
