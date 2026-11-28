module

public import Mathlib

public section

open Filter
open scoped Topology

namespace S243

private theorem growth_bounds (b : ℕ → ℕ) (hmono : StrictMono b)
    (hlim : Tendsto (fun n => (b (n + 1) : ℝ) / (b n : ℝ) ^ 2) atTop (𝓝 1)) :
    ∃ N : ℕ, ∀ n ≥ N,
      4 ≤ b n ∧ b n ^ 2 ≤ 2 * b (n + 1) ∧ 2 * b n ≤ b (n + 1) := by
  have hid (n : ℕ) : n ≤ b n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hmono (Nat.lt_succ_self n)))
  have he : ∀ᶠ n in atTop, (1 / 2 : ℝ) < (b (n + 1) : ℝ) / (b n : ℝ) ^ 2 :=
    (tendsto_order.1 hlim).1 _ (by norm_num)
  apply eventually_atTop.1
  filter_upwards [he, eventually_ge_atTop (4 : ℕ)] with n hn hn4
  have hb4 : 4 ≤ b n := hn4.trans (hid n)
  have hpN : 0 < b n := by omega
  have hp : (0 : ℝ) < b n := by exact_mod_cast hpN
  have hh := (lt_div_iff₀ (sq_pos_of_pos hp)).1 hn
  have hsqR : (b n : ℝ) ^ 2 ≤ 2 * (b (n + 1) : ℝ) := by
    linarith only [hh]
  have hsq : b n ^ 2 ≤ 2 * b (n + 1) := by exact_mod_cast hsqR
  refine ⟨hb4, hsq, ?_⟩
  have hmul : 4 * b n ≤ b n * b n := Nat.mul_le_mul_right _ hb4
  rw [pow_two] at hsq
  omega

private theorem tail_upper (b : ℕ → ℕ) (s : ℕ → ℚ) (S : ℚ)
    (hb : ∀ k, (0 : ℚ) < b k)
    (hstep : ∀ k, s (k + 1) = s k + 1 / (b k : ℚ))
    (hs : Tendsto s atTop (𝓝 S)) (m : ℕ)
    (hg : ∀ k ≥ m, 2 * b k ≤ b (k + 1)) :
    S - s m ≤ 2 / (b m : ℚ) := by
  have hx (j : ℕ) :
      s (m + j) + 2 / (b (m + j) : ℚ) ≤ s m + 2 / (b m : ℚ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hd : (2 : ℚ) * (b (m + j) : ℚ) ≤ (b ((m + j) + 1) : ℚ) := by
        exact_mod_cast hg (m + j) (by omega)
      have hfrac : (2 : ℚ) / (b ((m + j) + 1) : ℚ) ≤ 1 / (b (m + j) : ℚ) := by
        apply (div_le_div_iff₀ (hb _) (hb _)).2
        simpa only [one_mul] using hd
      rw [Nat.add_succ, hstep (m + j)]
      simp only [div_eq_mul_inv, one_mul] at ih hfrac ⊢
      linarith only [ih, hfrac]
  have hu : S ≤ s m + 2 / (b m : ℚ) := by
    apply le_of_tendsto hs
    filter_upwards [eventually_ge_atTop m] with k hk
    have hj := hx (k - m)
    have heq : m + (k - m) = k := by omega
    rw [heq] at hj
    have hp : (0 : ℚ) ≤ 2 / (b k : ℚ) := div_nonneg (by norm_num) (hb k).le
    linarith only [hj, hp]
  linarith only [hu]

/-- Integer state attached to a sequence whose reciprocal sum is rational. -/
theorem exists_state (b : ℕ → ℕ) (hb2 : ∀ n, 2 ≤ b n) (hmono : StrictMono b)
    (hsum : Summable (fun n => (1 : ℚ) / (b n : ℚ)))
    (hlim : Tendsto (fun n => (b (n + 1) : ℝ) / (b n : ℝ) ^ 2) atTop (𝓝 1)) :
    ∃ C D : ℕ → ℕ,
      (∀ n, D (n + 1) = b n * D n) ∧
      (∀ n, C (n + 1) + D n = b n * C n) ∧
      (∀ n, 0 < C n) ∧
      (∀ᶠ n in atTop, C (n + 1) * b (n + 1) ≤ C n * b n ^ 2) := by
  let f : ℕ → ℚ := fun n => 1 / (b n : ℚ)
  let S : ℚ := ∑' n, f n
  let s : ℕ → ℚ := fun n => ∑ k ∈ Finset.range n, f k
  let t : ℕ → ℚ := fun n => S - s n
  have hS : HasSum f S := hsum.hasSum
  have hs : Tendsto s atTop (𝓝 S) := hS.tendsto_sum_nat
  have hbn (n : ℕ) : 0 < b n := by have := hb2 n; omega
  have hb (n : ℕ) : (0 : ℚ) < b n := by exact_mod_cast hbn n
  have hf (n : ℕ) : 0 < f n := one_div_pos.mpr (hb n)
  have hstep (n : ℕ) : s (n + 1) = s n + f n := Finset.sum_range_succ f n
  have hsm : Monotone s := by
    apply monotone_nat_of_le_succ
    intro n
    rw [hstep n]
    exact le_add_of_nonneg_right (hf n).le
  have hle (n : ℕ) : s n ≤ S :=
    ge_of_tendsto hs (eventually_atTop.2 ⟨n, fun _ hm => hsm hm⟩)
  have hlo (n : ℕ) : f n ≤ t n := by
    change f n ≤ S - s n
    linarith only [hle (n + 1), hstep n]
  have hts (n : ℕ) : t (n + 1) = t n - 1 / (b n : ℚ) := by
    change S - s (n + 1) = (S - s n) - f n
    rw [hstep n]
    ring

  let D : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) S.den (fun k d => b k * d)
  have hD (n : ℕ) : D (n + 1) = b n * D n := rfl
  have hden : 0 < S.den := by
    first | exact S.den_pos | exact Nat.pos_of_ne_zero S.den_nz | exact S.pos
  have hDp (n : ℕ) : 0 < D n := by
    induction n with
    | zero => exact hden
    | succ n ih => exact Nat.mul_pos (hbn n) ih
  let Z : ℕ → ℤ := Nat.rec (motive := fun _ => ℤ) S.num
    (fun k z => (b k : ℤ) * z - (D k : ℤ))
  have hZs (n : ℕ) : Z (n + 1) = (b n : ℤ) * Z n - (D n : ℤ) := rfl
  have hZ (n : ℕ) : (Z n : ℚ) = (D n : ℚ) * t n := by
    induction n with
    | zero =>
      change (S.num : ℚ) = (S.den : ℚ) * (S - s 0)
      have hs0 : s 0 = 0 := by simp [s]
      rw [hs0, sub_zero]
      first
      | exact (Rat.den_mul_eq_num S).symm
      | simpa only [mul_comm] using (Rat.mul_den_eq_num S).symm
      | have heq : (S.num : ℚ) / (S.den : ℚ) = S := Rat.num_div_den S
        have hn : (S.den : ℚ) ≠ 0 := by exact_mod_cast hden.ne'
        simpa only [mul_comm] using (div_eq_iff hn).mp heq
    | succ n ih =>
      rw [hZs n, hD n, hts n]
      push_cast
      rw [ih]
      field_simp [(hb n).ne'] <;> ring
  have hZpos (n : ℕ) : 0 < Z n := by
    have hq : 0 < (Z n : ℚ) := by
      rw [hZ n]
      exact mul_pos (by exact_mod_cast hDp n) ((hf n).trans_le (hlo n))
    exact_mod_cast hq
  let C : ℕ → ℕ := fun n => (Z n).toNat
  have hCZ (n : ℕ) : (C n : ℤ) = Z n := Int.toNat_of_nonneg (hZpos n).le
  have hC (n : ℕ) : C (n + 1) + D n = b n * C n := by
    have h : (C (n + 1) : ℤ) + (D n : ℤ) = (b n : ℤ) * (C n : ℤ) := by
      rw [hCZ (n + 1), hCZ n, hZs n] <;> ring
    exact_mod_cast h
  have hCQ (n : ℕ) : (C n : ℚ) = (D n : ℚ) * t n := by
    calc
      (C n : ℚ) = ((C n : ℤ) : ℚ) := by simp
      _ = (Z n : ℚ) := by rw [hCZ n]
      _ = _ := hZ n
  refine ⟨C, D, hD, hC, ?_, ?_⟩
  · intro n
    have h : (0 : ℤ) < C n := by rw [hCZ n]; exact hZpos n
    exact_mod_cast h
  · obtain ⟨N, hg⟩ := growth_bounds b hmono hlim
    filter_upwards [eventually_ge_atTop N] with n hn
    have hup : t (n + 2) ≤ 2 / (b (n + 2) : ℚ) :=
      tail_upper b s S hb hstep hs (n + 2) (fun k hk => (hg k (by omega)).2.2)
    have hbase : 1 / (b (n + 1) : ℚ) ≤ t (n + 1) := hlo _
    have hcm : 2 * b (n + 1) ^ 2 ≤ b n * b (n + 2) := calc
      2 * b (n + 1) ^ 2 ≤ 2 * (2 * b (n + 2)) :=
        Nat.mul_le_mul_left 2 (hg (n + 1) (by omega)).2.1
      _ = 4 * b (n + 2) := by ring
      _ ≤ b n * b (n + 2) := Nat.mul_le_mul_right _ (hg n hn).1
    have hcmQ : (2 : ℚ) * (b (n + 1) : ℚ) ^ 2 ≤ (b n : ℚ) * (b (n + 2) : ℚ) := by
      exact_mod_cast hcm
    have hfrac : (b (n + 1) : ℚ) * (2 / (b (n + 2) : ℚ)) ≤
        (b n : ℚ) * (1 / (b (n + 1) : ℚ)) := by
      simp only [← mul_div_assoc, mul_one]
      apply (div_le_div_iff₀ (hb _) (hb _)).2
      nlinarith only [hcmQ]
    have hauxQ : (C (n + 2) : ℚ) ≤ (b n : ℚ) * (C (n + 1) : ℚ) := by
      rw [hCQ (n + 2), hCQ (n + 1), hD (n + 1), Nat.cast_mul]
      calc
        _ ≤ ((b (n + 1) : ℚ) * (D (n + 1) : ℚ)) * (2 / (b (n + 2) : ℚ)) :=
          mul_le_mul_of_nonneg_left hup (by positivity)
        _ = (D (n + 1) : ℚ) * ((b (n + 1) : ℚ) * (2 / (b (n + 2) : ℚ))) := by ring
        _ ≤ (D (n + 1) : ℚ) * ((b n : ℚ) * (1 / (b (n + 1) : ℚ))) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ = (b n : ℚ) * ((D (n + 1) : ℚ) * (1 / (b (n + 1) : ℚ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hbase (by positivity)) (by positivity)
    have haux : C (n + 2) ≤ b n * C (n + 1) := by exact_mod_cast hauxQ
    calc
      C (n + 1) * b (n + 1) = C (n + 2) + b n * D n := by
        rw [mul_comm (C (n + 1)), ← hC (n + 1), hD n]
      _ ≤ b n * C (n + 1) + b n * D n := Nat.add_le_add_right haux _
      _ = C n * b n ^ 2 := by rw [← Nat.mul_add, hC n]; ring

end S243
