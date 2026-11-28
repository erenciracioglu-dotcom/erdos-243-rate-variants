module

public import Mathlib
public import S243.Weight

public section

open Filter
open scoped Topology

set_option autoImplicit false

namespace S243

/-- Two-sided comparison of a logarithmic increment with the relative increment.
This is `1 - 1/y ≤ log y ≤ y - 1` at `y = q / p`. -/
private theorem il_log_diff (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (q - p) / q ≤ Real.log q - Real.log p ∧ Real.log q - Real.log p ≤ (q - p) / p := by
  have h := Real.log_div hq.ne' hp.ne'
  have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hq hp)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [h] at h1 h2
  have e1 : (q - p) / q = 1 - (q / p)⁻¹ := by
    rw [inv_div, sub_div, div_self hq.ne']
  have e2 : (q - p) / p = q / p - 1 := by
    rw [sub_div, div_self hp.ne']
  rw [e1, e2]
  exact ⟨h1, h2⟩

/-- The weight `y * L * J` (think `L = log y`, `J = log L`) grows at least as fast as the
iterated-logarithm rate allows. Purely algebraic, given the two logarithmic increments. -/
private theorem il_weight (y L L' J J' : ℝ) (hy : 0 < y) (hL : 0 < L) (hJ : 0 < J)
    (hL' : 0 < L') (a1 : 1 / (y + 1) ≤ L' - L) (a2 : (L' - L) / L' ≤ J' - J) :
    y * L * J * (1 + (1 + (1 / L + 1 / (L * J))) / y) ≤ (y + 1) * L' * J' := by
  have hy0 : y ≠ 0 := hy.ne'
  have hL0 : L ≠ 0 := hL.ne'
  have hJ0 : J ≠ 0 := hJ.ne'
  have e : y * L * J * (1 + (1 + (1 / L + 1 / (L * J))) / y) = (y + 1) * L * J + J + 1 := by
    field_simp
    ring
  rw [e]
  have b1 : 1 ≤ (L' - L) * (y + 1) := (div_le_iff₀ (by linarith)).1 a1
  have b2 : L' - L ≤ (J' - J) * L' := (div_le_iff₀ hL').1 a2
  have b3 : (y + 1) * (L' * J + (L' - L)) ≤ (y + 1) * (L' * J') :=
    mul_le_mul_of_nonneg_left (by linarith only [b2]) (by linarith only [hy])
  have b4 : ((y + 1) * L + 1) * J ≤ ((y + 1) * L') * J :=
    mul_le_mul_of_nonneg_right (by linarith only [b1]) hJ.le
  linarith only [b1, b3, b4]

/-- Cost of one level: where the allowed rise is below `k + 1`, the weight is controlled by
`log (k + 2)`. -/
private theorem il_cost (y L L' : ℝ) (k : ℕ) (hy : 0 < y) (hL : 3 ≤ L)
    (hJ : 1 ≤ Real.log L) (hLL : L ≤ L') (hL2 : L' ≤ 2 * L)
    (hprem : 1 < (1 / L + 1 / (L * Real.log L)) * ((k : ℝ) + 2)) :
    8 * ((k : ℝ) + 1) * ((1 / L + 1 / (L * Real.log L)) * ((y + 1) * L' * Real.log L')) ≤
      96 * ((k : ℝ) + 1) * Real.log ((k : ℝ) + 2) * (y + 1) := by
  have hLpos : 0 < L := by linarith
  have hL'pos : 0 < L' := by linarith
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by linarith
  have hη : 1 / L + 1 / (L * Real.log L) ≤ 2 / L := by
    have h1 : 1 / (L * Real.log L) ≤ 1 / L :=
      one_div_le_one_div_of_le hLpos (le_mul_of_one_le_right hLpos.le hJ)
    have h2 : (2 : ℝ) / L = 1 / L + 1 / L := by ring
    rw [h2]
    linarith only [h1]
  have hLlt : L < 2 * ((k : ℝ) + 2) := by
    have h1 : (1 / L + 1 / (L * Real.log L)) * ((k : ℝ) + 2) ≤ 2 / L * ((k : ℝ) + 2) :=
      mul_le_mul_of_nonneg_right hη hk2.le
    have h2 : 1 < 2 / L * ((k : ℝ) + 2) := lt_of_lt_of_le hprem h1
    rw [div_mul_eq_mul_div, lt_div_iff₀ hLpos] at h2
    linarith only [h2]
  have hlogk : Real.log 2 ≤ Real.log ((k : ℝ) + 2) :=
    Real.log_le_log (by norm_num) (by linarith only [hk0])
  have hJle : Real.log L ≤ Real.log 2 + Real.log ((k : ℝ) + 2) := by
    have e := Real.log_mul (show (2 : ℝ) ≠ 0 by norm_num) hk2.ne'
    rw [← e]
    exact Real.log_le_log hLpos hLlt.le
  have hJ'le : Real.log L' ≤ Real.log 2 + Real.log L := by
    have e := Real.log_mul (show (2 : ℝ) ≠ 0 by norm_num) hLpos.ne'
    rw [← e]
    exact Real.log_le_log hL'pos hL2
  have hJ'3 : Real.log L' ≤ 3 * Real.log ((k : ℝ) + 2) := by
    linarith only [hlogk, hJle, hJ'le]
  have hJ'0 : 0 ≤ Real.log L' := Real.log_nonneg (by linarith only [hL, hLL])
  have hy1 : 0 ≤ y + 1 := by linarith only [hy]
  have h3 : (1 / L + 1 / (L * Real.log L)) * ((y + 1) * L' * Real.log L') ≤
      12 * (y + 1) * Real.log ((k : ℝ) + 2) := by
    calc (1 / L + 1 / (L * Real.log L)) * ((y + 1) * L' * Real.log L')
        ≤ 2 / L * ((y + 1) * L' * Real.log L') :=
          mul_le_mul_of_nonneg_right hη (mul_nonneg (mul_nonneg hy1 hL'pos.le) hJ'0)
      _ = 2 * (y + 1) * Real.log L' * (L' / L) := by ring
      _ ≤ 2 * (y + 1) * Real.log L' * 2 :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ hLpos).2 hL2)
            (mul_nonneg (mul_nonneg (by norm_num) hy1) hJ'0)
      _ ≤ 2 * (y + 1) * (3 * Real.log ((k : ℝ) + 2)) * 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hJ'3 (mul_nonneg (by norm_num) hy1)) (by norm_num)
      _ = 12 * (y + 1) * Real.log ((k : ℝ) + 2) := by ring
  calc 8 * ((k : ℝ) + 1) * ((1 / L + 1 / (L * Real.log L)) * ((y + 1) * L' * Real.log L'))
      ≤ 8 * ((k : ℝ) + 1) * (12 * (y + 1) * Real.log ((k : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 96 * ((k : ℝ) + 1) * Real.log ((k : ℝ) + 2) * (y + 1) := by ring

/-- The increments of `log log` are at most `1 / (z log z)`; summed, this is the divergence of
the series `∑ 1 / (k log k)`. -/
private theorem il_div (z : ℝ) (hz : 3 ≤ z) :
    96 * (z - 1) * Real.log z *
      (1 / 192 * Real.log (Real.log (z + 1)) - 1 / 192 * Real.log (Real.log z)) ≤ 1 / 2 := by
  have hz0 : 0 < z := by linarith
  have hp : 0 < Real.log z := Real.log_pos (by linarith)
  have hpp : Real.log z ≤ Real.log (z + 1) := Real.log_le_log hz0 (by linarith)
  have hp' : 0 < Real.log (z + 1) := lt_of_lt_of_le hp hpp
  have d1 := (il_log_diff z (z + 1) hz0 (by linarith)).2
  have e : z + 1 - z = 1 := by ring
  rw [e] at d1
  have d2 := (il_log_diff (Real.log z) (Real.log (z + 1)) hp hp').2
  have hΔ : 0 ≤ Real.log (Real.log (z + 1)) - Real.log (Real.log z) :=
    sub_nonneg.2 (Real.log_le_log hp hpp)
  have h3 : (Real.log (Real.log (z + 1)) - Real.log (Real.log z)) * Real.log z ≤ 1 / z := by
    have h4 := (le_div_iff₀ hp).1 d2
    linarith only [h4, d1]
  have h5 : (Real.log (Real.log (z + 1)) - Real.log (Real.log z)) * Real.log z * z ≤ 1 :=
    (le_div_iff₀ hz0).1 h3
  have h7 : 0 ≤ (Real.log (Real.log (z + 1)) - Real.log (Real.log z)) * Real.log z :=
    mul_nonneg hΔ hp.le
  nlinarith [h5, h7]

/-- Erdős problem 243 under the one-sided iterated-logarithm rate
`a n ^ 2 / a (n + 1) ≤ 1 + 1/n + 1/(n log n) + 1/(n log n log log n)` for all large `n`.

The weight is `w n = n * log n * log (log n)`; it grows at least as fast as the rate allows,
by `log y ≥ 1 - 1/y` applied twice. On the level `k` of the allowed rise one has
`log n ≤ 2 (k + 2)`, so the cost of the level is of order `k log k`, and `∑ 1 / (k log k)`
diverges. This is one logarithm beyond `erdos_243_of_log_rate`. -/
theorem erdos_243_of_iterated_log_rate (a : ℕ → ℕ) (ha₀ : StrictMono a)
    (ha₁ : Tendsto (fun n ↦ (a n : ℝ) / a (n - 1) ^ 2) atTop (𝓝 1))
    (ha₂ : Summable ((1 : ℚ) / a ·))
    (ha₃ : ∀ᶠ n : ℕ in atTop,
      (a n : ℝ) ^ 2 / (a (n + 1) : ℝ) ≤
        1 + 1 / (n : ℝ) + 1 / ((n : ℝ) * Real.log n) +
          1 / ((n : ℝ) * Real.log n * Real.log (Real.log n))) :
    ∀ᶠ n in atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  let b : ℕ → ℕ := fun n => a (n + 27)
  have hidx (n : ℕ) : n ≤ a n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (ha₀ (Nat.lt_succ_self n)))
  have hb (n : ℕ) : 2 ≤ b n :=
    le_trans (by omega : 2 ≤ n + 27) (hidx (n + 27))
  have hbmono : StrictMono b := by
    intro i j hij
    exact ha₀ (show i + 27 < j + 27 by omega)
  have hbs : Summable (fun n => (1 : ℚ) / (b n : ℚ)) :=
    (summable_nat_add_iff 27).2 ha₂
  have hblim : Tendsto (fun n => (b (n + 1) : ℝ) / (b n : ℝ) ^ 2) atTop (𝓝 1) := by
    have h := ha₁.comp (tendsto_add_atTop_nat 28)
    exact h
  -- the index, the two logarithms, the excess of the rate, the weight, the level costs
  let u : ℕ → ℝ := fun n => ((n + 27 : ℕ) : ℝ)
  let L : ℕ → ℝ := fun n => Real.log (u n)
  let J : ℕ → ℝ := fun n => Real.log (L n)
  let η : ℕ → ℝ := fun n => 1 / L n + 1 / (L n * J n)
  let w : ℕ → ℝ := fun n => u n * L n * J n
  let c : ℕ → ℝ := fun k => 96 * ((k : ℝ) + 1) * Real.log ((k : ℝ) + 2)
  let S : ℕ → ℝ := fun k => 1 / 192 * Real.log (Real.log ((k : ℝ) + 3))
  have hu27 (n : ℕ) : 27 ≤ u n := by
    dsimp only [u]
    exact_mod_cast (show 27 ≤ n + 27 by omega)
  have hu1 (n : ℕ) : 1 ≤ u n := by linarith [hu27 n]
  have hupos (n : ℕ) : 0 < u n := by linarith [hu27 n]
  have hus (n : ℕ) : u (n + 1) = u n + 1 := by
    dsimp only [u]
    push_cast
    ring
  have hlog3 : (1 : ℝ) ≤ Real.log 3 :=
    (Real.le_log_iff_exp_le (by norm_num)).2 Real.exp_one_lt_three.le
  have hL3 (n : ℕ) : 3 ≤ L n := by
    have h27 : Real.log 27 = 3 * Real.log 3 := by
      rw [show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow]
      norm_num
    have h1 : Real.log 27 ≤ L n := Real.log_le_log (by norm_num) (hu27 n)
    linarith only [h27, h1, hlog3]
  have hLpos (n : ℕ) : 0 < L n := by linarith [hL3 n]
  have hJ1 (n : ℕ) : 1 ≤ J n :=
    hlog3.trans (Real.log_le_log (by norm_num) (hL3 n))
  have hJpos (n : ℕ) : 0 < J n := by linarith [hJ1 n]
  have hLs (n : ℕ) : 1 / (u n + 1) ≤ L (n + 1) - L n ∧ L (n + 1) - L n ≤ 1 / u n := by
    have h := il_log_diff (u n) (u n + 1) (hupos n) (by linarith [hupos n])
    rw [show u n + 1 - u n = 1 by ring] at h
    show 1 / (u n + 1) ≤ Real.log (u (n + 1)) - Real.log (u n) ∧
      Real.log (u (n + 1)) - Real.log (u n) ≤ 1 / u n
    rw [hus n]
    exact h
  have hLmono (n : ℕ) : L n ≤ L (n + 1) := by
    have h := (hLs n).1
    have h2 : 0 < 1 / (u n + 1) := one_div_pos.2 (by linarith [hupos n])
    linarith only [h, h2]
  have hJs (n : ℕ) : (L (n + 1) - L n) / L (n + 1) ≤ J (n + 1) - J n :=
    (il_log_diff (L n) (L (n + 1)) (hLpos n) (hLpos (n + 1))).1
  have hJmono (n : ℕ) : J n ≤ J (n + 1) := Real.log_le_log (hLpos n) (hLmono n)
  have hηpos (n : ℕ) : 0 < η n :=
    add_pos (one_div_pos.2 (hLpos n)) (one_div_pos.2 (mul_pos (hLpos n) (hJpos n)))
  have hηanti (n : ℕ) : η (n + 1) ≤ η n :=
    add_le_add (one_div_le_one_div_of_le (hLpos n) (hLmono n))
      (one_div_le_one_div_of_le (mul_pos (hLpos n) (hJpos n))
        (mul_le_mul (hLmono n) (hJmono n) (hJpos n).le (hLpos (n + 1)).le))
  have hη2 (n : ℕ) : η n ≤ 2 / L n := by
    have h1 : 1 / (L n * J n) ≤ 1 / L n :=
      one_div_le_one_div_of_le (hLpos n) (le_mul_of_one_le_right (hLpos n).le (hJ1 n))
    have h2 : (2 : ℝ) / L n = 1 / L n + 1 / L n := by ring
    rw [h2]
    show 1 / L n + 1 / (L n * J n) ≤ 1 / L n + 1 / L n
    linarith only [h1]
  have hLtop : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 27))
  have hηlim : Tendsto η atTop (𝓝 0) :=
    squeeze_zero (fun n => (hηpos n).le) hη2 (tendsto_const_nhds.div_atTop hLtop)
  have hwpos (n : ℕ) : 0 < w n := mul_pos (mul_pos (hupos n) (hLpos n)) (hJpos n)
  have hw (n : ℕ) : w n * (1 + (1 + η n) / u n) ≤ w (n + 1) := by
    show u n * L n * J n * (1 + (1 + (1 / L n + 1 / (L n * J n))) / u n) ≤
      u (n + 1) * L (n + 1) * J (n + 1)
    rw [hus n]
    exact il_weight (u n) (L n) (L (n + 1)) (J n) (J (n + 1)) (hupos n) (hLpos n) (hJpos n)
      (hLpos (n + 1)) (hLs n).1 (hJs n)
  have hsmall : ∀ M : ℝ, 0 ≤ M → ∀ᶠ n in atTop, M * (η n * w n) ≤ u n * (u n + 1) := by
    intro M hM
    obtain ⟨T, hT⟩ := exists_nat_ge (2 * (M + 1) ^ 2)
    filter_upwards [eventually_ge_atTop T] with n hn
    have huT : 2 * (M + 1) ^ 2 ≤ u n := by
      have h1 : (T : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h2 : (n : ℝ) ≤ u n := by
        dsimp only [u]
        push_cast
        linarith
      linarith only [hT, h1, h2]
    have hq : 1 + L n + L n ^ 2 / 2 ≤ u n := by
      have h := Real.quadratic_le_exp_of_nonneg (hLpos n).le
      rwa [show Real.exp (L n) = u n from Real.exp_log (hupos n)] at h
    have hML : (M + 1) * L n ≤ u n := by
      by_cases hc : L n ≤ 2 * (M + 1)
      · have h1 := mul_le_mul_of_nonneg_left hc (by linarith only [hM] : (0 : ℝ) ≤ M + 1)
        nlinarith [h1, huT]
      · have hc' : 2 * (M + 1) < L n := not_le.1 hc
        nlinarith [mul_nonneg (hLpos n).le (sub_nonneg.2 hc'.le), hq, hLpos n]
    have hJL : J n + 1 ≤ L n := by
      have h := Real.log_le_sub_one_of_pos (hLpos n)
      show Real.log (L n) + 1 ≤ L n
      linarith only [h]
    have e : η n * w n = u n * (J n + 1) := by
      have h1 := (hLpos n).ne'
      have h2 := (hJpos n).ne'
      show (1 / L n + 1 / (L n * J n)) * (u n * L n * J n) = u n * (J n + 1)
      field_simp
    rw [e]
    have h3 : M * (u n * (J n + 1)) ≤ M * (u n * L n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJL (hupos n).le) hM
    have h4 : M * L n ≤ u n := by nlinarith [hML, hLpos n]
    have h5 := mul_le_mul_of_nonneg_left h4 (hupos n).le
    nlinarith [h3, h5, hupos n]
  have hcpos (k : ℕ) : 0 < c k := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : 0 < Real.log ((k : ℝ) + 2) := Real.log_pos (by linarith only [hk0])
    exact mul_pos (mul_pos (by norm_num) (by linarith only [hk0])) h1
  have hcost (n k : ℕ) (hprem : 1 < η n * ((k : ℝ) + 2)) :
      8 * ((k : ℝ) + 1) * (η n * w (n + 1)) ≤ c k * (u n + 1) := by
    have hL2 : L (n + 1) ≤ 2 * L n := by
      have h1 := (hLs n).2
      have h2 : 1 / u n ≤ 1 := by
        rw [div_le_one (hupos n)]
        exact hu1 n
      linarith only [h1, h2, hL3 n]
    show 8 * ((k : ℝ) + 1) * ((1 / L n + 1 / (L n * J n)) *
      (u (n + 1) * L (n + 1) * J (n + 1))) ≤
      96 * ((k : ℝ) + 1) * Real.log ((k : ℝ) + 2) * (u n + 1)
    rw [hus n]
    exact il_cost (u n) (L n) (L (n + 1)) k (hupos n) (hL3 n) (hJ1 n) (hLmono n) hL2 hprem
  have hS (k : ℕ) : c (k + 1) * (S (k + 1) - S k) ≤ 1 / 2 := by
    have h := il_div ((k : ℝ) + 3) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have e1 : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 3 - 1 := by push_cast; ring
    have e2 : ((k + 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 3 := by push_cast; ring
    have e3 : ((k + 1 : ℕ) : ℝ) + 3 = (k : ℝ) + 3 + 1 := by push_cast; ring
    show 96 * (((k + 1 : ℕ) : ℝ) + 1) * Real.log (((k + 1 : ℕ) : ℝ) + 2) *
      (1 / 192 * Real.log (Real.log (((k + 1 : ℕ) : ℝ) + 3)) -
        1 / 192 * Real.log (Real.log ((k : ℝ) + 3))) ≤ 1 / 2
    rw [e1, e2, e3]
    exact h
  have hSlim : Tendsto S atTop atTop := by
    have h1 : Tendsto (fun k : ℕ => (k : ℝ) + 3) atTop atTop :=
      tendsto_atTop_mono (fun k => by show (k : ℝ) ≤ (k : ℝ) + 3; linarith)
        tendsto_natCast_atTop_atTop
    have h2 := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp h1)
    exact Tendsto.const_mul_atTop (by norm_num) h2
  have hbrate : ∀ᶠ n : ℕ in atTop,
      (b n : ℝ) ^ 2 ≤ (1 + (1 + η n) / u n) * (b (n + 1) : ℝ) := by
    filter_upwards [(tendsto_add_atTop_nat 27).eventually ha₃] with n hn
    have hq : (0 : ℝ) < (a (n + 27 + 1) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by omega : 0 < n + 27 + 1) (hidx (n + 27 + 1))
    have h1 := (div_le_iff₀ hq).1 hn
    have e : 1 + (1 + η n) / u n =
        1 + 1 / u n + 1 / (u n * L n) + 1 / (u n * L n * J n) := by
      have h2 := (hupos n).ne'
      have h3 := (hLpos n).ne'
      have h4 := (hJpos n).ne'
      show 1 + (1 + (1 / L n + 1 / (L n * J n))) / u n =
        1 + 1 / u n + 1 / (u n * L n) + 1 / (u n * L n * J n)
      field_simp
      ring
    rw [e]
    exact h1
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (core_weight b hb hbmono hbs hblim u η w c S hu1 hus hηpos hηanti hηlim hwpos hw
      hsmall hcpos hcost hS hSlim hbrate)
  refine eventually_atTop.2 ⟨N + 28, ?_⟩
  intro m hm
  have h := hN (m - 28) (by omega)
  change a (m - 28 + 28) = a (m - 28 + 27) ^ 2 - a (m - 28 + 27) + 1 at h
  simpa only [show m - 28 + 28 = m by omega, show m - 28 + 27 = m - 1 by omega] using h

end S243
