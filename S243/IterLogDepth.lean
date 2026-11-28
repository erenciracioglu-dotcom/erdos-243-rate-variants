module

public import Mathlib
public import S243.Weight

public section

open Filter
open scoped Topology

set_option autoImplicit false

namespace S243

/-- `1 - 1/t ≤ log t ≤ t - 1` at `t = q / p`. -/
private theorem dp_log_diff (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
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

/-- The iterated logarithm with `j` logarithms: `lgi 0 y = y`, `lgi (j + 1) y = log (lgi j y)`. -/
private noncomputable def lgi : ℕ → ℝ → ℝ
  | 0, y => y
  | j + 1, y => Real.log (lgi j y)

/-- `qqi i y` is the product of `lgi j y` over `1 ≤ j ≤ i`. -/
private noncomputable def qqi : ℕ → ℝ → ℝ
  | 0, _ => 1
  | i + 1, y => qqi i y * lgi (i + 1) y

/-- `eei i y` is the sum of `1 / qqi m y` over `1 ≤ m ≤ i`. -/
private noncomputable def eei : ℕ → ℝ → ℝ
  | 0, _ => 0
  | i + 1, y => eei i y + 1 / qqi (i + 1) y

private theorem dp_lgi_eq (j : ℕ) (y : ℝ) : lgi j y = Real.log^[j] y := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show Real.log (lgi j y) = Real.log^[j + 1] y
    rw [Function.iterate_succ_apply', ih]

private theorem dp_lgi_succ' (j : ℕ) (y : ℝ) : lgi (j + 1) y = lgi j (Real.log y) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show Real.log (lgi (j + 1) y) = Real.log (lgi j (Real.log y))
    rw [ih]

private theorem dp_qqi_succ' (i : ℕ) (y : ℝ) :
    qqi (i + 1) y = Real.log y * qqi i (Real.log y) := by
  induction i with
  | zero =>
    show (1 : ℝ) * Real.log y = Real.log y * 1
    ring
  | succ i ih =>
    show qqi (i + 1) y * lgi (i + 1 + 1) y =
      Real.log y * (qqi i (Real.log y) * lgi (i + 1) (Real.log y))
    rw [ih, dp_lgi_succ' (i + 1) y]
    ring

/-- The iterated logarithms are monotone where the earlier ones are positive. -/
private theorem dp_lgi_mono (y y' : ℝ) (hyy : y ≤ y') :
    ∀ j : ℕ, (∀ i, i < j → 0 < lgi i y) → lgi j y ≤ lgi j y' := by
  intro j
  induction j with
  | zero => intro _; exact hyy
  | succ j ih =>
    intro h
    exact Real.log_le_log (h j (Nat.lt_succ_self j))
      (ih (fun i hi => h i (Nat.lt_succ_of_lt hi)))

private theorem dp_adm_mono (k : ℕ) (y y' : ℝ) (hyy : y ≤ y')
    (h : ∀ j, j ≤ k → 3 ≤ lgi j y) : ∀ j, j ≤ k → 3 ≤ lgi j y' := by
  intro j hj
  have hm := dp_lgi_mono y y' hyy j (fun i hi => by linarith [h i (by omega)])
  linarith [h j hj]

private theorem dp_lgi_tendsto (j : ℕ) : Tendsto (lgi j) atTop atTop := by
  induction j with
  | zero =>
    have h : lgi 0 = id := funext (fun y => rfl)
    rw [h]
    exact tendsto_id
  | succ j ih =>
    have h : lgi (j + 1) = Real.log ∘ lgi j := funext (fun y => rfl)
    rw [h]
    exact Real.tendsto_log_atTop.comp ih

/-- All iterated logarithms up to depth `k` are at least `3` from some point on. -/
private theorem dp_adm_eventually (k : ℕ) :
    ∀ᶠ y : ℝ in atTop, ∀ j, j ≤ k → 3 ≤ lgi j y := by
  induction k with
  | zero =>
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with y hy j hj
    have hj0 : j = 0 := by omega
    subst hj0
    exact hy
  | succ k ih =>
    filter_upwards [ih, (dp_lgi_tendsto (k + 1)).eventually_ge_atTop 3] with y h1 h2 j hj
    by_cases hjk : j ≤ k
    · exact h1 j hjk
    · have hj1 : j = k + 1 := by omega
      subst hj1
      exact h2

private theorem dp_qqi_ge_one (k : ℕ) (y : ℝ) (h : ∀ j, j ≤ k → 3 ≤ lgi j y) :
    ∀ i, i ≤ k → 1 ≤ qqi i y := by
  intro i
  induction i with
  | zero => intro _; exact le_rfl
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 := h (i + 1) hi
    have h3 : 0 ≤ (qqi i y - 1) * (lgi (i + 1) y - 1) :=
      mul_nonneg (by linarith) (by linarith)
    show 1 ≤ qqi i y * lgi (i + 1) y
    linarith

private theorem dp_qqi_mono (k : ℕ) (y y' : ℝ) (hyy : y ≤ y')
    (h : ∀ j, j ≤ k → 3 ≤ lgi j y) : ∀ i, i ≤ k → qqi i y ≤ qqi i y' := by
  have h' := dp_adm_mono k y y' hyy h
  intro i
  induction i with
  | zero => intro _; exact le_rfl
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 : lgi (i + 1) y ≤ lgi (i + 1) y' :=
      dp_lgi_mono y y' hyy (i + 1) (fun m hm => by linarith [h m (by omega)])
    have h3 : 0 ≤ lgi (i + 1) y := by linarith [h (i + 1) hi]
    have h4 : 0 ≤ qqi i y' := by linarith [dp_qqi_ge_one k y' h' i (by omega)]
    show qqi i y * lgi (i + 1) y ≤ qqi i y' * lgi (i + 1) y'
    exact mul_le_mul h1 h2 h3 h4

private theorem dp_qqi_ge_lg (k : ℕ) (y : ℝ) (h : ∀ j, j ≤ k → 3 ≤ lgi j y) :
    ∀ i, i + 1 ≤ k → lgi 1 y ≤ qqi (i + 1) y := by
  intro i
  induction i with
  | zero =>
    intro _
    show lgi 1 y ≤ 1 * lgi 1 y
    linarith
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 := h (i + 1 + 1) hi
    have h3 : 0 ≤ lgi 1 y := by linarith [h 1 (by omega)]
    have h4 : 0 ≤ qqi (i + 1) y * (lgi (i + 1 + 1) y - 1) :=
      mul_nonneg (by linarith) (by linarith)
    show lgi 1 y ≤ qqi (i + 1) y * lgi (i + 1 + 1) y
    linarith

private theorem dp_lgi_le_lg1 (k : ℕ) (y : ℝ) (h : ∀ j, j ≤ k → 3 ≤ lgi j y) :
    ∀ j, j + 1 ≤ k → lgi (j + 1) y ≤ lgi 1 y := by
  intro j
  induction j with
  | zero => intro _; exact le_rfl
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have hp : 0 < lgi (j + 1) y := by linarith [h (j + 1) (by omega)]
    have h2 := Real.log_le_sub_one_of_pos hp
    show Real.log (lgi (j + 1) y) ≤ lgi 1 y
    linarith

private theorem dp_qqi_le_pow (k : ℕ) (y : ℝ) (h : ∀ j, j ≤ k → 3 ≤ lgi j y) :
    ∀ i, i ≤ k → qqi i y ≤ lgi 1 y ^ i := by
  intro i
  induction i with
  | zero =>
    intro _
    show (1 : ℝ) ≤ lgi 1 y ^ 0
    simp
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 := dp_lgi_le_lg1 k y h i hi
    have h3 : 0 ≤ lgi (i + 1) y := by linarith [h (i + 1) hi]
    have h4 : 0 ≤ lgi 1 y ^ i := pow_nonneg (by linarith [h 1 (by omega)]) i
    show qqi i y * lgi (i + 1) y ≤ lgi 1 y ^ (i + 1)
    rw [pow_succ]
    exact mul_le_mul h1 h2 h3 h4

private theorem dp_eei_nonneg (k : ℕ) (y : ℝ) (h : ∀ j, j ≤ k → 3 ≤ lgi j y) :
    ∀ i, i ≤ k → 0 ≤ eei i y := by
  intro i
  induction i with
  | zero => intro _; exact le_rfl
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 : 0 < qqi (i + 1) y := by linarith [dp_qqi_ge_one k y h (i + 1) hi]
    have h3 : 0 < 1 / qqi (i + 1) y := one_div_pos.2 h2
    show 0 ≤ eei i y + 1 / qqi (i + 1) y
    linarith

private theorem dp_eei_anti (k : ℕ) (y y' : ℝ) (hyy : y ≤ y')
    (h : ∀ j, j ≤ k → 3 ≤ lgi j y) : ∀ i, i ≤ k → eei i y' ≤ eei i y := by
  intro i
  induction i with
  | zero => intro _; exact le_rfl
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 : 0 < qqi (i + 1) y := by linarith [dp_qqi_ge_one k y h (i + 1) hi]
    have h3 : 1 / qqi (i + 1) y' ≤ 1 / qqi (i + 1) y :=
      one_div_le_one_div_of_le h2 (dp_qqi_mono k y y' hyy h (i + 1) hi)
    show eei i y' + 1 / qqi (i + 1) y' ≤ eei i y + 1 / qqi (i + 1) y
    linarith

private theorem dp_eei_le (k : ℕ) (y : ℝ) (h : ∀ j, j ≤ k → 3 ≤ lgi j y) :
    ∀ i, i ≤ k → eei i y ≤ (i : ℝ) / lgi 1 y := by
  intro i
  induction i with
  | zero =>
    intro _
    show (0 : ℝ) ≤ ((0 : ℕ) : ℝ) / lgi 1 y
    simp
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have hl : 0 < lgi 1 y := by linarith [h 1 (by omega)]
    have h2 : 1 / qqi (i + 1) y ≤ 1 / lgi 1 y :=
      one_div_le_one_div_of_le hl (dp_qqi_ge_lg k y h i hi)
    show eei i y + 1 / qqi (i + 1) y ≤ ((i + 1 : ℕ) : ℝ) / lgi 1 y
    push_cast
    rw [add_div]
    linarith

/-- One step of the weight comparison, as a statement about real numbers. -/
private theorem dp_step (y q q' l l' E : ℝ) (hy : 0 < y) (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (hl : 3 ≤ l) (hl' : 3 ≤ l')
    (ha : (y + 1) * q + q * E ≤ (y + 1) * q')
    (hb : 1 ≤ (y + 1) * q' * (l' - l)) :
    (y + 1) * (q * l) + q * l * (E + 1 / (q * l)) ≤ (y + 1) * (q' * l') ∧
      1 ≤ (y + 1) * (q' * l') * (Real.log l' - Real.log l) := by
  have hl0 : 0 < l := by linarith
  have hl'0 : 0 < l' := by linarith
  have hql : q * l ≠ 0 := ne_of_gt (mul_pos (by linarith) hl0)
  constructor
  · have e : q * l * (E + 1 / (q * l)) = q * E * l + 1 := by
      rw [mul_add, mul_one_div_cancel hql]
      ring
    rw [e]
    have h5 := mul_le_mul_of_nonneg_right ha hl0.le
    linarith only [h5, hb]
  · have hd := (dp_log_diff l l' hl0 hl'0).1
    have hd2 : l' - l ≤ (Real.log l' - Real.log l) * l' := (div_le_iff₀ hl'0).1 hd
    have hq'0 : 0 ≤ (y + 1) * q' := mul_nonneg (by linarith) (by linarith)
    have h6 := mul_le_mul_of_nonneg_left hd2 hq'0
    linarith only [hb, h6]

/-- The weight `y * qqi k y` grows at least as fast as the rate with `k` iterated logarithms
allows. The second component is the auxiliary statement carried through the induction. -/
private theorem dp_weight (k : ℕ) (y : ℝ) (h : ∀ j, j ≤ k → 3 ≤ lgi j y) :
    ∀ i, i ≤ k →
      (y + 1) * qqi i y + qqi i y * eei i y ≤ (y + 1) * qqi i (y + 1) ∧
        1 ≤ (y + 1) * qqi i (y + 1) * (lgi (i + 1) (y + 1) - lgi (i + 1) y) := by
  have h' := dp_adm_mono k y (y + 1) (by linarith) h
  have hy3 : 3 ≤ y := h 0 (Nat.zero_le k)
  have hy : 0 < y := by linarith
  intro i
  induction i with
  | zero =>
    intro _
    constructor
    · show (y + 1) * 1 + 1 * 0 ≤ (y + 1) * 1
      linarith
    · have hd := (dp_log_diff y (y + 1) hy (by linarith)).1
      rw [show y + 1 - y = (1 : ℝ) by ring] at hd
      have hd2 : 1 ≤ (Real.log (y + 1) - Real.log y) * (y + 1) :=
        (div_le_iff₀ (by linarith)).1 hd
      show 1 ≤ (y + 1) * 1 * (Real.log (y + 1) - Real.log y)
      linarith
  | succ i ih =>
    intro hi
    obtain ⟨ha, hb⟩ := ih (by omega)
    exact dp_step y (qqi i y) (qqi i (y + 1)) (lgi (i + 1) y) (lgi (i + 1) (y + 1)) (eei i y) hy
      (dp_qqi_ge_one k y h i (by omega)) (dp_qqi_ge_one k (y + 1) h' i (by omega))
      (h (i + 1) hi) (h' (i + 1) hi) ha hb

/-- Upper bound for the increment of an iterated logarithm. -/
private theorem dp_lgi_incr (z z' : ℝ) (hz : 0 < z) (hzz : z ≤ z') :
    ∀ i : ℕ, (∀ j, j ≤ i → 3 ≤ lgi j z) →
      lgi (i + 1) z' - lgi (i + 1) z ≤ (z' - z) / (z * qqi i z) := by
  intro i
  induction i with
  | zero =>
    intro _
    have hd := (dp_log_diff z z' hz (lt_of_lt_of_le hz hzz)).2
    show Real.log z' - Real.log z ≤ (z' - z) / (z * 1)
    rw [mul_one]
    exact hd
  | succ i ih =>
    intro h
    have ih' := ih (fun j hj => h j (by omega))
    have hp : 0 < lgi (i + 1) z := by linarith [h (i + 1) le_rfl]
    have hq : 0 < lgi (i + 1) z' :=
      lt_of_lt_of_le hp
        (dp_lgi_mono z z' hzz (i + 1) (fun m hm => by linarith [h m (by omega)]))
    have hd := (dp_log_diff (lgi (i + 1) z) (lgi (i + 1) z') hp hq).2
    show Real.log (lgi (i + 1) z') - Real.log (lgi (i + 1) z) ≤
      (z' - z) / (z * (qqi i z * lgi (i + 1) z))
    calc Real.log (lgi (i + 1) z') - Real.log (lgi (i + 1) z)
        ≤ (lgi (i + 1) z' - lgi (i + 1) z) / lgi (i + 1) z := hd
      _ ≤ (z' - z) / (z * qqi i z) / lgi (i + 1) z :=
          div_le_div_of_nonneg_right ih' hp.le
      _ = (z' - z) / (z * (qqi i z * lgi (i + 1) z)) := by rw [div_div, mul_assoc]

private theorem dp_prod (i : ℕ) (y : ℝ) :
    ∏ j ∈ Finset.range (i + 1), Real.log^[j] y = y * qqi i y := by
  induction i with
  | zero => simp [qqi]
  | succ i ih =>
    rw [Finset.prod_range_succ, ih, ← dp_lgi_eq]
    show y * qqi i y * lgi (i + 1) y = y * (qqi i y * lgi (i + 1) y)
    ring

/-- The rate in the statement, in terms of `eei`. -/
private theorem dp_sum_rate (i : ℕ) (y : ℝ) :
    ∑ m ∈ Finset.range (i + 1), 1 / ∏ j ∈ Finset.range (m + 1), Real.log^[j] y =
      (1 + eei i y) / y := by
  induction i with
  | zero => simp [dp_prod, qqi, eei]
  | succ i ih =>
    rw [Finset.sum_range_succ, ih, dp_prod]
    have e : 1 / (y * qqi (i + 1) y) = 1 / qqi (i + 1) y / y := by
      rw [div_mul_eq_div_div, div_right_comm]
    rw [e]
    show (1 + eei i y) / y + 1 / qqi (i + 1) y / y = (1 + (eei i y + 1 / qqi (i + 1) y)) / y
    ring

/-- The cost of one level, as an inequality between real numbers. -/
private theorem dp_cost (κ U L L' q qz e Kr : ℝ) (hκ : 0 ≤ κ) (hU : 0 < U) (hL : 3 ≤ L)
    (hL2 : L' ≤ 2 * L) (hL' : 0 ≤ L') (hq0 : 0 ≤ q) (hq : q ≤ qz) (he : e ≤ κ / L)
    (hK : 0 ≤ Kr) :
    8 * (Kr + 1) * (e * (U * (L' * q))) ≤ 16 * κ * (Kr + 1) * qz * U := by
  have hLpos : 0 < L := by linarith
  have h1 : e * L' ≤ 2 * κ := by
    have h2 : e * L' ≤ κ / L * L' := mul_le_mul_of_nonneg_right he hL'
    have h3 : κ / L * L' ≤ κ / L * (2 * L) :=
      mul_le_mul_of_nonneg_left hL2 (div_nonneg hκ hLpos.le)
    have h4 : κ / L * (2 * L) = 2 * κ := by
      rw [div_mul_eq_mul_div, div_eq_iff hLpos.ne']
      ring
    linarith only [h2, h3, h4]
  have h5 : e * L' * q ≤ 2 * κ * qz :=
    mul_le_mul h1 hq hq0 (by linarith only [hκ])
  have h6 : 0 ≤ 8 * (Kr + 1) * U :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hK])) hU.le
  calc 8 * (Kr + 1) * (e * (U * (L' * q))) = 8 * (Kr + 1) * U * (e * L' * q) := by ring
    _ ≤ 8 * (Kr + 1) * U * (2 * κ * qz) := mul_le_mul_of_nonneg_left h5 h6
    _ = 16 * κ * (Kr + 1) * qz * U := by ring

/-- The divergence step, as an inequality between real numbers. -/
private theorem dp_div (κ Kr z q Δ : ℝ) (hκ : 0 < κ) (hK : 0 ≤ Kr) (hq : 0 < q)
    (hz : 2 * κ * (Kr + 3) ≤ z) (hΔ : Δ ≤ 2 * κ / (z * q)) :
    16 * κ * (Kr + 2) * q * (Δ / (32 * κ)) ≤ 1 / 2 := by
  have hzpos : 0 < z :=
    lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) hκ) (by linarith only [hK])) hz
  have h1 : Δ * (z * q) ≤ 2 * κ := (le_div_iff₀ (mul_pos hzpos hq)).1 hΔ
  have hκ0 : κ ≠ 0 := hκ.ne'
  have e : 16 * κ * (Kr + 2) * q * (Δ / (32 * κ)) = (Kr + 2) * (Δ * q) / 2 := by
    field_simp
    ring
  rw [e]
  have h2 : (Kr + 2) * (Δ * (z * q)) ≤ (Kr + 2) * (2 * κ) :=
    mul_le_mul_of_nonneg_left h1 (by linarith only [hK])
  have h3 : (Kr + 2) * (2 * κ) ≤ z := by linarith only [hz, hκ]
  have h4 : (Kr + 2) * (Δ * q) ≤ 1 := by
    by_contra hcon
    have hcon' : 1 < (Kr + 2) * (Δ * q) := not_le.1 hcon
    have h5 := mul_lt_mul_of_pos_right hcon' hzpos
    linarith only [h2, h3, h5]
  linarith only [h4]

/-- **Erdős problem 243 under a one-sided rate with any fixed number of iterated logarithms.**

For every `k`, the conclusion of the problem holds as soon as, for all large `n`,
`a n ^ 2 / a (n + 1) ≤ 1 + 1/n + 1/(n log n) + ⋯ + 1/(n log n ⋯ log^[k] n)`.
The case `k = 1` is `erdos_243_of_log_rate`, the case `k = 2` is `erdos_243_of_iterated_log_rate`.

The proof applies `core_weight` to the rate with `k + 1` iterated logarithms (which is weaker
than the hypothesis), with the weight `w n = n * log n * ⋯ * log^[k + 1] n`. The cost of level `K`
is of order `K * log K * ⋯ * log^[k] K`, and the sum of the reciprocals of these costs diverges
like `log^[k + 1]`. -/
theorem erdos_243_of_iterated_log_depth (k : ℕ) (a : ℕ → ℕ) (ha₀ : StrictMono a)
    (ha₁ : Tendsto (fun n ↦ (a n : ℝ) / a (n - 1) ^ 2) atTop (𝓝 1))
    (ha₂ : Summable ((1 : ℚ) / a ·))
    (ha₃ : ∀ᶠ n : ℕ in atTop,
      (a n : ℝ) ^ 2 / (a (n + 1) : ℝ) ≤
        1 + ∑ i ∈ Finset.range (k + 1),
          1 / ∏ j ∈ Finset.range (i + 1), Real.log^[j] (n : ℝ)) :
    ∀ᶠ n in atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  obtain ⟨τ₀, hτ₀⟩ := eventually_atTop.1 (dp_adm_eventually (k + 1))
  obtain ⟨c, hc⟩ := exists_nat_ge τ₀
  have hc3 : (3 : ℝ) ≤ (c : ℝ) := hτ₀ (c : ℝ) hc 0 (Nat.zero_le _)
  have hc3' : 3 ≤ c := by exact_mod_cast hc3
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hκ : (0 : ℝ) < (k : ℝ) + 1 := by linarith only [hk0]
  let b : ℕ → ℕ := fun n => a (c + n)
  have hidx (n : ℕ) : n ≤ a n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (ha₀ (Nat.lt_succ_self n)))
  have hb (n : ℕ) : 2 ≤ b n := le_trans (by omega : 2 ≤ c + n) (hidx (c + n))
  have hbmono : StrictMono b := by
    intro i j hij
    exact ha₀ (show c + i < c + j by omega)
  have hbs : Summable (fun n => (1 : ℚ) / (b n : ℚ)) := by
    have e : (fun n => (1 : ℚ) / (b n : ℚ)) = fun n => (1 : ℚ) / (a (n + c) : ℚ) := by
      funext n
      show (1 : ℚ) / (a (c + n) : ℚ) = (1 : ℚ) / (a (n + c) : ℚ)
      rw [Nat.add_comm c n]
    rw [e]
    exact (summable_nat_add_iff c).2 ha₂
  have hs0 : Tendsto (fun n : ℕ => c + n) atTop atTop :=
    tendsto_atTop_mono (fun n => by show n ≤ c + n; omega) tendsto_id
  have hs1 : Tendsto (fun n : ℕ => c + n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by show n ≤ c + n + 1; omega) tendsto_id
  have hblim : Tendsto (fun n => (b (n + 1) : ℝ) / (b n : ℝ) ^ 2) atTop (𝓝 1) := by
    have h := ha₁.comp hs1
    exact h
  -- the index, the excess of the rate, the weight, the level costs
  let u : ℕ → ℝ := fun n => ((c + n : ℕ) : ℝ)
  let η : ℕ → ℝ := fun n => eei (k + 1) (u n)
  let w : ℕ → ℝ := fun n => u n * qqi (k + 1) (u n)
  let z : ℕ → ℝ := fun K => 2 * ((k : ℝ) + 1) * ((K : ℝ) + 2) + (c : ℝ)
  let cc : ℕ → ℝ := fun K => 16 * ((k : ℝ) + 1) * ((K : ℝ) + 1) * qqi k (z K)
  let S : ℕ → ℝ := fun K => lgi (k + 1) (z (K + 1)) / (32 * ((k : ℝ) + 1))
  have hadmu (n : ℕ) : ∀ j, j ≤ k + 1 → 3 ≤ lgi j (u n) :=
    hτ₀ (u n) (hc.trans (by
      show (c : ℝ) ≤ ((c + n : ℕ) : ℝ)
      exact_mod_cast Nat.le_add_right c n))
  have hzc (K : ℕ) : (c : ℝ) ≤ z K := by
    have h2 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    show (c : ℝ) ≤ 2 * ((k : ℝ) + 1) * ((K : ℝ) + 2) + (c : ℝ)
    nlinarith [mul_nonneg hk0 h2]
  have hadmz (K : ℕ) : ∀ j, j ≤ k + 1 → 3 ≤ lgi j (z K) :=
    hτ₀ (z K) (hc.trans (hzc K))
  have hu3 (n : ℕ) : 3 ≤ u n := hadmu n 0 (Nat.zero_le _)
  have hu1 (n : ℕ) : 1 ≤ u n := by linarith [hu3 n]
  have hupos (n : ℕ) : 0 < u n := by linarith [hu3 n]
  have hus (n : ℕ) : u (n + 1) = u n + 1 := by
    show ((c + (n + 1) : ℕ) : ℝ) = ((c + n : ℕ) : ℝ) + 1
    push_cast
    ring
  have hL3 (n : ℕ) : 3 ≤ lgi 1 (u n) := hadmu n 1 (by omega)
  have hQ1 (n : ℕ) : 1 ≤ qqi (k + 1) (u n) :=
    dp_qqi_ge_one (k + 1) (u n) (hadmu n) (k + 1) le_rfl
  have hηpos (n : ℕ) : 0 < η n := by
    have h1 := dp_eei_nonneg (k + 1) (u n) (hadmu n) k (by omega)
    have h2 : 0 < 1 / qqi (k + 1) (u n) := one_div_pos.2 (by linarith [hQ1 n])
    show 0 < eei k (u n) + 1 / qqi (k + 1) (u n)
    linarith
  have hηanti (n : ℕ) : η (n + 1) ≤ η n :=
    dp_eei_anti (k + 1) (u n) (u (n + 1)) (by rw [hus n]; linarith) (hadmu n) (k + 1) le_rfl
  have hη2 (n : ℕ) : η n ≤ ((k + 1 : ℕ) : ℝ) / lgi 1 (u n) :=
    dp_eei_le (k + 1) (u n) (hadmu n) (k + 1) le_rfl
  have hη3 (n : ℕ) : η n ≤ ((k : ℝ) + 1) / lgi 1 (u n) := by
    have h := hη2 n
    push_cast at h
    exact h
  have hLtop : Tendsto (fun n => lgi 1 (u n)) atTop atTop :=
    (dp_lgi_tendsto 1).comp (tendsto_natCast_atTop_atTop.comp hs0)
  have hηlim : Tendsto η atTop (𝓝 0) :=
    squeeze_zero (fun n => (hηpos n).le) hη2 (tendsto_const_nhds.div_atTop hLtop)
  have hwpos (n : ℕ) : 0 < w n := mul_pos (hupos n) (by linarith [hQ1 n])
  have hw (n : ℕ) : w n * (1 + (1 + η n) / u n) ≤ w (n + 1) := by
    have h1 := (dp_weight (k + 1) (u n) (hadmu n) (k + 1) le_rfl).1
    have hu0 : u n ≠ 0 := (hupos n).ne'
    have e : u n * qqi (k + 1) (u n) * (1 + (1 + eei (k + 1) (u n)) / u n) =
        (u n + 1) * qqi (k + 1) (u n) + qqi (k + 1) (u n) * eei (k + 1) (u n) := by
      field_simp
      ring
    show u n * qqi (k + 1) (u n) * (1 + (1 + eei (k + 1) (u n)) / u n) ≤
      u (n + 1) * qqi (k + 1) (u (n + 1))
    rw [e, hus n]
    exact h1
  have hsmall : ∀ M : ℝ, 0 ≤ M → ∀ᶠ n in atTop, M * (η n * w n) ≤ u n * (u n + 1) := by
    intro M hM
    have hA : (0 : ℝ) < M * ((k : ℝ) + 1) + 1 := by
      have h0 := mul_nonneg hM hκ.le
      linarith only [h0]
    have hε : (0 : ℝ) < 1 / (M * ((k : ℝ) + 1) + 1) := one_div_pos.2 hA
    have h1 := (Real.isLittleO_pow_log_id_atTop (n := k + 1)).def hε
    have h2 := (tendsto_natCast_atTop_atTop.comp hs0).eventually h1
    filter_upwards [h2] with n hn
    have hLpos : 0 < lgi 1 (u n) := by linarith [hL3 n]
    have hpow : (0 : ℝ) ≤ lgi 1 (u n) ^ (k + 1) := pow_nonneg hLpos.le _
    have h4 : |lgi 1 (u n) ^ (k + 1)| ≤ 1 / (M * ((k : ℝ) + 1) + 1) * |u n| := hn
    rw [abs_of_nonneg hpow, abs_of_nonneg (hupos n).le, one_div_mul_eq_div,
      le_div_iff₀ hA] at h4
    have hE : η n ≤ (k : ℝ) + 1 :=
      (hη3 n).trans (div_le_self hκ.le (by linarith [hL3 n]))
    have hQ : qqi (k + 1) (u n) ≤ lgi 1 (u n) ^ (k + 1) :=
      dp_qqi_le_pow (k + 1) (u n) (hadmu n) (k + 1) le_rfl
    have hQ0 : 0 ≤ qqi (k + 1) (u n) := by linarith [hQ1 n]
    have h6 : η n * qqi (k + 1) (u n) ≤ ((k : ℝ) + 1) * lgi 1 (u n) ^ (k + 1) :=
      mul_le_mul hE hQ hQ0 hκ.le
    have h7 : M * (η n * qqi (k + 1) (u n)) ≤ u n := by
      have h8 := mul_le_mul_of_nonneg_left h6 hM
      linarith only [h8, h4, hpow]
    calc M * (η n * w n) = M * (η n * qqi (k + 1) (u n)) * u n := by
          show M * (η n * (u n * qqi (k + 1) (u n))) = M * (η n * qqi (k + 1) (u n)) * u n
          ring
      _ ≤ u n * u n := mul_le_mul_of_nonneg_right h7 (hupos n).le
      _ ≤ u n * (u n + 1) := by nlinarith [hupos n]
  have hcpos (K : ℕ) : 0 < cc K := by
    have h1 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have h2 : 1 ≤ qqi k (z K) := dp_qqi_ge_one (k + 1) (z K) (hadmz K) k (by omega)
    show 0 < 16 * ((k : ℝ) + 1) * ((K : ℝ) + 1) * qqi k (z K)
    exact mul_pos (mul_pos (mul_pos (by norm_num) hκ) (by linarith only [h1]))
      (by linarith only [h2])
  have hcost (n K : ℕ) (hprem : 1 < η n * ((K : ℝ) + 2)) :
      8 * ((K : ℝ) + 1) * (η n * w (n + 1)) ≤ cc K * (u n + 1) := by
    have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have hL := hL3 n
    have hLpos : 0 < lgi 1 (u n) := by linarith only [hL]
    have hadm' := hadmu (n + 1)
    have hLL : lgi 1 (u (n + 1)) - lgi 1 (u n) ≤ 1 / u n := by
      have h := (dp_log_diff (u n) (u n + 1) (hupos n) (by linarith [hupos n])).2
      rw [show u n + 1 - u n = (1 : ℝ) by ring] at h
      show Real.log (u (n + 1)) - Real.log (u n) ≤ 1 / u n
      rw [hus n]
      exact h
    have hu1' : 1 / u n ≤ 1 := by
      rw [div_le_one (hupos n)]
      exact hu1 n
    have hL2 : lgi 1 (u (n + 1)) ≤ 2 * lgi 1 (u n) := by linarith only [hLL, hu1', hL]
    have hL'3 : 3 ≤ lgi 1 (u (n + 1)) := hadm' 1 (by omega)
    have hLlt : lgi 1 (u n) < ((k : ℝ) + 1) * ((K : ℝ) + 2) := by
      have h1 : η n * ((K : ℝ) + 2) ≤ ((k : ℝ) + 1) / lgi 1 (u n) * ((K : ℝ) + 2) :=
        mul_le_mul_of_nonneg_right (hη3 n) (by linarith only [hK0])
      have h2 : 1 < ((k : ℝ) + 1) / lgi 1 (u n) * ((K : ℝ) + 2) := lt_of_lt_of_le hprem h1
      rw [div_mul_eq_mul_div, lt_div_iff₀ hLpos] at h2
      linarith only [h2]
    have hLz : lgi 1 (u (n + 1)) ≤ z K := by
      show lgi 1 (u (n + 1)) ≤ 2 * ((k : ℝ) + 1) * ((K : ℝ) + 2) + (c : ℝ)
      linarith only [hL2, hLlt, hc0]
    have hadmL : ∀ j, j ≤ k → 3 ≤ lgi j (lgi 1 (u (n + 1))) := by
      intro j hj
      have h4 := hadm' (j + 1) (by omega)
      rw [dp_lgi_succ'] at h4
      exact h4
    have hqm : qqi k (lgi 1 (u (n + 1))) ≤ qqi k (z K) :=
      dp_qqi_mono k _ _ hLz hadmL k le_rfl
    have hq0 : 0 ≤ qqi k (lgi 1 (u (n + 1))) := by
      linarith [dp_qqi_ge_one k _ hadmL k le_rfl]
    have e1 : qqi (k + 1) (u (n + 1)) =
        lgi 1 (u (n + 1)) * qqi k (lgi 1 (u (n + 1))) := dp_qqi_succ' k (u (n + 1))
    have hw' : w (n + 1) =
        (u n + 1) * (lgi 1 (u (n + 1)) * qqi k (lgi 1 (u (n + 1)))) := by
      show u (n + 1) * qqi (k + 1) (u (n + 1)) =
        (u n + 1) * (lgi 1 (u (n + 1)) * qqi k (lgi 1 (u (n + 1))))
      rw [e1, hus n]
    rw [hw']
    exact dp_cost ((k : ℝ) + 1) (u n + 1) (lgi 1 (u n)) (lgi 1 (u (n + 1)))
      (qqi k (lgi 1 (u (n + 1)))) (qqi k (z K)) (η n) (K : ℝ) hκ.le
      (by linarith [hupos n]) hL hL2 (by linarith only [hL'3]) hq0 hqm (hη3 n) hK0
  have hS (K : ℕ) : cc (K + 1) * (S (K + 1) - S K) ≤ 1 / 2 := by
    have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have hz1 : z (K + 1) = 2 * ((k : ℝ) + 1) * ((K : ℝ) + 3) + (c : ℝ) := by
      show 2 * ((k : ℝ) + 1) * (((K + 1 : ℕ) : ℝ) + 2) + (c : ℝ) =
        2 * ((k : ℝ) + 1) * ((K : ℝ) + 3) + (c : ℝ)
      push_cast
      ring
    have hz2 : z (K + 1 + 1) - z (K + 1) = 2 * ((k : ℝ) + 1) := by
      show 2 * ((k : ℝ) + 1) * (((K + 1 + 1 : ℕ) : ℝ) + 2) + (c : ℝ) -
        (2 * ((k : ℝ) + 1) * (((K + 1 : ℕ) : ℝ) + 2) + (c : ℝ)) = 2 * ((k : ℝ) + 1)
      push_cast
      ring
    have hzlow : 2 * ((k : ℝ) + 1) * ((K : ℝ) + 3) ≤ z (K + 1) := by
      rw [hz1]
      linarith only [hc0]
    have hzpos : 0 < z (K + 1) :=
      lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) hκ) (by linarith only [hK0])) hzlow
    have hzz : z (K + 1) ≤ z (K + 1 + 1) := by linarith only [hz2, hκ]
    have hadm := hadmz (K + 1)
    have hinc := dp_lgi_incr (z (K + 1)) (z (K + 1 + 1)) hzpos hzz k
      (fun j hj => hadm j (by omega))
    rw [hz2] at hinc
    have hq : 0 < qqi k (z (K + 1)) := by
      linarith [dp_qqi_ge_one (k + 1) (z (K + 1)) hadm k (by omega)]
    have h := dp_div ((k : ℝ) + 1) (K : ℝ) (z (K + 1)) (qqi k (z (K + 1)))
      (lgi (k + 1) (z (K + 1 + 1)) - lgi (k + 1) (z (K + 1))) hκ hK0 hq hzlow hinc
    have e : cc (K + 1) * (S (K + 1) - S K) =
        16 * ((k : ℝ) + 1) * ((K : ℝ) + 2) * qqi k (z (K + 1)) *
          ((lgi (k + 1) (z (K + 1 + 1)) - lgi (k + 1) (z (K + 1))) / (32 * ((k : ℝ) + 1))) := by
      show 16 * ((k : ℝ) + 1) * (((K + 1 : ℕ) : ℝ) + 1) * qqi k (z (K + 1)) *
          (lgi (k + 1) (z (K + 1 + 1)) / (32 * ((k : ℝ) + 1)) -
            lgi (k + 1) (z (K + 1)) / (32 * ((k : ℝ) + 1))) =
        16 * ((k : ℝ) + 1) * ((K : ℝ) + 2) * qqi k (z (K + 1)) *
          ((lgi (k + 1) (z (K + 1 + 1)) - lgi (k + 1) (z (K + 1))) / (32 * ((k : ℝ) + 1)))
      push_cast
      ring
    rw [e]
    exact h
  have hSlim : Tendsto S atTop atTop := by
    have hz_ge (K : ℕ) : (K : ℝ) ≤ z (K + 1) := by
      have h2 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      show (K : ℝ) ≤ 2 * ((k : ℝ) + 1) * (((K + 1 : ℕ) : ℝ) + 2) + (c : ℝ)
      push_cast
      nlinarith [mul_nonneg hk0 h2]
    have hz_tend : Tendsto (fun K : ℕ => z (K + 1)) atTop atTop :=
      tendsto_atTop_mono hz_ge tendsto_natCast_atTop_atTop
    have h32 : (0 : ℝ) < 32 * ((k : ℝ) + 1) := mul_pos (by norm_num) hκ
    exact ((dp_lgi_tendsto (k + 1)).comp hz_tend).atTop_div_const h32
  have hbrate : ∀ᶠ n : ℕ in atTop,
      (b n : ℝ) ^ 2 ≤ (1 + (1 + η n) / u n) * (b (n + 1) : ℝ) := by
    filter_upwards [hs0.eventually ha₃] with n hn
    have hq : (0 : ℝ) < (a (c + n + 1) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by omega : 0 < c + n + 1) (hidx (c + n + 1))
    have h1 := (div_le_iff₀ hq).1 hn
    rw [dp_sum_rate k] at h1
    have h3 : eei k (u n) ≤ eei (k + 1) (u n) := by
      have h4 : 0 < 1 / qqi (k + 1) (u n) := one_div_pos.2 (by linarith [hQ1 n])
      show eei k (u n) ≤ eei k (u n) + 1 / qqi (k + 1) (u n)
      linarith only [h4]
    have h5 : (1 + eei k (u n)) / u n ≤ (1 + eei (k + 1) (u n)) / u n :=
      div_le_div_of_nonneg_right (by linarith only [h3]) (hupos n).le
    have h2 : 1 + (1 + eei k (u n)) / u n ≤ 1 + (1 + η n) / u n := by
      show 1 + (1 + eei k (u n)) / u n ≤ 1 + (1 + eei (k + 1) (u n)) / u n
      linarith only [h5]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hq.le)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (core_weight b hb hbmono hbs hblim u η w cc S hu1 hus hηpos hηanti hηlim hwpos hw
      hsmall hcpos hcost hS hSlim hbrate)
  refine eventually_atTop.2 ⟨N + c + 1, ?_⟩
  intro m hm
  have h := hN (m - c - 1) (by omega)
  have h' : a (c + (m - c - 1 + 1)) = a (c + (m - c - 1)) ^ 2 - a (c + (m - c - 1)) + 1 := h
  have e1 : c + (m - c - 1 + 1) = m := by omega
  have e2 : c + (m - c - 1) = m - 1 := by omega
  rw [e1, e2] at h'
  exact h'

end S243
