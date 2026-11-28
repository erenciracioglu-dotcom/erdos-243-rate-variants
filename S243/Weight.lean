module

public import Mathlib
public import S243.Wall
public import S243.State

public section

open Filter
open scoped Topology

set_option autoImplicit false

namespace S243

/-- Once the integer state `C` stops rising it is eventually constant, and a constant state
forces the Sylvester recurrence. -/
theorem sylvester_of_eventually_noninc (b C D : ℕ → ℕ) (hb2 : ∀ n, 2 ≤ b n)
    (hD : ∀ n, D (n + 1) = b n * D n)
    (hC : ∀ n, C (n + 1) + D n = b n * C n)
    (hCpos : ∀ n, 0 < C n) (T : ℕ)
    (hdown : ∀ n, T ≤ n → C (n + 1) ≤ C n) :
    ∀ᶠ n in atTop, b (n + 1) = b n ^ 2 - b n + 1 := by
  classical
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
  have htail (i : ℕ) (hi : J ≤ i) : C i = Nat.find hex := by
    simpa only [show J + (i - J) = i by omega] using hflat (i - J)
  refine eventually_atTop.2 ⟨J, ?_⟩
  intro n hn
  have heq1 : C (n + 1) = C n := (htail _ (by omega)).trans (htail n hn).symm
  have heq2 : C (n + 1 + 1) = C n := (htail _ (by omega)).trans (htail n hn).symm
  have h0 := hC n
  have h1 := hC (n + 1)
  rw [heq1] at h0
  rw [heq2, heq1, hD n] at h1
  have hh : (b n ^ 2 + 1) * C n = (b (n + 1) + b n) * C n := calc
    (b n ^ 2 + 1) * C n = C n + b n * (b n * C n) := by ring
    _ = C n + b n * (C n + D n) := by rw [h0]
    _ = (C n + b n * D n) + b n * C n := by ring
    _ = (b (n + 1) + b n) * C n := by rw [h1]; ring
  have hv : b n ^ 2 + 1 = b (n + 1) + b n := by
    rcases lt_trichotomy (b n ^ 2 + 1) (b (n + 1) + b n) with h | h | h
    · exact False.elim ((mul_lt_mul_of_pos_right h (hCpos n)).ne hh)
    · exact h
    · exact False.elim ((mul_lt_mul_of_pos_right h (hCpos n)).ne hh.symm)
  have hp := hb2 (n + 1)
  omega

/-- The linear trap: once the state lies below the line `K * u n` with `K * η m < 1`,
it stays below it, and every later rise is at most `K`. -/
private theorem ww_low (C : ℕ → ℕ) (u η x : ℕ → ℝ) (m K : ℕ)
    (hu : ∀ n, 1 ≤ u n) (hus : ∀ n, u (n + 1) = u n + 1)
    (hηpos : ∀ n, 0 < η n) (hηanti : ∀ n, η (n + 1) ≤ η n)
    (hx : ∀ n, x n = (1 + η n) / u n * (C n : ℝ))
    (hstart : (C m : ℝ) ≤ (K : ℝ) * u m) (hK : (K : ℝ) * η m < 1)
    (hr : ∀ n k : ℕ, m ≤ n → x n < (k : ℝ) + 1 → C (n + 1) ≤ C n + k) :
    ∀ n, m ≤ n → C (n + 1) ≤ C n + K := by
  have hη (n : ℕ) (hn : m ≤ n) : η n ≤ η m := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact (hηanti n).trans ih
  have step (n : ℕ) (hn : m ≤ n) (h : (C n : ℝ) ≤ (K : ℝ) * u n) :
      C (n + 1) ≤ C n + K := by
    apply hr n K hn
    rw [hx]
    have hup : 0 < u n := by linarith [hu n]
    have h1 : (C n : ℝ) / u n ≤ (K : ℝ) := (div_le_iff₀ hup).2 h
    have h2 : (1 + η n) / u n * (C n : ℝ) = (1 + η n) * ((C n : ℝ) / u n) := by ring
    rw [h2]
    have h3 : (1 + η n) * ((C n : ℝ) / u n) ≤ (1 + η n) * (K : ℝ) :=
      mul_le_mul_of_nonneg_left h1 (by linarith [hηpos n])
    have h4 : (K : ℝ) * η n ≤ (K : ℝ) * η m :=
      mul_le_mul_of_nonneg_left (hη n hn) (Nat.cast_nonneg K)
    linarith
  have lin (n : ℕ) (hn : m ≤ n) : (C n : ℝ) ≤ (K : ℝ) * u n := by
    induction n, hn using Nat.le_induction with
    | base => exact hstart
    | succ n hn ih =>
      have hs : (C (n + 1) : ℝ) ≤ (C n : ℝ) + (K : ℝ) := by exact_mod_cast step n hn ih
      rw [hus]
      linarith
  exact fun n hn => step n hn (lin n hn)

/-- First passages through successive integer levels force a divergent cumulative loss.
Here `c k` is the cost of level `k`, and `S` is a divergent sequence whose increments are at most
`1 / (2 * c k)`. -/
private theorem ww_cross (t x c S : ℕ → ℝ) (N : ℕ)
    (ht : ∀ n, N ≤ n → 0 ≤ t n)
    (hx : ∀ z : ℝ, ∃ n, N ≤ n ∧ z ≤ x n)
    (hsmall : ∀ n, N ≤ n → x (n + 1) ≤ x n + 1 / 8)
    (hstep : ∀ k n : ℕ, N ≤ n → x n < (k : ℝ) + 3 / 4 →
      max (x (n + 1) - ((k : ℝ) + 1 / 4)) 0 ≤
        max (x n - ((k : ℝ) + 1 / 4)) 0 + c k * (t n - t (n + 1)))
    (hc : ∀ k, 0 < c k)
    (hS : ∀ k, c (k + 1) * (S (k + 1) - S k) ≤ 1 / 2)
    (hSlim : Tendsto S atTop atTop) : False := by
  classical
  let hit (k : ℕ) := Nat.find (hx ((k : ℝ) + 3 / 4))
  have spec (k : ℕ) : N ≤ hit k ∧ (k : ℝ) + 3 / 4 ≤ x (hit k) :=
    Nat.find_spec (hx ((k : ℝ) + 3 / 4))
  have before (k n : ℕ) (hn : N ≤ n) (hlt : n < hit k) :
      x n < (k : ℝ) + 3 / 4 := by
    by_contra! h
    exact (Nat.not_le_of_lt hlt) (Nat.find_min' (hx ((k : ℝ) + 3 / 4)) ⟨hn, h⟩)
  have ordered (k : ℕ) : hit k ≤ hit (k + 1) := by
    apply Nat.find_min' (hx ((k : ℝ) + 3 / 4))
    refine ⟨(spec _).1, ?_⟩
    have h := (spec (k + 1)).2
    push_cast at h
    linarith
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (x N)
  have start (k : ℕ) (hk : k₀ ≤ k) : x (hit k) ≤ ((k + 1 : ℕ) : ℝ) + 1 / 4 := by
    have hk' : x N < (k : ℝ) := hk₀.trans_le (by exact_mod_cast hk)
    have hn := (spec k).1
    have hne : hit k ≠ N := by
      intro he
      have hh := (spec k).2
      rw [he] at hh
      linarith
    let j := hit k - 1
    have hj : N ≤ j := by dsimp [j]; omega
    have he : j + 1 = hit k := by dsimp [j]; omega
    have h₁ := before k j hj (by omega)
    have h₂ := hsmall j hj
    rw [he] at h₂
    push_cast
    linarith
  have drop (k : ℕ) (hk : k₀ ≤ k) :
      t (hit (k + 1)) + S (k + 1) ≤ t (hit k) + S k := by
    let l := k + 1
    let B : ℝ := c l
    let p (i : ℕ) : ℝ := max (x i - ((l : ℝ) + 1 / 4)) 0
    have acc (i : ℕ) (hi : hit k ≤ i) : i ≤ hit l →
        p i ≤ p (hit k) + B * (t (hit k) - t i) := by
      induction i, hi using Nat.le_induction with
      | base => simp
      | succ i hi ih =>
        intro hi'
        have hn := (spec k).1.trans hi
        have h := hstep l i hn (before l i hn (by omega))
        change p (i + 1) ≤ p i + B * (t i - t (i + 1)) at h
        linarith only [h, ih (by omega : i ≤ hit l)]
    have he := acc (hit l) (ordered k) le_rfl
    have hz : p (hit k) = 0 := max_eq_right (sub_nonpos.mpr (start k hk))
    rw [hz, zero_add] at he
    have hp : (1 / 2 : ℝ) ≤ p (hit l) :=
      le_trans (show 1 / 2 ≤ x (hit l) - ((l : ℝ) + 1 / 4) by linarith [(spec l).2])
        (le_max_left _ _)
    have hB : 0 < B := hc l
    have hs := hS k
    change B * (S l - S k) ≤ 1 / 2 at hs
    have hm : B * (S l - S k) ≤ B * (t (hit k) - t (hit l)) := by
      linarith only [hs, hp, he]
    have hd := le_of_mul_le_mul_left hm hB
    change t (hit l) + S l ≤ t (hit k) + S k
    linarith only [hd]
  have bound (k : ℕ) (hk : k₀ ≤ k) :
      t (hit k) + S k ≤ t (hit k₀) + S k₀ := by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (drop k hk).trans ih
  obtain ⟨k, hk1, hk2⟩ := ((tendsto_atTop.1 hSlim (t (hit k₀) + S k₀ + 1)).and
    (eventually_ge_atTop k₀)).exists
  have h₁ := bound k hk2
  have h₃ : 0 ≤ t (hit k) := ht _ (spec k).1
  linarith only [hk1, h₁, h₃]

/-- Abstract weight criterion for Erdős problem 243.

The allowed one-sided rate is `b n ^ 2 / b (n + 1) ≤ 1 + (1 + η n) / u n`, where `u` is the index
(`u (n + 1) = u n + 1`) and `η` is a positive, non-increasing excess tending to `0`.
`w` is a weight growing at least as fast as that rate (`hw`); the ratio of the integer state to
`w` is then non-increasing, and every step loses at least the fractional part of the allowed rise
divided by `w`.

Either the state falls into the linear trap (`ww_low`), which bounds its rises and gives the
Sylvester tail by the wall lemma, or the allowed rise tends to infinity and crosses every integer
level. `c k` bounds the weight on level `k` (`hcost`), and `S` witnesses that `∑ 1 / c k`
diverges (`hS`, `hSlim`), so the losses would add up to infinity, which is impossible. -/
theorem core_weight (b : ℕ → ℕ) (hb2 : ∀ n, 2 ≤ b n) (hmono : StrictMono b)
    (hsum : Summable (fun n => (1 : ℚ) / (b n : ℚ)))
    (hlim : Tendsto (fun n => (b (n + 1) : ℝ) / (b n : ℝ) ^ 2) atTop (𝓝 1))
    (u η w c S : ℕ → ℝ)
    (hu : ∀ n, 1 ≤ u n) (hus : ∀ n, u (n + 1) = u n + 1)
    (hηpos : ∀ n, 0 < η n) (hηanti : ∀ n, η (n + 1) ≤ η n)
    (hηlim : Tendsto η atTop (𝓝 0))
    (hwpos : ∀ n, 0 < w n)
    (hw : ∀ n, w n * (1 + (1 + η n) / u n) ≤ w (n + 1))
    (hsmall : ∀ M : ℝ, 0 ≤ M → ∀ᶠ n in atTop, M * (η n * w n) ≤ u n * (u n + 1))
    (hcpos : ∀ k, 0 < c k)
    (hcost : ∀ n k : ℕ, 1 < η n * ((k : ℝ) + 2) →
      8 * ((k : ℝ) + 1) * (η n * w (n + 1)) ≤ c k * (u n + 1))
    (hS : ∀ k, c (k + 1) * (S (k + 1) - S k) ≤ 1 / 2)
    (hSlim : Tendsto S atTop atTop)
    (hrate : ∀ᶠ n : ℕ in atTop,
      (b n : ℝ) ^ 2 ≤ (1 + (1 + η n) / u n) * (b (n + 1) : ℝ)) :
    ∀ᶠ n in atTop, b (n + 1) = b n ^ 2 - b n + 1 := by
  classical
  obtain ⟨C, D, hD, hC, hCpos, hU⟩ := exists_state b hb2 hmono hsum hlim
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hU.and hrate)
  let x (n : ℕ) : ℝ := (1 + η n) / u n * (C n : ℝ)
  let t (n : ℕ) : ℝ := (C n : ℝ) / w n
  have hup (n : ℕ) : 0 < u n := by linarith [hu n]
  have hup' (n : ℕ) : 0 < u n + 1 := by linarith [hu n]
  have hCr (n : ℕ) : (0 : ℝ) < (C n : ℝ) := by exact_mod_cast hCpos n
  have htpos (n : ℕ) : 0 ≤ t n := div_nonneg (Nat.cast_nonneg _) (hwpos n).le
  have mass (n : ℕ) : t n * w n = (C n : ℝ) := by
    dsimp only [t]
    field_simp [ne_of_gt (hwpos n)]
  have hηm (i j : ℕ) (hij : i ≤ j) : η j ≤ η i := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact (hηanti j).trans ih
  have hun (n : ℕ) : (n : ℝ) + 1 ≤ u n := by
    induction n with
    | zero => simpa using hu 0
    | succ n ih =>
      rw [hus]
      push_cast
      linarith
  -- the state grows by at most the allowed rate
  have grow (n : ℕ) (hn : N ≤ n) : (C (n + 1) : ℝ) ≤ (C n : ℝ) + x n := by
    obtain ⟨h₁, h₂⟩ := hN n hn
    have h₁' : (C (n + 1) : ℝ) * (b (n + 1) : ℝ) ≤ (C n : ℝ) * (b n : ℝ) ^ 2 := by
      exact_mod_cast h₁
    have hb' : 0 < (b (n + 1) : ℝ) := by
      exact_mod_cast (show 0 < b (n + 1) by have := hb2 (n + 1); omega)
    have h₃ := mul_le_mul_of_nonneg_left h₂ (hCr n).le
    have h₄ : (C (n + 1) : ℝ) * (b (n + 1) : ℝ) ≤ ((C n : ℝ) + x n) * (b (n + 1) : ℝ) := by
      have e : ((C n : ℝ) + x n) * (b (n + 1) : ℝ) =
          (C n : ℝ) * ((1 + (1 + η n) / u n) * (b (n + 1) : ℝ)) := by
        dsimp only [x]
        ring
      rw [e]
      exact h₁'.trans h₃
    exact le_of_mul_le_mul_right h₄ hb'
  have rise (n k : ℕ) (hn : N ≤ n) (hx : x n < (k : ℝ) + 1) : C (n + 1) ≤ C n + k := by
    have hl : (C (n + 1) : ℝ) < (C n : ℝ) + (k : ℝ) + 1 := by linarith [grow n hn]
    have hl' : C (n + 1) < C n + k + 1 := by exact_mod_cast hl
    omega
  -- the loss of `t` in one step
  have gap (n : ℕ) :
      (C n : ℝ) + x n - (C (n + 1) : ℝ) ≤ (t n - t (n + 1)) * w (n + 1) := by
    have h1 : t n * (w n * (1 + (1 + η n) / u n)) ≤ t n * w (n + 1) :=
      mul_le_mul_of_nonneg_left (hw n) (htpos n)
    have h2 : t n * (w n * (1 + (1 + η n) / u n)) = (C n : ℝ) + x n := by
      have e : t n * (w n * (1 + (1 + η n) / u n)) =
          (t n * w n) * (1 + (1 + η n) / u n) := by ring
      rw [e, mass n]
      dsimp only [x]
      ring
    rw [sub_mul, mass (n + 1)]
    linarith only [h1, h2]
  have dec (n : ℕ) (hn : N ≤ n) : t (n + 1) ≤ t n := by
    have h1 := gap n
    have h2 := grow n hn
    have h3 : 0 ≤ (t n - t (n + 1)) * w (n + 1) := by linarith only [h1, h2]
    have h4 := nonneg_of_mul_nonneg_left h3 (hwpos (n + 1))
    linarith only [h4]
  have anti (i j : ℕ) (hi : N ≤ i) (hij : i ≤ j) : t j ≤ t i := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact (dec j (hi.trans hj)).trans ih
  by_cases htrap : ∃ m, N ≤ m ∧ ∃ K : ℕ, (C m : ℝ) ≤ (K : ℝ) * u m ∧ (K : ℝ) * η m < 1
  · -- the linear trap: bounded rise, hence a bounded and eventually constant state
    obtain ⟨m, hm, K, hK1, hK2⟩ := htrap
    have br := ww_low C u η x m K hu hus hηpos hηanti (fun _ => rfl) hK1 hK2
      (fun n k hn => rise n k (hm.trans hn))
    obtain ⟨M, hM⟩ := bounded_of_bounded_rise
      (fun j => b (m + j)) (fun j => C (m + j)) (fun j => D (m + j)) K
      (fun j => hb2 (m + j)) (fun j => hD (m + j)) (fun j => hC (m + j))
      (fun j => hCpos (m + j)) (fun j => br (m + j) (by omega))
    obtain ⟨L, hL⟩ := exists_nat_gt ((1 + η m) * (M : ℝ))
    let T := m + L
    have hdown (n : ℕ) (hn : T ≤ n) : C (n + 1) ≤ C n := by
      have hmn : m ≤ n := by dsimp [T] at hn; omega
      have hbnd := hM (n - m)
      change C (m + (n - m)) ≤ M at hbnd
      rw [show m + (n - m) = n by omega] at hbnd
      have hbnd' : (C n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hbnd
      have hbig : (1 + η m) * (M : ℝ) < u n := by
        have h1 : (L : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (show L ≤ n by dsimp [T] at hn; omega)
        linarith [hun n]
      have hx : x n < 1 := by
        dsimp only [x]
        rw [div_mul_eq_mul_div, div_lt_one (hup n)]
        have h1 : (1 + η n) * (C n : ℝ) ≤ (1 + η m) * (M : ℝ) :=
          mul_le_mul (by linarith [hηm m n hmn]) hbnd' (Nat.cast_nonneg _)
            (by linarith [hηpos m])
        linarith
      simpa using rise n 0 (hm.trans hmn) (by simpa using hx)
    exact sylvester_of_eventually_noninc b C D hb2 hD hC hCpos T hdown
  · -- no trap: the allowed rise is unbounded and crosses every level
    push Not at htrap
    have low (n : ℕ) (hn : N ≤ n) : 1 < η n * (x n + 1) := by
      let K := ⌈(C n : ℝ) / u n⌉₊
      have hK : (C n : ℝ) ≤ (K : ℝ) * u n := (div_le_iff₀ (hup n)).1 (Nat.le_ceil _)
      have h1 := htrap n hn K hK
      have hq : 0 ≤ (C n : ℝ) / u n := div_nonneg (Nat.cast_nonneg _) (hup n).le
      have h2 : (K : ℝ) < (C n : ℝ) / u n + 1 := Nat.ceil_lt_add_one hq
      have h3 : (C n : ℝ) / u n ≤ x n := by
        have e : x n = (1 + η n) * ((C n : ℝ) / u n) := by
          dsimp only [x]
          ring
        rw [e]
        linarith [mul_nonneg (hηpos n).le hq]
      have h4 : (K : ℝ) * η n < ((C n : ℝ) / u n + 1) * η n :=
        mul_lt_mul_of_pos_right h2 (hηpos n)
      have h5 : ((C n : ℝ) / u n + 1) * η n ≤ (x n + 1) * η n :=
        mul_le_mul_of_nonneg_right (by linarith) (hηpos n).le
      linarith
    let Θ := t N
    have hΘ : 0 ≤ Θ := htpos N
    have hM0 : 0 ≤ 8 * Θ * (1 + η N) :=
      mul_nonneg (mul_nonneg (by norm_num) hΘ) (by linarith [hηpos N])
    obtain ⟨P₀, hP₀⟩ := eventually_atTop.1 (hsmall (8 * Θ * (1 + η N)) hM0)
    let P := max N P₀
    have hPN : N ≤ P := le_max_left _ _
    have xw (n : ℕ) (hn : N ≤ n) : x n * u n ≤ Θ * (1 + η N) * w n := by
      have e : x n * u n = (1 + η n) * (C n : ℝ) := by
        dsimp only [x]
        field_simp [ne_of_gt (hup n)]
      have h1 : (1 + η n) * (t n * w n) ≤ (1 + η N) * (Θ * w n) :=
        mul_le_mul (by linarith [hηm N n hn])
          (mul_le_mul_of_nonneg_right (anti N n le_rfl hn) (hwpos n).le)
          (mul_nonneg (htpos n) (hwpos n).le) (by linarith [hηpos N])
      calc x n * u n = (1 + η n) * (C n : ℝ) := e
        _ = (1 + η n) * (t n * w n) := by rw [mass n]
        _ ≤ (1 + η N) * (Θ * w n) := h1
        _ = Θ * (1 + η N) * w n := by ring
    have dx (n : ℕ) (hn : N ≤ n) : x (n + 1) ≤ x n + x n * (η n / (u n + 1)) := by
      have h1 : (1 + η (n + 1)) / u (n + 1) ≤ (1 + η n) / (u n + 1) := by
        rw [hus]
        exact div_le_div_of_nonneg_right (by linarith [hηanti n]) (hup' n).le
      have h2 := grow n hn
      have h3 : x (n + 1) ≤ (1 + η n) / (u n + 1) * ((C n : ℝ) + x n) :=
        mul_le_mul h1 h2 (Nat.cast_nonneg _)
          (div_nonneg (by linarith [hηpos n]) (hup' n).le)
      have e : (1 + η n) / (u n + 1) * ((C n : ℝ) + x n) =
          x n + x n * (η n / (u n + 1)) := by
        have hu0 : u n ≠ 0 := ne_of_gt (hup n)
        have hu1 : u n + 1 ≠ 0 := ne_of_gt (hup' n)
        dsimp only [x]
        field_simp
        ring
      rw [← e]
      exact h3
    have step8 (n : ℕ) (hn : P ≤ n) : x (n + 1) ≤ x n + 1 / 8 := by
      have hnN : N ≤ n := hPN.trans hn
      have h1 := hP₀ n ((le_max_right N P₀).trans hn)
      have h2 := xw n hnN
      have h3 : 8 * (x n * u n) * η n ≤ u n * (u n + 1) := by
        have h4 : 8 * (x n * u n) * η n ≤ 8 * (Θ * (1 + η N) * w n) * η n :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h2 (by norm_num)) (hηpos n).le
        linarith only [h4, h1]
      have h5 : x n * η n * 8 ≤ u n + 1 := by
        have h6 : u n * (x n * η n * 8) ≤ u n * (u n + 1) := by linarith only [h3]
        exact le_of_mul_le_mul_left h6 (hup n)
      have h7 : x n * (η n / (u n + 1)) ≤ 1 / 8 := by
        rw [← mul_div_assoc, div_le_iff₀ (hup' n)]
        linarith only [h5]
      linarith only [h7, dx n hnN]
    have hxun : ∀ z : ℝ, ∃ n, P ≤ n ∧ z ≤ x n := by
      intro z
      have hlim' := hηlim.mul_const (z + 1)
      have hev : ∀ᶠ n in atTop, η n * (z + 1) < 1 :=
        (tendsto_order.1 hlim').2 1 (by simp)
      obtain ⟨n, hn1, hn2⟩ := (hev.and (eventually_ge_atTop P)).exists
      refine ⟨n, hn2, ?_⟩
      have h1 := low n (hPN.trans hn2)
      have h2 : η n * (z + 1) < η n * (x n + 1) := hn1.trans h1
      have h3 := lt_of_mul_lt_mul_left h2 (hηpos n).le
      linarith only [h3]
    have clip (k n : ℕ) (hn : P ≤ n) (hxk : x n < (k : ℝ) + 3 / 4) :
        max (x (n + 1) - ((k : ℝ) + 1 / 4)) 0 ≤
          max (x n - ((k : ℝ) + 1 / 4)) 0 + c k * (t n - t (n + 1)) := by
      have hnN : N ≤ n := hPN.trans hn
      have hδ : 0 ≤ t n - t (n + 1) := sub_nonneg.2 (dec n hnN)
      have hp : 0 ≤ max (x n - ((k : ℝ) + 1 / 4)) 0 := le_max_right _ _
      have hm : x n - ((k : ℝ) + 1 / 4) ≤ max (x n - ((k : ℝ) + 1 / 4)) 0 := le_max_left _ _
      have hq : 0 ≤ c k * (t n - t (n + 1)) := mul_nonneg (hcpos k).le hδ
      apply max_le
      · by_cases ha : x n < (k : ℝ) + 1 / 8
        · linarith only [step8 n hn, ha, hp, hq]
        · have ha' : (k : ℝ) + 1 / 8 ≤ x n := not_lt.1 ha
          have hr := rise n k hnN (by linarith only [hxk])
          have hr' : (C (n + 1) : ℝ) ≤ (C n : ℝ) + (k : ℝ) := by exact_mod_cast hr
          have h18 : 1 / 8 ≤ (t n - t (n + 1)) * w (n + 1) := by
            linarith only [gap n, hr', ha']
          have hprem : 1 < η n * ((k : ℝ) + 2) := by
            have h1 := low n hnN
            have h2 : η n * (x n + 1) ≤ η n * ((k : ℝ) + 2) :=
              mul_le_mul_of_nonneg_left (by linarith only [hxk]) (hηpos n).le
            linarith only [h1, h2]
          have hcst := hcost n k hprem
          have hsb : x n * (η n / (u n + 1)) ≤ c k * (t n - t (n + 1)) := by
            rw [← mul_div_assoc, div_le_iff₀ (hup' n)]
            have hk1 : 0 ≤ ((k : ℝ) + 1) * η n :=
              mul_nonneg (by positivity) (hηpos n).le
            calc x n * η n ≤ ((k : ℝ) + 1) * η n :=
                  mul_le_mul_of_nonneg_right (by linarith only [hxk]) (hηpos n).le
              _ ≤ ((k : ℝ) + 1) * η n * (8 * ((t n - t (n + 1)) * w (n + 1))) :=
                  le_mul_of_one_le_right hk1 (by linarith only [h18])
              _ = 8 * ((k : ℝ) + 1) * (η n * w (n + 1)) * (t n - t (n + 1)) := by ring
              _ ≤ c k * (u n + 1) * (t n - t (n + 1)) :=
                  mul_le_mul_of_nonneg_right hcst hδ
              _ = c k * (t n - t (n + 1)) * (u n + 1) := by ring
          linarith only [dx n hnN, hsb, hm]
      · linarith only [hp, hq]
    exact (ww_cross t x c S P (fun n _ => htpos n) hxun step8 clip hcpos hS hSlim).elim

end S243
