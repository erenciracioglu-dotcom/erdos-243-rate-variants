import Mathlib
import S243.Main

open Filter
open scoped Topology

set_option autoImplicit false

namespace S243

private theorem hh_mono : Monotone harmonic := by
  apply monotone_nat_of_le_succ
  intro n
  rw [harmonic_succ]
  exact le_add_of_nonneg_right (by positivity)

private theorem hh_one : harmonic 1 = 1 := by
  norm_num [harmonic, Finset.sum_range_succ]

private theorem hh_double (n : ℕ) (hn : 1 ≤ n) :
    harmonic n + 1 / 2 ≤ harmonic (n + n) := by
  have hn' : 0 < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
  have h (j : ℕ) : j ≤ n →
      harmonic n + (j : ℚ) / (2 * (n : ℚ)) ≤ harmonic (n + j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hd : (n : ℚ) + j + 1 ≤ 2 * (n : ℚ) := by
        exact_mod_cast (show n + j + 1 ≤ 2 * n by omega)
      have hr : 1 / (2 * (n : ℚ)) ≤ 1 / (((n + j : ℕ) : ℚ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        simpa only [Nat.cast_add] using hd
      rw [show n + j.succ = (n + j) + 1 by omega, harmonic_succ]
      push_cast at hr ⊢
      rw [add_div]
      simp only [one_div] at hr ⊢
      linarith only [hr, ih (by omega : j ≤ n)]
  have he : (n : ℚ) / (2 * (n : ℚ)) = 1 / 2 := by
    field_simp [ne_of_gt hn'] <;> ring
  simpa only [he] using h n le_rfl

private theorem hh_large (z : ℚ) : ∃ i : ℕ, z < harmonic i := by
  have h (j : ℕ) : 1 + (j : ℚ) / 2 ≤ harmonic (2 ^ j) := by
    induction j with
    | zero => simp [hh_one]
    | succ j ih =>
      rw [pow_succ, mul_two]
      push_cast
      have hp : 0 < (2 : ℕ) ^ j := by positivity
      linarith [hh_double (2 ^ j) hp]
  obtain ⟨j, hj⟩ := exists_nat_gt (2 * z)
  exact ⟨2 ^ j, by linarith [h j]⟩

/-- Below density one, an integral linear majorant propagates. -/
private theorem hh_low (C : ℕ → ℕ) (u H t x : ℕ → ℚ) (m : ℕ)
    (hu : ∀ n, 1 ≤ u n) (hus : ∀ n, u (n + 1) = u n + 1)
    (hmass : ∀ n, t n * (u n * H n) = C n)
    (hx : ∀ n, x n = t n * (H n + 1))
    (ht : ∀ n, m ≤ n → t n < 1)
    (hr : ∀ n k : ℕ, m ≤ n → x n < (k : ℚ) + 1 → C (n + 1) ≤ C n + k) :
    ∀ n, m ≤ n → C (n + 1) ≤ C n + C m := by
  let K := C m
  have step (n : ℕ) (hn : m ≤ n) (h : (C n : ℚ) ≤ (K : ℚ) * u n) :
      C (n + 1) ≤ C n + K := by
    have h' : t n * H n ≤ (K : ℚ) := by
      by_contra! hg
      have hl := mul_lt_mul_of_pos_right hg (show 0 < u n by linarith [hu n])
      nlinarith only [hl, hmass n, h]
    apply hr n K hn
    rw [hx]
    nlinarith only [h', ht n hn]
  have lin (n : ℕ) (hn : m ≤ n) : (C n : ℚ) ≤ (K : ℚ) * u n := by
    induction n, hn using Nat.le_induction with
    | base =>
      simpa [K] using mul_le_mul_of_nonneg_left (hu m) (Nat.cast_nonneg (α := ℚ) K)
    | succ n hn ih =>
      have hs : (C (n + 1) : ℚ) ≤ (C n : ℚ) + K := by exact_mod_cast step n hn ih
      rw [hus]
      linarith
  exact fun n hn => step n hn (lin n hn)

/-- Only steps starting inside the middle band need to be charged. -/
private theorem hh_clip (k : ℕ) (a b δ A v h : ℚ)
    (hv : 0 < v) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hb : b ≤ a + A / v) (hs : A / v ≤ 1 / 8)
    (ht : a < (k : ℚ) + 3 / 4) (hc : h ≤ a)
    (hgap : a - k ≤ δ * (v * h)) :
    max (b - ((k : ℚ) + 1 / 4)) 0 ≤
      max (a - ((k : ℚ) + 1 / 4)) 0 + 8 * A * ((k : ℚ) + 1) * δ := by
  have hp : 0 ≤ max (a - ((k : ℚ) + 1 / 4)) 0 := le_max_right _ _
  have hq : 0 ≤ 8 * A * ((k : ℚ) + 1) * δ := by positivity
  apply max_le
  · by_cases ha : a < (k : ℚ) + 1 / 8
    · linarith
    · have hl : h ≤ (k : ℚ) + 1 := by linarith
      have hc' := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hl hv.le) hδ
      have he : (1 / 8 : ℚ) ≤ δ * (v * ((k : ℚ) + 1)) := by linarith
      have hcost : A / v ≤ 8 * A * ((k : ℚ) + 1) * δ := by
        apply (div_le_iff₀ hv).2
        nlinarith only [mul_le_mul_of_nonneg_left he hA]
      linarith only [hb, hcost, le_max_left (a - ((k : ℚ) + 1 / 4)) (0 : ℚ)]
  · linarith

/-- First passages through successive levels force a divergent cumulative loss. -/
private theorem hh_cross (t x : ℕ → ℚ) (A : ℚ) (N : ℕ)
    (hA : 0 ≤ A) (ht : ∀ n, N ≤ n → 0 ≤ t n)
    (hx : ∀ z : ℚ, ∃ n, N ≤ n ∧ z ≤ x n)
    (hsmall : ∀ n, N ≤ n → x (n + 1) ≤ x n + 1 / 8)
    (hstep : ∀ k n : ℕ, N ≤ n → x n < (k : ℚ) + 3 / 4 →
      max (x (n + 1) - ((k : ℚ) + 1 / 4)) 0 ≤
        max (x n - ((k : ℚ) + 1 / 4)) 0 +
          8 * A * ((k : ℚ) + 1) * (t n - t (n + 1))) : False := by
  classical
  let hit (k : ℕ) := Nat.find (hx ((k : ℚ) + 3 / 4))
  have spec (k : ℕ) : N ≤ hit k ∧ (k : ℚ) + 3 / 4 ≤ x (hit k) :=
    Nat.find_spec (hx ((k : ℚ) + 3 / 4))
  have before (k n : ℕ) (hn : N ≤ n) (hlt : n < hit k) :
      x n < (k : ℚ) + 3 / 4 := by
    by_contra! h
    exact (Nat.not_le_of_lt hlt) (Nat.find_min' (hx ((k : ℚ) + 3 / 4)) ⟨hn, h⟩)
  have ordered (k : ℕ) : hit k ≤ hit (k + 1) := by
    apply Nat.find_min' (hx ((k : ℚ) + 3 / 4))
    refine ⟨(spec _).1, ?_⟩
    have h := (spec (k + 1)).2
    push_cast at h
    linarith
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (x N)
  have start (k : ℕ) (hk : k₀ ≤ k) : x (hit k) ≤ ((k + 1 : ℕ) : ℚ) + 1 / 4 := by
    have hk' : x N < (k : ℚ) := hk₀.trans_le (by exact_mod_cast hk)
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
      16 * A * t (hit (k + 1)) + harmonic (k + 1 + 1) ≤
        16 * A * t (hit k) + harmonic (k + 1) := by
    let l := k + 1
    let B : ℚ := 8 * A * ((l : ℚ) + 1)
    let p (i : ℕ) : ℚ := max (x i - ((l : ℚ) + 1 / 4)) 0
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
    have hp : (1 / 2 : ℚ) ≤ p (hit l) :=
      le_trans (show 1 / 2 ≤ x (hit l) - ((l : ℚ) + 1 / 4) by linarith [(spec l).2])
        (le_max_left _ _)
    dsimp only [B] at he
    have hm : 1 ≤ (16 * A * t (hit k) - 16 * A * t (hit l)) * ((l : ℚ) + 1) := by
      nlinarith only [hp, he]
    have hd : 1 / ((l : ℚ) + 1) ≤ 16 * A * t (hit k) - 16 * A * t (hit l) :=
      (div_le_iff₀ (by positivity)).2 hm
    change 16 * A * t (hit l) + harmonic (l + 1) ≤ 16 * A * t (hit k) + harmonic l
    rw [harmonic_succ]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_succ, one_div] at hd ⊢
    linarith only [hd]
  have bound (k : ℕ) (hk : k₀ ≤ k) :
      16 * A * t (hit k) + harmonic (k + 1) ≤
        16 * A * t (hit k₀) + harmonic (k₀ + 1) := by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (drop k hk).trans ih
  obtain ⟨j, hj⟩ := hh_large (16 * A * t (hit k₀) + harmonic (k₀ + 1))
  let k := max k₀ j
  have h₁ := bound k (le_max_left _ _)
  have hjk : j ≤ k := le_max_right _ _
  have h₂ := hh_mono (show j ≤ k + 1 by omega)
  have h₃ : 0 ≤ 16 * A * t (hit k) :=
    mul_nonneg (by positivity) (ht _ (spec k).1)
  linarith only [hj, h₁, h₂, h₃]

/-- Core statement with the weight `w n = (n + c) * (H (n + c) + β)`: the harmonic number may be
shifted by any constant `β`, as long as `H c + β ≥ 1`. -/
theorem core_harmonic_shift (b : ℕ → ℕ) (hb2 : ∀ n, 2 ≤ b n) (hmono : StrictMono b)
    (hsum : Summable (fun n => (1 : ℚ) / (b n : ℚ)))
    (hlim : Tendsto (fun n => (b (n + 1) : ℝ) / (b n : ℝ) ^ 2) atTop (𝓝 1))
    (c : ℕ) (hc : 1 ≤ c) (β : ℚ) (hβ : 1 ≤ harmonic c + β)
    (hrate : ∀ᶠ n : ℕ in atTop,
      ((n + c : ℕ) : ℚ) * (harmonic (n + c) + β) * (b n : ℚ) ^ 2 ≤
        ((n + c + 1 : ℕ) : ℚ) * (harmonic (n + c + 1) + β) * (b (n + 1) : ℚ)) :
    ∀ᶠ n in atTop, b (n + 1) = b n ^ 2 - b n + 1 := by
  classical
  obtain ⟨C, D, hD, hC, hCpos, hU⟩ := exists_state b hb2 hmono hsum hlim
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hU.and hrate)
  let u (n : ℕ) : ℚ := ((n + c : ℕ) : ℚ)
  let H (n : ℕ) := harmonic (n + c) + β
  let w (n : ℕ) := u n * H n
  let t (n : ℕ) := (C n : ℚ) / w n
  let x (n : ℕ) := t n * (H n + 1)
  have hu (n : ℕ) : 1 ≤ u n := by
    dsimp [u]
    exact_mod_cast (show 1 ≤ n + c by omega)
  have hu' (n : ℕ) : 0 < u n + 1 := by linarith [hu n]
  have hH (n : ℕ) : 1 ≤ H n := by
    have h := hh_mono (show c ≤ n + c by omega)
    dsimp only [H]
    linarith only [h, hβ]
  have hw (n : ℕ) : 0 < w n := mul_pos (by linarith [hu n]) (by linarith [hH n])
  have htpos (n : ℕ) : 0 ≤ t n := div_nonneg (Nat.cast_nonneg _) (hw n).le
  have hus (n : ℕ) : u (n + 1) = u n + 1 := by dsimp [u]; push_cast; ring
  have hHs (n : ℕ) : H (n + 1) = H n + 1 / (u n + 1) := by
    dsimp only [H, u]
    rw [show n + 1 + c = n + c + 1 by omega, harmonic_succ]
    simp only [Nat.cast_add, Nat.cast_one, one_div]
    ring
  have hws (n : ℕ) : w (n + 1) = w n + (H n + 1) := by
    dsimp only [w]
    rw [hus, hHs]
    field_simp [ne_of_gt (hu' n)] <;> ring
  have mass (n : ℕ) : t n * w n = C n := by
    dsimp only [t]
    field_simp [ne_of_gt (hw n)]
  have dec (n : ℕ) (hn : N ≤ n) : t (n + 1) ≤ t n := by
    apply (div_le_div_iff₀ (hw _) (hw _)).2
    obtain ⟨h₁, h₂⟩ := hN n hn
    have h₁' : (C (n + 1) : ℚ) * b (n + 1) ≤ (C n : ℚ) * (b n : ℚ) ^ 2 := by
      exact_mod_cast h₁
    have h₂' : w n * (b n : ℚ) ^ 2 ≤ w (n + 1) * (b (n + 1) : ℚ) := by
      simpa only [w, H, u, show n + 1 + c = n + c + 1 by omega] using h₂
    have hb' : 0 < (b (n + 1) : ℚ) := by
      exact_mod_cast (show 0 < b (n + 1) by have := hb2 (n + 1); omega)
    by_contra! h
    nlinarith only [mul_lt_mul_of_pos_right h hb',
      mul_le_mul_of_nonneg_right h₁' (hw n).le,
      mul_le_mul_of_nonneg_left h₂' (Nat.cast_nonneg (α := ℚ) (C n))]
  have anti (i j : ℕ) (hi : N ≤ i) (hij : i ≤ j) : t j ≤ t i := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact (dec j (hi.trans hj)).trans ih
  have gap (n : ℕ) : (t n - t (n + 1)) * w (n + 1) =
      (C n : ℚ) + x n - (C (n + 1) : ℚ) := by
    rw [sub_mul, mass, hws, mul_add, mass]
  have rise (n k : ℕ) (hn : N ≤ n) (hx : x n < (k : ℚ) + 1) :
      C (n + 1) ≤ C n + k := by
    have hn' := mul_nonneg (sub_nonneg.mpr (dec n hn)) (hw (n + 1)).le
    rw [gap] at hn'
    have hl : (C (n + 1) : ℚ) < (C n : ℚ) + k + 1 := by linarith
    have hl' : C (n + 1) < C n + k + 1 := by exact_mod_cast hl
    omega
  have dip : ∃ m, N ≤ m ∧ t m < 1 := by
    by_contra! hall
    let A := t N
    have hA : 0 ≤ A := htpos N
    obtain ⟨L, hL⟩ := exists_nat_gt (8 * A)
    let P := max N L
    have hPN : N ≤ P := le_max_left _ _
    have small (n : ℕ) (hn : P ≤ n) : A / (u n + 1) ≤ 1 / 8 := by
      apply (div_le_iff₀ (hu' n)).2
      have hLn : L ≤ n + c := (le_max_right N L).trans (hn.trans (by omega))
      have hh : (L : ℚ) ≤ u n := by
        dsimp only [u]
        exact_mod_cast hLn
      linarith only [hL, hh]
    have dx (n : ℕ) (hn : N ≤ n) : x (n + 1) ≤ x n + A / (u n + 1) := by
      have h₁ := mul_le_mul_of_nonneg_right (dec n hn)
        (show 0 ≤ H (n + 1) + 1 by linarith [hH (n + 1)])
      have h₂ := div_le_div_of_nonneg_right (anti N n le_rfl hn) (hu' n).le
      change t n / (u n + 1) ≤ A / (u n + 1) at h₂
      rw [hHs] at h₁
      dsimp only [x]
      rw [hHs]
      simp only [div_eq_mul_inv, one_mul] at h₁ h₂ ⊢
      linarith only [h₁, h₂]
    have lower (n : ℕ) (hn : N ≤ n) : H n + 1 ≤ x n := by
      simpa only [one_mul, x] using mul_le_mul_of_nonneg_right (hall n hn)
        (show 0 ≤ H n + 1 by linarith [hH n])
    apply hh_cross t x A P hA (fun n _ => htpos n)
    · intro z
      obtain ⟨j, hj⟩ := hh_large (z - β)
      let n := max P j
      have hn : P ≤ n := le_max_left _ _
      have hjn : j ≤ n := le_max_right _ _
      have hh := hh_mono (show j ≤ n + c by omega)
      have hh' : harmonic j + β ≤ H n := by
        change harmonic j + β ≤ harmonic (n + c) + β
        linarith only [hh]
      exact ⟨n, hn, by linarith [lower n (hPN.trans hn)]⟩
    · intro n hn
      linarith [dx n (hPN.trans hn), small n hn]
    · intro k n hn hx
      have hn' := hPN.trans hn
      apply hh_clip k (x n) (x (n + 1)) (t n - t (n + 1)) A
        (u n + 1) (H (n + 1)) (hu' n) hA (sub_nonneg.mpr (dec n hn'))
        (dx n hn') (small n hn) hx
      · have hh : 1 / (u n + 1) ≤ 1 := (div_le_iff₀ (hu' n)).2 (by linarith [hu n])
        rw [hHs]
        linarith [lower n hn']
      · have hr := rise n k hn' (by linarith)
        have hr' : (C (n + 1) : ℚ) ≤ (C n : ℚ) + k := by exact_mod_cast hr
        rw [← hus]
        change x n - k ≤ (t n - t (n + 1)) * w (n + 1)
        rw [gap]
        linarith
  obtain ⟨m, hm, htm⟩ := dip
  have br := hh_low C u H t x m hu hus mass (fun _ => rfl)
    (fun n hn => lt_of_le_of_lt (anti m n hm hn) htm)
    (fun n k hn => rise n k (hm.trans hn))
  obtain ⟨M, hM⟩ := bounded_of_bounded_rise
    (fun j => b (m + j)) (fun j => C (m + j)) (fun j => D (m + j)) (C m)
    (fun j => hb2 (m + j)) (fun j => hD (m + j)) (fun j => hC (m + j))
    (fun j => hCpos (m + j)) (fun j => br (m + j) (by omega))
  let T := m + 2 * M + 1
  have hdown (n : ℕ) (hn : T ≤ n) : C (n + 1) ≤ C n := by
    have hmn : m ≤ n := by dsimp [T] at hn; omega
    have hbnd := hM (n - m)
    change C (m + (n - m)) ≤ M at hbnd
    rw [show m + (n - m) = n by omega] at hbnd
    have hbnd' : (C n : ℚ) ≤ M := by exact_mod_cast hbnd
    have hbig : 2 * (M : ℚ) < u n := by
      dsimp only [u]
      exact_mod_cast (show 2 * M < n + c by dsimp [T] at hn; omega)
    have hmass := mass n
    change t n * (u n * H n) = (C n : ℚ) at hmass
    have hx : x n < 1 := by
      by_contra! hg
      have hg' := mul_le_mul_of_nonneg_right hg (show 0 ≤ u n by linarith [hu n])
      dsimp only [x] at hg'
      have hprod := mul_nonneg (mul_nonneg (htpos n) (show 0 ≤ u n by linarith [hu n]))
        (sub_nonneg.mpr (hH n))
      nlinarith only [hg', hprod, hmass, hbnd', hbig]
    simpa using rise n 0 (hm.trans hmn) (by simpa using hx)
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

/-- The unshifted case `β = 0` of `core_harmonic_shift`. -/
theorem core_harmonic (b : ℕ → ℕ) (hb2 : ∀ n, 2 ≤ b n) (hmono : StrictMono b)
    (hsum : Summable (fun n => (1 : ℚ) / (b n : ℚ)))
    (hlim : Tendsto (fun n => (b (n + 1) : ℝ) / (b n : ℝ) ^ 2) atTop (𝓝 1))
    (c : ℕ) (hc : 1 ≤ c)
    (hrate : ∀ᶠ n : ℕ in atTop,
      ((n + c : ℕ) : ℚ) * harmonic (n + c) * (b n : ℚ) ^ 2 ≤
        ((n + c + 1 : ℕ) : ℚ) * harmonic (n + c + 1) * (b (n + 1) : ℚ)) :
    ∀ᶠ n in atTop, b (n + 1) = b n ^ 2 - b n + 1 := by
  refine core_harmonic_shift b hb2 hmono hsum hlim c hc 0 ?_ ?_
  · have h := hh_mono hc
    rw [hh_one] at h
    linarith only [h]
  · simpa only [add_zero] using hrate

/-- Erdős problem 243 under the one-sided rate condition
`a n / a (n-1)^2 ≥ ((n-1) * H (n-1)) / (n * H n) = 1 - 1/n - (n-1)/(n^2 * H n)`,
where `H n` is the n-th harmonic number. -/
theorem erdos_243_of_harmonic_rate (a : ℕ → ℕ) (ha₀ : StrictMono a)
    (ha₁ : Tendsto (fun n ↦ (a n : ℝ) / a (n - 1) ^ 2) atTop (𝓝 1))
    (ha₂ : Summable ((1 : ℚ) / a ·))
    (ha₃ : ∀ᶠ n : ℕ in atTop,
      ((n - 1 : ℕ) : ℚ) * harmonic (n - 1) * (a (n - 1) : ℚ) ^ 2 ≤
        (n : ℚ) * harmonic n * (a n : ℚ)) :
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
    simpa only [Function.comp_def, b, Nat.cast_pow] using
      ha₁.comp (tendsto_add_atTop_nat 3)
  have hbrate : ∀ᶠ n : ℕ in atTop,
      ((n + 2 : ℕ) : ℚ) * harmonic (n + 2) * (b n : ℚ) ^ 2 ≤
        ((n + 2 + 1 : ℕ) : ℚ) * harmonic (n + 2 + 1) * (b (n + 1) : ℚ) := by
    filter_upwards [(tendsto_add_atTop_nat 3).eventually ha₃] with n hn
    exact hn
  obtain ⟨N, hN⟩ := eventually_atTop.1 (core_harmonic b hb hbmono hbs hblim 2 (by decide) hbrate)
  refine eventually_atTop.2 ⟨N + 3, ?_⟩
  intro m hm
  have h := hN (m - 3) (by omega)
  change a (m - 3 + 3) = a (m - 3 + 2) ^ 2 - a (m - 3 + 2) + 1 at h
  simpa only [show m - 3 + 3 = m by omega, show m - 3 + 2 = m - 1 by omega] using h

end S243
