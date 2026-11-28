module

public import Mathlib

public section

set_option autoImplicit false

namespace S243

private theorem cover_tail (C : ℕ → ℕ) (N T : ℕ)
    (ht : ∀ n, N ≤ n → C n ≤ T) : ∃ M, ∀ n, C n ≤ M := by
  induction N generalizing T with
  | zero => exact ⟨T, fun n => ht n (Nat.zero_le n)⟩
  | succ k ih =>
    apply ih (max (C k) T)
    intro n hn
    by_cases he : n = k
    · subst n
      exact le_max_left _ _
    · exact (ht n (by omega)).trans (le_max_right _ _)

private theorem dvd_later (u : ℕ → ℕ) (hs : ∀ n, u n ∣ u (n + 1))
    {n m : ℕ} (hnm : n ≤ m) : u n ∣ u m := by
  induction m, hnm using Nat.le_induction with
  | base => exact dvd_rfl
  | succ k _ ih => exact dvd_trans ih (hs k)

private theorem dvd_summand {q y d m : ℕ} (h : y + d = m)
    (hd : q ∣ d) (hm : q ∣ m) : q ∣ y := by
  have hs : q ∣ y + d := by rw [h]; exact hm
  simpa using Nat.dvd_sub hs hd

private theorem common_one {q u v : ℕ} (h : Nat.Coprime u v)
    (hu : q ∣ u) (hv : q ∣ v) : q = 1 := by
  have hh := Nat.dvd_gcd hu hv
  change Nat.gcd u v = 1 at h
  rw [h] at hh
  exact Nat.dvd_one.mp hh

private theorem transfer_dvd {q x y t : ℕ} (h : x ≡ y [MOD q])
    (hd : q ∣ y + t) : q ∣ x + t := by
  have ht : t ≡ t [MOD q] := by rfl
  exact Nat.modEq_zero_iff_dvd.mp
    ((h.add ht).trans (Nat.modEq_zero_iff_dvd.mpr hd))

-- Extend the block modulo D k and a k directly; prime factors are not needed.
private theorem wall_block (a D : ℕ → ℕ) (ha : ∀ n, 2 ≤ a n)
    (hD : ∀ n, D (n + 1) = a n * D n)
    (hrel : ∀ n, Nat.Coprime (D n) (a n)) (L k : ℕ) :
    ∃ x : ℕ, ∀ i : ℕ, i < k →
      ∃ q : ℕ, 1 < q ∧ q ∣ D k ∧ q ∣ x + (L + i + 1) := by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    intro i hi
    omega
  | succ k ih =>
    obtain ⟨x, hx⟩ := ih
    let t := L + k + 1
    let r := (a k - 1) * t
    obtain ⟨z, hzD, hza⟩ := Nat.chineseRemainder (hrel k) x r
    refine ⟨z, ?_⟩
    intro i hi
    by_cases hik : i < k
    · obtain ⟨q, hq, hqD, hqx⟩ := hx i hik
      have hzq : z ≡ x [MOD q] := Nat.ModEq.of_dvd hqD hzD
      refine ⟨q, hq, ?_, transfer_dvd hzq hqx⟩
      rw [hD k]
      exact dvd_mul_of_dvd_right hqD _
    · have he : i = k := by omega
      subst i
      have hsub : a k - 1 + 1 = a k := by have := ha k; omega
      have hrt : a k ∣ r + t := by
        refine ⟨t, ?_⟩
        calc
          r + t = (a k - 1 + 1) * t := by dsimp only [r]; ring
          _ = a k * t := by rw [hsub]
      refine ⟨a k, ha k, ?_, transfer_dvd hza hrt⟩
      rw [hD k]
      exact ⟨D k, rfl⟩

/-- Wall lemma, reduced form. -/
theorem wall (a C D : ℕ → ℕ) (B : ℕ)
    (ha : ∀ n, 2 ≤ a n)
    (hD : ∀ n, D (n + 1) = a n * D n)
    (hC : ∀ n, C (n + 1) + D n = a n * C n)
    (hcop : ∀ n, Nat.Coprime (C n) (D n))
    (hrise : ∀ n, C (n + 1) ≤ C n + B) :
    ∃ M, ∀ n, C n ≤ M := by
  have hlink (n : ℕ) : D n ∣ D (n + 1) := by
    rw [hD n]
    exact ⟨a n, Nat.mul_comm _ _⟩
  have hrel (n : ℕ) : Nat.Coprime (D n) (a n) := by
    let q := Nat.gcd (D n) (a n)
    have hd : q ∣ D n := Nat.gcd_dvd_left _ _
    have hqa : q ∣ a n := Nat.gcd_dvd_right _ _
    have hc := dvd_summand (hC n) hd (dvd_mul_of_dvd_left hqa (C n))
    exact common_one (hcop (n + 1)) hc (dvd_trans hd (hlink n))
  obtain ⟨x, hx⟩ := wall_block a D ha hD hrel (C B) B
  let Y := x + C B
  apply cover_tail C B Y
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => dsimp only [Y]; omega
  | succ n hn ih =>
    by_contra! hover
    let i := C (n + 1) - Y - 1
    have hr := hrise n
    have hi : i < B := by dsimp only [i]; omega
    obtain ⟨q, hq, hqd, hqx⟩ := hx i hi
    have he : C (n + 1) = Y + i + 1 := by dsimp only [i]; omega
    have hqc : q ∣ C (n + 1) := by
      rw [he]
      simpa only [Y, Nat.add_assoc] using hqx
    have hd := dvd_trans hqd (dvd_later D hlink (show B ≤ n + 1 by omega))
    have := common_one (hcop (n + 1)) hqc hd
    omega

private theorem bounded_attains (G : ℕ → ℕ) (b : ℕ) (h : ∀ n, G n ≤ b) :
    ∃ k, ∀ n, G n ≤ G k := by
  classical
  induction b with
  | zero => exact ⟨0, fun n => (h n).trans (Nat.zero_le _)⟩
  | succ b ih =>
    by_cases hex : ∃ k, G k = b + 1
    · obtain ⟨k, hk⟩ := hex
      exact ⟨k, fun n => (h n).trans (le_of_eq hk.symm)⟩
    · apply ih
      intro n
      have hh := h n
      have hne : G n ≠ b + 1 := fun he => hex ⟨n, he⟩
      omega

/-- Bounded rise implies bounded, without the coprimality assumption. -/
theorem bounded_of_bounded_rise (a C D : ℕ → ℕ) (B : ℕ)
    (ha : ∀ n, 2 ≤ a n)
    (hD : ∀ n, D (n + 1) = a n * D n)
    (hC : ∀ n, C (n + 1) + D n = a n * C n)
    (hCpos : ∀ n, 0 < C n)
    (hrise : ∀ n, C (n + 1) ≤ C n + B) :
    ∃ M, ∀ n, C n ≤ M := by
  classical
  let G (n : ℕ) := Nat.gcd (C n) (D n)
  have hgc (n : ℕ) : G n ∣ C n := Nat.gcd_dvd_left _ _
  have hgd (n : ℕ) : G n ∣ D n := Nat.gcd_dvd_right _ _
  have hgp (n : ℕ) : 0 < G n := by
    change 0 < Nat.gcd (C n) (D n)
    exact Nat.gcd_pos_of_pos_left _ (hCpos n)
  have hnext (n : ℕ) : G n ∣ C (n + 1) :=
    dvd_summand (hC n) (hgd n) (dvd_mul_of_dvd_right (hgc n) (a n))
  have hlink (n : ℕ) : G n ∣ G (n + 1) := by
    apply Nat.dvd_gcd (hnext n)
    rw [hD n]
    exact dvd_mul_of_dvd_right (hgd n) _
  have hmono : Monotone G := by
    intro n m hnm
    exact Nat.le_of_dvd (hgp m) (dvd_later G hlink hnm)
  by_cases hlarge : ∃ k, B < G k
  · obtain ⟨k, hk⟩ := hlarge
    have hdown (n : ℕ) (hn : k ≤ n) : C (n + 1) ≤ C n := by
      by_contra! hup
      have hd := Nat.dvd_sub (hnext n) (hgc n)
      have hh := Nat.le_of_dvd (show 0 < C (n + 1) - C n by omega) hd
      have hm := hmono hn
      have hr := hrise n
      omega
    apply cover_tail C k (C k)
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact (hdown n hn).trans ih
  · have hsmall (n : ℕ) : G n ≤ B := le_of_not_gt (fun h => hlarge ⟨n, h⟩)
    obtain ⟨k, hk⟩ := bounded_attains G B hsmall
    let g := G k
    have hg : 0 < g := hgp k
    have hs (n : ℕ) : G (k + n) = g :=
      le_antisymm (hk _) (hmono (show k ≤ k + n by omega))
    let A (n : ℕ) := a (k + n)
    let X (n : ℕ) := C (k + n) / g
    let Z (n : ℕ) := D (k + n) / g
    have hX (n : ℕ) : g * X n = C (k + n) := by
      have hd : g ∣ C (k + n) := by rw [← hs n]; exact hgc _
      rw [Nat.mul_comm]
      exact Nat.div_mul_cancel hd
    have hZ (n : ℕ) : g * Z n = D (k + n) := by
      have hd : g ∣ D (k + n) := by rw [← hs n]; exact hgd _
      rw [Nat.mul_comm]
      exact Nat.div_mul_cancel hd
    have hDZ (n : ℕ) : Z (n + 1) = A n * Z n := by
      apply Nat.eq_of_mul_eq_mul_left hg
      calc
        g * Z (n + 1) = D (k + n + 1) := hZ _
        _ = A n * D (k + n) := hD _
        _ = g * (A n * Z n) := by rw [← hZ n]; ac_rfl
    have hCX (n : ℕ) : X (n + 1) + Z n = A n * X n := by
      apply Nat.eq_of_mul_eq_mul_left hg
      calc
        g * (X (n + 1) + Z n) = C (k + n + 1) + D (k + n) := by
          simp only [Nat.mul_add, hX, hZ, Nat.add_assoc]
        _ = A n * C (k + n) := hC _
        _ = g * (A n * X n) := by rw [← hX n]; ac_rfl
    have hXZ (n : ℕ) : Nat.Coprime (X n) (Z n) := by
      change Nat.gcd (X n) (Z n) = 1
      apply Nat.eq_of_mul_eq_mul_left hg
      calc
        g * Nat.gcd (X n) (Z n) = Nat.gcd (g * X n) (g * Z n) := by
          rw [Nat.gcd_mul_left] <;> ac_rfl
        _ = g * 1 := by
          rw [hX n, hZ n, Nat.mul_one]
          exact hs n
    have hRX (n : ℕ) : X (n + 1) ≤ X n + B := by
      have hB : 1 * B ≤ g * B := Nat.mul_le_mul_right B hg
      have hh : g * X (n + 1) ≤ g * (X n + B) := calc
        g * X (n + 1) = C (k + n + 1) := hX _
        _ ≤ C (k + n) + B := hrise _
        _ ≤ g * (X n + B) := by rw [Nat.mul_add, hX n]; omega
      by_contra! hlt
      exact (not_lt_of_ge hh) (Nat.mul_lt_mul_of_pos_left hlt hg)
    obtain ⟨T, hT⟩ := wall A X Z B (fun n => ha (k + n)) hDZ hCX hXZ hRX
    apply cover_tail C k (g * T)
    intro n hn
    calc
      C n = C (k + (n - k)) := congrArg C (by omega)
      _ = g * X (n - k) := (hX _).symm
      _ ≤ g * T := Nat.mul_le_mul_left g (hT _)

end S243

-- Manual rewrite check: in hCX, Nat.mul_add followed by hX and hZ
-- leaves identical sides after Nat.add_assoc normalizes the index of C.
