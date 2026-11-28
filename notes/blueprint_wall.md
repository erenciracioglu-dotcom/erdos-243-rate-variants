# Task: write the Lean 4 file `S243/Wall.lean`

Toolchain: Lean v4.27.0, Mathlib release v4.27.0, `autoImplicit false`. No `sorry`, no axioms.
You may add helper lemmas inside `namespace S243`. The two theorem signatures below are frozen: copy them verbatim.

```lean
import Mathlib

namespace S243

/-- Wall lemma, reduced form. -/
theorem wall (a C D : ℕ → ℕ) (B : ℕ)
    (ha : ∀ n, 2 ≤ a n)
    (hD : ∀ n, D (n + 1) = a n * D n)
    (hC : ∀ n, C (n + 1) + D n = a n * C n)
    (hcop : ∀ n, Nat.Coprime (C n) (D n))
    (hrise : ∀ n, C (n + 1) ≤ C n + B) :
    ∃ M, ∀ n, C n ≤ M := by
  sorry

/-- Bounded rise implies bounded, without the coprimality assumption. -/
theorem bounded_of_bounded_rise (a C D : ℕ → ℕ) (B : ℕ)
    (ha : ∀ n, 2 ≤ a n)
    (hD : ∀ n, D (n + 1) = a n * D n)
    (hC : ∀ n, C (n + 1) + D n = a n * C n)
    (hCpos : ∀ n, 0 < C n)
    (hrise : ∀ n, C (n + 1) ≤ C n + B) :
    ∃ M, ∀ n, C n ≤ M := by
  sorry

end S243
```

## Proof of `wall`
1. `Nat.Coprime (a n) (D n)` for every n. Let g = gcd (a n) (D n). g divides a n * C n = C (n+1) + D n and
   divides D n, hence divides C (n+1). g divides a n * D n = D (n+1). So g divides gcd (C (n+1)) (D (n+1)) = 1.
2. `D n ∣ D m` for n ≤ m (induction), and `a n ∣ D (n+1)`.
3. p n := (a n).minFac is prime (a n ≠ 1) and divides a n. For i < j: p i ∣ a i ∣ D (i+1) ∣ D j and p j ∣ a j,
   so p i ≠ p j by step 1. Hence p i and p j are coprime whenever i ≠ j.
4. For every L there is Y ≥ L such that p l ∣ Y + l + 1 for all l < B. Suggested: induction on B, keeping the
   invariant for the product P = ∏ l in range B, p l (coprime to p B); combine with `Nat.chineseRemainder`
   for the two coprime moduli P and p B (or use `Nat.chineseRemainderOfFinset`). To avoid subtraction, ask for
   Y ≡ (p l - 1) * (l + 1) [MOD p l], which gives p l ∣ Y + (l + 1). Adding a multiple of the product of the
   moduli keeps the congruences and makes Y ≥ L.
5. Take Y from step 4 with L = C B. For l < B and n ≥ B: p l ∣ a l ∣ D (l+1) ∣ D n.
6. By induction C n ≤ Y for all n ≥ B. Step: if C n ≤ Y and Y < C (n+1), then C (n+1) ≤ Y + B, so
   C (n+1) = Y + l + 1 with l < B; then p l divides both C (n+1) and D (n+1), contradicting `hcop (n+1)`
   (a prime cannot divide two coprime numbers: `Nat.Coprime.eq_one_of_dvd` or `Nat.Prime.not_coprime_iff_dvd`).
7. M := Y + ∑ k in Finset.range B, C k works (`Finset.single_le_sum` for n < B).
The case B = 0 is covered by the same argument (no primes are needed).

## Proof of `bounded_of_bounded_rise`
Let G n := Nat.gcd (C n) (D n); G n > 0 because C n > 0.
* G n ∣ G (n+1): G n divides C n and D n, hence a n * C n = C (n+1) + D n and so C (n+1); it divides
  D (n+1) = a n * D n. So G n ∣ G m and G n ≤ G m for n ≤ m.
* If C n < C (n+1) then G n ∣ C (n+1) - C n, and 0 < C (n+1) - C n ≤ B, so G n ≤ B.
Case 1: B < G n₁ for some n₁. Then for n ≥ n₁ there is no rise (it would give G n ≤ B < G n₁ ≤ G n), so
  C (n+1) ≤ C n and C n ≤ C n₁ for all n ≥ n₁. Bound: C n₁ + ∑ k in range n₁, C k.
Case 2: G n ≤ B for all n. The set `Set.range G` is nonempty and bounded above, so its `sSup` is attained
  (`Nat.sSup_mem`) at some n₀, and G n = G n₀ for all n ≥ n₀ (monotone and ≤ sup). Put g := G n₀ > 0.
  Apply `wall` to a' n := a (n + n₀), C' n := C (n + n₀) / g, D' n := D (n + n₀) / g with the same B:
  g = gcd (C (n+n₀)) (D (n+n₀)) divides both, so the recurrences survive division
  (`Nat.mul_div_assoc`, `Nat.add_div_of_dvd_right` or work with C m = g * C' m, D m = g * D' m and cancel g),
  coprimality is `Nat.coprime_div_gcd_div_gcd`, and C' (n+1) ≤ C' n + B follows from
  g * C' (n+1) ≤ g * C' n + B ≤ g * (C' n + B). This bounds C (n + n₀) ≤ g * M'; add ∑ k in range n₀, C k.
