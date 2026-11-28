# Task: write the Lean 4 file `S243/Main.lean`

Toolchain: Lean v4.27.0, Mathlib release v4.27.0, `autoImplicit false`. No `sorry`, no axioms.
You may add helper lemmas inside `namespace S243`. The two theorem signatures below are frozen: copy them verbatim.

The file imports two modules that already compile. They provide exactly these theorems (do not restate them):

```lean
theorem S243.bounded_of_bounded_rise (a C D : ℕ → ℕ) (B : ℕ)
    (ha : ∀ n, 2 ≤ a n)
    (hD : ∀ n, D (n + 1) = a n * D n)
    (hC : ∀ n, C (n + 1) + D n = a n * C n)
    (hCpos : ∀ n, 0 < C n)
    (hrise : ∀ n, C (n + 1) ≤ C n + B) :
    ∃ M, ∀ n, C n ≤ M

theorem S243.exists_state (b : ℕ → ℕ) (hb2 : ∀ n, 2 ≤ b n) (hmono : StrictMono b)
    (hsum : Summable (fun n => (1 : ℚ) / (b n : ℚ)))
    (hlim : Tendsto (fun n => (b (n + 1) : ℝ) / (b n : ℝ) ^ 2) atTop (𝓝 1)) :
    ∃ C D : ℕ → ℕ,
      (∀ n, D (n + 1) = b n * D n) ∧
      (∀ n, C (n + 1) + D n = b n * C n) ∧
      (∀ n, 0 < C n) ∧
      (∀ᶠ n in atTop, C (n + 1) * b (n + 1) ≤ C n * b n ^ 2)
```

File to write:

```lean
import Mathlib
import S243.Wall
import S243.State

open Filter
open scoped Topology

namespace S243

theorem core (b : ℕ → ℕ) (hb2 : ∀ n, 2 ≤ b n) (hmono : StrictMono b)
    (hsum : Summable (fun n => (1 : ℚ) / (b n : ℚ)))
    (hlim : Tendsto (fun n => (b (n + 1) : ℝ) / (b n : ℝ) ^ 2) atTop (𝓝 1))
    (c : ℕ) (hrate : ∀ᶠ n in atTop, (n + c) * b n ^ 2 ≤ (n + c + 1) * b (n + 1)) :
    ∀ᶠ n in atTop, b (n + 1) = b n ^ 2 - b n + 1 := by
  sorry

/-- Erdős problem 243 under the one-sided rate condition `a n ≥ (1 - 1/n) * a (n-1)^2`. -/
theorem erdos_243_of_rate (a : ℕ → ℕ) (ha₀ : StrictMono a)
    (ha₁ : Tendsto (fun n ↦ (a n : ℝ) / a (n - 1) ^ 2) atTop (𝓝 1))
    (ha₂ : Summable ((1 : ℚ) / a ·))
    (ha₃ : ∀ᶠ n in atTop, (1 - 1 / (n : ℝ)) * (a (n - 1) : ℝ) ^ 2 ≤ a n) :
    ∀ᶠ n in atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  sorry

end S243
```

## Proof of `core`
Obtain C, D, hD, hC, hCpos, hU from `exists_state b hb2 hmono hsum hlim`.
(L) For all n: b n ^ 2 * C n < (b (n+1) + b n) * C (n+1). Indeed the recurrences hC n, hC (n+1), hD n give the
identity C (n+2) + b n ^ 2 * C n = (b (n+1) + b n) * C (n+1) (zify, then `nlinarith` or `linear_combination`),
and C (n+2) > 0.
Step 1 (bounded rise). Take N ≥ 1 such that hU and hrate hold for all n ≥ N (`eventually_atTop`). For n ≥ N:
  C (n+1) * (n + c) ≤ C n * (n + c + 1)  (multiply hU by n + c, use hrate, cancel b (n+1) > 0).
  With K := C N: C n ≤ K * (n + c) for all n ≥ N (induction; cancel n + c > 0), hence C (n+1) ≤ C n + K for n ≥ N.
Step 2. Apply `bounded_of_bounded_rise` to n ↦ b (n+N), n ↦ C (n+N), n ↦ D (n+N) with B = K (the index
  n + 1 + N must be rewritten as (n + N) + 1). Get M' with C (n+N) ≤ M' for all n; then C n ≤ M for all n with
  M := M' + ∑ k in Finset.range N, C k. Note M ≥ 1 because C 0 > 0 (or replace M by M + 1).
Step 3 (C is eventually constant). From hlim, eventually (statements about naturals):
  (i)  M * b n ^ 2 < (M + 1) * b (n+1)            [the ratio is eventually > M / (M+1)]
  (ii) (b (n+1) + b n) * M < b n ^ 2 * (M + 1)    [the ratio is eventually < 1 + 1/(2M), and b n > 2M
                                                   eventually because n ≤ b n]
  For n ≥ N with (i), (ii) and hU: from hU and (i), C (n+1) * M < C n * (M+1) ≤ C n * M + M, so C (n+1) ≤ C n.
  From (L) and (ii), C n * M < C (n+1) * (M+1) ≤ C (n+1) * M + M, so C n ≤ C (n+1). Hence C (n+1) = C n eventually.
Step 4. If C (n+1) = C n and C (n+2) = C (n+1), then hC n, hC (n+1), hD n give
  (b (n+1) + b n) * C n = (b n ^ 2 + 1) * C n, so b (n+1) + b n = b n ^ 2 + 1, i.e. b (n+1) = b n ^ 2 - b n + 1
  (natural subtraction is harmless since b n ≤ b n ^ 2).

## Proof of `erdos_243_of_rate`
Apply `core` to b := fun n => a (n + 2) with c = 2.
* 2 ≤ b n: n ≤ a n for strictly monotone a : ℕ → ℕ (`StrictMono.le_apply`, older name `StrictMono.id_le`).
* StrictMono b: from ha₀.
* Summable: `(summable_nat_add_iff 2).2 ha₂` (the summand is `fun n => (1 : ℚ) / (a (n + 2) : ℚ)`).
* Limit: for every n, (b (n+1) : ℝ) / (b n : ℝ) ^ 2 is the value of `fun m => (a m : ℝ) / a (m - 1) ^ 2` at
  m = n + 3, since n + 3 - 1 = n + 2. Compose ha₁ with `tendsto_add_atTop_nat 3`.
* Rate: `(tendsto_add_atTop_nat 3).eventually ha₃` gives, eventually in n,
  (1 - 1 / ((n + 3 : ℕ) : ℝ)) * (a (n + 2) : ℝ) ^ 2 ≤ a (n + 3). Multiply by (n + 3 : ℝ) > 0 to get
  ((n : ℝ) + 2) * (a (n+2) : ℝ) ^ 2 ≤ ((n : ℝ) + 3) * a (n + 3), then `exact_mod_cast` to
  (n + 2) * b n ^ 2 ≤ (n + 2 + 1) * b (n + 1).
* Conclusion: from `∀ᶠ n, b (n+1) = b n ^ 2 - b n + 1` get N; for m ≥ N + 3 write m = n + 3 with n ≥ N.
