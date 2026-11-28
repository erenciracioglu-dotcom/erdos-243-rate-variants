# Task: write the Lean 4 file `S243/State.lean`

Toolchain: Lean v4.27.0, Mathlib release v4.27.0, `autoImplicit false`. No `sorry`, no axioms.
You may add helper lemmas inside `namespace S243`. The theorem signature below is frozen: copy it verbatim.
Note that `hsum` is summability in ℚ (with its usual topology), i.e. the reciprocal sum is a rational number.

```lean
import Mathlib

open Filter
open scoped Topology

namespace S243

/-- Integer state attached to a sequence whose reciprocal sum is rational. -/
theorem exists_state (b : ℕ → ℕ) (hb2 : ∀ n, 2 ≤ b n) (hmono : StrictMono b)
    (hsum : Summable (fun n => (1 : ℚ) / (b n : ℚ)))
    (hlim : Tendsto (fun n => (b (n + 1) : ℝ) / (b n : ℝ) ^ 2) atTop (𝓝 1)) :
    ∃ C D : ℕ → ℕ,
      (∀ n, D (n + 1) = b n * D n) ∧
      (∀ n, C (n + 1) + D n = b n * C n) ∧
      (∀ n, 0 < C n) ∧
      (∀ᶠ n in atTop, C (n + 1) * b (n + 1) ≤ C n * b n ^ 2) := by
  sorry

end S243
```

## Proof
Notation: f n = 1 / (b n : ℚ), S = ∑' n, f n, hS : HasSum f S, s n = ∑ k in Finset.range n, f k, τ n = S - s n.
1. In ℚ: f n > 0; s (n+1) ≤ S by `sum_le_hasSum` (all terms are nonnegative); hence τ n ≥ f n > 0.
   Also s is monotone.
2. D n := S.den * ∏ k in Finset.range n, b k (a positive natural), so D (n+1) = b n * D n (`Finset.prod_range_succ`).
   Z : ℕ → ℤ with Z 0 = S.num and Z (n+1) = b n * Z n - D n. By induction (Z n : ℚ) = D n * τ n.
   Base: (S.den : ℚ) * S = S.num (`Rat.den_mul_eq_num` or `Rat.mul_den_eq_num`). Step: τ (n+1) = τ n - 1 / b n
   (`Finset.sum_range_succ`), b n ≠ 0, `field_simp`, `ring`. Hence (Z n : ℚ) > 0 and Z n > 0.
   Put C n := (Z n).toNat, so (C n : ℤ) = Z n (`Int.toNat_of_nonneg`). The recurrence
   C (n+1) + D n = b n * C n and positivity follow by casting to ℤ.
   So (C n : ℚ) = D n * τ n for all n.
3. Tail bound: if 2 * b k ≤ b (k+1) for all k ≥ m, then τ m ≤ 2 / b m.
   By induction on j: s (m + j) - s m ≤ 2 / b m - 2 / b (m + j) (the step uses 2 / b (m+j+1) ≤ 1 / b (m+j)).
   So s n ≤ s m + 2 / b m for every n (for n ≤ m by monotonicity of s), and then S ≤ s m + 2 / b m by
   `le_of_tendsto'` applied to `hS.tendsto_sum_nat`.
4. Eventually facts. From hlim and `Filter.Tendsto.eventually_gt_const` (or `(tendsto_order.1 hlim).1`):
   eventually 1/2 < b (n+1) / b n ^ 2, which gives b n ^ 2 ≤ 2 * b (n+1) as naturals (cast, `div_lt_iff`-style
   lemmas; b n > 0). Since n ≤ b n (`hmono.le_apply`, also known as `StrictMono.id_le`), 4 ≤ b n for n ≥ 4, and then
   2 * b n ≤ b (n+1) because 4 * b n ≤ b n ^ 2. Use `eventually_atTop` to obtain N with, for all n ≥ N:
   4 ≤ b n, b n ^ 2 ≤ 2 * b (n+1), 2 * b n ≤ b (n+1).
5. For n ≥ N: C (n+2) ≤ b n * C (n+1). Work in ℚ:
   C (n+2) = D (n+2) * τ (n+2) ≤ D (n+2) * (2 / b (n+2))   (step 3 with m = n+2),
   b n * C (n+1) = b n * D (n+1) * τ (n+1) ≥ b n * D (n+1) * (1 / b (n+1))   (step 1),
   D (n+2) = b (n+1) * D (n+1), and 2 * b (n+1) ^ 2 ≤ 4 * b (n+2) ≤ b n * b (n+2).
6. Identity from the recurrences (pure algebra in ℕ or ℤ):
   C (n+2) + b n ^ 2 * C n = (b (n+1) + b n) * C (n+1).
   Together with step 5: C (n+1) * b (n+1) ≤ C n * b n ^ 2 for all n ≥ N, which is the last conjunct.
