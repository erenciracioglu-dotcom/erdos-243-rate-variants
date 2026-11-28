# Task: write the Lean 4 file `S243/Harmonic.lean`

Toolchain: Lean v4.27.0, Mathlib release v4.27.0, `autoImplicit false`. No `sorry`, no axioms, no local notation/macros.
You may add helper lemmas and definitions inside `namespace S243`. The two theorem signatures below are frozen: copy
them verbatim (they have been type-checked as written).

```lean
import Mathlib
import S243.Main

open Filter
open scoped Topology

namespace S243

theorem core_harmonic (b : ℕ → ℕ) (hb2 : ∀ n, 2 ≤ b n) (hmono : StrictMono b)
    (hsum : Summable (fun n => (1 : ℚ) / (b n : ℚ)))
    (hlim : Tendsto (fun n => (b (n + 1) : ℝ) / (b n : ℝ) ^ 2) atTop (𝓝 1))
    (c : ℕ) (hc : 1 ≤ c)
    (hrate : ∀ᶠ n : ℕ in atTop,
      ((n + c : ℕ) : ℚ) * harmonic (n + c) * (b n : ℚ) ^ 2 ≤
        ((n + c + 1 : ℕ) : ℚ) * harmonic (n + c + 1) * (b (n + 1) : ℚ)) :
    ∀ᶠ n in atTop, b (n + 1) = b n ^ 2 - b n + 1 := by
  sorry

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
  sorry

end S243
```

Imported and usable: `S243.exists_state`, `S243.bounded_of_bounded_rise` (signatures as used in the reference file
appended at the end) and everything public in `S243.Main`. Private lemmas of the reference file are NOT accessible:
re-prove what you need. Mathlib: `harmonic : ℕ → ℚ`, `harmonic_succ : harmonic (n + 1) = harmonic n + 1 / (↑n + 1)`,
`harmonic_pos`. Harmonic numbers are unbounded: derive it from `Real.tendsto_sum_range_one_div_nat_succ_atTop`,
or prove directly `harmonic (2 * n) ≥ harmonic n + 1/2` and iterate.

## Notation (all in ℚ)
For n : ℕ put μ = n + c (so μ ≥ 1), H μ = harmonic μ (H μ ≥ 1, H monotone),
w n = μ * H μ > 0,   d n = w (n+1) - w n = H μ + 1   (because (μ+1) * H (μ+1) = (μ+1) * H μ + 1),
θ n = C n / w n,   x n = θ n * d n.   Note d (n+1) = d n + 1/(μ+1).

## Proof of `core_harmonic`
Step 0. Obtain C, D, hD, hC, hCpos, hU from `exists_state`. Take N such that hU and hrate hold for n ≥ N.
 (F0) for n ≥ N: C (n+1) * w n ≤ C n * w (n+1).  [cast hU to ℚ, multiply by w n, use hrate, cancel b (n+1) > 0]
 (F1) for n ≥ N: θ (n+1) ≤ θ n.
 (F2) for n ≥ N: (C (n+1) : ℚ) - C n ≤ x n.   [C (n+1) * w n ≤ C n * (w n + d n)]
 (F3) for n ≥ N and k : ℕ with x n < k + 1: C (n+1) ≤ C n + k (naturals), and θ n - θ (n+1) ≥ (x n - k) / w (n+1).
      [θ (n+1) * w (n+1) = C (n+1) ≤ C n + k = θ n * w (n+1) - (x n - k)]
Step 1 (lemma T). If C (n+1) ≤ C n for all n ≥ T₀, the conclusion holds: a non-increasing sequence of naturals is
 eventually constant, and C (n+1) = C n, C (n+2) = C n with hC n, hC (n+1), hD n give
 (b (n+1) + b n) * C n = (b n ^ 2 + 1) * C n, hence b (n+1) = b n ^ 2 - b n + 1. (Same as the end of `core`.)
Step 2 (lemma BR). If for some m ≥ N and K : ℕ, C (n+1) ≤ C n + K for all n ≥ m, the conclusion holds.
 `bounded_of_bounded_rise` on the sequences shifted by m gives M with C n ≤ M for n ≥ m. For n ≥ max m N with
 μ > 2 * M: by (F2), C (n+1) - C n ≤ x n = C n * (H μ + 1) / (μ * H μ) ≤ M * 2 / μ < 1, so C (n+1) ≤ C n. Apply T.
Step 3 (claim A). If m ≥ N, K : ℕ, (K : ℚ) < H (m + c) and C m ≤ K * (m + c), then for all n ≥ m:
 C n ≤ K * (n + c) and C (n+1) ≤ C n + K; hence BR applies.
 Induction: if C n ≤ K * μ then x n ≤ K * (H μ + 1) / H μ = K + K / H μ < K + 1 because K < H (m+c) ≤ H μ;
 by (F3) with k = K, C (n+1) ≤ C n + K ≤ K * (μ + 1).
Step 4. If θ n₀ < 1 for some n₀ ≥ N, claim A applies. Let η = 1 - θ n₀ > 0. Pick m ≥ n₀ with H (m+c) > 1/η + 1.
 Let K = ⌈H (m+c)⌉₊ - 1, so K < H (m+c) ≤ K + 1. Then C m = θ m * w m ≤ (1 - η) * (m+c) * H (m+c)
 ≤ (H (m+c) - 1) * (m+c) ≤ K * (m+c), using η * H (m+c) ≥ 1.
Step 5. Otherwise 1 ≤ θ n for all n ≥ N; derive False. Let Θ = θ N, so 1 ≤ θ n ≤ Θ for n ≥ N.
 (G1) x n ≥ d n = H μ + 1; in particular x is unbounded.
 (G2) x (n+1) ≤ x n + Θ / (μ + 1).   [θ (n+1) * d (n+1) ≤ θ n * (d n + 1/(μ+1))]
 Choose N₁ ≥ N with Θ / (n + c + 1) ≤ 1/8 for all n ≥ N₁.
 Level lemma. Fix K : ℕ and put p n = min (max (x n - (K + 1/4)) 0) (1/2). For n ≥ N₁ with x n < K + 3/4:
      p (n+1) - p n ≤ 8 * Θ * (K + 1) * (θ n - θ (n+1)).
   Case x n < K + 1/8: x (n+1) < K + 1/4 by (G2), so p (n+1) = 0 ≤ p n, and the right side is ≥ 0 by (F1).
   Case K + 1/8 ≤ x n: (F3) with k = K gives θ n - θ (n+1) ≥ (1/8) / w (n+1); moreover
   w (n+1) = (μ+1) * H (μ+1) ≤ (μ+1) * (K+1) since H (μ+1) ≤ H μ + 1 = d n ≤ x n < K + 1; and
   p (n+1) - p n ≤ max (x (n+1) - x n) 0 ≤ Θ / (μ+1) (the clamp is monotone and 1-Lipschitz).
 Telescoping: if N₁ ≤ n₀ ≤ n₁, x n < K + 3/4 for n₀ ≤ n < n₁, x n₀ ≤ K + 1/4 and K + 3/4 ≤ x n₁, then
      θ n₁ ≤ θ n₀ - 1 / (16 * Θ * (K + 1)).      (p n₀ = 0, p n₁ = 1/2)
 Levels. Fix k₀ : ℕ with x N₁ + 1 ≤ k₀. Claim S(K), for K ≥ k₀: for every n ≥ N₁ with K + 3/4 ≤ x n,
      θ n ≤ Θ - (1 / (16 * Θ)) * ∑ k ∈ Finset.Ioc k₀ K, 1 / ((k : ℚ) + 1).
   S(k₀): the sum is empty and θ n ≤ Θ. Step to K > k₀: given such n, let n₁ be the least index ≥ N₁ with
   K + 3/4 ≤ x n₁ and n₀ the least index ≥ N₁ with (K - 1) + 3/4 ≤ x n₀ (`Nat.find`). Then n₀ ≤ n₁ ≤ n, and
   n₀ > N₁ because x N₁ ≤ k₀ - 1 < K - 1/4; so x (n₀ - 1) < K - 1/4 and x n₀ < K - 1/8 ≤ K + 1/4 by (G2).
   S(K-1) bounds θ n₀; the telescoped level lemma on [n₀, n₁] gives θ n₁ ≤ θ n₀ - 1/(16 Θ (K+1)); θ n ≤ θ n₁ by (F1).
 Contradiction: ∑ k ∈ Ioc k₀ K, 1/(k+1) = H (K+1) - H (k₀+1) is unbounded in K, so some K has
   Θ - (1/(16 Θ)) * ∑ < 1; x is unbounded, so some n ≥ N₁ has K + 3/4 ≤ x n; S(K) gives θ n < 1, but θ n ≥ 1.

## Proof of `erdos_243_of_harmonic_rate`
As for `erdos_243_of_rate` in the reference file: b n := a (n + 2), c = 2. Evaluating ha₃ at n + 3
(`(tendsto_add_atTop_nat 3).eventually ha₃`, and n + 3 - 1 = n + 2) gives exactly hrate for b with c = 2.

## Advice
Keep everything in ℚ. Do not write one giant proof: state (F0)-(F3), T, BR, A, (G1), (G2), the level lemma, its
telescoped form and S(K) as separate lemmas with explicit hypotheses about arbitrary sequences where possible
(e.g. the level lemma only needs sequences θ x : ℕ → ℚ with the listed inequalities). Use `Nat.find` for least
indices and `Nat.le_induction` / `Nat.rec` for inductions. Useful: `div_le_iff₀`, `le_div_iff₀`, `div_le_div_iff_of_pos`,
`mul_le_mul_of_nonneg_left`, `nlinarith`, `positivity`, `push_cast`, `field_simp`, `min_le_iff`, `le_max_iff`.

## Reference file `S243/Main.lean` (compiles; shows how `exists_state` and `bounded_of_bounded_rise` are used)
