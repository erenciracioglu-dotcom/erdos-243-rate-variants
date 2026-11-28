# Erdős Problem 243: a Lean-verified one-sided rate criterion, up to `(1 + 1/log n)/n`

**Status: a partial result. This does not settle Erdős Problem 243.**
First published 28 November 2026 and revised the same day: the log-rate theorem was added and the prior work of
Will Cook, which we had missed, is now credited (see "Relation to earlier work"). License: Apache-2.0.

**Registry record:** [PALOMAR-2026-11-28-000101](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000101)
(version 1, commit `9b5c43b`). The registry rebuilt the project in a sandbox and checked `Solution.lean` against
`Challenge.lean` with Comparator and the Lean, NanoDa and con-ron kernels. Its automated editorial review found no
blocking problem. This is a machine check and an automated filter, not peer review.

## The problem
Let `a 0 < a 1 < ...` be positive integers with `a n / a (n-1)^2 → 1` and `∑ 1 / a n` rational.
Erdős and Graham (1980), following Erdős–Straus (1964), asked whether `a n = a (n-1)^2 - a (n-1) + 1` must hold
for all large `n` (a "Sylvester tail"). See <https://www.erdosproblems.com/243>.

## Main theorem (Lean 4, no `sorry`, standard axioms only)
Write `γ n = a n ^ 2 / a (n + 1) - 1`. A Sylvester tail has `γ n ≈ 1 / a n`, which is doubly exponentially small.
The theorem says that a rational sum forces a Sylvester tail as soon as `γ n ≤ (1 + 1/log n)/n` for all large `n`.
No lower bound on `γ n` is assumed.

```lean
theorem S243.erdos_243_of_log_rate (a : ℕ → ℕ) (ha₀ : StrictMono a)
    (ha₁ : Tendsto (fun n ↦ (a n : ℝ) / a (n - 1) ^ 2) atTop (𝓝 1))
    (ha₂ : Summable ((1 : ℚ) / a ·))
    (ha₃ : ∀ᶠ n : ℕ in atTop,
      (a n : ℝ) ^ 2 / (a (n + 1) : ℝ) ≤ 1 + 1 / (n : ℝ) + 1 / ((n : ℝ) * Real.log n)) :
    ∀ᶠ n in atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1
```

`ha₀`, `ha₁`, `ha₂` and the conclusion are exactly those of `Erdos243.erdos_243` in
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures); `ha₃` is the only extra hypothesis.
For instance, for a large enough seed the sequence `a (n+1) = ⌈a n ^ 2 / (1 + 1/n + 1/(n log n))⌉` satisfies the
hypotheses and is not eventually Sylvester, so its reciprocal sum is irrational.

Two weaker statements from the first version of this repository are kept:
`S243.erdos_243_of_rate` (eventually `(1 - 1/n) * a (n-1)^2 ≤ a n`) and `S243.erdos_243_of_harmonic_rate`
(eventually `(n-1) * H (n-1) * a (n-1)^2 ≤ n * H n * a n`, `H` the harmonic numbers). Both hypotheses imply `ha₃`
by a short computation (`1/(1 - 1/(n+1)) = 1 + 1/n` and `H n ≥ log n`), so the main theorem contains them.

## Relation to earlier work (what is new here and what is not)
The reference for this circle of ideas is Will Cook, *Reciprocal Sums and the Sylvester Recurrence* (September 2026)
and its long companion paper, with Lean proofs:
[papers](https://github.com/wcook04/plectis-erdos/tree/a501de956765730ba4e6c9ad284e6d65855d533a/paper/243),
[Lean](https://github.com/wcook04/plectis-erdos-lean), formal-conjectures PRs
[#6523](https://github.com/google-deepmind/formal-conjectures/pull/6523) and
[#7290](https://github.com/google-deepmind/formal-conjectures/pull/7290). We found it only after the first version
of this repository was online. Compared with it:

* **Not new.** The bounded-rise lemma of `Wall.lean` is Cook's theorem on a bounded negative part (also
  formal-conjectures issue #5291). `erdos_243_of_rate` is a special case of his corollary on an inclusive one-sided
  `1/n` bound, which proves the Sylvester tail under `γ n ≤ 1/n + K / n^(1+ε)`. These parts of the repository are an
  independent rediscovery and a second Lean proof, nothing more.
* **New, as far as we can tell.** Cook's corollary needs a summable excess over `1/n`. His paper points out that the
  product estimate behind it stops working at `γ n = (1 + 1/log n)/n`, where `P n / a n` (`P n = ∏ j < n, a j`) grows
  like `n log n` and its increments like `log n`, and it leaves that case undecided. `erdos_243_of_log_rate` proves
  the Sylvester tail in exactly that case: the excess `1/(n log n)` is not summable. The slow-growth clause of
  PR #6523 allows increments of order `log log`, here they may be of order `log n`; as bounds on the sequence,
  neither condition implies the other.
* As far as we can see the proof idea does not reach `γ n ≤ 1/n + λ/(n log n)` with `λ > 1` (the loss series in the
  last step then converges), so the condition `limsup n * γ n ≤ 1` remains open.
* Classical results: the case where the numerator never rises (Erdős–Straus 1964; Badea), Duverney (2001) when
  `∑ (a (n+1) / a n ^ 2 - 1)` converges, and Koizumi, arXiv:2504.05933, whose state coordinates are used here and who
  already has a criterion at the rate `1 + o(1/n)`.
* We could not read the erdosproblems.com discussion threads, so we make no priority claim.

## Idea of the proof
Write the sum as `p/q` and keep the unreduced integer state `D (n+1) = a n * D n`, `C (n+1) = a n * C n - D n`
(`C n = D n * ∑_{k ≥ n} 1 / a k` is a positive integer). A Sylvester tail is the same as `C` being eventually constant.

* `Wall.lean`: if `C (n+1) ≤ C n + B` for all `n`, then `C` is bounded. The gcd chain `gcd (C n) (D n)` stabilises;
  afterwards every prime of every `a n` stays in the denominator, so `B` such primes and the Chinese remainder
  theorem give `B` consecutive values that the numerator can neither take nor jump over.
* `State.lean`: construction of `C`, `D` from a rational sum, positivity, and the bound
  `C (n+1) * a (n+1) ≤ C n * a n ^ 2` for large `n` (geometric tail estimate).
* `Main.lean`: under the rate `1 - 1/n`, `C n / n` is non-increasing, hence the rise is bounded; conclude.
* `Harmonic.lean` (`core_harmonic_shift`): with the weight `w n = n * (H n + β)`, `β` any constant,
  `θ n = C n / w n` is non-increasing. Either `θ` drops below 1 at some point, and then `C n ≤ K * n` with
  `K < H n + β` is invariant and the rise is bounded; or `θ ≥ 1` for ever, and then each time `θ n * (H n + β + 1)`
  crosses a window `[K + 1/4, K + 3/4]` the integrality of the rise costs `θ` at least `1 / (16 Θ (K+1))`,
  which sums to infinity.
* `LogRate.lean`: the case `β = -1`. Since `H n ≤ 1 + log n`, the rate `1 + 1/n + 1/(n log n)` is at most
  `w (n+1) / w n` for `w n = n * (H n - 1)`.

## How it was made
Wall, State, Main and the first version of Harmonic: mathematics and Lean code by GPT-6.2 Astra (OpenAI), prompted
through a command-line client in two research rounds and eight Lean-writing calls, from proof blueprints written by
Claude Fable 5.2 (Anthropic), which also chose the problem, designed the statements, audited the generated files and
wrote the referee. The shift `β` in `core_harmonic_shift` and `LogRate.lean` were written by Claude after reading
Cook's paper. Everything was compiled on the PC of Faruk Eren Çıracıoğlu (Independent Researcher, Türkiye),
who initiated and supervised the project.
One generated file initially contained a local macro that made an ill-typed frozen signature elaborate;
the audit caught it, the signature was corrected (`∀ᶠ n : ℕ in atTop`) and the macro removed.

## Checking it yourself
Lean `v4.36.0`, Mathlib `v4.36.0`; every Lean file uses the module system. The library files only import Mathlib
and each other.

* `lake exe cache get`, then `lake build` builds the library, `Challenge.lean` and `Solution.lean`.
* `Challenge.lean` is the statement to audit: one theorem, `Erdos243.sylvester_tail_of_log_rate`, with `sorry`.
  `Solution.lean` proves the same statement from the library. On Linux, `bash scripts/verify-comparator.sh` runs
  `lake comparator`, which checks that the two statements agree and that the proof uses only
  `propext`, `Quot.sound` and `Classical.choice` (it needs `bwrap`).
* `lake env lean referee/check_243.lean` restates the three rate theorems by hand and prints their axioms; each
  line should end with `[propext, Classical.choice, Quot.sound]`.

The first version of this repository (Lean `v4.27.0`, without the module system) is commit `f98bf98`.

## Notes that are not formalized
`notes/astra_round1.md` and `notes/astra_round2.md` are the unedited answers of the two research rounds. They were
checked by reading only, not by Lean, and they were written before we knew Cook's papers: their smooth-rate
irrationality statement (`a (n+1) / a n ^ 2 = 1 - C/n + o(n^(-C))`, `C > 1` not an integer) is his nonintegral
regular-rate theorem (PR #7290), and their "rise at most 2" criterion is close to his record-increment criteria.
They also contain a rate statement with iterated logarithms and a structural constraint on counterexamples with
bounded reduced rise. `notes/blueprint_*.md` are the proof plans given to the model for the Lean files
(the frozen signature in `blueprint_main.md` is the ill-typed first version).

## Layout
`S243/` Lean library (`Wall`, `State`, `Main`, `Harmonic`, `LogRate`), `Challenge.lean` and `Solution.lean` the
statement and its proof in the form used by the [Palomar registry](https://palomar-registry.org/),
`comparator.json` and `formalization.yaml` the matching configuration and metadata, `referee/` the hand-written
statements and axiom check, `logs/` referee output, `notes/` unformalized material, `scripts/` checks taken from
the Palomar template.
