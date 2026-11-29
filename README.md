# Erdős Problem 243: Lean-verified one-sided rate criteria with iterated logarithms

**Status: a partial result. This does not settle Erdős Problem 243.**
First published 28 November 2026. Revised the same day (the log-rate theorem was added and the prior work of
Will Cook, which we had missed, is now credited) and on 29 November 2026 (the rate with any fixed number of
iterated logarithms was added). License: Apache-2.0.

**Registry records:**
[PALOMAR-2026-11-29-000052](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-29-000052)
(version 1, commit `cec4497`) records the theorem for every number of iterated logarithms,
`Erdos243.sylvester_tail_of_iterated_log_rate`, and its written-out case of two logarithms
(`ChallengeIteratedLog.lean`, `SolutionIteratedLog.lean`, `comparator-iterated-log.json`).
[PALOMAR-2026-11-28-000101](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000101)
(version 1, commit `9b5c43b`) records the case of one logarithm, `Erdos243.sylvester_tail_of_log_rate`
(`Challenge.lean`, `Solution.lean`, `comparator.json`). Before a record can be registered, the registry rebuilds the
project in a sandbox and checks the solution file against the challenge file with Comparator and the Lean, NanoDa and
con-ron kernels; an automated editorial review follows. This is a machine check and an automated filter, not peer
review.

## The problem
Let `a 0 < a 1 < ...` be positive integers with `a n / a (n-1)^2 → 1` and `∑ 1 / a n` rational.
Erdős and Graham (1980), following Erdős–Straus (1964), asked whether `a n = a (n-1)^2 - a (n-1) + 1` must hold
for all large `n` (a "Sylvester tail"). See <https://www.erdosproblems.com/243>.

## Main theorem (Lean 4, no `sorry`, standard axioms only)
Write `γ n = a n ^ 2 / a (n + 1) - 1` and `log^[j]` for the natural logarithm iterated `j` times. A Sylvester tail
has `γ n ≈ 1 / a n`, which is doubly exponentially small. The theorem says that, for every fixed `k`, a rational
sum forces a Sylvester tail as soon as, for all large `n`,

    γ n ≤ 1/n + 1/(n log n) + 1/(n log n log log n) + ... + 1/(n log n ... log^[k] n).

No lower bound on `γ n` is assumed.

```lean
theorem S243.erdos_243_of_iterated_log_depth (k : ℕ) (a : ℕ → ℕ) (ha₀ : StrictMono a)
    (ha₁ : Tendsto (fun n ↦ (a n : ℝ) / a (n - 1) ^ 2) atTop (𝓝 1))
    (ha₂ : Summable ((1 : ℚ) / a ·))
    (ha₃ : ∀ᶠ n : ℕ in atTop,
      (a n : ℝ) ^ 2 / (a (n + 1) : ℝ) ≤
        1 + ∑ i ∈ Finset.range (k + 1),
          1 / ∏ j ∈ Finset.range (i + 1), Real.log^[j] (n : ℝ)) :
    ∀ᶠ n in atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1
```

`ha₀`, `ha₁`, `ha₂` and the conclusion are exactly those of `Erdos243.erdos_243` in
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures); `ha₃` is the only extra hypothesis.
The term `i = 0` of the sum is `1/n`, the term `i = 1` is `1/(n log n)`, and so on. For instance, a strictly
increasing sequence with `a (n+1) = ⌈a n ^ 2 / (1 + β n)⌉` for all large `n`, `β n` being the bound above, satisfies
the hypotheses and is not eventually Sylvester, so its reciprocal sum is irrational.

Special cases with the bound written out:

* `S243.erdos_243_of_log_rate` (`k = 1`): `a n ^ 2 / a (n + 1) ≤ 1 + 1/n + 1/(n log n)`. This is the statement
  of the first registry record.
* `S243.erdos_243_of_iterated_log_rate` (`k = 2`):
  `a n ^ 2 / a (n + 1) ≤ 1 + 1/n + 1/(n log n) + 1/(n log n log log n)`. It is proved directly, without the
  general theorem.

Two weaker statements from the first version of this repository are kept:
`S243.erdos_243_of_rate` (eventually `(1 - 1/n) * a (n-1)^2 ≤ a n`) and `S243.erdos_243_of_harmonic_rate`
(eventually `(n-1) * H (n-1) * a (n-1)^2 ≤ n * H n * a n`, `H` the harmonic numbers). Both hypotheses imply the
case `k = 1` by a short computation (`1/(1 - 1/(n+1)) = 1 + 1/n` and `H n ≥ log n`).

The general theorem and the case `k = 2` are instances of an abstract criterion, `S243.core_weight`
(`S243/Weight.lean`), which takes a weight sequence and a divergent "cost" series as data; see below.

## Relation to earlier work (what is new here and what is not)
The reference for this circle of ideas is Will Cook, *Reciprocal Sums and the Sylvester Recurrence* (September 2026)
and its long companion paper, with Lean proofs:
[papers](https://github.com/wcook04/plectis-erdos/tree/a501de956765730ba4e6c9ad284e6d65855d533a/paper/243),
[Lean](https://github.com/wcook04/plectis-erdos-lean), formal-conjectures PRs
[#6523](https://github.com/google-deepmind/formal-conjectures/pull/6523) and
[#7290](https://github.com/google-deepmind/formal-conjectures/pull/7290). We found it only after the first version
of this repository was online. Compared with it:

* **Not new.** The bounded-rise lemma of `Wall.lean` is Cook's theorem on a bounded negative part (also
  formal-conjectures issue #5291). `erdos_243_of_rate` and the case `k = 0` of the main theorem are special cases of
  his corollary on an inclusive one-sided `1/n` bound, which proves the Sylvester tail under
  `γ n ≤ 1/n + K / n^(1+ε)`. These parts of the repository are an independent rediscovery and a second Lean proof,
  nothing more.
* **New, as far as we can tell.** Cook's corollary needs a summable excess over `1/n`. His paper points out that the
  product estimate behind it stops working at `γ n = (1 + 1/log n)/n`, where `P n / a n` (`P n = ∏ j < n, a j`) grows
  like `n log n` and its increments like `log n`, and it leaves that case undecided. The case `k = 1` proves the
  Sylvester tail in exactly that case, and the cases `k ≥ 2` go on along the scale of iterated logarithms; every
  term of the bound is non-summable. The slow-growth clause of PR #6523 allows increments of order `log log`, here
  they may be of order `log n` and more; as bounds on the sequence, neither condition implies the other.
* For every `k` the bound is eventually below `1/n + λ/(n log n)` for each fixed `λ > 1`. As far as we can see the
  proof idea does not reach that rate (the loss series in the last step then converges), so the condition
  `limsup n * γ n ≤ 1` remains open.
* Classical results: the case where the numerator never rises (Erdős–Straus 1964; Badea), Duverney (2001) when
  `∑ (a (n+1) / a n ^ 2 - 1)` converges, and Koizumi, arXiv:2504.05933, whose state coordinates are used here and who
  already has a criterion at the rate `1 + o(1/n)`.
* The comments on the problem page of erdosproblems.com (eight comments and no proof claim on 29 November 2026)
  contain Cook's announcement of his results, with the question whether the mechanism behind his bounded-rise
  theorem can be pushed beyond the growth regimes his papers control, and earlier remarks by Tao and Kovač that
  point to Koizumi's preprint. They do not contain the rate criteria above; the main theorem is an answer in the
  direction of Cook's question. We did not search the site's other forum threads, and we make no priority claim.

## Idea of the proof
Write the sum as `p/q` and keep the unreduced integer state `D (n+1) = a n * D n`, `C (n+1) = a n * C n - D n`
(`C n = D n * ∑_{k ≥ n} 1 / a k` is a positive integer). A Sylvester tail is the same as `C` being eventually constant.

* `Wall.lean`: if `C (n+1) ≤ C n + B` for all `n`, then `C` is bounded. The gcd chain `gcd (C n) (D n)` stabilises;
  afterwards every prime of every `a n` stays in the denominator, so `B` such primes and the Chinese remainder
  theorem give `B` consecutive values that the numerator can neither take nor jump over.
* `State.lean`: construction of `C`, `D` from a rational sum, positivity, and the bound
  `C (n+1) * a (n+1) ≤ C n * a n ^ 2` for large `n` (geometric tail estimate).
* `Weight.lean` (`core_weight`): the abstract criterion. The allowed rate is written `1 + (1 + η n) / u n`, with the
  index `u` (`u (n+1) = u n + 1`) and a positive, non-increasing excess `η → 0`, and `w` is any weight with
  `w (n+1) ≥ w n * (1 + (1 + η n) / u n)`. Then `θ n = C n / w n` is non-increasing, and with the allowed rise
  `x n = C n * (1 + η n) / u n` one step loses at least `(C n + x n - C (n+1)) / w (n+1)`. Either `C m ≤ K * u m`
  with `K * η m < 1` at some late `m`; this "linear trap" is invariant, the rise is at most `K` from then on, and
  the wall lemma applies. Or `x n > 1 / η n - 1` for ever, so `x → ∞` and it crosses every window
  `[K + 1/4, K + 3/4]`. On such a window the rise is at most `K` while `x n ≥ K + 1/8`, so the loss of `θ` is at
  least the upward displacement of `x` divided by a cost `c K`; the hypothesis `hcost` supplies `c K` from a bound
  on `η n * w (n+1)` where `1 < η n * (K + 2)`. If `∑ 1 / c K` diverges (hypotheses `hS`, `hSlim`), the total loss
  is infinite, which is impossible because `θ ≥ 0`.
* `IterLog.lean` (`k = 2`): `w n = n * log n * log (log n)`. The inequality `w (n+1) / w n ≥ 1 + 1/n + 1/(n log n) +
  1/(n log n log log n)` follows from `log y ≥ 1 - 1/y`, applied twice. On the window `K` one has
  `log n < 2 (K + 2)`, the cost is `96 (K + 1) log (K + 2)`, and `log log (K + 3)` has increments at most
  `1 / ((K + 3) log (K + 3))`.
* `IterLogDepth.lean` (every `k`): the same with `w n = n * log n * ⋯ * log^[k+1] n` (one logarithm more than in
  the hypothesis, so that no case distinction is needed). The weight inequality is proved by induction on the
  depth, together with the auxiliary bound `∏_{0 ≤ j ≤ i} log^[j] (y+1) * (log^[i+1] (y+1) - log^[i+1] y) ≥ 1`.
  The cost of the window `K` is `16 (k+1) (K+1) ∏_{1 ≤ i ≤ k} log^[i] (2 (k+1) (K+2) + c)`, and the divergence comes
  from the increment bound `log^[k+1] z' - log^[k+1] z ≤ (z' - z) / ∏_{i ≤ k} log^[i] z`.
* `Main.lean`, `Harmonic.lean`, `LogRate.lean`: the earlier route to `k = 1` (weights `n` and `n * (H n + β)`,
  rational arithmetic, `H n ≤ 1 + log n`). It is kept because the statement of the first registry record is proved
  this way.

## How it was made
Wall, State, Main and the first version of Harmonic: mathematics and Lean code by GPT-6.2 Astra (OpenAI), prompted
through a command-line client in research rounds and eight Lean-writing calls, from proof blueprints written by
Claude Fable 5.2 (Anthropic), which also chose the problem, designed the statements, audited the generated files and
wrote the referee. The shift `β` in `core_harmonic_shift` and `LogRate.lean` were written by Claude after reading
Cook's paper. The rate theorem for every number of iterated logarithms was stated, with a proof sketch, by Astra in
the first research round (`notes/astra_round1.md`), and the third round gave explicit loss estimates for two
logarithms (`notes/astra_round3.md`). `Weight.lean`, `IterLog.lean` and `IterLogDepth.lean` were written by Claude
from these: the abstract criterion, explicit weights in place of recursively defined ones, and the induction on the
depth. Everything was compiled on the PC of Faruk Eren Çıracıoğlu (Independent Researcher, Türkiye), who initiated
and supervised the project.
One generated file initially contained a local macro that made an ill-typed frozen signature elaborate;
the audit caught it, the signature was corrected (`∀ᶠ n : ℕ in atTop`) and the macro removed.

## Checking it yourself
Lean `v4.36.0`, Mathlib `v4.36.0`; every Lean file uses the module system. The library files only import Mathlib
and each other.

* `lake exe cache get`, then `lake build` builds the library and the four statement files.
* There are two statement files to audit, each with `sorry`, and each with a proof file and a Comparator
  configuration: `ChallengeIteratedLog.lean` / `SolutionIteratedLog.lean` / `comparator-iterated-log.json` (the
  theorem for every `k` and the case `k = 2` written out), and `Challenge.lean` / `Solution.lean` /
  `comparator.json` (the case `k = 1`). `lake comparator --config <file>` checks that the statements
  agree and that the proofs use only `propext`, `Quot.sound` and `Classical.choice`. On Linux,
  `bash scripts/verify-comparator.sh comparator-iterated-log.json` does this the way the registry does, with the
  NanoDa and con-ron kernels (it needs `bwrap`; without an argument it checks `comparator.json`).
* `lake env lean referee/check_243.lean` restates the theorems by hand and prints their axioms; each line should
  end with `[propext, Classical.choice, Quot.sound]`. It also derives the written-out rates for `k = 1` and `k = 2`
  from the general statement, as a check on how the sum over iterated logarithms is read.

The first version of this repository (Lean `v4.27.0`, without the module system) is commit `f98bf98`.

## Notes that are not formalized
`notes/astra_round1.md`, `notes/astra_round2.md` and `notes/astra_round3.md` are the unedited answers of the three
research rounds. They were checked by reading only, and the first two were written before we knew Cook's papers:
the smooth-rate irrationality statement of round 2 (`a (n+1) / a n ^ 2 = 1 - C/n + o(n^(-C))`, `C > 1` not an
integer) is his nonintegral regular-rate theorem (PR #7290), and their "rise at most 2" criterion is close to his
record-increment criteria. The rate theorem of round 1 is the main theorem above, up to the form of the hypothesis
(a lower bound for `a (n+1) / a n ^ 2` with an extra `O(n^(-2))`, which the next depth absorbs); its Lean proof is
organised differently (explicit weights, no comparison with integrals). Round 3 also discusses the rate `1/n + λ/(n log n)`
with `λ > 1`: a necessary condition for counterexamples and a model meant to show why the present tools do not
decide it. That part has not been checked beyond a first reading. The notes also contain a structural constraint on
counterexamples with bounded reduced rise. `notes/blueprint_*.md` are the proof plans given to the model for the
Lean files (the frozen signature in `blueprint_main.md` is the ill-typed first version).

## Layout
`S243/` Lean library (`Wall`, `State`, `Weight`, `IterLog`, `IterLogDepth`, and the earlier `Main`, `Harmonic`,
`LogRate`), `ChallengeIteratedLog.lean` / `SolutionIteratedLog.lean` and `Challenge.lean` / `Solution.lean` the
statements and their proofs in the form used by the [Palomar registry](https://palomar-registry.org/),
`comparator-iterated-log.json`, `comparator.json` and `formalization.yaml` the matching configurations and
metadata, `referee/` the hand-written statements and axiom check, `logs/` referee output, `notes/` unformalized
material, `scripts/` checks taken from the Palomar template.
