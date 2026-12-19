import Mathlib
import U11M7_NonVac

/-!
# Short linearly independent vectors from the quantum step

The main theorems: for a decoder with failure probability at most `0.003`, `n ≥ 16` and
(Discretization) at width `√2 / s`, one run of the sampler gives a vector outside any given
proper subspace with norm at most `√(2 n) / s` with probability at least `0.15` (`cor197_run`);
and the keeping procedure with `⌈20 (i + ln (1/ε))⌉` runs keeps `i` linearly independent
vectors of `X` of norm at most `√(2 n) / s`, except with probability `ε` (`cor197_chernoff`).
-/

open MeasureTheory Real

namespace U11M7

open U11M3

variable {P : MlweC.Par} [NeZero P.N]

/-- The numerical inequality of the one-run estimate:
`0.28 - B(1)^16 - 0.009 - 2^{-16} - 3 * 0.003 ≥ 0.15`, using `B(1) ≤ 1/4`. -/
theorem cor197_numeric :
    0.28 - Bfun 1 ^ 16 - 0.009 - ((1 : ℝ) / 2) ^ 16 - 3 * 0.003 ≥ 0.15 := by
  have h1 : Bfun 1 ^ 16 ≤ (1 / 4) ^ 16 := pow_le_pow_left₀ Bfun_one_nonneg Bfun_one_le 16
  have h3 : ((1 : ℝ) / 4) ^ 16 ≤ 1 / 100 := by norm_num
  have h4 : ((1 : ℝ) / 2) ^ 16 ≤ 1 / 100 := by norm_num
  linarith

/-- Corollary 19.7, first part. Let `U` be a decoder for `X*` on `G = R⁻¹ X*` with failure
probability `f ≤ 0.003` at width `s`, let `n ≥ 16`, and let (Discretization) hold for
`r = √2 / s`. Then for every proper subspace `V'` of the span of `X`, with probability at least
`0.15` the output of one run of QSample at width `√2 / s` lies outside `V'` and has norm at most
`√(2 n) / s`. -/
theorem cor197_run (h53 : Lemma53c) (hB : Fact23bTail)
    {X : ModLat P} {R : ℕ} (Q : QInterface X R) (U : Q.UDec) {s : ℝ} (hs : 0 < s) (hR : 0 < R)
    (hn : 16 ≤ P.n) (hf : (Q.law U).f (groupG X R) s ≤ 0.003)
    (hD : Discr X R (√2 / s)) (V' : Submodule ℝ (En P.n)) (hV' : V' < spanX X) :
    0.15 ≤ (Q.qs U s 1 (fun _ => √2 / s)).real
      {z | z 0 ∉ V' ∧ ‖z 0‖ ≤ √(2 * (P.n : ℝ)) / s} :=
  cor197_run_aux h53 hB Q U hs hR hn hf hD V' hV'

/-- Corollary 19.7, second part, with the explicit constant `C = 20`. Under the hypotheses of
`cor197_run`, for `i ≤ rank X` and `0 < ε < 1`, the procedure that makes
`⌈20 (i + ln (1/ε))⌉` runs of QSample at width `√2 / s` and keeps an output when fewer than `i`
vectors are kept, its norm is at most `√(2 n) / s` and it is not in the span of the vectors kept
before, ends with `i` kept vectors, linearly independent, in `X`, of norm at most `√(2 n) / s`,
except with probability `ε`: a measurable set of outcomes of probability at least `1 - ε` on
which this holds. -/
theorem cor197_chernoff (h53 : Lemma53c) (hB : Fact23bTail)
    {X : ModLat P} {R : ℕ} (Q : QInterface X R) (U : Q.UDec) {s : ℝ} (hs : 0 < s) (hR : 0 < R)
    (hn : 16 ≤ P.n) (hf : (Q.law U).f (groupG X R) s ≤ 0.003)
    (hD : Discr X R (√2 / s)) (i : ℕ) (hi : i ≤ X.r) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ M : Set (Fin (numRuns i ε) → En P.n), MeasurableSet M ∧
      (∀ y ∈ M, ∃ v : Fin i → En P.n, kept i (√(2 * (P.n : ℝ)) / s) (numRuns i ε) y = ⟨i, v⟩ ∧
        LinearIndependent ℝ v ∧ ∀ j, v j ∈ X.L ∧ ‖v j‖ ≤ √(2 * (P.n : ℝ)) / s) ∧
      ENNReal.ofReal (1 - ε) ≤ Q.qs U s (numRuns i ε) (fun _ => √2 / s) M :=
  cor197_chernoff_aux h53 hB Q U hs hR hn hf hD i hi hε0 hε1

/-- The constant of `cor197_chernoff` is `20`. -/
theorem cor197_constant : chernoffC = 20 := rfl

end U11M7
