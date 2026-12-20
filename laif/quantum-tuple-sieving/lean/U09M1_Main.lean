import Mathlib
import U09T2_Main
import TupE
/-! # Theorem 1.2 for every model of the four rules

`U09T2.theorem1_2` takes the cost hypothesis of the nested search (`TupC2.NestedSearchCost`) and monotonicity of the
sieve predicate as arguments. Here both are derived: for every model `M` of the primitives satisfying the four rules
(`TupE.ModelHyp M`: the search cost rule, the cap volume, the wedge volume and the random-looking list heuristic),
the sieve predicate `TupE.Ach M` is monotone and satisfies the cost hypothesis, so the table of Theorem 1.2 holds
for `TupE.Ach M`. -/
namespace U09M1

open U09T2

/-- Theorem 1.2 for every model of the four rules: for every `m` in `[0.1625, 0.1887)`, `k`-tuple sieving with
`k = kOf m` in `{4, 5, 6}` and memory exponent `m` runs in time exponent `tPlus m <= 0.298262 < 0.2989`. -/
theorem theorem1_2_derived (M : TupE.Model) (hH : TupE.ModelHyp M) {m : ℝ}
    (h0 : 0.1625 ≤ m) (h1 : m < 0.1887) :
    (kOf m = 4 ∨ kOf m = 5 ∨ kOf m = 6) ∧ TupE.Ach M (kOf m) m (tPlus m) ∧
      tPlus m ≤ 0.298262 ∧ tPlus m < 0.2989 :=
  theorem1_2 (TupE.Ach M) (TupE.nsc_c2 hH) (TupE.achMono M) h0 h1

/-- The standard model (search cost `(N + S)/2 + c`, cap and wedge volumes, expected counts `m + v`). -/
theorem theorem1_2_std {m : ℝ} (h0 : 0.1625 ≤ m) (h1 : m < 0.1887) :
    (kOf m = 4 ∨ kOf m = 5 ∨ kOf m = 6) ∧ TupE.Ach TupE.stdModel (kOf m) m (tPlus m) ∧
      tPlus m ≤ 0.298262 ∧ tPlus m < 0.2989 :=
  theorem1_2_derived TupE.stdModel TupE.stdModel_hyp h0 h1

/-! ## Non-vacuity -/

/-- A concrete instance in the standard model, at memory exponent `0.17`. -/
theorem theorem1_2_std_instance :
    (kOf 0.17 = 4 ∨ kOf 0.17 = 5 ∨ kOf 0.17 = 6) ∧ TupE.Ach TupE.stdModel (kOf 0.17) 0.17 (tPlus 0.17) ∧
      tPlus 0.17 ≤ 0.298262 ∧ tPlus 0.17 < 0.2989 :=
  theorem1_2_std (by norm_num) (by norm_num)

/-- At memory exponent `0.17` the table entry is `k = 5`, `t = 0.294325`. -/
theorem table_at_017 : kOf 0.17 = 5 ∧ tPlus 0.17 = 0.294325 := by
  unfold kOf tPlus row; norm_num

/-- The model rules are needed: for the model with search cost `1000`, which violates the search cost rule, no
strategy of any size, memory or time below `1000` exists. -/
theorem badModel_no_sieve (k : ℕ) (m t : ℝ) (ht : t < 1000) : ¬ TupE.Ach TupE.badModel k m t := by
  rintro ⟨L, -, hv, -, hc⟩
  have := TupE.badModel_cost_ge hv
  linarith

/-- The conclusion of Theorem 1.2 fails for the model `badModel` at memory exponent `0.17`, while the other three
rules hold for it. -/
theorem conclusion_fails_badModel :
    ¬ TupE.Ach TupE.badModel (kOf 0.17) 0.17 (tPlus 0.17) := by
  refine badModel_no_sieve _ _ _ ?_
  rw [(table_at_017).2]; norm_num

/-- The model `badModel` violates the search cost rule, and satisfies the three other rules. -/
theorem badModel_violates_grover_only :
    ¬ TupE.GroverRule TupE.badModel ∧ TupE.CapVolume TupE.badModel ∧ TupE.WedgeVolume TupE.badModel ∧
      TupE.RandomLike TupE.badModel :=
  ⟨TupE.badModel_not_grover, TupE.badModel_hyp_rest⟩

/-- The rules cannot be dropped: there is a model for which the conclusion of Theorem 1.2 fails at some memory of
the range. -/
theorem conclusion_needs_model_rules :
    ∃ M : TupE.Model, ¬ TupE.ModelHyp M ∧ ¬ ∀ m : ℝ, 0.1625 ≤ m → m < 0.1887 → TupE.Ach M (kOf m) m (tPlus m) :=
  ⟨TupE.badModel, fun h => TupE.badModel_not_grover h.1, fun hall =>
    conclusion_fails_badModel (hall 0.17 (by norm_num) (by norm_num))⟩

/-! ## The table of the README -/

/-- At the ten listed memory thresholds the entry of the table at the largest listed memory not above `m` is the
proved value (`tPlus`); the six-decimal README entry (`TupMain.table`) lies below it by at most `2.6e-5`. -/
theorem tPlus_monotone_table :
    (tPlus 0.1625 = 0.298262 ∧ TupMain.table 0.1625 = 0.298236) ∧
    (tPlus 0.165 = 0.296819 ∧ TupMain.table 0.165 = 0.296795) ∧
    (tPlus 0.1675 = 0.295704 ∧ TupMain.table 0.1675 = 0.295680) ∧
    (tPlus 0.17 = 0.294325 ∧ TupMain.table 0.17 = 0.294306) ∧
    (tPlus 0.1725 = 0.292943 ∧ TupMain.table 0.1725 = 0.292926) ∧
    (tPlus 0.175 = 0.292125 ∧ TupMain.table 0.175 = 0.292104) ∧
    (tPlus 0.1775 = 0.289575 ∧ TupMain.table 0.1775 = 0.289559) ∧
    (tPlus 0.18 = 0.288099 ∧ TupMain.table 0.18 = 0.288084) ∧
    (tPlus 0.1825 = 0.287459 ∧ TupMain.table 0.1825 = 0.287445) ∧
    (tPlus 0.1846 = 0.287314 ∧ TupMain.table 0.1846 = 0.287305) ∧
    (∀ m : ℝ, TupMain.table m ≤ tPlus m ∧ tPlus m ≤ TupMain.table m + 0.000026) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, tPlus_vs_table⟩ <;>
    (constructor <;> norm_num [tPlus, row, TupMain.table])

end U09M1
