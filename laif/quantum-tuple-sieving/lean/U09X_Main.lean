import TupMin
import U09T1_NonVac

/-!
# Memory of closing four-chains and the time exponents of Theorem 1

Lean: cost model with named primitive costs.

The primitives are `TupE.GroverRule` for search [1, Section 2.3.3],
`TupE.CapVolume` and `TupE.WedgeVolume` for spherical volumes [1, Lemmas 2.7 and 2.8],
and `TupE.RandomLike` for expected counts [1, Section 4].
The minimum of the memory exponent over closing chains is independent of these primitives.
-/

namespace U09X

open TupB TupE

/-- The memory exponent is minus one sixth of the binary logarithm of the product
of the three squared sines. -/
lemma memExp4_log {x y z : ℝ} (px : 0 < 1 - x ^ 2) (py : 0 < 1 - y ^ 2)
    (pz : 0 < 1 - z ^ 2) :
    memExp4 x y z = -(1 / 6) * Real.logb 2 ((1 - x ^ 2) * (1 - y ^ 2) * (1 - z ^ 2)) := by
  rw [Real.logb_mul (mul_pos px py).ne' pz.ne', Real.logb_mul px.ne' py.ne']
  unfold memExp4 capExp
  ring

/-- Among closing chains with three cosines in the open unit interval,
the minimum is attained at `(1/4, 1/√6, √(3/8))`. -/
theorem minimalMemory4 : U09T1.MinimalMemory4 := by
  intro x y z hx hx' hy hy' hz hz' hc
  have px : 0 < 1 - x ^ 2 := by nlinarith
  have py : 0 < 1 - y ^ 2 := by nlinarith
  have pz : 0 < 1 - z ^ 2 := by nlinarith
  have hp := TupMin.prod_le hx hx' hy hy' hz hz' hc
  rw [TupMin.memExp4_ct_eq, memExp4_log px py pz]
  exact mul_le_mul_of_nonpos_left
    (Real.logb_le_logb_of_le (by norm_num) (mul_pos (mul_pos px py) pz) hp) (by norm_num)

/-- The exact minimum lies strictly above the six-decimal lower bound. -/
theorem memory4_lower (t1 t2 t3 : ℝ) (h1 : 0 < t1) (h1' : t1 < 1)
    (h2 : 0 < t2) (h2' : t2 < 1) (h3 : 0 < t3) (h3' : t3 < 1)
    (hc : TupC2.chainOK 1 [t1, t2, t3]) :
    (0.172369 : ℝ) < memExp4 t1 t2 t3 := by
  have hmin : (0.172369 : ℝ) < memExp4 ct1 ct2 ct3 :=
    lt_of_lt_of_le (by norm_num) memExp4_main_enc.1
  exact hmin.trans_le (minimalMemory4 t1 t2 t3 h1 h1' h2 h2' h3 h3' hc)

/-- The extremal chain closes. Three cosines equal to one tenth satisfy the
interval conditions but violate both memory bounds when closure is omitted. -/
theorem minimalMemory4_nonvac :
    (0 < ct1 ∧ ct1 < 1 ∧ 0 < ct2 ∧ ct2 < 1 ∧ 0 < ct3 ∧ ct3 < 1 ∧
      TupC2.chainOK 1 [ct1, ct2, ct3]) ∧
    (0 < (1 / 10 : ℝ) ∧ (1 / 10 : ℝ) < 1 ∧
      ¬ TupC2.chainOK 1 [1 / 10, 1 / 10, 1 / 10] ∧
      memExp4 (1 / 10) (1 / 10) (1 / 10) < memExp4 ct1 ct2 ct3 ∧
      memExp4 (1 / 10) (1 / 10) (1 / 10) < 0.172369) := by
  have ho := U09T1.minimalMemory4_needs_closing
  refine ⟨⟨ct1_pos, ct1_ub.trans_lt (by norm_num), ct2_pos, ct2_ub.trans_lt (by norm_num),
    ct3_pos, ct3_ub.trans_lt (by norm_num), U09T1.config_chain_closes⟩,
    by norm_num, by norm_num, ho.1, ho.2, ?_⟩
  have p : 0 < 1 - (1 / 10 : ℝ) ^ 2 := by norm_num
  have h : Real.logb 2 (1 / 2) ≤ Real.logb 2
      ((1 - (1 / 10) ^ 2) * (1 - (1 / 10) ^ 2) * (1 - (1 / 10) ^ 2)) :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
  rw [Real.logb_div (by norm_num) (by norm_num), Real.logb_one,
    Real.logb_self_eq_one (by norm_num)] at h
  rw [memExp4_log p p p]
  linarith only [h]

/-- The four primitive costs imply the nested search formula in all three representations. -/
theorem nestedSearchCost (M : Model) (hs : GroverRule M) (hc : CapVolume M)
    (hw : WedgeVolume M) (hr : RandomLike M) : TupMain.NestedSearchCost (Ach M) :=
  nestedSearchCost_derived (M := M) ⟨hs, hc, hw, hr⟩

/-- The standard model satisfies all four rules. Changing only the search cost
can invalidate the nested search formula. -/
theorem nestedSearchCost_nonvac :
    (ModelHyp stdModel ∧ TupMain.NestedSearchCost (Ach stdModel)) ∧
    ((CapVolume badModel ∧ WedgeVolume badModel ∧ RandomLike badModel) ∧
      ¬ GroverRule badModel ∧ ¬ TupMain.NestedSearchCost (Ach badModel)) :=
  ⟨⟨stdModel_hyp, nestedSearchCost_derived stdModel_hyp⟩, badModel_hyp_rest,
    badModel_not_grover, fun h => nestedSearchCost_fails_without_grover h.2.1⟩

/-- Theorem 1. The minimum four-chain memory admits time exponent `0.3044954`.
Every memory in `[0.1625, 0.1887)` admits the listed time with tolerance `10⁻⁶`. -/
theorem theorem1 (M : Model) (hs : GroverRule M) (hc : CapVolume M)
    (hw : WedgeVolume M) (hr : RandomLike M) :
    (((0.172368 : ℝ) < memExp4 ct1 ct2 ct3 ∧ memExp4 ct1 ct2 ct3 < 0.172370) ∧
      (∀ t1 t2 t3 : ℝ, 0 < t1 → t1 < 1 → 0 < t2 → t2 < 1 → 0 < t3 → t3 < 1 →
        TupC2.chainOK 1 [t1, t2, t3] →
        memExp4 ct1 ct2 ct3 ≤ memExp4 t1 t2 t3) ∧
      ((0.3044949 : ℝ) ≤ time4 (memExp4 ct1 ct2 ct3) cfg4 ∧
        time4 (memExp4 ct1 ct2 ct3) cfg4 ≤ 0.3044954) ∧
      Ach M 4 (memExp4 ct1 ct2 ct3) 0.3044954) ∧
    (∀ m : ℝ, 0.1625 ≤ m → m < 0.1887 →
      (∃ k : ℕ, (k = 4 ∨ k = 5 ∨ k = 6) ∧ Ach M k m (U09T1.tableTol m)) ∧
        U09T1.tableTol m < 0.2989) :=
  U09T1.theorem1 (Ach M) (nestedSearchCost M hs hc hw hr) (achMono M) minimalMemory4

/-- The standard model realizes both time bounds. With the other three rules
unchanged, a constant search exponent of `1000` precludes both bounds. -/
theorem theorem1_nonvac :
    (ModelHyp stdModel ∧ Ach stdModel 4 (memExp4 ct1 ct2 ct3) 0.3044954 ∧
      ∀ m : ℝ, 0.1625 ≤ m → m < 0.1887 →
        (∃ k : ℕ, (k = 4 ∨ k = 5 ∨ k = 6) ∧ Ach stdModel k m (U09T1.tableTol m)) ∧
          U09T1.tableTol m < 0.2989) ∧
    ((CapVolume badModel ∧ WedgeVolume badModel ∧ RandomLike badModel) ∧
      ¬ GroverRule badModel ∧ ¬ Ach badModel 4 (memExp4 ct1 ct2 ct3) 0.3044954 ∧
      ∀ m : ℝ, 0.1625 ≤ m → m < 0.1887 → ∀ k : ℕ, ¬ Ach badModel k m (U09T1.tableTol m)) := by
  have h := theorem1 stdModel stdModel_hyp.1 stdModel_hyp.2.1
    stdModel_hyp.2.2.1 stdModel_hyp.2.2.2
  refine ⟨⟨stdModel_hyp, h.1.2.2.2, h.2⟩, badModel_hyp_rest, badModel_not_grover, ?_, ?_⟩
  · rintro ⟨L, _, hv, _, ht⟩
    linarith only [badModel_cost_ge hv, ht]
  · rintro m h0 h1 k ⟨L, _, hv, _, ht⟩
    linarith only [badModel_cost_ge hv, ht, U09T1.tableTol_lt_prev h0 h1]

end U09X
