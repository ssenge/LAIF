import Mathlib
import QueryModel
import Colouring.Basic
import Colouring.Algorithm
import Colouring.AlgorithmLists

/-!
# Quantum (Δ + 1)-colouring: the proofs

Part 1 (this part) treats the program: its cost, the abort probability by the first-moment inequality, and
the failure probability of the searches by `fail_le`.
-/

namespace Colouring

open QueryModel Finset
open scoped ENNReal Classical

variable {n : ℕ}

section Program

variable (ans : (q : CQ n) → PMF (CR n q))

/-- The law of the output of a query program, for an event on the output. -/
theorem pOut_query {α : Type} (q : CQ n) (k : CR n q → Prog (CQ n) (CR n) α) (S : α → Prop) :
    (Prog.eval ans (ccost n) (Prog.query q k)).toOuterMeasure {x | S x.1} =
      ∑' r, ans q r * (Prog.eval ans (ccost n) (k r)).toOuterMeasure {x | S x.1} := by
  rw [Prog.eval, PMF.toOuterMeasure_bind_apply]
  refine tsum_congr fun r => ?_
  rw [PMF.toOuterMeasure_map_apply]
  rfl

/-- Cost of the loop: every run costs at most the remaining budget. -/
theorem loop_costLE (mode : Bool) (L : Fin n → Finset ℕ) (B : ℕ) :
    ∀ (vs : List (Fin n)) (s : ℕ) (acc : Fin n → Finset (Fin n)), s ≤ B →
      Prog.CostLE (ccost n) (loop mode L B vs s acc) (B - s) := by
  intro vs
  induction vs with
  | nil => intro s acc _; exact Prog.CostLE.pure _ _
  | cons v vs ih =>
    intro s acc hs
    refine Prog.CostLE.query _ _ _ (by simp [ccost]) fun r => ?_
    simp only [ccost, Nat.sub_zero]
    by_cases h : s + r.2 ≤ B
    · simp only [h, if_true]
      refine Prog.CostLE.query _ _ _ (by simp [ccost]; omega) fun _ => ?_
      have := ih (s + r.2) (Function.update acc v r.1) h
      have e : B - s - ccost n (CQ.pay r.2) = B - (s + r.2) := by simp [ccost]; omega
      rw [e]; exact this
    · simp only [h, ite_false]
      exact Prog.CostLE.pure _ _

/-- **First-moment inequality for the abort rule.** If the expected number of oracle calls of every search is
at most `e`, the loop over `vs` stops with `none` with probability at most `(s + |vs| e) / B`. -/
theorem loop_abort (hpay : ∀ u, ans (CQ.pay u) = PMF.pure ()) (mode : Bool) (L : Fin n → Finset ℕ)
    (B : ℕ) (hB : 0 < B) (e : ℝ≥0∞)
    (hE : ∀ v, ∑' r, ans (CQ.search mode v L) r * (r.2 : ℝ≥0∞) ≤ e) :
    ∀ (vs : List (Fin n)) (s : ℕ) (acc : Fin n → Finset (Fin n)),
      (Prog.eval ans (ccost n) (loop mode L B vs s acc)).toOuterMeasure {x | x.1 = none} ≤
        ((s : ℝ≥0∞) + vs.length * e) / B := by
  intro vs
  induction vs with
  | nil =>
    intro s acc
    simp [loop, Prog.eval, PMF.toOuterMeasure_pure_apply]
  | cons v vs ih =>
    intro s acc
    have hBne : (B : ℝ≥0∞) ≠ 0 := by simpa using hB.ne'
    have hBtop : (B : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top B
    rw [loop, pOut_query ans (CQ.search mode v L) _ (fun o => o = none)]
    set a : ℝ≥0∞ := (s : ℝ≥0∞) + vs.length * e with ha
    have hper : ∀ r : Finset (Fin n) × ℕ,
        (Prog.eval ans (ccost n) (if s + r.2 ≤ B then
            Prog.query (CQ.pay r.2) (fun _ => loop mode L B vs (s + r.2) (Function.update acc v r.1))
          else Prog.pure none)).toOuterMeasure {x | x.1 = none} ≤ (a + r.2) * (B : ℝ≥0∞)⁻¹ := by
      intro r
      by_cases h : s + r.2 ≤ B
      · simp only [h, if_true]
        rw [pOut_query ans (CQ.pay r.2) _ (fun o => o = none), hpay]
        simp only [PMF.pure_apply, ite_mul, one_mul, zero_mul]
        simp only [ite_true]
        rw [tsum_fintype]
        simp only [Finset.univ_unique, Finset.sum_singleton]
        have := ih (s + r.2) (Function.update acc v r.1)
        calc _ ≤ _ := this
          _ = (a + r.2) * (B : ℝ≥0∞)⁻¹ := by
            rw [ha, div_eq_mul_inv]; push_cast; ring_nf
      · simp only [h, ite_false]
        have h1 : (Prog.eval ans (ccost n) (Prog.pure (none : Option (Fin n → ℕ)) :
            Prog (CQ n) (CR n) _)).toOuterMeasure {x | x.1 = none} = 1 := by
          simp [Prog.eval, PMF.toOuterMeasure_pure_apply]
        rw [h1]
        have hle : (B : ℝ≥0∞) ≤ a + r.2 := by
          have : B ≤ s + r.2 := by omega
          calc (B : ℝ≥0∞) ≤ ((s + r.2 : ℕ) : ℝ≥0∞) := by exact_mod_cast this
            _ ≤ a + r.2 := by rw [ha]; push_cast; gcongr; exact le_self_add
        calc (1 : ℝ≥0∞) = (B : ℝ≥0∞) * (B : ℝ≥0∞)⁻¹ := (ENNReal.mul_inv_cancel hBne hBtop).symm
          _ ≤ _ := by gcongr
    calc ∑' r, ans (CQ.search mode v L) r * _
        ≤ ∑' r, ans (CQ.search mode v L) r * ((a + r.2) * (B : ℝ≥0∞)⁻¹) :=
          ENNReal.tsum_le_tsum fun r => mul_le_mul_right (hper r) _
      _ = (a + ∑' r, ans (CQ.search mode v L) r * (r.2 : ℝ≥0∞)) * (B : ℝ≥0∞)⁻¹ := by
          have : ∀ r : Finset (Fin n) × ℕ, ans (CQ.search mode v L) r * ((a + r.2) * (B : ℝ≥0∞)⁻¹)
              = (ans (CQ.search mode v L) r * a + ans (CQ.search mode v L) r * r.2) * (B : ℝ≥0∞)⁻¹ := by
            intro r; ring
          simp_rw [this]
          rw [ENNReal.tsum_mul_right, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      _ ≤ (a + e) * (B : ℝ≥0∞)⁻¹ := by gcongr; exact hE v
      _ = ((s : ℝ≥0∞) + ((v :: vs).length : ℕ) * e) / B := by
          rw [div_eq_mul_inv, ha]; simp only [List.length_cons]; push_cast; ring_nf

/-- The searches answer correctly: the answer of `search _ v L` is the set of conflict neighbours of `v`. -/
def goodA (G : SimpleGraph (Fin n)) : (q : CQ n) → CR n q → Prop
  | .search _ v L, r => r.1 = confNbr G L v
  | _, _ => True

theorem safeWithin_mono {Q : Type} {R : Q → Type} {α : Type} {good : (q : Q) → R q → Prop}
    {P P' : α → Prop} {p : Prog Q R α} {m : ℕ} (h : Prog.SafeWithin good P p m)
    (hPP : ∀ a, P a → P' a) : Prog.SafeWithin good P' p m := by
  induction h with
  | pure a ha m => exact Prog.SafeWithin.pure a (hPP a ha) m
  | query q k m hk ih => exact Prog.SafeWithin.query q k m fun r hr => ih r hr

/-- Along every path on which all searches answer correctly the loop outputs `none` or the colouring of the
conflict graph computed from the exact conflict neighbour sets. -/
theorem loop_safe (G : SimpleGraph (Fin n)) (mode : Bool) (L : Fin n → Finset ℕ) (B : ℕ) :
    ∀ (vs : List (Fin n)) (s : ℕ) (acc : Fin n → Finset (Fin n)),
      Prog.SafeWithin (goodA G)
        (fun o => o = none ∨
          o = some (colourH L (fun w => if w ∈ vs then confNbr G L w else acc w)))
        (loop mode L B vs s acc) (2 * vs.length) := by
  intro vs
  induction vs with
  | nil =>
    intro s acc
    exact Prog.SafeWithin.pure (some (colourH L acc)) (Or.inr (by simp)) _
  | cons v vs ih =>
    intro s acc
    have hm : 2 * (v :: vs).length = (2 * vs.length + 1) + 1 := by simp; omega
    rw [hm, loop]
    refine Prog.SafeWithin.query _ _ _ fun r hr => ?_
    have hr' : r.1 = confNbr G L v := hr
    by_cases h : s + r.2 ≤ B
    · simp only [h, ite_true]
      refine Prog.SafeWithin.query _ _ _ fun _ _ => ?_
      refine safeWithin_mono (ih (s + r.2) (Function.update acc v r.1)) ?_
      intro o ho
      rcases ho with ho | ho
      · exact Or.inl ho
      · refine Or.inr (ho.trans ?_)
        congr 2
        funext w
        by_cases hw : w = v
        · subst hw; simp [hr']
        · simp [hw]
    · simp only [h, ite_false]
      exact Prog.SafeWithin.pure (none : Option (Fin n → ℕ)) (Or.inl rfl) _

theorem goodAnswers (G : SimpleGraph (Fin n)) (cs : ℝ) (c : ℕ) (hspec : ColSpec G cs c ans) :
    Prog.GoodAnswers ans (goodA G) (ENNReal.ofReal (1 / (n : ℝ) ^ 3)) := by
  intro q
  cases q with
  | degs => simp [goodA]
  | lists Δ => simp [goodA]
  | pay u => simp [goodA]
  | search mode v L =>
    cases mode
    · exact (hspec.adj v L).1
    · exact (hspec.nbr v L).1

/-- **Loop, conclusion.** If the colouring of the conflict graph from the exact conflict sets is a proper
colouring, the loop fails with probability at most `n e / B + 2 n n⁻³`. -/
theorem loop_fail (G : SimpleGraph (Fin n)) (cs : ℝ) (c : ℕ) (hspec : ColSpec G cs c ans) (k : ℕ)
    (mode : Bool) (L : Fin n → Finset ℕ) (B : ℕ) (hB : 0 < B) (e : ℝ≥0∞)
    (hE : ∀ v, ∑' r, ans (CQ.search mode v L) r * (r.2 : ℝ≥0∞) ≤ e)
    (hcol : IsProperColouring G k (colourH L (confNbr G L))) :
    (Prog.eval ans (ccost n)
      (loop mode L B (List.finRange n) 0 (fun _ => ∅))).toOuterMeasure
        {x | ¬ ∃ χ, x.1 = some χ ∧ IsProperColouring G k χ} ≤
      (n * e) / B + (2 * n) * ENNReal.ofReal (1 / (n : ℝ) ^ 3) := by
  have h1 := loop_abort ans hspec.pay mode L B hB e hE (List.finRange n) 0 (fun _ => ∅)
  have h2 := Prog.fail_le ans (ccost n) (goodAnswers ans G cs c hspec)
    (loop_safe G mode L B (List.finRange n) 0 (fun _ => ∅))
  have hsub : {x : Option (Fin n → ℕ) × ℕ | ¬ ∃ χ, x.1 = some χ ∧ IsProperColouring G k χ} ⊆
      {x | x.1 = none} ∪ {x | ¬ (x.1 = none ∨ x.1 = some (colourH L
        (fun w => if w ∈ List.finRange n then confNbr G L w else (∅ : Finset (Fin n)))))} := by
    intro x hx
    by_cases hx1 : x.1 = none
    · exact Or.inl hx1
    · refine Or.inr fun hx2 => hx ?_
      rcases hx2 with hx2 | hx2
      · exact absurd hx2 hx1
      · refine ⟨_, hx2, ?_⟩
        have : (fun w => if w ∈ List.finRange n then confNbr G L w else (∅ : Finset (Fin n))) =
            confNbr G L := by funext w; simp
        rw [this]; exact hcol
  calc _ ≤ _ := MeasureTheory.measure_mono hsub
    _ ≤ _ := MeasureTheory.measure_union_le _ _
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by simp [mul_comm]

end Program

/-- Splitting the first answer into good and bad. -/
theorem tsum_bind_le {α : Type} (p : PMF α) (f : α → ℝ≥0∞) (good : α → Prop) (β : ℝ≥0∞)
    (h1 : ∀ a, f a ≤ 1) (h2 : ∀ a, good a → f a ≤ β) :
    ∑' a, p a * f a ≤ β + p.toOuterMeasure {a | ¬ good a} := by
  calc ∑' a, p a * f a
      ≤ ∑' a, (p a * β + p a * Set.indicator {a | ¬ good a} 1 a) := by
        refine ENNReal.tsum_le_tsum fun a => ?_
        by_cases hg : good a
        · simp only [Set.indicator, Set.mem_ofPred_eq, hg, not_true_eq_false, if_false, mul_zero,
            add_zero]
          exact mul_le_mul_right (h2 a hg) _
        · simp only [Set.indicator, Set.mem_ofPred_eq, hg, not_false_eq_true, if_true, Pi.one_apply,
            mul_one]
          exact le_trans (mul_le_mul_right (h1 a) _) (by simp)
    _ = β + p.toOuterMeasure {a | ¬ good a} := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, PMF.toOuterMeasure_apply]
        congr 1
        refine tsum_congr fun a => ?_
        by_cases hg : good a <;> simp [hg, Set.indicator]

theorem outer_le_one {α : Type} (p : PMF α) (s : Set α) : p.toOuterMeasure s ≤ 1 :=
  le_trans (PMF.toOuterMeasure_mono _ (Set.subset_univ _))
    ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)).le

/-- **Expected usage of a search is within the bound `e`** (from the search specification and `vertex_cost`). -/
theorem search_exp_le (G : SimpleGraph (Fin n)) (cs : ℝ) (hcs : 0 ≤ cs) (c : ℕ)
    (hspec : ColSpec G cs c ans) (L : Fin n → Finset ℕ) (hL : SizesOK G c (maxDeg G) L) (v : Fin n)
    (hlog : 0 ≤ Real.log n) :
    ∑' r, ans (CQ.search (useNbr c n (maxDeg G)) v L) r * (r.2 : ℝ≥0∞) ≤
      ENNReal.ofReal (eBound cs c n (maxDeg G)) := by
  have hT := (hL v).1
  have hM := (hL v).2
  have ht0 : (0 : ℝ) ≤ (confNbr G L v).card := Nat.cast_nonneg _
  by_cases h : ((maxDeg G : ℕ) : ℝ) ≤ mBound c n (maxDeg G)
  · have hmode : useNbr c n (maxDeg G) = true := by simp [useNbr, h]
    rw [hmode]
    refine (hspec.nbr v L).2.trans (ENNReal.ofReal_le_ofReal ?_)
    have hnb : nBound c n (maxDeg G) = (maxDeg G : ℝ) := min_eq_left h
    have hdeg : ((deg G v : ℕ) : ℝ) ≤ maxDeg G := by exact_mod_cast le_maxDeg G v
    have := vertex_cost (deg G v) (maxDeg G) (confNbr G L v).card (tBound c n) (Real.log n)
      (Nat.cast_nonneg _) hdeg ht0 hT hlog
    unfold eBound
    rw [hnb, mul_assoc]
    exact mul_le_mul_of_nonneg_left this hcs
  · have hmode : useNbr c n (maxDeg G) = false := by simp [useNbr, h]
    rw [hmode]
    refine (hspec.adj v L).2.trans (ENNReal.ofReal_le_ofReal ?_)
    have hnb : nBound c n (maxDeg G) = mBound c n (maxDeg G) := min_eq_right (not_le.1 h).le
    have := vertex_cost (candSet L v).card (mBound c n (maxDeg G)) (confNbr G L v).card (tBound c n)
      (Real.log n) (Nat.cast_nonneg _) hM ht0 hT hlog
    unfold eBound
    rw [hnb, mul_assoc]
    exact mul_le_mul_of_nonneg_left this hcs

theorem abort_le (E : ℝ) (hE : 0 ≤ E) (B : ℕ) (hB : 0 < B) (hBE : 6 * n * E ≤ B) :
    (n : ℝ≥0∞) * ENNReal.ofReal E / B ≤ ENNReal.ofReal (1 / 6) := by
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have : (n : ℝ≥0∞) * ENNReal.ofReal E / B = ENNReal.ofReal ((n : ℝ) * E / B) := by
    rw [ENNReal.ofReal_div_of_pos hBr, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]
  rw [this]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ hBr]
  linarith

theorem eBound_nonneg (cs : ℝ) (hcs : 0 ≤ cs) (c Δ : ℕ) (hlog : 0 ≤ Real.log n) :
    0 ≤ eBound cs c n Δ := by
  unfold eBound
  positivity

theorem final_arith (m : ℝ) (hm : 12 ≤ m) :
    1 / 6 + 2 * m / m ^ 3 + (1 / m + 2 / m ^ 3) ≤ 1 / 3 := by
  have hm0 : 0 < m := by linarith
  have hx0 : 0 < 1 / m := by positivity
  have hx1 : 1 / m ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) hm
  have e1 : 2 * m / m ^ 3 = 2 * (1 / m) ^ 2 := by field_simp
  have e2 : 2 / m ^ 3 = 2 * (1 / m) ^ 3 := by field_simp
  rw [e1, e2]
  nlinarith [pow_le_pow_left₀ hx0.le hx1 2, pow_le_pow_left₀ hx0.le hx1 3]

/-- **Failure probability.** For `n ≥ 12` and `n ≥ n0`, the program outputs a proper `(Δ + 1)`-colouring
with probability at least `2/3` (here stated for the complement). -/
theorem algo_fail (hCh : ChernoffUpper) (n0 c : ℕ) (hPS : PaletteSparsification c n0) (cs : ℝ)
    (hcs : 0 ≤ cs) (hn : 12 ≤ n) (hn0 : n0 ≤ n) (G : SimpleGraph (Fin n))
    (ans : (q : CQ n) → PMF (CR n q)) (hspec : ColSpec G cs c ans) :
    (Prog.eval ans (ccost n) (algo cs c n)).toOuterMeasure
      {x | ¬ ∃ χ, x.1 = some χ ∧ IsProperColouring G (maxDeg G + 1) χ} ≤ ENNReal.ofReal (1 / 3) := by
  have hn2 : 2 ≤ n := by omega
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hnR : (12 : ℝ) ≤ n := by exact_mod_cast hn
  unfold algo
  rw [pOut_query ans CQ.degs _ (fun o => ¬ ∃ χ, o = some χ ∧ IsProperColouring G (maxDeg G + 1) χ),
    hspec.degs]
  simp only [PMF.pure_apply, ite_mul, one_mul, zero_mul]
  rw [tsum_ite_eq]
  have hΔ : (univ.sup (deg G)) = maxDeg G := rfl
  rw [hΔ]
  rw [pOut_query ans (CQ.lists _) _ (fun o => ¬ ∃ χ, o = some χ ∧ IsProperColouring G (maxDeg G + 1) χ),
    hspec.lists]
  set δ' : ℝ≥0∞ := ENNReal.ofReal (1 / (n : ℝ) ^ 3) with hδ'
  refine (tsum_bind_le (listLaw n c (maxDeg G)) _ (ListGood G c)
    (ENNReal.ofReal (1 / 6) + (2 * n) * δ') (fun L => outer_le_one _ _) (fun L hL => ?_)).trans ?_
  · obtain ⟨hsub, hcol, hsz⟩ := hL
    have hB : 0 < budget cs c n (maxDeg G) := Nat.succ_pos _
    have hBE : 6 * (n : ℝ) * eBound cs c n (maxDeg G) ≤ budget cs c n (maxDeg G) := by
      unfold budget
      push_cast
      have := Nat.le_ceil (6 * (n : ℝ) * eBound cs c n (maxDeg G))
      linarith
    have h1 := loop_fail ans G cs c hspec (maxDeg G + 1) (useNbr c n (maxDeg G)) L
      (budget cs c n (maxDeg G)) hB (ENNReal.ofReal (eBound cs c n (maxDeg G)))
      (fun v => search_exp_le G cs hcs c hspec L hsz v hlog)
      (colourH_proper G L (maxDeg G) hsub hcol)
    exact h1.trans (add_le_add (abort_le _ (eBound_nonneg cs hcs c _ hlog) _ hB hBE) le_rfl)
  · have h2 := listLaw_bad hCh n0 c hPS hn2 hn0 G
    refine add_le_add le_rfl h2 |>.trans ?_
    have hpos : (0 : ℝ) < n := by linarith
    have e1 : ((2 : ℝ≥0∞) * n) * δ' = ENNReal.ofReal (2 * n / (n : ℝ) ^ 3) := by
      rw [hδ', show (2 * n / (n : ℝ) ^ 3) = (2 * n) * (1 / (n : ℝ) ^ 3) by ring,
        ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]
      simp
    rw [e1, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (final_arith n hnR)

/-- **Worst-case cost.** Every run costs at most `n + budget`. -/
theorem algo_cost (cs : ℝ) (c : ℕ) (G : SimpleGraph (Fin n)) (ans : (q : CQ n) → PMF (CR n q))
    (hspec : ColSpec G cs c ans) :
    ∀ x ∈ (Prog.eval ans (ccost n) (algo cs c n)).support, x.2 ≤ n + budget cs c n (maxDeg G) := by
  intro x hx
  unfold algo at hx
  simp only [Prog.eval, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hx
  obtain ⟨ds, hds, y, hy, rfl⟩ := hx
  rw [hspec.degs, PMF.support_pure, Set.mem_singleton_iff] at hds
  subst hds
  obtain ⟨L, _, z, hz, rfl⟩ := hy
  have hΔ : (univ.sup (deg G)) = maxDeg G := rfl
  rw [hΔ] at hz
  have hB : 0 ≤ budget cs c n (maxDeg G) := Nat.zero_le _
  have h := Prog.cost_le_of_mem_support ans (ccost n)
    (loop_costLE _ L (budget cs c n (maxDeg G)) (List.finRange n) 0 (fun _ => ∅) hB) z hz
  have e1 : ccost n (CQ.lists (univ.sup (deg G))) = 0 := rfl
  have e2 : ccost n CQ.degs = n := rfl
  simp only [e1, e2, Nat.sub_zero] at h ⊢
  omega

/-! ## The cost bound -/

/-- The polylogarithmic factor `W = √(T + 1) + ln n`. -/
noncomputable def wBound (c n : ℕ) : ℝ := Real.sqrt (tBound c n + 1) + Real.log n

theorem maxDeg_succ_le (G : SimpleGraph (Fin n)) (hn : 1 ≤ n) : maxDeg G + 1 ≤ n := by
  have : maxDeg G ≤ n - 1 := by
    refine Finset.sup_le fun v _ => ?_
    have h1 : (univ.filter (fun u => G.Adj v u)) ⊆ univ.erase v := by
      intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu
      simp [mem_erase, (G.ne_of_adj hu).symm]
    have := card_le_card h1
    unfold deg
    simpa [card_erase_of_mem] using this
  omega

theorem mBound_le (c n Δ : ℕ) (hΔ : Δ + 1 ≤ n) (hlog : 0 ≤ Real.log n) (hn : 1 ≤ n) :
    mBound c n Δ ≤ tBound c n * n / (Δ + 1) := by
  unfold mBound tBound
  have hpos : (0 : ℝ) < Δ + 1 := by positivity
  have hq : 1 ≤ (n : ℝ) / (Δ + 1) := by
    rw [le_div_iff₀ hpos]; simpa using (by exact_mod_cast hΔ : ((Δ : ℝ) + 1) ≤ n)
  have e1 : 2 * (lcard c n : ℝ) ^ 2 * n / (Δ + 1) = 2 * (lcard c n : ℝ) ^ 2 * ((n : ℝ) / (Δ + 1)) := by
    ring
  have e2 : (2 * (lcard c n : ℝ) ^ 2 + 11 * Real.log n) * n / (Δ + 1) =
      (2 * (lcard c n : ℝ) ^ 2 + 11 * Real.log n) * ((n : ℝ) / (Δ + 1)) := by ring
  rw [e1, e2]
  nlinarith [sq_nonneg (lcard c n : ℝ)]

theorem eBound_nbr (cs : ℝ) (hcs : 0 ≤ cs) (c n Δ : ℕ) (hlog : 0 ≤ Real.log n) :
    eBound cs c n Δ ≤ cs * Real.sqrt Δ * wBound c n := by
  unfold eBound wBound
  have : Real.sqrt (nBound c n Δ) ≤ Real.sqrt Δ := Real.sqrt_le_sqrt (min_le_left _ _)
  have hw : 0 ≤ Real.sqrt (tBound c n + 1) + Real.log n := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hcs) hw

theorem tBound_nonneg (c n : ℕ) (hlog : 0 ≤ Real.log n) : 0 ≤ tBound c n := by
  unfold tBound; positivity

theorem eBound_adj (cs : ℝ) (hcs : 0 ≤ cs) (c n Δ : ℕ) (hΔ1 : 1 ≤ Δ) (hΔ : Δ + 1 ≤ n)
    (hlog : 0 ≤ Real.log n) :
    eBound cs c n Δ ≤ cs * (Real.sqrt n / Real.sqrt Δ) * wBound c n ^ 2 := by
  have hn : 1 ≤ n := by omega
  have hT := tBound_nonneg c n hlog
  have hΔpos : (0 : ℝ) < Δ := by exact_mod_cast hΔ1
  have hsΔ : 0 < Real.sqrt Δ := Real.sqrt_pos.2 hΔpos
  have h1 : nBound c n Δ ≤ tBound c n * n / Δ := by
    refine (min_le_right _ _).trans ((mBound_le c n Δ hΔ hlog hn).trans ?_)
    exact div_le_div_of_nonneg_left (by positivity) hΔpos (by linarith)
  have h2 : Real.sqrt (nBound c n Δ) ≤ Real.sqrt (tBound c n) * Real.sqrt n / Real.sqrt Δ := by
    refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul hT]
  have h3 : Real.sqrt (tBound c n) ≤ wBound c n := by
    unfold wBound
    have := Real.sqrt_le_sqrt (show tBound c n ≤ tBound c n + 1 by linarith)
    linarith
  have hw : 0 ≤ wBound c n := by unfold wBound; positivity
  have h4 : Real.sqrt (nBound c n Δ) ≤ wBound c n * (Real.sqrt n / Real.sqrt Δ) := by
    refine h2.trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)) hsΔ.le
  unfold eBound
  change cs * Real.sqrt (nBound c n Δ) * wBound c n ≤ _
  calc cs * Real.sqrt (nBound c n Δ) * wBound c n
      ≤ cs * (wBound c n * (Real.sqrt n / Real.sqrt Δ)) * wBound c n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hcs) hw
    _ = _ := by ring

theorem rpow_form (m W x : ℝ) (hm : 0 < m) (hW : 0 ≤ W) (hx : 0 ≤ x)
    (h : x ^ 2 ≤ m ^ 2 * Real.sqrt m * W ^ 3) : x ≤ m ^ ((5 : ℝ) / 4) * W ^ ((3 : ℝ) / 2) := by
  have hR : 0 ≤ m ^ ((5 : ℝ) / 4) * W ^ ((3 : ℝ) / 2) := by positivity
  refine (pow_le_pow_iff_left₀ hx hR two_ne_zero).1 ?_
  have e1 : (m ^ ((5 : ℝ) / 4)) ^ 2 = m ^ 2 * Real.sqrt m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm.le, Real.sqrt_eq_rpow,
      show (m ^ 2 : ℝ) = m ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hm]
    norm_num
  have e2 : (W ^ ((3 : ℝ) / 2)) ^ 2 = W ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hW]
    norm_num
  rw [mul_pow, e1, e2]
  exact h

/-- The total cost bound: `6 n e ≤ 6 cs n^{5/4} W^{3/2}`. -/
theorem n_mul_eBound_le (cs : ℝ) (hcs : 0 ≤ cs) (c : ℕ) (hn : 12 ≤ n) (G : SimpleGraph (Fin n)) :
    (n : ℝ) * eBound cs c n (maxDeg G) ≤
      cs * ((n : ℝ) ^ ((5 : ℝ) / 4) * wBound c n ^ ((3 : ℝ) / 2)) := by
  have hn1 : 1 ≤ n := by omega
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hΔ := maxDeg_succ_le G hn1
  have hw : 0 ≤ wBound c n := by unfold wBound; positivity
  rcases Nat.eq_zero_or_pos (maxDeg G) with h0 | hpos
  · have : eBound cs c n (maxDeg G) = 0 := by
      unfold eBound nBound
      rw [h0]
      have hM0 : (0 : ℝ) ≤ mBound c n 0 := by unfold mBound; positivity
      have : min ((0 : ℕ) : ℝ) (mBound c n 0) = 0 := by simpa using min_eq_left hM0
      rw [this]; simp
    rw [this]; simp only [mul_zero]; positivity
  · have hΔr : (0 : ℝ) < maxDeg G := by exact_mod_cast hpos
    have hsΔ : 0 < Real.sqrt (maxDeg G) := Real.sqrt_pos.2 hΔr
    have hn1' := eBound_nbr cs hcs c n (maxDeg G) hlog
    have hn2' := eBound_adj cs hcs c n (maxDeg G) hpos hΔ hlog
    have hmin : (n : ℝ) * eBound cs c n (maxDeg G) ≤ cs *
        min ((n : ℝ) * Real.sqrt (maxDeg G) * wBound c n)
          ((n : ℝ) * Real.sqrt n / Real.sqrt (maxDeg G) * wBound c n ^ 2) := by
      rw [mul_min_of_nonneg _ _ hcs]
      refine le_min ?_ ?_
      · calc (n : ℝ) * eBound cs c n (maxDeg G) ≤ n * (cs * Real.sqrt (maxDeg G) * wBound c n) :=
            mul_le_mul_of_nonneg_left hn1' hnpos.le
          _ = _ := by ring
      · calc (n : ℝ) * eBound cs c n (maxDeg G)
            ≤ n * (cs * (Real.sqrt n / Real.sqrt (maxDeg G)) * wBound c n ^ 2) :=
            mul_le_mul_of_nonneg_left hn2' hnpos.le
          _ = _ := by ring
    refine hmin.trans (mul_le_mul_of_nonneg_left ?_ hcs)
    have hbal := balance (n : ℝ) (maxDeg G) (wBound c n) hnpos.le hΔr hw
    exact rpow_form n (wBound c n) _ hnpos hw (le_min (by positivity) (by positivity)) hbal

theorem outer_add_compl {α : Type} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s + p.toOuterMeasure sᶜ = 1 := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
  have : ∀ a, s.indicator p a + sᶜ.indicator p a = p a := fun a => by
    by_cases h : a ∈ s <;> simp [Set.indicator, h]
  simp_rw [this]
  exact p.tsum_coe

theorem budget_le (cs : ℝ) (hcs : 0 ≤ cs) (c Δ : ℕ) (hlog : 0 ≤ Real.log n) :
    (budget cs c n Δ : ℝ) ≤ 6 * n * eBound cs c n Δ + 2 := by
  unfold budget
  push_cast
  have h0 : 0 ≤ 6 * (n : ℝ) * eBound cs c n Δ := by
    have := eBound_nonneg (n := n) cs hcs c Δ hlog
    positivity
  have := Nat.ceil_lt_add_one h0
  linarith

/-- **Theorem 1 (end to end).** Let `n ≥ max {12, n0}`, `G` a graph on `n` vertices with maximum degree `Δ`,
and let the answer laws of the queries satisfy the specification `ColSpec` (degrees exact; lists sampled as in
step 2; every search finds the conflict neighbours with probability `1 - n⁻³` and expected usage at most
`cs (√(N (t + 1)) + √N ln n)`). Assume the palette sparsification theorem and the Chernoff bound.
Then
1. the output of `algo` is a proper `(Δ + 1)`-colouring with probability at least `2/3`;
2. every run costs at most `n + budget ≤ n + 2 + 6 cs n^{5/4} W^{3/2}` queries, where `W = √(T + 1) + ln n`
   and `T = 2 ℓ² + 11 ln n`, `ℓ = ⌈c ln n⌉`.

The bound in 2 is a worst-case bound after the abort rule of the program (budget six times the bound on the
expected total, by the first-moment inequality); the program outputs `none` when the budget is exceeded, and
this is counted as a failure in 1. -/
theorem quantum_colouring (hCh : ChernoffUpper) (n0 c : ℕ) (hPS : PaletteSparsification c n0) (cs : ℝ)
    (hcs : 0 ≤ cs) (hn : 12 ≤ n) (hn0 : n0 ≤ n) (G : SimpleGraph (Fin n))
    (ans : (q : CQ n) → PMF (CR n q)) (hspec : ColSpec G cs c ans) :
    ENNReal.ofReal (2 / 3) ≤ (Prog.eval ans (ccost n) (algo cs c n)).toOuterMeasure
        {x | ∃ χ, x.1 = some χ ∧ IsProperColouring G (maxDeg G + 1) χ} ∧
      ∀ x ∈ (Prog.eval ans (ccost n) (algo cs c n)).support,
        (x.2 : ℝ) ≤ n + 2 + 6 * cs * ((n : ℝ) ^ ((5 : ℝ) / 4) * wBound c n ^ ((3 : ℝ) / 2)) := by
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  refine ⟨?_, ?_⟩
  · have h1 := algo_fail hCh n0 c hPS cs hcs hn hn0 G ans hspec
    set S : Set (Option (Fin n → ℕ) × ℕ) :=
      {x | ∃ χ, x.1 = some χ ∧ IsProperColouring G (maxDeg G + 1) χ} with hS
    have hc : {x : Option (Fin n → ℕ) × ℕ | ¬ ∃ χ, x.1 = some χ ∧ IsProperColouring G (maxDeg G + 1) χ} =
        Sᶜ := rfl
    rw [hc] at h1
    have h2 := outer_add_compl (Prog.eval ans (ccost n) (algo cs c n)) S
    have h3 : ENNReal.ofReal (2 / 3) + ENNReal.ofReal (1 / 3) = 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    have h4 : ENNReal.ofReal (2 / 3) + ENNReal.ofReal (1 / 3) ≤
        (Prog.eval ans (ccost n) (algo cs c n)).toOuterMeasure S + ENNReal.ofReal (1 / 3) := by
      rw [h3, ← h2]
      exact add_le_add le_rfl h1
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h4
  · intro x hx
    have h1 := algo_cost cs c G ans hspec x hx
    have h2 : (x.2 : ℝ) ≤ n + budget cs c n (maxDeg G) := by exact_mod_cast h1
    have h3 := budget_le (n := n) cs hcs c (maxDeg G) hlog
    have h4 := n_mul_eBound_le cs hcs c hn G
    linarith

theorem one_le_log (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])

/-- `W = O(ln n)` with the explicit constant `κ = √(2 (c + 1)² + 12) + 1`. -/
theorem wBound_le (c : ℕ) (hn : 3 ≤ n) :
    wBound c n ≤ (Real.sqrt (2 * ((c : ℝ) + 1) ^ 2 + 12) + 1) * Real.log n := by
  have ha := one_le_log hn
  set a := Real.log n with ha'
  have hl : (lcard c n : ℝ) ≤ ((c : ℝ) + 1) * a := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ (c : ℝ) * Real.log n by positivity)
    have : (lcard c n : ℝ) < (c : ℝ) * a + 1 := h
    nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  have hl0 : (0 : ℝ) ≤ lcard c n := Nat.cast_nonneg _
  have hT : tBound c n + 1 ≤ (2 * ((c : ℝ) + 1) ^ 2 + 12) * a ^ 2 := by
    unfold tBound
    have h1 : (lcard c n : ℝ) ^ 2 ≤ (((c : ℝ) + 1) * a) ^ 2 := pow_le_pow_left₀ hl0 hl 2
    nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  unfold wBound
  have : Real.sqrt (tBound c n + 1) ≤ Real.sqrt (2 * ((c : ℝ) + 1) ^ 2 + 12) * a := by
    refine (Real.sqrt_le_sqrt hT).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
  linarith

/-- **Theorem 1, polylogarithmic form.** The cost is at most `n + 2 + 6 cs κ^{3/2} n^{5/4} (ln n)^{3/2}`,
that is `O(n^{5/4} log^{3/2} n)`. -/
theorem quantum_colouring_polylog (hCh : ChernoffUpper) (n0 c : ℕ) (hPS : PaletteSparsification c n0)
    (cs : ℝ) (hcs : 0 ≤ cs) (hn : 12 ≤ n) (hn0 : n0 ≤ n) (G : SimpleGraph (Fin n))
    (ans : (q : CQ n) → PMF (CR n q)) (hspec : ColSpec G cs c ans) :
    ENNReal.ofReal (2 / 3) ≤ (Prog.eval ans (ccost n) (algo cs c n)).toOuterMeasure
        {x | ∃ χ, x.1 = some χ ∧ IsProperColouring G (maxDeg G + 1) χ} ∧
      ∀ x ∈ (Prog.eval ans (ccost n) (algo cs c n)).support,
        (x.2 : ℝ) ≤ n + 2 + 6 * cs * (Real.sqrt (2 * ((c : ℝ) + 1) ^ 2 + 12) + 1) ^ ((3 : ℝ) / 2) *
          ((n : ℝ) ^ ((5 : ℝ) / 4) * Real.log n ^ ((3 : ℝ) / 2)) := by
  obtain ⟨h1, h2⟩ := quantum_colouring hCh n0 c hPS cs hcs hn hn0 G ans hspec
  refine ⟨h1, fun x hx => (h2 x hx).trans ?_⟩
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hw : wBound c n ^ ((3 : ℝ) / 2) ≤
      (Real.sqrt (2 * ((c : ℝ) + 1) ^ 2 + 12) + 1) ^ ((3 : ℝ) / 2) * Real.log n ^ ((3 : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) hlog]
    exact Real.rpow_le_rpow (by unfold wBound; positivity) (wBound_le c (by omega)) (by norm_num)
  have hn54 : (0 : ℝ) ≤ (n : ℝ) ^ ((5 : ℝ) / 4) := by positivity
  have : 6 * cs * ((n : ℝ) ^ ((5 : ℝ) / 4) * wBound c n ^ ((3 : ℝ) / 2)) ≤
      6 * cs * ((Real.sqrt (2 * ((c : ℝ) + 1) ^ 2 + 12) + 1) ^ ((3 : ℝ) / 2) *
        ((n : ℝ) ^ ((5 : ℝ) / 4) * Real.log n ^ ((3 : ℝ) / 2))) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (n : ℝ) ^ ((5 : ℝ) / 4) * wBound c n ^ ((3 : ℝ) / 2)
        ≤ (n : ℝ) ^ ((5 : ℝ) / 4) * ((Real.sqrt (2 * ((c : ℝ) + 1) ^ 2 + 12) + 1) ^ ((3 : ℝ) / 2) *
            Real.log n ^ ((3 : ℝ) / 2)) := mul_le_mul_of_nonneg_left hw hn54
      _ = _ := by ring
  linarith

/-- **Corollary 2.** For `ε ≥ 0` with `ε Δ ≥ 1` the same program, with the same probability and the same
cost, outputs a proper colouring with any `k ≥ (1 + ε) Δ` colours, since `k ≥ Δ + 1`. The bound does not
depend on `ε`. -/
theorem quantum_colouring_eps (hCh : ChernoffUpper) (n0 c : ℕ) (hPS : PaletteSparsification c n0)
    (cs : ℝ) (hcs : 0 ≤ cs) (hn : 12 ≤ n) (hn0 : n0 ≤ n) (G : SimpleGraph (Fin n))
    (ans : (q : CQ n) → PMF (CR n q)) (hspec : ColSpec G cs c ans) (ε : ℝ)
    (hε : 1 ≤ ε * maxDeg G) (k : ℕ) (hk : (1 + ε) * maxDeg G ≤ k) :
    ENNReal.ofReal (2 / 3) ≤ (Prog.eval ans (ccost n) (algo cs c n)).toOuterMeasure
        {x | ∃ χ, x.1 = some χ ∧ IsProperColouring G k χ} ∧
      ∀ x ∈ (Prog.eval ans (ccost n) (algo cs c n)).support,
        (x.2 : ℝ) ≤ n + 2 + 6 * cs * ((n : ℝ) ^ ((5 : ℝ) / 4) * wBound c n ^ ((3 : ℝ) / 2)) := by
  obtain ⟨h1, h2⟩ := quantum_colouring hCh n0 c hPS cs hcs hn hn0 G ans hspec
  refine ⟨h1.trans (MeasureTheory.measure_mono ?_), h2⟩
  rintro x ⟨χ, hx, hχ⟩
  have hkk : maxDeg G + 1 ≤ k := by
    have : ((maxDeg G : ℕ) : ℝ) + 1 ≤ k := by nlinarith
    exact_mod_cast this
  exact ⟨χ, hx, fun v => lt_of_lt_of_le (hχ.1 v) hkk, hχ.2⟩

/-! ## Non-vacuity -/

/-- The ideal answer laws: exact degrees, the lists of step 2, exact conflict neighbours with a usage equal to
the bound of the specification. -/
noncomputable def idealAns (G : SimpleGraph (Fin n)) (cs : ℝ) (c : ℕ) : (q : CQ n) → PMF (CR n q)
  | .degs => PMF.pure (deg G)
  | .lists Δ => listLaw n c Δ
  | .search mode v L => PMF.pure (confNbr G L v,
      ⌊cs * (Real.sqrt (((if mode then deg G v else (candSet L v).card : ℕ) : ℝ) *
          ((confNbr G L v).card + 1)) +
        Real.sqrt ((if mode then deg G v else (candSet L v).card : ℕ) : ℝ) * Real.log n)⌋₊)
  | .pay _ => PMF.pure ()

theorem findAll_pure (cs : ℝ) (hcs : 0 ≤ cs) (N : ℕ) (F : Finset (Fin n)) :
    FindAllSpec cs N F (PMF.pure (F, ⌊cs * (Real.sqrt (N * (F.card + 1)) +
      Real.sqrt N * Real.log n)⌋₊)) := by
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  refine ⟨?_, ?_⟩
  · rw [PMF.toOuterMeasure_pure_apply]
    simp
  · have hb : 0 ≤ cs * (Real.sqrt (N * (F.card + 1)) + Real.sqrt N * Real.log n) := by positivity
    have : ∑' r : Finset (Fin n) × ℕ,
        (PMF.pure (F, ⌊cs * (Real.sqrt (N * (F.card + 1)) + Real.sqrt N * Real.log n)⌋₊)) r *
          (r.2 : ℝ≥0∞) = (⌊cs * (Real.sqrt (N * (F.card + 1)) +
            Real.sqrt N * Real.log n)⌋₊ : ℝ≥0∞) := by
      simp [PMF.pure_apply, tsum_ite_eq]
    rw [this, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.floor_le hb)

/-- **Non-vacuity of the hypotheses.** For every graph the specification `ColSpec` is satisfiable: the ideal
answer laws meet it. -/
theorem colSpec_exists (G : SimpleGraph (Fin n)) (cs : ℝ) (hcs : 0 ≤ cs) (c : ℕ) :
    ColSpec G cs c (idealAns G cs c) :=
  { degs := rfl
    lists := fun _ => rfl
    pay := fun _ => rfl
    nbr := fun v L => by simpa [idealAns] using findAll_pure cs hcs (deg G v) (confNbr G L v)
    adj := fun v L => by simpa [idealAns] using findAll_pure cs hcs (candSet L v).card (confNbr G L v) }

/-- The correctness notion can fail: a constant colouring is not proper on an edge. -/
theorem improper_example : ¬ IsProperColouring (⊤ : SimpleGraph (Fin 2)) 1 (fun _ => 0) := by
  intro h
  exact h.2 0 1 (by decide) rfl

/-- The step-4 colouring is improper when a conflict edge is missing: with the lists `{0}` on an edge and no
conflict edge recorded, the colouring of the (empty) conflict graph is not proper. Hence the exactness of the
searches is needed for the conclusion. -/
theorem colourH_missing_edge :
    ¬ IsProperColouring (⊤ : SimpleGraph (Fin 2)) 1 (colourH (fun _ : Fin 2 => ({0} : Finset ℕ)) (fun _ => ∅)) := by
  intro h
  have hex : ∃ χ : Fin 2 → ℕ, (∀ v, χ v ∈ ({0} : Finset ℕ)) ∧
      ∀ v, ∀ u ∈ (fun _ : Fin 2 => (∅ : Finset (Fin 2))) v, χ u ≠ χ v :=
    ⟨fun _ => 0, by simp, by simp⟩
  have hc : colourH (fun _ : Fin 2 => ({0} : Finset ℕ)) (fun _ => ∅) = hex.choose := by
    unfold colourH
    rw [dif_pos hex]
  rw [hc] at h
  have h0 := hex.choose_spec.1 0
  have h1 := hex.choose_spec.1 1
  simp only [mem_singleton] at h0 h1
  exact h.2 0 1 (by decide) (h0.trans h1.symm)

/-- The palette sparsification event is not trivial: lists of one colour on an edge admit no list colouring. -/
theorem list_colouring_can_fail :
    ¬ ∃ χ : Fin 2 → ℕ, (∀ v, χ v ∈ (fun _ : Fin 2 => ({0} : Finset ℕ)) v) ∧
      ∀ u v, (⊤ : SimpleGraph (Fin 2)).Adj u v → χ u ≠ χ v := by
  rintro ⟨χ, h1, h2⟩
  have h0 := h1 0
  have h1' := h1 1
  simp only [mem_singleton] at h0 h1'
  exact h2 0 1 (by decide) (h0.trans h1'.symm)

/-- The Chernoff bound is a nontrivial statement: for one fair coin, `μ = λ = 1/2`, the bound is below `1`
and the probability `P[X ≥ 1] = 1/2` is positive and below it. -/
theorem chernoff_instance : (1 / 2 : ℝ) ≤ Real.exp (-((1 / 2 : ℝ) ^ 2) / (2 * (1 / 2 + (1 / 2 : ℝ) / 3))) ∧
    Real.exp (-((1 / 2 : ℝ) ^ 2) / (2 * (1 / 2 + (1 / 2 : ℝ) / 3))) < 1 := by
  have h : -((1 / 2 : ℝ) ^ 2) / (2 * (1 / 2 + (1 / 2 : ℝ) / 3)) = -(3 / 16) := by norm_num
  rw [h]
  refine ⟨?_, by
    have := Real.exp_lt_exp.2 (show (-(3 / 16 : ℝ)) < 0 by norm_num)
    rwa [Real.exp_zero] at this⟩
  have := Real.add_one_le_exp (-(3 / 16 : ℝ))
  linarith

end Colouring
