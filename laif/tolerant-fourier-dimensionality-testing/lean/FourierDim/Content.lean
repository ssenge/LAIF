import FourierDim.Upper

/-!
# Non-vacuity of Theorem 1

Exact answer laws meet both specifications for every `f`; there are a yes instance and a no instance; on them
the tester accepts and rejects; and the program that always accepts does not meet the conclusion.
-/

namespace FourierDim

open scoped ENNReal
open QueryModel QueryModel.Prog

variable {n : ℕ}

open Classical in
/-- Exact answers: the estimate is the true mass, and a search run returns an exact conditional sample
whenever the marked mass is positive. -/
noncomputable def exactAns (f : V n → ℝ) : (q : Qry n) → PMF (Ans n q)
  | .est S _ => PMF.pure (mass f (lspan S))
  | .samp S _ =>
      if h : 0 < mass f (lspan S) then
        (PMF.ofFintype (fun s => ENNReal.ofReal (cond f (lspan S) s)) (by
          rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => cond_nonneg _ _, sum_cond h,
            ENNReal.ofReal_one])).map some
      else PMF.pure none

theorem exact_AE (f : V n → ℝ) : AESpec f (exactAns f) := by
  intro S M _
  refine le_of_eq_of_le ?_ (zero_le)
  change (PMF.pure (mass f (lspan S))).toOuterMeasure _ = 0
  rw [PMF.toOuterMeasure_pure_apply, if_neg]
  rw [Set.mem_setOf_eq, not_not, sub_self, abs_zero]
  positivity

theorem exact_search (f : V n → ℝ) : SearchSpec f (exactAns f) := by
  classical
  intro S p hp hpm
  have h : 0 < mass f (lspan S) := lt_of_lt_of_le hp hpm
  refine ⟨1, by norm_num, le_rfl, fun s => ?_, ?_⟩
  · simp only [exactAns, dif_pos h, one_mul]
    rw [PMF.map_apply, tsum_eq_single s]
    · simp [PMF.ofFintype_apply]
    · intro b hb
      rw [if_neg]
      simpa using fun c => hb c.symm
  · simp only [exactAns, dif_pos h, sub_self, ENNReal.ofReal_zero]
    rw [PMF.map_apply]
    simp

/-- The constant function `1`. -/
def fOne : V 2 → ℝ := fun _ => 1

/-- The function with value `−1` exactly at `(1, 1)`. -/
def fAnd : V 2 → ℝ := fun y => if y = (fun _ => 1) then -1 else 1

lemma fOne_sign : IsSign fOne := fun _ => Or.inl rfl

lemma fAnd_sign : IsSign fAnd := fun y => by
  unfold fAnd
  split_ifs
  exacts [Or.inr rfl, Or.inl rfl]

lemma sum_chi' (s : V n) : ∑ y, chi s y = if s = 0 then (2 : ℝ) ^ n else 0 := by
  rw [← sum_chi s]
  exact Finset.sum_congr rfl fun y _ => chi_comm s y

theorem fOne_yes : YesInst fOne 1 0 (1 / 8) := by
  refine ⟨fOne, fOne_sign, ?_, by simp [dist]⟩
  have h : fspan fOne = ⊥ := by
    refine Submodule.span_eq_bot.mpr fun s hs => ?_
    by_contra c
    apply hs
    have := sum_chi' s
    rw [if_neg c] at this
    simp [fhat, fOne, this]
  unfold FDimLE
  rw [h]
  simp

lemma fAnd_hat (s : V 2) : fhat fAnd s ^ 2 = 1 / 4 := by
  classical
  have e : ∑ y, fAnd y * chi s y = (∑ y, chi s y) - 2 * chi s (fun _ => 1) := by
    have : ∀ y, fAnd y * chi s y
        = chi s y - (if y = (fun _ => 1) then 2 * chi s (fun _ => 1) else 0) := by
      intro y
      unfold fAnd
      split_ifs with h
      · rw [h]; ring
      · ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hc : chi s (fun _ => 1) = 1 ∨ chi s (fun _ => 1) = -1 := by
    unfold chi sgn
    split_ifs
    exacts [Or.inl rfl, Or.inr rfl]
  rw [fhat, e, sum_chi']
  split_ifs with h
  · subst h
    have : chi (0 : V 2) (fun _ => 1) = 1 := by rw [chi_comm, chi_zero_right]
    rw [this]; norm_num
  · rcases hc with c | c <;> rw [c] <;> norm_num

theorem fAnd_no : NoInst fAnd 1 (1 / 8) := by
  classical
  intro g hg hdim
  have hY : mass fAnd (fspan g) ≤ 4 * 1 * dist fAnd g := fact_Y fAnd_sign hg (by rw [one_mul])
  have hm : 1 / 2 ≤ mass fAnd (fspan g) := by
    set U := fspan g with hU
    have hcard : (Finset.univ.filter fun s => s ∈ U).card ≤ 2 := by
      have h1 : Fintype.card U = 2 ^ Module.finrank (ZMod 2) U := by
        rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
      rw [← Fintype.card_subtype]
      refine le_trans (le_of_eq (by convert h1)) ?_
      exact (Nat.pow_le_pow_right (by norm_num) hdim).trans_eq (pow_one 2)
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun s : V 2 => s ∈ U)
    have h4 : (Finset.univ : Finset (V 2)).card = 4 := by
      rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num
    have h2 : 2 ≤ (Finset.univ.filter fun s => s ∉ U).card := by omega
    have e : mass fAnd U = ((Finset.univ.filter fun s => s ∉ U).card : ℝ) * (1 / 4) := by
      unfold mass
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add,
        Finset.sum_congr rfl fun s _ => fAnd_hat s, Finset.sum_const, nsmul_eq_mul]
    rw [e]
    have : (2 : ℝ) ≤ ((Finset.univ.filter fun s => s ∉ U).card : ℝ) := by exact_mod_cast h2
    linarith
  linarith

/-- The hypotheses of Theorem 1 hold together on concrete instances, where the tester accepts `fOne` and
rejects `fAnd` with probability at least `2/3`. -/
theorem content_tester :
    ENNReal.ofReal (2 / 3) ≤ (out (exactAns fOne) (tester 2 1 0 (1 / 8))).toOuterMeasure {true} ∧
    ENNReal.ofReal (2 / 3) ≤ (out (exactAns fAnd) (tester 2 1 0 (1 / 8))).toOuterMeasure {false} := by
  have h := fun f hf => tester_correct 2 1 0 (1 / 8) le_rfl le_rfl (by norm_num) (by norm_num) f hf
    (exactAns f) (exact_AE f) (exact_search f)
  exact ⟨(h fOne fOne_sign).1 fOne_yes, (h fAnd fAnd_sign).2 fAnd_no⟩

/-- The program that always accepts does not reject the no instance. -/
theorem content_wrong_tester :
    ¬ ENNReal.ofReal (2 / 3) ≤
      (out (exactAns fAnd) (.pure true : Prog (Qry 2) (Ans 2) Bool)).toOuterMeasure {false} := by
  rw [out_pure, PMF.toOuterMeasure_pure_apply, if_neg (by simp)]
  simp

/-- The conclusion of Theorem 1 fails for the wrong instance: `fAnd` is not accepted with probability at
least `2/3`. -/
theorem content_wrong_instance :
    ¬ ENNReal.ofReal (2 / 3) ≤ (out (exactAns fAnd) (tester 2 1 0 (1 / 8))).toOuterMeasure {true} := by
  intro h
  have h2 := content_tester.2
  have h3 : (out (exactAns fAnd) (tester 2 1 0 (1 / 8))).toOuterMeasure {true}
      + (out (exactAns fAnd) (tester 2 1 0 (1 / 8))).toOuterMeasure {false} ≤ 1 := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add,
      ← (out (exactAns fAnd) (tester 2 1 0 (1 / 8))).tsum_coe]
    refine ENNReal.tsum_le_tsum fun b => ?_
    cases b <;> simp
  have h4 := (add_le_add h h2).trans h3
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one,
    ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h4
  norm_num at h4

end FourierDim
