import Expectiminimax.Model
import Expectiminimax.Norm

/-!
# The weighted positive adversary bound for a relation

A relation between inputs with value `false` and inputs with value `true`, in which every `false` input is
related to at least `m` inputs, every `true` input to at least `m'` inputs, and at most `lx`, respectively
`ly`, related inputs differ from a given one in a given position, gives `Adv± ≥ √(m m' / (lx ly))`
[4, 5].
-/

namespace Expectiminimax

open Finset Matrix
open scoped Matrix.Norms.L2Operator
open Classical

/-- The symmetrized `0/1` relation matrix. -/
noncomputable def relMat {ι : Type} [Fintype ι] (F : PFun ι) (R : (ι → Bool) → (ι → Bool) → Prop) :
    Matrix F.dom F.dom ℝ :=
  Matrix.of fun x y => if R x.1 y.1 ∨ R y.1 x.1 then 1 else 0

theorem relMat_mulVec {ι : Type} [Fintype ι] (F : PFun ι) (R : (ι → Bool) → (ι → Bool) → Prop)
    (S : Finset (ι → Bool)) (r : F.dom) :
    (relMat F R *ᵥ (fun s : F.dom => if s.1 ∈ S then (1 : ℝ) else 0)) r
      = ∑ s ∈ F.dom, if (R r.1 s ∨ R s r.1) ∧ s ∈ S then (1 : ℝ) else 0 := by
  simp only [Matrix.mulVec, dotProduct, relMat, Matrix.of_apply]
  rw [← Finset.sum_coe_sort F.dom (fun s => if (R r.1 s ∨ R s r.1) ∧ s ∈ S then (1 : ℝ) else 0)]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  by_cases h1 : R r.1 s.1 ∨ R s.1 r.1 <;> by_cases h2 : s.1 ∈ S <;> simp [h1, h2]

theorem relMat_norm_lower {ι : Type} [Fintype ι] (F : PFun ι) (R : (ι → Bool) → (ι → Bool) → Prop)
    (S T : Finset (ι → Bool)) (hS : S ⊆ F.dom) (hT : T ⊆ F.dom) (c : ℝ) (hc : 0 ≤ c)
    (hrow : ∀ x ∈ S, c ≤ ∑ s ∈ F.dom, if (R x s ∨ R s x) ∧ s ∈ T then (1 : ℝ) else 0) :
    c ^ 2 * S.card ≤ ‖relMat F R‖ ^ 2 * T.card := by
  classical
  have hmv := sq_mulVec_le (relMat F R) (fun s : F.dom => if s.1 ∈ T then (1 : ℝ) else 0)
  have hR : ∑ s : F.dom, (if s.1 ∈ T then (1 : ℝ) else 0) ^ 2 = T.card := by
    rw [Finset.sum_coe_sort F.dom (fun s => (if s ∈ T then (1 : ℝ) else 0) ^ 2)]
    calc ∑ s ∈ F.dom, (if s ∈ T then (1 : ℝ) else 0) ^ 2
        = ∑ s ∈ F.dom, if s ∈ T then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl (fun s _ => ?_); split_ifs <;> simp
      _ = T.card := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hT]; simp
  rw [hR] at hmv
  have hL : ∑ r : F.dom, (relMat F R *ᵥ (fun s : F.dom => if s.1 ∈ T then (1 : ℝ) else 0)) r ^ 2
      = ∑ r ∈ F.dom, (∑ s ∈ F.dom, if (R r s ∨ R s r) ∧ s ∈ T then (1 : ℝ) else 0) ^ 2 := by
    rw [← Finset.sum_coe_sort F.dom (fun r => (∑ s ∈ F.dom, if (R r s ∨ R s r) ∧ s ∈ T then (1 : ℝ) else 0) ^ 2)]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [relMat_mulVec]
  rw [hL] at hmv
  calc c ^ 2 * S.card = ∑ r ∈ S, c ^ 2 := by simp [mul_comm]
    _ ≤ ∑ r ∈ S, (∑ s ∈ F.dom, if (R r s ∨ R s r) ∧ s ∈ T then (1 : ℝ) else 0) ^ 2 :=
        Finset.sum_le_sum (fun r hr => pow_le_pow_left₀ hc (hrow r hr) 2)
    _ ≤ ∑ r ∈ F.dom, (∑ s ∈ F.dom, if (R r s ∨ R s r) ∧ s ∈ T then (1 : ℝ) else 0) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := hmv


theorem adv_of_relation {ι : Type} [Fintype ι] (F : PFun ι) (X Y : Finset (ι → Bool))
    (R : (ι → Bool) → (ι → Bool) → Prop)
    (hXd : X ⊆ F.dom) (hYd : Y ⊆ F.dom) (hX : ∀ x ∈ X, F.f x = false) (hY : ∀ y ∈ Y, F.f y = true)
    (hR : ∀ x y, R x y → x ∈ X ∧ y ∈ Y) (m m' lx ly : ℝ)
    (hm : 0 < m) (hm' : 0 < m') (hlx : 0 < lx) (hly : 0 < ly) (hXn : X.Nonempty)
    (h1 : ∀ x ∈ X, m ≤ ((Y.filter (R x)).card : ℝ))
    (h2 : ∀ y ∈ Y, m' ≤ ((X.filter (fun x => R x y)).card : ℝ))
    (h3 : ∀ x ∈ X, ∀ i, (((Y.filter (R x)).filter (fun y => x i ≠ y i)).card : ℝ) ≤ lx)
    (h4 : ∀ y ∈ Y, ∀ i, (((X.filter (fun x => R x y)).filter (fun x => x i ≠ y i)).card : ℝ) ≤ ly) :
    AdvAtLeast F (Real.sqrt (m * m' / (lx * ly))) := by
  intro r' hr' hr'pos
  have hXYd : ∀ x, x ∈ X → x ∉ Y := by
    intro x hx hy; have := hX x hx; have := hY x hy; simp_all
  obtain ⟨x0, hx0⟩ := hXn
  obtain ⟨y0, hy0, hRxy0⟩ : ∃ y0 ∈ Y, R x0 y0 := by
    have hc : 0 < (Y.filter (R x0)).card := by
      have : (0 : ℝ) < ((Y.filter (R x0)).card : ℝ) := lt_of_lt_of_le hm (h1 x0 hx0)
      exact_mod_cast this
    obtain ⟨y, hy⟩ := Finset.card_pos.1 hc
    exact ⟨y, (Finset.mem_filter.1 hy).1, (Finset.mem_filter.1 hy).2⟩
  have hXpos : (0 : ℝ) < X.card := by exact_mod_cast Finset.card_pos.2 ⟨x0, hx0⟩
  have hYpos : (0 : ℝ) < Y.card := by exact_mod_cast Finset.card_pos.2 ⟨y0, hy0⟩
  have hRfl' : ∀ x y, R x y → F.f x = false ∧ F.f y = true := fun x y h =>
    ⟨hX x (hR x y h).1, hY y (hR x y h).2⟩
  refine ⟨relMat F R, ⟨?_, ?_, ?_⟩, ?_⟩
  · ext x y
    simp only [Matrix.transpose_apply, relMat, Matrix.of_apply]
    simp only [or_comm]
  · intro x y hxy
    simp only [relMat, Matrix.of_apply]
    rw [if_neg]
    rintro (h | h)
    · have := hRfl' x.1 y.1 h; simp_all
    · have := hRfl' y.1 x.1 h; simp_all
  · intro h
    have := congrFun (congrFun h ⟨x0, hXd hx0⟩) ⟨y0, hYd hy0⟩
    simp [relMat, hRxy0] at this
  · intro i
    -- lower bound of the norm
    have rowX : ∀ x ∈ X, m ≤ ∑ s ∈ F.dom, if (R x s ∨ R s x) ∧ s ∈ Y then (1 : ℝ) else 0 := by
      intro x hx
      refine (h1 x hx).trans ?_
      calc ((Y.filter (R x)).card : ℝ) = ∑ s ∈ Y.filter (R x), (1 : ℝ) := by simp
        _ = ∑ s ∈ Y.filter (R x), (if (R x s ∨ R s x) ∧ s ∈ Y then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl (fun s hs => ?_)
            have := Finset.mem_filter.1 hs
            rw [if_pos ⟨Or.inl this.2, this.1⟩]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
            (fun s hs => hYd (Finset.mem_filter.1 hs).1)
            (fun _ _ _ => by split_ifs <;> norm_num)
    have rowY : ∀ y ∈ Y, m' ≤ ∑ s ∈ F.dom, if (R y s ∨ R s y) ∧ s ∈ X then (1 : ℝ) else 0 := by
      intro y hy
      refine (h2 y hy).trans ?_
      calc ((X.filter (fun x => R x y)).card : ℝ) = ∑ s ∈ X.filter (fun x => R x y), (1 : ℝ) := by simp
        _ = ∑ s ∈ X.filter (fun x => R x y), (if (R y s ∨ R s y) ∧ s ∈ X then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl (fun s hs => ?_)
            have := Finset.mem_filter.1 hs
            rw [if_pos ⟨Or.inr this.2, this.1⟩]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
            (fun s hs => hXd (Finset.mem_filter.1 hs).1)
            (fun _ _ _ => by split_ifs <;> norm_num)
    have n1 := relMat_norm_lower F R X Y hXd hYd m hm.le rowX
    have n2 := relMat_norm_lower F R Y X hYd hXd m' hm'.le rowY
    set N := ‖relMat F R‖ with hN
    have hN0 : 0 ≤ N := norm_nonneg _
    have hprod : m * m' ≤ N ^ 2 := by
      have h3' : (m * m') ^ 2 * (X.card * Y.card) ≤ (N ^ 2) ^ 2 * (X.card * Y.card) := by
        calc (m * m') ^ 2 * (X.card * Y.card) = (m ^ 2 * X.card) * (m' ^ 2 * Y.card) := by ring
          _ ≤ (N ^ 2 * Y.card) * (N ^ 2 * X.card) :=
              mul_le_mul n1 n2 (by positivity) (by positivity)
          _ = (N ^ 2) ^ 2 * (X.card * Y.card) := by ring
      have := le_of_mul_le_mul_right h3' (by positivity)
      exact le_of_sq_le_sq this (by positivity)
    have hlow : Real.sqrt (m * m') ≤ N := Real.sqrt_le_iff.2 ⟨hN0, hprod⟩
    -- upper bound for the mask
    have hdegX : ∀ r : F.dom, r.1 ∈ X → (∑ t : F.dom, (PFun.maskAt F (relMat F R) i) r t) ≤ lx := by
      intro r hr
      have e : (∑ t : F.dom, (PFun.maskAt F (relMat F R) i) r t)
          = ∑ t ∈ F.dom, if (R r.1 t ∨ R t r.1) ∧ r.1 i ≠ t i then (1 : ℝ) else 0 := by
        rw [← Finset.sum_coe_sort F.dom (fun t => if (R r.1 t ∨ R t r.1) ∧ r.1 i ≠ t i then (1 : ℝ) else 0)]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        simp only [PFun.maskAt, relMat, Matrix.of_apply]
        by_cases h1 : R r.1 t.1 ∨ R t.1 r.1 <;> by_cases h2 : r.1 i ≠ t.1 i <;> simp [h1, h2]
      rw [e, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      refine le_trans ?_ (h3 r.1 hr i)
      exact_mod_cast Finset.card_le_card (fun t ht => by
        have ht' := Finset.mem_filter.1 ht
        obtain ⟨hh, hne⟩ := ht'.2
        have hRt : R r.1 t := by
          rcases hh with h | h
          · exact h
          · exact absurd (hR t r.1 h).2 (hXYd _ hr)
        exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨(hR _ _ hRt).2, hRt⟩, hne⟩)
    have hdegY : ∀ r : F.dom, r.1 ∈ Y → (∑ t : F.dom, (PFun.maskAt F (relMat F R) i) r t) ≤ ly := by
      intro r hr
      have e : (∑ t : F.dom, (PFun.maskAt F (relMat F R) i) r t)
          = ∑ t ∈ F.dom, if (R r.1 t ∨ R t r.1) ∧ r.1 i ≠ t i then (1 : ℝ) else 0 := by
        rw [← Finset.sum_coe_sort F.dom (fun t => if (R r.1 t ∨ R t r.1) ∧ r.1 i ≠ t i then (1 : ℝ) else 0)]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        simp only [PFun.maskAt, relMat, Matrix.of_apply]
        by_cases h1 : R r.1 t.1 ∨ R t.1 r.1 <;> by_cases h2 : r.1 i ≠ t.1 i <;> simp [h1, h2]
      rw [e, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      refine le_trans ?_ (h4 r.1 hr i)
      exact_mod_cast Finset.card_le_card (fun t ht => by
        have ht' := Finset.mem_filter.1 ht
        obtain ⟨hh, hne⟩ := ht'.2
        have hRt : R t r.1 := by
          rcases hh with h | h
          · exact absurd (hR r.1 t h).1 (fun hx => hXYd _ hx hr)
          · exact h
        exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨(hR _ _ hRt).1, hRt⟩, fun e => hne e.symm⟩)
    have hsch : ‖PFun.maskAt F (relMat F R) i‖ ≤ Real.sqrt (lx * ly) := by
      refine norm_le_schur _ ?_ ?_ (lx * ly) (by positivity) ?_
      · ext x y
        simp only [Matrix.transpose_apply, PFun.maskAt, relMat, Matrix.of_apply]
        by_cases h1 : R x.1 y.1 ∨ R y.1 x.1
        · by_cases h2 : x.1 i ≠ y.1 i
          · simp [h1, h2, or_comm, ne_comm]
          · simp [h2, ne_comm]
        · simp [or_comm] at h1 ⊢; simp [h1]
      · intro r s
        simp only [PFun.maskAt, relMat, Matrix.of_apply]
        split_ifs <;> simp
      · intro r s hrs
        simp only [PFun.maskAt, relMat, Matrix.of_apply] at hrs
        have hnn : ∀ a b : F.dom, 0 ≤ (PFun.maskAt F (relMat F R) i) a b := by
          intro a b; simp only [PFun.maskAt, relMat, Matrix.of_apply]; split_ifs <;> norm_num
        have hnnsum : ∀ a : F.dom, 0 ≤ ∑ t : F.dom, (PFun.maskAt F (relMat F R) i) a t :=
          fun a => Finset.sum_nonneg (fun t _ => hnn a t)
        by_cases hc : R r.1 s.1
        · exact mul_le_mul (hdegX r (hR _ _ hc).1) (hdegY s (hR _ _ hc).2) (hnnsum s) hlx.le
        · have hc' : R s.1 r.1 := by
            by_contra hc2
            simp [hc, hc2] at hrs
          calc (∑ t : F.dom, (PFun.maskAt F (relMat F R) i) r t) * (∑ t : F.dom, (PFun.maskAt F (relMat F R) i) s t)
              ≤ ly * lx := mul_le_mul (hdegY r (hR _ _ hc').2) (hdegX s (hR _ _ hc').1) (hnnsum s) hly.le
            _ = lx * ly := mul_comm _ _
    calc r' * ‖PFun.maskAt F (relMat F R) i‖ ≤ Real.sqrt (m * m' / (lx * ly)) * Real.sqrt (lx * ly) :=
          mul_le_mul hr'.le hsch (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt (m * m') := by
          rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ (by positivity)]
      _ ≤ N := hlow

end Expectiminimax
