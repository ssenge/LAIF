import U11P_Generic
import U11T7_Alg

/-!
# Periodized Gaussian noise on a finite torus

Each residue receives the total Gaussian mass of its integer lifts.
The law on the torus is the product over the slots.
-/

open MlweH MlweI

namespace U11P

/-- The mass of the residue class of the centred representative of `x`. -/
noncomputable def gwP (n : ℕ) [NeZero n] (s : ℝ) (x : ZMod n) : ℝ :=
  ∑' k : ℤ, Real.exp (-Real.pi * (((x.valMinAbs : ℝ) + (k : ℝ) * n) / s) ^ 2)

lemma gwP_summable (n : ℕ) [NeZero n] (s : ℝ) (hs : s ≠ 0) (x : ZMod n) :
    Summable fun k : ℤ =>
      Real.exp (-Real.pi * (((x.valMinAbs : ℝ) + (k : ℝ) * n) / s) ^ 2) :=
  summable_gaussian_progression x.valMinAbs n s hs

lemma gwP_pos (n : ℕ) [NeZero n] (s : ℝ) (hs : s ≠ 0) (x : ZMod n) : 0 < gwP n s x :=
  (gwP_summable n s hs x).tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)

/-- At zero width every summand is one, so the series diverges and its totalized sum is zero. -/
lemma gwP_zero_width (n : ℕ) [NeZero n] (x : ZMod n) :
    (¬ Summable fun k : ℤ =>
      Real.exp (-Real.pi * (((x.valMinAbs : ℝ) + (k : ℝ) * n) / 0) ^ 2)) ∧
      gwP n 0 x = 0 := by
  have h : ¬ Summable (fun k : ℤ =>
      Real.exp (-Real.pi * (((x.valMinAbs : ℝ) + (k : ℝ) * n) / 0) ^ 2)) := by
    simp [summable_const_iff]
  exact ⟨h, tsum_eq_zero_of_not_summable h⟩

/-- Negation preserves the mass, including the class of half the modulus. -/
lemma gwP_neg (n : ℕ) [NeZero n] (s : ℝ) (x : ZMod n) : gwP n s (-x) = gwP n s x := by
  by_cases hx : 2 * x.val = n
  · rw [x.neg_eq_self_iff.mpr (Or.inr hx)]
  unfold gwP
  rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun k => ?_
  simp only [Equiv.neg_apply, ZMod.valMinAbs_neg_of_ne_half hx, Int.cast_neg, neg_mul,
    ← neg_add, neg_div, neg_sq]

lemma sum_gwP_pos (n : ℕ) [NeZero n] (s : ℝ) (hs : s ≠ 0) :
    0 < ∑ x : ZMod n, gwP n s x :=
  Finset.sum_pos (fun x _ => gwP_pos n s hs x) Finset.univ_nonempty

/-- The normalized periodized law, extended at width zero by the uniform law. -/
noncomputable def g1P (n : ℕ) [NeZero n] (s : ℝ) (x : ZMod n) : ℝ :=
  if s = 0 then (Fintype.card (ZMod n) : ℝ)⁻¹ else gwP n s x / ∑ y, gwP n s y

lemma g1P_pos (n : ℕ) [NeZero n] (s : ℝ) (x : ZMod n) : 0 < g1P n s x := by
  unfold g1P
  split_ifs with hs
  · exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  · exact div_pos (gwP_pos n s hs x) (sum_gwP_pos n s hs)

lemma sum_g1P (n : ℕ) [NeZero n] (s : ℝ) : ∑ x : ZMod n, g1P n s x = 1 := by
  by_cases hs : s = 0
  · have hc : (0 : ℝ) < Fintype.card (ZMod n) := Nat.cast_pos.mpr Fintype.card_pos
    simp only [g1P, if_pos hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hc.ne'
  · simp only [g1P, if_neg hs, ← Finset.sum_div]
    exact div_self (sum_gwP_pos n s hs).ne'

/-- Independent periodized Gaussian coordinates indexed by `U`. -/
noncomputable def prodLawP (U : Type) [Fintype U] (n : ℕ) [NeZero n] (s : ℝ)
    (f : U → ZMod n) : ℝ :=
  ∏ u, g1P n s (f u)

lemma sum_prodLawP (U : Type) [Fintype U] [DecidableEq U] (n : ℕ) [NeZero n] (s : ℝ) :
    ∑ f : U → ZMod n, prodLawP U n s f = 1 := by
  unfold prodLawP
  rw [MlweI.sum_pi_prod (J := U) (g1P n s), sum_g1P, one_pow]

/-- The residue field, slots and torus of `algC` with periodized product noise. -/
noncomputable def algP (Lr : ℕ) (hL : 0 < Lr) (c q : ℕ) : Alg8 c q :=
  haveI : NeZero (pr q * Lr) := ⟨Nat.mul_ne_zero (pr_fact q).out.ne_zero hL.ne'⟩
  { U11T7.algC Lr hL c q with
    ν := fun α => prodLawP (Ufam c) (pr q * Lr) (α * (pr q * Lr))
    hν0 := fun _ _ => Finset.prod_nonneg fun _ _ => (g1P_pos _ _ _).le
    hνpos := fun _ _ => Finset.prod_pos fun _ _ => g1P_pos _ _ _
    hν1 := fun _ => sum_prodLawP _ _ _
    hνσ := fun α t x => by
      unfold prodLawP
      exact Fintype.prod_equiv (Equiv.mulLeft t⁻¹) _ _ (fun u => rfl) }

/-- Uniform secret and periodized product noise with output predicate `OutW`. -/
noncomputable def dataP (Lr : ℕ) (hL : 0 < Lr) (OutW : ℕ → ℕ → ℝ → ℝ → Prop) : Data8 where
  A := algP Lr hL
  DG := fun c k q m α x =>
    (Fintype.card (Fin k → (algP Lr hL c q).U → (algP Lr hL c q).F) : ℝ)⁻¹ *
      wSmp ((algP Lr hL c q).ν α) x.2
  Y := fun _ _ => 1
  OutW := OutW

end U11P
