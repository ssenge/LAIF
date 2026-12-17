import Targets.Common2
import Units.T13_Lemma13_b1
import U12L12_Lemma12
import U12L19_RdLat
import U12XT10_Ring

/-!
# The norm of an element with bounded power basis coefficients

The quadratic form of the trace matrix is the mean square over the complex embeddings.
The supremum on the unit sphere bounds this form after rescaling.
-/

open Targets U12L12 U12L19 Finset

namespace U12Z

noncomputable section

set_option maxHeartbeats 800000

variable (c : ℕ) [NeZero c]

/-- The absolute discriminant formula in real powers. -/
theorem discrFormula : CycC.DiscrFormula c := by
  unfold CycC.DiscrFormula
  have hd := IsCyclotomicExtension.Rat.natAbs_discr c (Kc c)
  have he : |(NumberField.discr (Kc c) : ℝ)| =
      ((NumberField.discr (Kc c)).natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [he, hd, Nat.cast_div_charZero (Nat.prod_primeFactors_pow_totient_ediv_dvd (NeZero.pos c)),
    Nat.cast_pow, Nat.cast_prod, div_eq_mul_inv, ← Finset.prod_inv_distrib]
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  have hdiv : p - 1 ∣ c.totient := by
    rw [← Nat.totient_prime (Nat.prime_of_mem_primeFactors hp)]
    exact Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
  rw [Nat.cast_pow, ← Real.rpow_natCast, Nat.cast_div_charZero hdiv,
    ← Real.rpow_neg (Nat.cast_nonneg _), neg_div]

lemma form_power (i j : Fin c.totient) :
    (form c (Kc c) (zc c ^ (i : ℕ)) (zc c ^ (j : ℕ)) : ℝ) = gramC c i j := by
  have hz : IsPrimitiveRoot (zc c) c := IsCyclotomicExtension.zeta_spec c ℚ (Kc c)
  have hp : zc c ^ ((i : ℤ) - j) = zc c ^ (i : ℕ) * (zc c ^ (j : ℕ))⁻¹ := by
    rw [zpow_sub₀ (hz.ne_zero (NeZero.ne c)), zpow_natCast, zpow_natCast, div_eq_mul_inv]
  unfold form
  change _ = (Algebra.trace ℚ (Kc c) (zc c ^ ((i : ℤ) - j)) : ℝ) / c.totient
  rw [IsCyclotomicExtension.Rat.finrank c (Kc c), map_pow, cj_root c (Kc c) hz.pow_eq_one,
    inv_pow, hp]
  push_cast
  ring

lemma form_coeff (x : Rc c) :
    (form c (Kc c) x x : ℝ) =
      ∑ i, ∑ j, (coef c x i : ℝ) * gramC c i j * (coef c x j : ℝ) := by
  let v := fun i : Fin c.totient => coef c x i • (zc c ^ (i : ℕ))
  have hex : (x : Kc c) = ∑ i, v i := by
    have h := congrArg (algebraMap (Rc c) (Kc c)) ((pbasis c).sum_repr x)
    rw [map_sum] at h
    refine h.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_zsmul]
    have hi : ((pbasis c i : Rc c) : Kc c) = zc c ^ (i : ℕ) := by
      simp [pbasis, zc] <;> rfl
    exact congrArg (fun z : Kc c => coef c x i • z) hi
  have hL (y : Kc c) : form c (Kc c) (∑ i, v i) y = ∑ i, form c (Kc c) (v i) y := by
    simp only [form, Finset.sum_mul, map_sum, Finset.mul_sum]
  have hR (y : Kc c) : form c (Kc c) y (∑ i, v i) = ∑ i, form c (Kc c) y (v i) := by
    simp only [form, map_sum, Finset.mul_sum]
  rw [hex, hL]
  simp_rw [hR]
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp only [v]
  rw [form_zsmul_left, form_zsmul_right]
  push_cast
  rw [form_power]
  ring

lemma gram_symm (i j : Fin c.totient) : gramC c i j = gramC c j i := by
  rw [← form_power, ← form_power, form_symm c (Kc c)]

/-- The quadratic form of the power basis is bounded by the largest
eigenvalue times the squared Euclidean norm of the coefficients. -/
lemma gram_le (a : Fin c.totient → ℝ) (ha : 0 < ∑ i, a i ^ 2) :
    ∑ i, ∑ j, a i * gramC c i j * a j ≤ tauC c ^ 2 * ∑ i, a i ^ 2 := by
  let r := Real.sqrt (∑ i, a i ^ 2)
  have hr : 0 < r := Real.sqrt_pos.2 ha
  have hr2 : r ^ 2 = ∑ i, a i ^ 2 := Real.sq_sqrt ha.le
  let v := fun i => a i / r
  have hv : ∑ i, v i ^ 2 = 1 := by
    simp only [v, div_pow, ← Finset.sum_div]
    rw [hr2, div_self ha.ne']
  have hu : ∑ i, ∑ j, v i * gramC c i j * v j ≤ CycC.tauSq (gramC c) := by
    unfold CycC.tauSq
    refine le_csSup ?_ ⟨v, hv, rfl⟩
    refine ⟨∑ i, ∑ j, |gramC c i j|, ?_⟩
    rintro t ⟨w, hw, rfl⟩
    have hb (i : Fin c.totient) : ∑ j, |gramC c i j| ≤ ∑ k, ∑ j, |gramC c k j| :=
      Finset.single_le_sum (f := fun k => ∑ j, |gramC c k j|)
        (fun k _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)
    simpa only [hw, mul_one] using CycC.quad_le_rowsum _ (gram_symm c) _ hb w
  have he : (∑ i, ∑ j, a i * gramC c i j * a j) / r ^ 2 =
      ∑ i, ∑ j, v i * gramC c i j * v j := by
    simp only [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only [v]
    field_simp <;> ring
  have ht : CycC.tauSq (gramC c) ≤ tauC c ^ 2 := by
    unfold tauC
    rw [Real.sq_sqrt']
    exact le_max_left _ _
  rw [← hr2]
  exact (div_le_iff₀ (by positivity : 0 < r ^ 2)).mp (he.le.trans (hu.trans ht))

lemma coef_ext {x y : Rc c} (h : ∀ i, coef c x i = coef c y i) : x = y := by
  apply (pbasis c).repr.injective
  exact Finsupp.ext h

/-- An ideal containing a nonzero element with coefficient bound 2B has norm
at most (2B τ √n)ⁿ. -/
theorem small_norm (I : Ideal (Rc c)) (x : Rc c) (hx : x ≠ 0) (hI : x ∈ I)
    (B : ℕ) (hb : CoefBound c (2 * B) x) :
    (Ideal.absNorm I : ℝ) ≤ (2 * (B : ℝ) * tauC c * Real.sqrt c.totient) ^ c.totient := by
  let a := fun i => (coef c x i : ℝ)
  have ha : 0 < ∑ i, a i ^ 2 := by
    have h : ∃ i, coef c x i ≠ 0 := by
      by_contra! h
      exact hx (coef_ext c fun i => by rw [h]; simp [coef])
    obtain ⟨i, hi⟩ := h
    apply Finset.sum_pos' (fun j _ => sq_nonneg _)
    have hai : a i ≠ 0 := by
      dsimp only [a]
      exact_mod_cast hi
    exact ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hai⟩
  have hsum : ∑ i, a i ^ 2 ≤ (c.totient : ℝ) * (2 * B : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin c.totient, (2 * B : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h : |a i| ≤ (2 * B : ℝ) := by
          dsimp only [a]
          exact_mod_cast hb i
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = _ := by simp
  let t := (form c (Kc c) x x : ℝ)
  have ht : 0 ≤ t := by
    have hx' : (x : Kc c) ≠ 0 := fun h => hx (Subtype.ext h)
    dsimp only [t]
    exact_mod_cast (form_self_pos c (Kc c) hx').le
  have hcard : Fintype.card (Kc c →+* ℂ) = c.totient := by
    rw [NumberField.Embeddings.card, IsCyclotomicExtension.Rat.finrank c (Kc c)]
  have he : Real.sqrt t ^ 2 =
      (∑ σ : Kc c →+* ℂ, ‖σ x‖ ^ 2) / Fintype.card (Kc c →+* ℂ) := by
    rw [Real.sq_sqrt ht, hcard]
    dsimp only [t]
    rw [form_self_real, IsCyclotomicExtension.Rat.finrank c (Kc c)]
    have hs : (∑ σ : Kc c →+* ℂ, ‖σ x‖ ^ 2) = ∑ σ : Kc c →ₐ[ℚ] ℂ, ‖σ x‖ ^ 2 :=
      Fintype.sum_equiv (RingHom.equivRatAlgHom (Kc c) ℂ) _ _ (fun σ => rfl)
    rw [hs]
    ring
  have h := U12XT10.absNorm_le_of_mem I x hx hI _ (Real.sqrt_nonneg _) he
  rw [hcard] at h
  refine h.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ _)
  have hτ : 0 ≤ tauC c := Real.sqrt_nonneg _
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  dsimp only [t]
  rw [form_coeff]
  refine (gram_le c a ha).trans ((mul_le_mul_of_nonneg_left hsum (sq_nonneg _)).trans ?_)
  rw [mul_pow _ (Real.sqrt (c.totient : ℝ)), Real.sq_sqrt (Nat.cast_nonneg _)]
  exact le_of_eq (by ring)

end
end U12Z
