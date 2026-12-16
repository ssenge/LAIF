import U12L17_Descent

/-!
# Lemma 17: a concrete instance and a failing case

`F' = F = ℚ`, `O = ℤ`, `M = O`, `T'(x, y) = x y`, basis `b_0 = 1`, `b*_0 = 1`.
-/

open NumberField

namespace U12L17

instance : @IsScalarTower (𝓞 ℚ) (𝓞 ℚ) (𝓞 ℚ)
    (@Algebra.toSMul (𝓞 ℚ) (𝓞 ℚ) _ _ (NumberField.inst_ringOfIntegersAlgebra (K := ℚ) (L := ℚ)))
    inferInstance inferInstance :=
  ⟨fun a b c => by
    show (algebraMap (𝓞 ℚ) (𝓞 ℚ) a * b) * c = algebraMap (𝓞 ℚ) (𝓞 ℚ) a * (b * c)
    rw [mul_assoc]⟩

/-- The `ℤ`-basis `{1}` of `O_ℚ`. -/
noncomputable def qBasis : ZBasis ℚ Unit where
  b := Module.Basis.singleton Unit ℚ
  bO := fun _ => 1
  coe_bO := fun _ => by simp
  span := fun x => by
    refine ⟨fun _ => Rat.ringOfIntegersEquiv x, ?_⟩
    have h1 := Rat.ringOfIntegersEquiv.symm_apply_apply x
    have h2 := map_intCast Rat.ringOfIntegersEquiv.symm (Rat.ringOfIntegersEquiv x)
    simp only [Finset.univ_unique, Finset.sum_singleton, zsmul_eq_mul, mul_one]
    rw [← h2]; exact h1.symm

lemma qBasis_dual (j : Unit) : qBasis.dual j = 1 := by
  have h := qBasis.tr_dual_b j j
  have e : qBasis.b j = 1 := by simp [qBasis]
  rw [e] at h
  simpa using h

/-- The form `T'(x, y) = x y` on `M = O_ℚ`. -/
noncomputable def mulForm : 𝓞 ℚ →ₗ[𝓞 ℚ] 𝓞 ℚ →ₗ[𝓞 ℚ] 𝓞 ℚ := LinearMap.mul (𝓞 ℚ) (𝓞 ℚ)

lemma descT_instance (d : ℚ) (x y : 𝓞 ℚ) :
    descT qBasis mulForm d x y = d ^ 2 * ((x : ℚ) * y) := by
  simp only [descT, qBasis_dual, tF, mulForm]
  simp [qBasis]

/-- All hypotheses of Lemma 17 hold in the instance with `d = 1`, and the conclusions are visible. -/
theorem lemma17_instance :
    (∀ x y : 𝓞 ℚ, mulForm x y = mulForm y x) ∧
    (∀ j : Unit, ∃ o : 𝓞 ℚ, (o : ℚ) = ((1 : ℤ) : ℚ) * qBasis.dual j) ∧
    (∀ x y : 𝓞 ℚ, ∃ o : 𝓞 ℚ, (o : ℚ) = descT qBasis mulForm ((1 : ℤ) : ℚ) x y) := by
  refine ⟨fun x y => mul_comm x y, fun j => ⟨1, by simp [qBasis_dual]⟩, ?_⟩
  exact fun x y => descT_mem qBasis mulForm _ (fun j => ⟨1, by simp [qBasis_dual]⟩) x y

/-- Without `d b*_j ∈ O` the integrality conclusion fails: `d = 1/2`, `x = y = 1` gives `T = 1/4`. -/
theorem lemma17_needs_integral_d :
    ¬ ∃ o : 𝓞 ℚ, (o : ℚ) = descT qBasis mulForm (1 / 2 : ℚ) 1 1 := by
  rintro ⟨o, ho⟩
  rw [descT_instance] at ho
  obtain ⟨n, hn⟩ := Rat.ringOfIntegersEquiv.symm.surjective o
  have : ((Rat.ringOfIntegersEquiv.symm n : 𝓞 ℚ) : ℚ) = (n : ℚ) := by simp
  rw [← hn, this] at ho
  simp at ho
  have h4 : (4 : ℚ) * n = 1 := by linarith
  have : (4 * n : ℤ) = 1 := by exact_mod_cast h4
  omega

end U12L17
