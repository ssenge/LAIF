import LatentRotation.Energy

/-! # Jacobians of worlds, and a family of worlds with two latents -/

open MeasureTheory ProbabilityTheory Matrix Finset

namespace LatentRotation

section General

variable {R K : Type*} [Fintype R] [Fintype K] [DecidableEq K]

theorem hasFDerivAt_additive (φ : R → K → ℝ → ℝ) (z : K → ℝ) (h : ∀ r i, DifferentiableAt ℝ (φ r i) (z i)) :
    HasFDerivAt (additive φ) (ContinuousLinearMap.pi fun r => ∑ i, deriv (φ r i) (z i) •
      (ContinuousLinearMap.proj i : (K → ℝ) →L[ℝ] ℝ)) z := by
  refine hasFDerivAt_pi.2 fun r => ?_
  have h1 : ∀ i ∈ (univ : Finset K), HasFDerivAt (fun y : K → ℝ => φ r i (y i)) (deriv (φ r i) (z i) •
      (ContinuousLinearMap.proj i : (K → ℝ) →L[ℝ] ℝ)) z := fun i _ =>
    (h r i).hasDerivAt.comp_hasFDerivAt z (hasFDerivAt_apply i z)
  exact HasFDerivAt.fun_sum h1

theorem jac_additive (φ : R → K → ℝ → ℝ) (z : K → ℝ) (h : ∀ r i, DifferentiableAt ℝ (φ r i) (z i)) :
    jac (additive φ) z = Matrix.of fun r k => deriv (φ r k) (z k) := by
  ext r k
  simp [jac, (hasFDerivAt_additive φ z h).fderiv, Pi.single_apply]

/-- With respect to `h = Q z` the Jacobian of the observed variables is `D z * Qᵀ`. -/
theorem jac_rotated {x : (K → ℝ) → R → ℝ} {Q : Matrix K K ℝ} (hQ : Q ∈ orthogonalGroup K ℝ) {z : K → ℝ}
    (hx : DifferentiableAt ℝ x z) : jac (fun h => x (Qᵀ *ᵥ h)) (Q *ᵥ z) = jac x z * Qᵀ := by
  set L : (K → ℝ) →L[ℝ] (K → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin Qᵀ) with hL
  have hLa : ∀ h, L h = Qᵀ *ᵥ h := fun h => rfl
  have hz : L (Q *ᵥ z) = z := by
    rw [hLa, mulVec_mulVec, (mem_orthogonalGroup_iff' _ _).1 hQ, one_mulVec]
  have h1 : HasFDerivAt x (fderiv ℝ x z) (L (Q *ᵥ z)) := by rw [hz]; exact hx.hasFDerivAt
  have h2 : HasFDerivAt (fun h => x (Qᵀ *ᵥ h)) ((fderiv ℝ x z).comp L) (Q *ᵥ z) :=
    h1.comp (Q *ᵥ z) L.hasFDerivAt
  ext r i
  have h3 : L (Pi.single i 1) = ∑ k, Q i k • (Pi.single k 1 : K → ℝ) := by
    funext j
    rw [hLa]
    simp [Pi.single_apply]
  simp only [jac, Matrix.of_apply, h2.fderiv, ContinuousLinearMap.comp_apply, h3, map_sum, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
  exact sum_congr rfl fun k _ => mul_comm _ _

end General

/-! ## Two latents -/

variable {S B C : Type*}

/-- Observed variables `α_r (Ψ(z₁) + ρ Ψ(z₂))`, `β_r z₁` and `γ_r z₂`. -/
def world (Ψ : ℝ → ℝ) (α : S → ℝ) (ρ : ℝ) (β : B → ℝ) (γ : C → ℝ) (z : Fin 2 → ℝ) : S ⊕ (B ⊕ C) → ℝ :=
  Sum.elim (fun r => α r * (Ψ (z 0) + ρ * Ψ (z 1))) (Sum.elim (fun r => β r * z 0) fun r => γ r * z 1)

/-- The Jacobian of `world` in terms of the derivatives `e₁`, `e₂` of `Ψ` at `z₁`, `z₂`. -/
def sJ (α : S → ℝ) (ρ : ℝ) (β : B → ℝ) (γ : C → ℝ) (e₁ e₂ : ℝ) : Matrix (S ⊕ (B ⊕ C)) (Fin 2) ℝ :=
  Matrix.of (Sum.elim (fun r => ![α r * e₁, α r * (ρ * e₂)]) (Sum.elim (fun r => ![β r, 0]) fun r => ![0, γ r]))

/-- `x` determines `z`. -/
theorem world_injective [Nonempty B] [Nonempty C] (Ψ : ℝ → ℝ) (α : S → ℝ) (ρ : ℝ) {β : B → ℝ} {γ : C → ℝ}
    (hβ : ∀ r, β r ≠ 0) (hγ : ∀ r, γ r ≠ 0) : Function.Injective (world Ψ α ρ β γ) := by
  intro z z' h
  obtain ⟨b⟩ := ‹Nonempty B›
  obtain ⟨c⟩ := ‹Nonempty C›
  have h1 : β b * z 0 = β b * z' 0 := congrFun h (Sum.inr (Sum.inl b))
  have h2 : γ c * z 1 = γ c * z' 1 := congrFun h (Sum.inr (Sum.inr c))
  funext i
  fin_cases i
  · exact mul_left_cancel₀ (hβ b) h1
  · exact mul_left_cancel₀ (hγ c) h2

variable [Fintype S] [Fintype B] [Fintype C]

theorem world_jac (Ψ : ℝ → ℝ) (α : S → ℝ) (ρ : ℝ) (β : B → ℝ) (γ : C → ℝ) {z : Fin 2 → ℝ}
    (h : ∀ i, DifferentiableAt ℝ Ψ (z i)) : DifferentiableAt ℝ (world Ψ α ρ β γ) z ∧
      jac (world Ψ α ρ β γ) z = sJ α ρ β γ (deriv Ψ (z 0)) (deriv Ψ (z 1)) := by
  set φ : S ⊕ (B ⊕ C) → Fin 2 → ℝ → ℝ := Sum.elim (fun r => ![fun t => α r * Ψ t, fun t => α r * (ρ * Ψ t)])
    (Sum.elim (fun r => ![fun t => β r * t, fun _ => 0]) fun r => ![fun _ => 0, fun t => γ r * t]) with hφ
  have e : world Ψ α ρ β γ = additive φ := by
    funext z r
    rcases r with r | r | r <;> simp [world, additive, hφ, Fin.sum_univ_two]
    ring
  have hd : ∀ r i, DifferentiableAt ℝ (φ r i) (z i) := by
    have h0 := h 0
    have h1 := h 1
    intro r i
    rcases r with r | r | r <;> fin_cases i <;> simp only [hφ] <;> simp <;> fun_prop
  rw [e]
  refine ⟨(hasFDerivAt_additive φ z hd).differentiableAt, ?_⟩
  rw [jac_additive φ z hd]
  ext r i
  rcases r with r | r | r <;> fin_cases i <;> simp [hφ, sJ]

/-- `ψ` takes the values `a` and `b`, and takes the other one at `-t`. -/
def TwoVal (ψ : ℝ → ℝ) (a b : ℝ) : Prop := ∀ t, t ≠ 0 → (ψ t = a ∧ ψ (-t) = b) ∨ (ψ t = b ∧ ψ (-t) = a)

section Coin

variable {ν : Fin 2 → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)] [∀ i, NullSingletonClass (ν i)]

omit [∀ i, IsProbabilityMeasure (ν i)] in
theorem ae_ne [∀ i, SigmaFinite (ν i)] : ∀ᵐ z ∂(Measure.pi ν), ∀ i, z i ≠ 0 :=
  ae_all_iff.2 fun i => Measure.ae_eval_ne (μ := ν) i 0

variable (hs : ∀ i, (ν i).map (fun t => -t) = ν i) {ψ : ℝ → ℝ} {a b : ℝ} (hψm : Measurable ψ) (hψ : TwoVal ψ a b)
include hs hψm hψ

/-- For independent symmetric `z₁`, `z₂` without atoms, `ψ(z₁)` and `ψ(z₂)` are independent and take each of the values
`a` and `b` with probability 1/2. -/
theorem coin_int (g : ℝ → ℝ → ℝ) (hg : Continuous fun p : ℝ × ℝ => g p.1 p.2) :
    Integrable (fun z : Fin 2 → ℝ => g (ψ (z 0)) (ψ (z 1))) (Measure.pi ν) ∧
      ∫ z, g (ψ (z 0)) (ψ (z 1)) ∂(Measure.pi ν) = (g a a + g a b + g b a + g b b) / 4 := by
  set f : (Fin 2 → ℝ) → ℝ := fun z => g (ψ (z 0)) (ψ (z 1)) with hf
  have hfm : Measurable f := hg.measurable.comp
    ((hψm.comp (measurable_pi_apply 0)).prodMk (hψm.comp (measurable_pi_apply 1)))
  have hfi : Integrable f (Measure.pi ν) := by
    refine Integrable.of_bound hfm.aestronglyMeasurable (|g a a| + |g a b| + |g b a| + |g b b|) ?_
    filter_upwards [ae_ne (ν := ν)] with z hz
    have h1 := abs_nonneg (g a a)
    have h2 := abs_nonneg (g a b)
    have h3 := abs_nonneg (g b a)
    have h4 := abs_nonneg (g b b)
    rw [Real.norm_eq_abs]
    simp only [hf]
    rcases hψ (z 0) (hz 0) with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases hψ (z 1) (hz 1) with ⟨h', _⟩ | ⟨h', _⟩ <;>
      rw [h, h'] <;> linarith
  refine ⟨hfi, ?_⟩
  have hmp : ∀ s : Fin 2 → Bool, MeasurePreserving (fun (z : Fin 2 → ℝ) i => if s i then -z i else z i)
      (Measure.pi ν) (Measure.pi ν) := fun s => by
    refine measurePreserving_pi ν ν (f := fun i t => if s i then -t else t) fun i => ?_
    cases hsi : s i
    · have h : (fun t : ℝ => if s i then -t else t) = id := by funext t; simp [hsi]
      have h' : MeasurePreserving (fun t : ℝ => if s i then -t else t) (ν i) (ν i) := by
        rw [h]; exact MeasurePreserving.id (ν i)
      simpa only [hsi] using h'
    · simpa using (⟨measurable_neg, hs i⟩ : MeasurePreserving (fun t : ℝ => -t) (ν i) (ν i))
  have hi : ∀ s : Fin 2 → Bool, Integrable (fun z : Fin 2 → ℝ => f fun i => if s i then -z i else z i)
      (Measure.pi ν) := fun s => (hmp s).integrable_comp_of_integrable hfi
  have he : ∀ s : Fin 2 → Bool, ∫ z, f (fun i => if s i then -z i else z i) ∂(Measure.pi ν) = ∫ z, f z ∂(Measure.pi ν) := by
    intro s
    have h := integral_map (μ := Measure.pi ν) (hmp s).measurable.aemeasurable (f := f)
      (by rw [(hmp s).map_eq]; exact hfm.aestronglyMeasurable)
    rw [(hmp s).map_eq] at h
    exact h.symm
  have key : ∀ T₁ T₂ T₃ T₄ : (Fin 2 → ℝ) → ℝ, Integrable T₁ (Measure.pi ν) → Integrable T₂ (Measure.pi ν) →
      Integrable T₃ (Measure.pi ν) → Integrable T₄ (Measure.pi ν) → ∫ z, ((T₁ z + T₂ z) + (T₃ z + T₄ z)) ∂(Measure.pi ν)
        = (∫ z, T₁ z ∂(Measure.pi ν) + ∫ z, T₂ z ∂(Measure.pi ν))
          + (∫ z, T₃ z ∂(Measure.pi ν) + ∫ z, T₄ z ∂(Measure.pi ν)) := by
    intro T₁ T₂ T₃ T₄ i₁ i₂ i₃ i₄
    have i12 : Integrable (fun z => T₁ z + T₂ z) (Measure.pi ν) := i₁.add i₂
    have i34 : Integrable (fun z => T₃ z + T₄ z) (Measure.pi ν) := i₃.add i₄
    rw [integral_add i12 i34, integral_add i₁ i₂, integral_add i₃ i₄]
  have h1 := key _ _ _ _ (hi ![false, false]) (hi ![true, false]) (hi ![false, true]) (hi ![true, true])
  rw [he, he, he, he] at h1
  have h2 : ∫ z, ((f (fun i => if (![false, false] : Fin 2 → Bool) i then -z i else z i)
      + f (fun i => if (![true, false] : Fin 2 → Bool) i then -z i else z i))
      + (f (fun i => if (![false, true] : Fin 2 → Bool) i then -z i else z i)
      + f (fun i => if (![true, true] : Fin 2 → Bool) i then -z i else z i))) ∂(Measure.pi ν)
      = ∫ _, (g a a + g a b + g b a + g b b) ∂(Measure.pi ν) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_ne (ν := ν)] with z hz
    simp only [hf, cons_val_zero, cons_val_one, Bool.false_eq_true, if_true, if_false]
    rcases hψ (z 0) (hz 0) with ⟨h, k⟩ | ⟨h, k⟩ <;> rcases hψ (z 1) (hz 1) with ⟨h', k'⟩ | ⟨h', k'⟩ <;>
      rw [h, h', k, k'] <;> ring
  rw [integral_const, probReal_univ, one_smul] at h2
  linarith [h1.symm.trans h2]

variable (α : S → ℝ) (ρ : ℝ) (β : B → ℝ) (γ : C → ℝ)

omit hs hψm hψ [∀ i, IsProbabilityMeasure (ν i)] [∀ i, NullSingletonClass (ν i)] [Fintype S] [Fintype B] [Fintype C] in
theorem continuous_sJ (r : S ⊕ (B ⊕ C)) (k : Fin 2) : Continuous fun p : ℝ × ℝ => sJ α ρ β γ p.1 p.2 r k := by
  rcases r with r | r | r <;> fin_cases k <;> simp only [sJ, Matrix.of_apply] <;> simp <;> fun_prop

theorem sJ_sqInt : SqInt (Measure.pi ν) fun z => sJ α ρ β γ (ψ (z 0)) (ψ (z 1)) := by
  intro r k
  have h1 := coin_int hs hψm hψ (fun x y => sJ α ρ β γ x y r k) (continuous_sJ α ρ β γ r k)
  have h2 := coin_int hs hψm hψ (fun x y => sJ α ρ β γ x y r k ^ 2) ((continuous_sJ α ρ β γ r k).pow 2)
  exact (memLp_two_iff_integrable_sq h1.1.aestronglyMeasurable).2 h2.1

theorem sJ_energy (r : S ⊕ (B ⊕ C)) (k l : Fin 2) :
    energy (Measure.pi ν) (fun z => sJ α ρ β γ (ψ (z 0)) (ψ (z 1))) r k l
      = (sJ α ρ β γ a a r k * sJ α ρ β γ a a r l + sJ α ρ β γ a b r k * sJ α ρ β γ a b r l
        + sJ α ρ β γ b a r k * sJ α ρ β γ b a r l + sJ α ρ β γ b b r k * sJ α ρ β γ b b r l) / 4 :=
  (coin_int hs hψm hψ (fun x y => sJ α ρ β γ x y r k * sJ α ρ β γ x y r l)
    ((continuous_sJ α ρ β γ r k).mul (continuous_sJ α ρ β γ r l))).2

/-- (A1) and (A2) in the family. -/
theorem sJ_assumptions [Nonempty B] [Nonempty C] (hab : a ≠ b) (hα : ∀ r, α r ≠ 0) (hρ : ρ ≠ 0) (hβ : ∀ r, β r ≠ 0)
    (hγ : ∀ r, γ r ≠ 0) : A1 (Measure.pi ν) (fun z => sJ α ρ β γ (ψ (z 0)) (ψ (z 1))) ∧
      A2 (Measure.pi ν) (fun z => sJ α ρ β γ (ψ (z 0)) (ψ (z 1))) := by
  have hE := sJ_energy hs hψm hψ α ρ β γ
  have b0 : ∀ r, Active (Measure.pi ν) (fun z => sJ α ρ β γ (ψ (z 0)) (ψ (z 1))) (Sum.inr (Sum.inl r)) 0 := fun r => by
    have := mul_self_pos.2 (hβ r)
    unfold Active; rw [hE]; simp [sJ]; linarith
  have b1 : ∀ r, ¬ Active (Measure.pi ν) (fun z => sJ α ρ β γ (ψ (z 0)) (ψ (z 1))) (Sum.inr (Sum.inl r)) 1 := fun r => by
    unfold Active; rw [hE]; simp [sJ]
  have c0 : ∀ r, ¬ Active (Measure.pi ν) (fun z => sJ α ρ β γ (ψ (z 0)) (ψ (z 1))) (Sum.inr (Sum.inr r)) 0 := fun r => by
    unfold Active; rw [hE]; simp [sJ]
  constructor
  · intro k l h
    obtain ⟨r⟩ := ‹Nonempty B›
    have h1 := h (Sum.inr (Sum.inl r))
    fin_cases k <;> fin_cases l
    · rfl
    · exact absurd (h1.1 (b0 r)) (b1 r)
    · exact absurd (h1.2 (b0 r)) (b1 r)
    · rfl
  · intro r c hc h0
    have h1 : ∫ z, (∑ k, sJ α ρ β γ (ψ (z 0)) (ψ (z 1)) r k * c k) ^ 2 ∂(Measure.pi ν) = 0 := by
      rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (h0.mono fun z hz => by simp only [hz]; norm_num)]
      simp
    rw [(coin_int hs hψm hψ (fun x y => (∑ k, sJ α ρ β γ x y r k * c k) ^ 2) (by
      have := continuous_sJ α ρ β γ r
      fun_prop)).2] at h1
    simp only [Fin.sum_univ_two] at h1
    rcases r with r | r | r
    · simp only [sJ, Matrix.of_apply, Sum.elim_inl, cons_val_zero, cons_val_one] at h1
      have s1 := sq_nonneg (α r * a * c 0 + α r * (ρ * a) * c 1)
      have s2 := sq_nonneg (α r * a * c 0 + α r * (ρ * b) * c 1)
      have s3 := sq_nonneg (α r * b * c 0 + α r * (ρ * a) * c 1)
      have s4 := sq_nonneg (α r * b * c 0 + α r * (ρ * b) * c 1)
      have t1 : α r * a * c 0 + α r * (ρ * a) * c 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      have t2 : α r * a * c 0 + α r * (ρ * b) * c 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      have t3 : α r * b * c 0 + α r * (ρ * a) * c 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      have u0 : α r * (a - b) * c 0 = 0 := by linear_combination t1 - t3
      have u1 : α r * ρ * (a - b) * c 1 = 0 := by linear_combination t1 - t2
      have hab' := sub_ne_zero.2 hab
      funext i
      fin_cases i
      · exact (mul_eq_zero.1 u0).resolve_left (mul_ne_zero (hα r) hab')
      · exact (mul_eq_zero.1 u1).resolve_left (mul_ne_zero (mul_ne_zero (hα r) hρ) hab')
    · have h3 := hc 1 (b1 r)
      simp only [sJ, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, cons_val_zero, cons_val_one, zero_mul, add_zero] at h1
      have h4 : (β r * c 0) ^ 2 = 0 := by linarith
      funext i
      fin_cases i
      · exact (mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)).resolve_left (hβ r)
      · exact h3
    · have h3 := hc 0 (c0 r)
      simp only [sJ, Matrix.of_apply, Sum.elim_inr, cons_val_zero, cons_val_one, zero_mul, zero_add] at h1
      have h4 : (γ r * c 1) ^ 2 = 0 := by linarith
      funext i
      fin_cases i
      · exact h3
      · exact (mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)).resolve_left (hγ r)

end Coin

end LatentRotation
