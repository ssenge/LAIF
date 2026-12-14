import Mathlib

/-!
# Symmetry of the teacher form under a linear conditional mean

The teacher form of the EMA linearization is `A_t[U, V] = E[(U z)ᵀ J (V z′)]`, with `J` the (symmetric) softmax
Jacobian of the teacher, a function of the second view `z′`. If `E[z | z′] = ρ z′`, stated coordinatewise for a
sub-σ-algebra `m` for which `z′` and `J` are measurable, then

* `teacher_form_eq`: `A_t[U, V] = ρ E[(U z′)ᵀ J (V z′)]`,
* `teacher_form_symm`: `A_t[U, V] = A_t[V, U]`.
-/

namespace DinoTemp

open MeasureTheory Matrix Finset

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]

/-- If `E[f | m] = h`, then `E[f g] = E[h g]` for `m`-measurable `g`. -/
theorem integral_mul_of_condExp (hm : m ≤ m₀) {f g h : Ω → ℝ} (hcm : μ[f | m] =ᵐ[μ] h)
    (hf : Integrable f μ) (hg : StronglyMeasurable[m] g) (hfg : Integrable (f * g) μ) :
    ∫ ω, f ω * g ω ∂μ = ∫ ω, h ω * g ω ∂μ := by
  have h1 : ∫ ω, (f * g) ω ∂μ = ∫ ω, (μ[f * g | m]) ω ∂μ := (integral_condExp hm).symm
  have h2 : μ[f * g | m] =ᵐ[μ] h * g :=
    (condExp_mul_of_stronglyMeasurable_right hg hfg hf).trans (hcm.mul Filter.EventuallyEq.rfl)
  simp only [Pi.mul_apply] at h1
  rw [h1, integral_congr_ae h2]
  rfl

variable {d K : ℕ}

/-- The teacher form. -/
noncomputable def teacherForm (μ : Measure Ω) (z z' : Ω → Fin d → ℝ) (J : Ω → Matrix (Fin K) (Fin K) ℝ)
    (U V : Matrix (Fin K) (Fin d) ℝ) : ℝ :=
  ∫ ω, (U *ᵥ z ω) ⬝ᵥ (J ω *ᵥ (V *ᵥ z' ω)) ∂μ

/-- The vector the first view is paired with. -/
def pairVec (U V : Matrix (Fin K) (Fin d) ℝ) (Jω : Matrix (Fin K) (Fin K) ℝ) (y : Fin d → ℝ) : Fin d → ℝ :=
  (Jω *ᵥ (V *ᵥ y)) ᵥ* U

theorem dot_expand (U V : Matrix (Fin K) (Fin d) ℝ) (Jω : Matrix (Fin K) (Fin K) ℝ) (x y : Fin d → ℝ) :
    (U *ᵥ x) ⬝ᵥ (Jω *ᵥ (V *ᵥ y)) = ∑ j, x j * pairVec U V Jω y j := by
  rw [dotProduct_comm, dotProduct_mulVec, dotProduct_comm]
  rfl

theorem teacher_form_eq (hm : m ≤ m₀) (z z' : Ω → Fin d → ℝ) (J : Ω → Matrix (Fin K) (Fin K) ℝ) (ρ : ℝ)
    (hcm : ∀ j, μ[fun ω => z ω j | m] =ᵐ[μ] fun ω => ρ * z' ω j)
    (hz : ∀ j, Integrable (fun ω => z ω j) μ)
    (hJm : StronglyMeasurable[m] J) (hz'm : StronglyMeasurable[m] z')
    (U V : Matrix (Fin K) (Fin d) ℝ)
    (hint : ∀ j, Integrable (fun ω => z ω j * pairVec U V (J ω) (z' ω) j) μ)
    (hint' : ∀ j, Integrable (fun ω => z' ω j * pairVec U V (J ω) (z' ω) j) μ) :
    teacherForm μ z z' J U V = ρ * teacherForm μ z' z' J U V := by
  unfold teacherForm
  simp only [dot_expand]
  have hGm : ∀ j, StronglyMeasurable[m] (fun ω => pairVec U V (J ω) (z' ω) j) := fun j => by
    have hc : Continuous fun p : Matrix (Fin K) (Fin K) ℝ × (Fin d → ℝ) => pairVec U V p.1 p.2 j := by
      unfold pairVec
      exact (continuous_apply j).comp (Continuous.matrix_vecMul
        (Continuous.matrix_mulVec continuous_fst (Continuous.matrix_mulVec continuous_const continuous_snd))
        continuous_const)
    exact hc.comp_stronglyMeasurable (hJm.prodMk hz'm)
  rw [integral_finsetSum _ fun j _ => hint j, integral_finsetSum _ fun j _ => hint' j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_mul_of_condExp hm (hcm j) (hz j) (hGm j) (hint j), ← integral_const_mul]
  congr 1; funext ω; ring

theorem teacher_form_symm (hm : m ≤ m₀) (z z' : Ω → Fin d → ℝ) (J : Ω → Matrix (Fin K) (Fin K) ℝ) (ρ : ℝ)
    (hJ : ∀ ω, (J ω)ᵀ = J ω)
    (hcm : ∀ j, μ[fun ω => z ω j | m] =ᵐ[μ] fun ω => ρ * z' ω j)
    (hz : ∀ j, Integrable (fun ω => z ω j) μ)
    (hJm : StronglyMeasurable[m] J) (hz'm : StronglyMeasurable[m] z')
    (U V : Matrix (Fin K) (Fin d) ℝ)
    (hint : ∀ U V : Matrix (Fin K) (Fin d) ℝ, ∀ j,
      Integrable (fun ω => z ω j * pairVec U V (J ω) (z' ω) j) μ)
    (hint' : ∀ U V : Matrix (Fin K) (Fin d) ℝ, ∀ j,
      Integrable (fun ω => z' ω j * pairVec U V (J ω) (z' ω) j) μ) :
    teacherForm μ z z' J U V = teacherForm μ z z' J V U := by
  rw [teacher_form_eq hm z z' J ρ hcm hz hJm hz'm U V (hint U V) (hint' U V),
    teacher_form_eq hm z z' J ρ hcm hz hJm hz'm V U (hint V U) (hint' V U)]
  congr 1
  unfold teacherForm
  congr 1; funext ω
  have key : ∀ a b : Fin K → ℝ, a ⬝ᵥ J ω *ᵥ b = b ⬝ᵥ J ω *ᵥ a := fun a b => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hJ ω, dotProduct_comm]
  exact key _ _

/-- Non-vacuity: on a one-point space with `z = z′`, `ρ = 1` and `m` the full σ-algebra, the conditional-mean
hypothesis of `teacher_form_symm` holds (measurability and integrability are automatic there). -/
theorem teacher_symm_nonvacuous (v : Fin d → ℝ) :
    ∀ j, (Measure.dirac ())[fun _ : Unit => v j | (⊤ : MeasurableSpace Unit)] =ᵐ[Measure.dirac ()]
      fun _ => 1 * v j := by
  intro j
  rw [condExp_of_stronglyMeasurable le_rfl stronglyMeasurable_const (integrable_const _)]
  simp

end DinoTemp
