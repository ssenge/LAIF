import Mathlib
import U11K_Main
import U11M5_Accept
/-! Transfer of the acceptance probability of a test across the divergence bound.
The test `T x` sees the Gaussian part `e` of the samples, `x` is the uniform part. -/
open MeasureTheory

namespace U11M5

variable {A : Type} [Fintype A] {m' M : ℕ}

/-- Mean over the uniform part `x` of the expectation of `T x` under the Gaussian noise with
the slot rates `a`, each rate used on both real coordinates of its slot. -/
noncomputable def acc (T : A → (Fin m' × (Fin M × Fin 2) → ℝ) → ℝ) (a : Fin M → ℝ) : ℝ :=
  (Fintype.card A : ℝ)⁻¹ * ∑ x, ∫ e, T x e ∂(U11K.noise
    (U11K.repeatRates m' (fun i : Fin M × Fin 2 => a i.1)))

/-- (2) The acceptance probability moves by at most `δ / 100` inside the window. -/
theorem acc_gap [Nonempty A] (hm : 1 ≤ m') (hM : 1 ≤ M)
    {δ α : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hα : 0 < α)
    (T : A → (Fin m' × (Fin M × Fin 2) → ℝ) → ℝ) (hT : ∀ x, Measurable (T x))
    (hT0 : ∀ x e, 0 ≤ T x e) (hT1 : ∀ x e, T x e ≤ 1)
    (a : Fin M → ℝ)
    (ha : ∀ j, α ≤ a j ∧ a j ≤ α * √(1 + U11K.rho (m' * ((2 * M : ℕ) : ℝ)) δ))
    (hP : U11K.PinskerIneq (U11K.noise (U11K.repeatRates m' (fun i : Fin M × Fin 2 => a i.1)))
      (U11K.noise (fun _ : Fin m' × (Fin M × Fin 2) => α)))
    (hG : U11K.GaussianKLFormula (U11K.repeatRates m' (fun i : Fin M × Fin 2 => a i.1))
      (fun _ => α)) :
    |acc T a - acc T (fun _ => α)| ≤ δ / 100 := by
  have hb := U11K.cor4_slots hm hM hδ hδ' hα a ha hP hG
  have hsd := hb.2.2.2.2
  have hc : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have key : ∀ x, |∫ e, T x e ∂(U11K.noise
        (U11K.repeatRates m' (fun i : Fin M × Fin 2 => a i.1))) -
      ∫ e, T x e ∂(U11K.noise
        (U11K.repeatRates m' (fun i : Fin M × Fin 2 => (fun _ : Fin M => α) i.1)))| ≤ δ / 100 :=
    fun x => (acc_abs_le_sd (hT x) (hT0 x) (hT1 x)).trans hsd
  unfold acc
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.2 hc)]
  calc (Fintype.card A : ℝ)⁻¹ * |∑ x, _| ≤ (Fintype.card A : ℝ)⁻¹ * ∑ x : A, δ / 100 := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => key x)
    _ = δ / 100 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp

/-- (3) A solver accepting at least `0.9 δ` at the base rate accepts at least `0.89 δ`
inside the window. -/
theorem solverAdv_window [Nonempty A] (hm : 1 ≤ m') (hM : 1 ≤ M)
    {δ α : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hα : 0 < α)
    (T : A → (Fin m' × (Fin M × Fin 2) → ℝ) → ℝ) (hT : ∀ x, Measurable (T x))
    (hT0 : ∀ x e, 0 ≤ T x e) (hT1 : ∀ x e, T x e ≤ 1)
    (hbase : 0.9 * δ ≤ acc T (fun _ => α))
    (a : Fin M → ℝ)
    (ha : ∀ j, α ≤ a j ∧ a j ≤ α * √(1 + U11K.rho (m' * ((2 * M : ℕ) : ℝ)) δ))
    (hP : U11K.PinskerIneq (U11K.noise (U11K.repeatRates m' (fun i : Fin M × Fin 2 => a i.1)))
      (U11K.noise (fun _ : Fin m' × (Fin M × Fin 2) => α)))
    (hG : U11K.GaussianKLFormula (U11K.repeatRates m' (fun i : Fin M × Fin 2 => a i.1))
      (fun _ => α)) :
    0.89 * δ ≤ acc T a :=
  MlweC.accept_transfer hbase
    (by rw [abs_sub_comm]; exact acc_gap hm hM hδ hδ' hα T hT hT0 hT1 a ha hP hG)

/-- (4) On the window the acceptance is at least `0.89 δ`; at a far rate vector with small
acceptance (assumed for the test) it is at most `δ / 10`. -/
theorem solverAdv_window_far [Nonempty A] (hm : 1 ≤ m') (hM : 1 ≤ M)
    {δ α : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hα : 0 < α)
    (T : A → (Fin m' × (Fin M × Fin 2) → ℝ) → ℝ) (hT : ∀ x, Measurable (T x))
    (hT0 : ∀ x e, 0 ≤ T x e) (hT1 : ∀ x e, T x e ≤ 1)
    (hbase : 0.9 * δ ≤ acc T (fun _ => α))
    (hPG : ∀ a : Fin M → ℝ,
      (∀ j, α ≤ a j ∧ a j ≤ α * √(1 + U11K.rho (m' * ((2 * M : ℕ) : ℝ)) δ)) →
      U11K.PinskerIneq (U11K.noise (U11K.repeatRates m' (fun i : Fin M × Fin 2 => a i.1)))
        (U11K.noise (fun _ : Fin m' × (Fin M × Fin 2) => α)) ∧
      U11K.GaussianKLFormula (U11K.repeatRates m' (fun i : Fin M × Fin 2 => a i.1))
        (fun _ => α))
    (a' : Fin M → ℝ) (hfar : acc T a' ≤ δ / 10) :
    (∀ a : Fin M → ℝ,
      (∀ j, α ≤ a j ∧ a j ≤ α * √(1 + U11K.rho (m' * ((2 * M : ℕ) : ℝ)) δ)) →
      0.89 * δ ≤ acc T a) ∧ acc T a' ≤ δ / 10 :=
  ⟨fun a ha => solverAdv_window hm hM hδ hδ' hα T hT hT0 hT1 hbase a ha
      (hPG a ha).1 (hPG a ha).2, hfar⟩

end U11M5
