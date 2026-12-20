import Mathlib
import U11K_Main
import U11M5_Accept
import U11M5_Main
import U11M5_Fail
/-! Concrete instance of the transfer theorems (constant test) and a failing case without the
window hypothesis (a coordinate test separating a wide law from a narrow law). -/
open MeasureTheory

namespace U11M5

/-- Identical laws satisfy the divergence inequality trivially. -/
lemma pinsker_self (s : ι → ℝ) [Fintype ι] : U11K.PinskerIneq (U11K.noise s) (U11K.noise s) := by
  intro _ _ _
  simp [U11K.sd]

/-- The divergence formula for a family of positive equal rates. -/
lemma gauss_self {ι : Type} [Fintype ι] (s : ι → ℝ) : U11K.GaussianKLFormula s s := by
  have hp : ∀ i, IsProbabilityMeasure (U11K.normal (s i)) := fun i => by
    unfold U11K.normal; infer_instance
  constructor
  · intro i hi _
    have hd : s i ^ 2 / s i ^ 2 = 1 := div_self (by positivity)
    have := hp i
    rw [hd]
    simp [U11K.coordKL, InformationTheory.klDiv_self]
  · have : ∀ i, InformationTheory.klDiv (U11K.normal (s i)) (U11K.normal (s i)) = 0 :=
      fun i => by have := hp i; exact InformationTheory.klDiv_self _
    simp [this, InformationTheory.klDiv_self]

section Concrete

/-- The constant test accepting always. -/
def Tone : Unit → (Fin 1 × (Fin 1 × Fin 2) → ℝ) → ℝ := fun _ _ => 1

lemma acc_Tone (a : Fin 1 → ℝ) : acc Tone a = 1 := by
  unfold acc Tone
  simp

/-- Non-vacuity: with `m' = M = 1`, `δ = α = 1` and the window point `a = 1`, all hypotheses of
the transfer theorems hold, and the conclusions hold. -/
theorem transfer_nonvacuous :
    let a : Fin 1 → ℝ := fun _ => 1
    (1 ≤ (1 : ℕ)) ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧
    (∀ j, (1 : ℝ) ≤ a j ∧ a j ≤ 1 * √(1 + U11K.rho ((1 : ℕ) * ((2 * 1 : ℕ) : ℝ)) 1)) ∧
    U11K.PinskerIneq (U11K.noise (U11K.repeatRates 1 (fun i : Fin 1 × Fin 2 => a i.1)))
      (U11K.noise (fun _ : Fin 1 × (Fin 1 × Fin 2) => (1 : ℝ))) ∧
    U11K.GaussianKLFormula (U11K.repeatRates 1 (fun i : Fin 1 × Fin 2 => a i.1))
      (fun _ => (1 : ℝ)) ∧
    0.9 * (1 : ℝ) ≤ acc Tone (fun _ => (1 : ℝ)) ∧
    |acc Tone a - acc Tone (fun _ => (1 : ℝ))| ≤ 1 / 100 ∧
    0.89 * (1 : ℝ) ≤ acc Tone a := by
  intro a
  have hρ : 0 < U11K.rho ((1 : ℕ) * ((2 * 1 : ℕ) : ℝ)) 1 :=
    (U11K.rho_range (by norm_num) one_pos le_rfl).1
  have ha : ∀ j, (1 : ℝ) ≤ a j ∧ a j ≤ 1 * √(1 + U11K.rho ((1 : ℕ) * ((2 * 1 : ℕ) : ℝ)) 1) := by
    intro j
    refine ⟨le_rfl, ?_⟩
    change (1 : ℝ) ≤ 1 * √(1 + U11K.rho ((1 : ℕ) * ((2 * 1 : ℕ) : ℝ)) 1)
    rw [one_mul, Real.one_le_sqrt]
    linarith
  have hP : U11K.PinskerIneq (U11K.noise (U11K.repeatRates 1 (fun i : Fin 1 × Fin 2 => a i.1)))
      (U11K.noise (fun _ : Fin 1 × (Fin 1 × Fin 2) => (1 : ℝ))) := pinsker_self _
  have hG : U11K.GaussianKLFormula (U11K.repeatRates 1 (fun i : Fin 1 × Fin 2 => a i.1))
      (fun _ => (1 : ℝ)) := gauss_self _
  have hT : ∀ x, Measurable (Tone x) := fun _ => measurable_const
  have hT0 : ∀ x e, 0 ≤ Tone x e := fun _ _ => zero_le_one
  have hT1 : ∀ x e, Tone x e ≤ 1 := fun _ _ => le_rfl
  have hb : 0.9 * (1 : ℝ) ≤ acc Tone (fun _ => (1 : ℝ)) := by rw [acc_Tone]; norm_num
  exact ⟨le_rfl, one_pos, le_rfl, ha, hP, hG, hb,
    acc_gap le_rfl le_rfl one_pos le_rfl one_pos Tone hT hT0 hT1 a ha hP hG,
    solverAdv_window le_rfl le_rfl one_pos le_rfl one_pos Tone hT hT0 hT1 hb a ha hP hG⟩

end Concrete

section Failing

lemma rho_two_le : U11K.rho ((1 : ℕ) * ((2 * 1 : ℕ) : ℝ)) 1 ≤ 1 / 50 :=
  (U11K.rho_range (by norm_num) one_pos le_rfl).2

/-- The coordinate used by the separating test. -/
def i0 : Fin 1 × (Fin 1 × Fin 2) := (0, (0, 0))

/-- The test accepting when the first coordinate is small. -/
noncomputable def Tsep : Unit → (Fin 1 × (Fin 1 × Fin 2) → ℝ) → ℝ :=
  fun _ e => Set.indicator {y : ℝ | |y| < 1 / 10} 1 (e i0)

lemma acc_Tsep (a : Fin 1 → ℝ) :
    acc Tsep a = (U11K.normal (a 0)).real {y : ℝ | |y| < 1 / 10} := by
  have hB : MeasurableSet {y : ℝ | |y| < 1 / 10} :=
    measurableSet_lt (measurable_id.abs) measurable_const
  have hpr : ∀ i, IsProbabilityMeasure (U11K.normal
      ((U11K.repeatRates 1 (fun i : Fin 1 × Fin 2 => a i.1)) i)) := fun i => by
    unfold U11K.normal; infer_instance
  have hmp := measurePreserving_eval (fun i : Fin 1 × (Fin 1 × Fin 2) =>
    U11K.normal ((U11K.repeatRates 1 (fun i : Fin 1 × Fin 2 => a i.1)) i)) i0
  have h1 : (fun e : Fin 1 × (Fin 1 × Fin 2) → ℝ =>
      Set.indicator {y : ℝ | |y| < 1 / 10} (1 : ℝ → ℝ) (e i0)) =
      Set.indicator ((fun e : Fin 1 × (Fin 1 × Fin 2) → ℝ => e i0) ⁻¹' {y : ℝ | |y| < 1 / 10})
        (1 : (Fin 1 × (Fin 1 × Fin 2) → ℝ) → ℝ) := by
    ext e; by_cases h : |e i0| < 1 / 10 <;> simp [Set.indicator, h]
  unfold acc Tsep
  simp only [Finset.univ_unique, Finset.sum_singleton, Fintype.card_unique, Nat.cast_one,
    inv_one, one_mul]
  rw [U11K.noise, h1, integral_indicator_one (hmp.measurable hB), Measure.real,
    hmp.measure_preimage hB.nullMeasurableSet]
  simp [U11K.repeatRates, i0, Measure.real]

/-- Failing case without the window hypothesis: for `m' = M = 1`, `δ = 1`, `α = 1/100` and the
rate `a = 1` the window hypothesis is false and the acceptance gap exceeds `δ / 100`. -/
theorem window_needed :
    let a : Fin 1 → ℝ := fun _ => 1
    ¬ (∀ j, (1 / 100 : ℝ) ≤ a j ∧
        a j ≤ (1 / 100 : ℝ) * √(1 + U11K.rho ((1 : ℕ) * ((2 * 1 : ℕ) : ℝ)) 1)) ∧
    (∀ x, Measurable (Tsep x)) ∧ (∀ x e, 0 ≤ Tsep x e) ∧ (∀ x e, Tsep x e ≤ 1) ∧
    1 / 100 < |acc Tsep a - acc Tsep (fun _ => (1 / 100 : ℝ))| := by
  intro a
  have hB : MeasurableSet {y : ℝ | |y| < 1 / 10} :=
    measurableSet_lt (measurable_id.abs) measurable_const
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := (h 0).2
    have hr := rho_two_le
    have hs : √(1 + U11K.rho ((1 : ℕ) * ((2 * 1 : ℕ) : ℝ)) 1) ≤ 2 :=
      Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num; linarith⟩
    have key : ∀ t : ℝ, t ≤ 2 → 1 ≤ 1 / 100 * t → False := by
      intro t h2 h3; linarith
    exact key _ hs h1
  · intro x
    exact (measurable_const.indicator hB).comp (measurable_pi_apply i0)
  · intro x e; unfold Tsep; apply Set.indicator_nonneg; intros; norm_num
  · intro x e; unfold Tsep
    rw [Set.indicator]; split_ifs <;> simp
  · rw [acc_Tsep, acc_Tsep]
    have h1 := normal_one_small
    have h2 := normal_small_tail
    have hc : (U11K.normal (1 / 100)).real {y : ℝ | |y| < 1 / 10} =
        1 - (U11K.normal (1 / 100)).real {y : ℝ | 1 / 10 ≤ |y|} := by
      have e : {y : ℝ | 1 / 10 ≤ |y|} = {y : ℝ | |y| < 1 / 10}ᶜ := by ext y; simp
      have hp : IsProbabilityMeasure (U11K.normal (1 / 100)) := by
        unfold U11K.normal; infer_instance
      rw [e, measureReal_compl hB, probReal_univ]
      ring
    have e1 : a 0 = 1 := rfl
    simp only [e1]
    rw [abs_sub_comm, abs_of_nonneg]
    · linarith
    · rw [hc]; linarith

end Failing

end U11M5
