import Mathlib
import U12L19_Main
/-!
# Non-vacuity of Lemma 19

The hypotheses hold for `L = Q(ζ_3)`, `c = 3` and the chain `d_0 = 1`, `d_1 = 3`, `p_1 = 3`. Without the
divisibility `d ∣ c` the inequality `ν_c ≤ ν_d` fails: `ν_7 < ν_3`.
-/

open Polynomial Algebra IntermediateField NumberField

namespace U12L19

instance inst1 : IsCyclotomicExtension {1} ℚ (CyclotomicField 1 ℚ) :=
  CyclotomicField.isCyclotomicExtension 1 ℚ

instance inst3 : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
  CyclotomicField.isCyclotomicExtension 3 ℚ

/-- The discriminant formula holds for the conductor `1`. -/
theorem discrFormula_one : CycC.DiscrFormula 1 := by
  have hfin : Module.finrank ℚ (CyclotomicField 1 ℚ) = 1 := by
    rw [IsCyclotomicExtension.Rat.finrank 1 (CyclotomicField 1 ℚ)]; simp
  have hbij : Function.Bijective (algebraMap ℚ (CyclotomicField 1 ℚ)) := by
    refine ⟨(algebraMap ℚ _).injective, ?_⟩
    have : (⊥ : Subalgebra ℚ (CyclotomicField 1 ℚ)) = ⊤ :=
      Subalgebra.bot_eq_top_iff_finrank_eq_one.mpr hfin
    intro x
    have hx : x ∈ (⊤ : Subalgebra ℚ (CyclotomicField 1 ℚ)) := Algebra.mem_top
    rw [← this] at hx
    obtain ⟨y, hy⟩ := Algebra.mem_bot.1 hx
    exact ⟨y, hy⟩
  let e : ℚ ≃ₐ[ℚ] CyclotomicField 1 ℚ := AlgEquiv.ofBijective (Algebra.ofId ℚ _) hbij
  have hd : NumberField.discr (CyclotomicField 1 ℚ) = 1 := by
    rw [← NumberField.discr_eq_discr_of_algEquiv ℚ e]
    exact NumberField.discr_rat
  unfold CycC.DiscrFormula
  rw [hd]
  simp

instance : NeZero (3 : ℕ) := ⟨by norm_num⟩

/-- The chain `d_0 = 1`, `d_1 = 3` of conductor `3`. -/
def chain3d : ℕ → ℕ := fun i => if i = 0 then 1 else 3

theorem chain3 : CycE.IsChain 3 1 chain3d (fun _ => 3) := by
  refine ⟨by simp [chain3d], ?_, by simp [chain3d]⟩
  intro i h1 hi
  have : i = 1 := by omega
  subst this
  simp [chain3d]
  exact Nat.prime_three

/-- The hypotheses of Lemma 19 are satisfied for `L = Q(ζ_3)`. -/
theorem lemma19_instance :
    CycC.nu 3 ≤ CycC.nu (chain3d 0) ∧ Module.finrank ℤ ↥(Rd 3 (chain3d 0)
      (IsCyclotomicExtension.zeta 3 ℚ (CyclotomicField 3 ℚ))) = 1 := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  have h3 : DiscrFormulaFor 3 := fun {_} => CycC.discrFormula_three
  have hd : ∀ i, i ≤ 1 → DiscrFormulaFor (chain3d i) := by
    intro i hi
    interval_cases i
    · exact fun {_} => discrFormula_one
    · exact h3
  have := (lemma19 hζ chain3 h3 hd).1 0 (by omega)
  refine ⟨this.2.2.2.2, ?_⟩
  rw [this.2.2.1]
  simp [chain3d]

lemma nuSq_three : CycE.nuSq 3 = Real.sqrt 3 / 2 := by
  have : (3 : ℕ).primeFactors = {3} := Nat.Prime.primeFactors (by norm_num)
  unfold CycE.nuSq; rw [this]; simp only [Finset.prod_singleton]
  norm_num
  rw [Real.sqrt_eq_rpow]

lemma nuSq_seven : CycE.nuSq 7 = (7 : ℝ) ^ ((5 : ℝ) / 6) / 6 := by
  have : (7 : ℕ).primeFactors = {7} := Nat.Prime.primeFactors (by norm_num)
  unfold CycE.nuSq; rw [this]; simp only [Finset.prod_singleton]
  norm_num

/-- Without `d ∣ c` the inequality of Lemma 19(a) fails: `ν_7 < ν_3`. -/
theorem nu_not_le_without_dvd : ¬ (CycE.nu 3 ≤ CycE.nu 7) := by
  have h6 : ((7 : ℝ) ^ ((5 : ℝ) / 6)) ^ 6 = 7 ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h6' : (3 * Real.sqrt 3) ^ 6 = 19683 := by
    have : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h : Real.sqrt 3 ^ 6 = 27 := by
      calc Real.sqrt 3 ^ 6 = (Real.sqrt 3 ^ 2) ^ 3 := by ring
        _ = 27 := by rw [this]; norm_num
    calc (3 * Real.sqrt 3) ^ 6 = 3 ^ 6 * Real.sqrt 3 ^ 6 := by ring
      _ = 19683 := by rw [h]; norm_num
  have hlt : (7 : ℝ) ^ ((5 : ℝ) / 6) < 3 * Real.sqrt 3 := by
    apply lt_of_pow_lt_pow_left₀ 6 (by positivity)
    rw [h6, h6']; norm_num
  have h2 : CycE.nuSq 7 < CycE.nuSq 3 := by
    rw [nuSq_seven, nuSq_three]
    linarith
  intro h
  unfold CycE.nu at h
  have := Real.sqrt_le_sqrt_iff (CycE.nuSq_pos 7).le |>.1 h
  linarith

end U12L19
