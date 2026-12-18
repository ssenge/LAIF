import Mathlib
import MlweC
import MlweJ
import U11M3_Summ

/-!
# The discrete Gaussian law on a lattice coset

For a lattice `L` with a linearly independent basis (full or partial rank), `dgM L σ c` is the
probability measure on `L + c` giving the point `x + c` mass proportional to
`exp (-π ‖x + c‖² / σ²)`.
-/

open MeasureTheory Real ENNReal

namespace U11M3

/-- The ambient Euclidean space of dimension `n`. -/
abbrev En (n : ℕ) := MlweJ.E n

/-- A lattice given by a linearly independent family of real vectors (any rank). -/
def IsLat {n : ℕ} (L : Submodule ℤ (En n)) : Prop :=
  ∃ (r : ℕ) (b : Fin r → En n), LinearIndependent ℝ b ∧ L = MlweJ.lat b

/-- The Gaussian weight `exp (-π ‖x‖² / σ²)` as an extended real. -/
noncomputable def gw {n : ℕ} (σ : ℝ) (x : En n) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-π * ‖x‖ ^ 2 / σ ^ 2))

/-- The unnormalised Gaussian measure on the coset `L + c`. -/
noncomputable def dgRaw {n : ℕ} (L : Submodule ℤ (En n)) (σ : ℝ) (c : En n) : Measure (En n) :=
  Measure.sum fun x : L => gw σ ((x : En n) + c) • Measure.dirac ((x : En n) + c)

/-- The discrete Gaussian law on the coset `L + c`. -/
noncomputable def dgM {n : ℕ} (L : Submodule ℤ (En n)) (σ : ℝ) (c : En n) : Measure (En n) :=
  (dgRaw L σ c Set.univ)⁻¹ • dgRaw L σ c

lemma dgRaw_univ {n : ℕ} (L : Submodule ℤ (En n)) (σ : ℝ) (c : En n) :
    dgRaw L σ c Set.univ = ∑' x : L, gw σ ((x : En n) + c) := by
  simp [dgRaw, Measure.sum_apply _ MeasurableSet.univ]

/-- Gaussian sums over a lattice converge. -/
lemma summable_gauss_lat {n : ℕ} {L : Submodule ℤ (En n)} (hL : IsLat L) (a : ℝ) (ha : 0 < a) :
    Summable (fun x : L => Real.exp (-a * ‖(x : En n)‖ ^ 2)) := by
  obtain ⟨r, b, hb, rfl⟩ := hL
  have hs := summable_gauss_pt b hb a ha
  have hmem : ∀ z : Fin r → ℤ, pt b z ∈ MlweJ.lat b := fun z => by
    unfold pt MlweJ.lat
    refine Submodule.sum_mem _ (fun i _ => ?_)
    rw [Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hinj : Function.Injective (fun z : Fin r → ℤ => (⟨pt b z, hmem z⟩ : MlweJ.lat b)) := by
    intro z w h
    have h' : pt b z = pt b w := congrArg Subtype.val h
    have : ∑ i, ((z i : ℝ) - (w i : ℝ)) • b i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      unfold pt at h'; rw [h']; simp
    have := Fintype.linearIndependent_iff.mp hb _ this
    ext i
    have := this i
    exact_mod_cast sub_eq_zero.mp this
  have hsurj : Function.Surjective (fun z : Fin r → ℤ => (⟨pt b z, hmem z⟩ : MlweJ.lat b)) := by
    rintro ⟨x, hx⟩
    unfold MlweJ.lat at hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx
    refine ⟨c, Subtype.ext ?_⟩
    simp only [pt]
    rw [← hc]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Int.cast_smul_eq_zsmul]
  let e := Equiv.ofBijective _ ⟨hinj, hsurj⟩
  exact (e.summable_iff (f := fun x : MlweJ.lat b => Real.exp (-a * ‖(x : En n)‖ ^ 2))).mp hs

lemma summable_gauss_coset {n : ℕ} {L : Submodule ℤ (En n)} (hL : IsLat L) {σ : ℝ} (hσ : 0 < σ)
    (c : En n) : Summable (fun x : L => Real.exp (-π * ‖(x : En n) + c‖ ^ 2 / σ ^ 2)) := by
  have hs := (summable_gauss_lat hL (π / (2 * σ ^ 2)) (by positivity)).mul_left
    (Real.exp (π * ‖c‖ ^ 2 / σ ^ 2))
  refine Summable.of_nonneg_of_le (fun x => (Real.exp_pos _).le) (fun x => ?_) hs
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : ‖(x : En n)‖ ≤ ‖(x : En n) + c‖ + ‖c‖ := by
    calc ‖(x : En n)‖ = ‖((x : En n) + c) - c‖ := by simp
      _ ≤ ‖(x : En n) + c‖ + ‖c‖ := norm_sub_le _ _
  have h2 : ‖(x : En n)‖ ^ 2 ≤ 2 * ‖(x : En n) + c‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
    nlinarith [norm_nonneg (x : En n), norm_nonneg ((x : En n) + c), norm_nonneg c,
      sq_nonneg (‖(x : En n) + c‖ - ‖c‖)]
  have hσ2 : 0 < σ ^ 2 := by positivity
  have : -π * ‖(x : En n) + c‖ ^ 2 / σ ^ 2 ≤
      π * ‖c‖ ^ 2 / σ ^ 2 + -(π / (2 * σ ^ 2)) * ‖(x : En n)‖ ^ 2 := by
    rw [← sub_nonneg]
    have : π * ‖c‖ ^ 2 / σ ^ 2 + -(π / (2 * σ ^ 2)) * ‖(x : En n)‖ ^ 2 -
        (-π * ‖(x : En n) + c‖ ^ 2 / σ ^ 2) =
        π / (2 * σ ^ 2) * (2 * ‖(x : En n) + c‖ ^ 2 + 2 * ‖c‖ ^ 2 - ‖(x : En n)‖ ^ 2) := by
      field_simp; ring
    rw [this]
    exact mul_nonneg (by positivity) (by linarith)
  exact this

/-- The total unnormalised mass is positive and finite. -/
lemma dgRaw_univ_pos_ne_top {n : ℕ} {L : Submodule ℤ (En n)} (hL : IsLat L) {σ : ℝ} (hσ : 0 < σ)
    (c : En n) : dgRaw L σ c Set.univ ≠ 0 ∧ dgRaw L σ c Set.univ ≠ ⊤ := by
  rw [dgRaw_univ]
  constructor
  · intro h
    have h0 := (ENNReal.tsum_eq_zero.mp h) 0
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' h0
  · unfold gw
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => (Real.exp_pos _).le)
      (summable_gauss_coset hL hσ c)]
    exact ENNReal.ofReal_ne_top

/-- `dgM L σ c` is a probability measure for a lattice `L` of any rank and `σ > 0`. -/
theorem dgM_prob {n : ℕ} {L : Submodule ℤ (En n)} (hL : IsLat L) {σ : ℝ} (hσ : 0 < σ)
    (c : En n) : IsProbabilityMeasure (dgM L σ c) := by
  obtain ⟨h0, ht⟩ := dgRaw_univ_pos_ne_top hL hσ c
  refine ⟨?_⟩
  simp only [dgM, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 ht

end U11M3
