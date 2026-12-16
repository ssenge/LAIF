import Mathlib
import NtruGauss
import NtruOrth
import NtruMoments
namespace NtruThreshold
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-- scaled coefficients: unit variance rows -/
noncomputable def Z (m : ℕ) (s : ℝ) {Ω : Type*} (X : Fin (m + m) ⊕ Fin (m + m) → Ω → ℝ)
    (j : Fin m) (i : Fin 4) (ω : Ω) : ℝ := ∑ a, (s * Mcoef m (j, i) a) * X a ω

lemma gamma_family {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℕ) (hm : 0 < m) (X : Fin (m + m) ⊕ Fin (m + m) → Ω → ℝ) (v : ℝ≥0) (hv : 0 < v)
    (hmeas : ∀ a, Measurable (X a)) (hind : iIndepFun X P)
    (hlaw : ∀ a, P.map (X a) = gaussianReal 0 v) :
    ∃ Γ : Fin m → Ω → ℝ, (∀ j, Measurable (Γ j)) ∧ iIndepFun Γ P ∧
      (∀ j, P.map (Γ j) = gammaMeasure 2 1) ∧
      ∀ ω j, ∑ i : Fin 4, (∑ a, Mcoef m (j, i) a * X a ω) ^ 2 = 2 * ((v : ℝ) * m) * Γ j ω := by
  classical
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hvR : (0:ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hvm : (0:ℝ) < (v : ℝ) * m := mul_pos hvR hmR
  set s : ℝ := (Real.sqrt ((v : ℝ) * m))⁻¹ with hs
  have hs2 : s ^ 2 * ((v : ℝ) * m) = 1 := by
    rw [hs, inv_pow, Real.sq_sqrt hvm.le]; field_simp
  set M' : Fin m → Fin 4 → Fin (m + m) ⊕ Fin (m + m) → ℝ := fun j i a => s * Mcoef m (j, i) a with hM'
  have hZmeas : ∀ j i, Measurable (Z m s X j i) := by
    intro j i
    unfold Z
    exact Finset.measurable_sum _ (fun a _ => (hmeas a).const_mul _)
  have horth_block : ∀ j j', j ≠ j' → ∀ i i', ∑ a, M' j i a * M' j' i' a = 0 := by
    intro j j' hjj' i i'
    have := Morth m hm (j, i) (j', i')
    have h0 : ∑ a, Mcoef m (j, i) a * Mcoef m (j', i') a = 0 := by
      rw [this]; simp [hjj']
    simp only [hM']
    have : ∀ a, s * Mcoef m (j, i) a * (s * Mcoef m (j', i') a)
        = s ^ 2 * (Mcoef m (j, i) a * Mcoef m (j', i') a) := fun a => by ring
    simp_rw [this, ← Finset.mul_sum, h0, mul_zero]
  have horth_in : ∀ j i i', i ≠ i' → ∑ a, M' j i a * M' j i' a = 0 := by
    intro j i i' hii'
    have := Morth m hm (j, i) (j, i')
    have h0 : ∑ a, Mcoef m (j, i) a * Mcoef m (j, i') a = 0 := by
      rw [this]; simp [hii']
    simp only [hM']
    have : ∀ a, s * Mcoef m (j, i) a * (s * Mcoef m (j, i') a)
        = s ^ 2 * (Mcoef m (j, i) a * Mcoef m (j, i') a) := fun a => by ring
    simp_rw [this, ← Finset.mul_sum, h0, mul_zero]
  have hnorm : ∀ j i, (v : ℝ) * ∑ a, M' j i a * M' j i a = 1 := by
    intro j i
    have := Morth m hm (j, i) (j, i)
    have h0 : ∑ a, Mcoef m (j, i) a * Mcoef m (j, i) a = m := by rw [this]; simp
    simp only [hM']
    have : ∀ a, s * Mcoef m (j, i) a * (s * Mcoef m (j, i) a)
        = s ^ 2 * (Mcoef m (j, i) a * Mcoef m (j, i) a) := fun a => by ring
    simp_rw [this, ← Finset.mul_sum, h0]
    nlinarith [hs2]
  have hblock : iIndepFun (fun j ω i => Z m s X j i ω) P :=
    block_indep hmeas hind hlaw M' horth_block
  set Φ : (Fin 4 → ℝ) → ℝ := fun z => (∑ i, z i ^ 2) / 2 with hΦ
  have hΦm : Measurable Φ := by simp only [hΦ]; fun_prop
  refine ⟨fun j ω => Φ (fun i => Z m s X j i ω), ?_, ?_, ?_, ?_⟩
  · intro j
    exact hΦm.comp (measurable_pi_iff.mpr (fun i => hZmeas j i))
  · exact hblock.comp (fun _ => Φ) (fun _ => hΦm)
  · intro j
    have hin : iIndepFun (fun i ω => Z m s X j i ω) P :=
      within_indep hmeas hind hlaw (M' j) (horth_in j)
    have hl : ∀ i, P.map (Z m s X j i) = gaussianReal 0 1 := by
      intro i
      have := law_lin hmeas hind hlaw (M' j i)
      have h1 := hnorm j i
      have e : Real.toNNReal ((v : ℝ) * ∑ a, M' j i a * M' j i a) = 1 := by rw [h1]; simp
      rw [e] at this
      exact this
    have h4 : (fun ω => Φ (fun i => Z m s X j i ω)) = fun ω =>
        (Z m s X j 0 ω ^ 2 + Z m s X j 1 ω ^ 2 + Z m s X j 2 ω ^ 2 + Z m s X j 3 ω ^ 2) / 2 := by
      funext ω; simp [hΦ, Fin.sum_univ_four]
    show Measure.map (fun ω => Φ (fun i => Z m s X j i ω)) P = gammaMeasure 2 1
    rw [h4]
    exact law_four_sq (fun i ω => Z m s X j i ω) (hZmeas j) hin hl
  · intro ω j
    have hz : ∀ i, Z m s X j i ω = s * ∑ a, Mcoef m (j, i) a * X a ω := by
      intro i; unfold Z; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    simp only [hz, mul_pow, ← Finset.mul_sum]
    simp only [hΦ, mul_pow, ← Finset.mul_sum]
    have : 2 * ((v:ℝ) * m) * ((s ^ 2 * ∑ i : Fin 4, (∑ a, Mcoef m (j, i) a * X a ω) ^ 2) / 2)
        = (s ^ 2 * ((v:ℝ) * m)) * ∑ i : Fin 4, (∑ a, Mcoef m (j, i) a * X a ω) ^ 2 := by ring
    rw [this, hs2, one_mul]

end NtruThreshold
