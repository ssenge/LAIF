import Mathlib
import MlweC
import MlweD
import MlweConstants
/-! Finite-index versions of the Hoeffding step `MlweD.estimate_prob` and of the union bound
(`T` runs indexed by `Fin T`). -/
open Real MeasureTheory ProbabilityTheory MlweD

namespace MlweH

theorem hoeffding_avg_fin {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℕ} (hT : 0 < T) (X : Fin T → Ω → ℝ)
    (hm : ∀ i, Measurable (X i)) (hb : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hind : iIndepFun X μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |(∑ i, (X i ω - μ[X i])) / T|} ≤ 2 * exp (-2 * T * t ^ 2) := by
  set Y : Fin T → Ω → ℝ := fun i ω => X i ω - ∫ ω', X i ω' ∂μ with hY
  have hsub : ∀ i, HasSubgaussianMGF (Y i) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μ := fun i =>
    hasSubgaussianMGF_of_mem_Icc (hm i).aemeasurable (ae_of_all _ (hb i))
  have hindY : iIndepFun Y μ :=
    hind.comp (fun i x => x - ∫ ω', X i ω' ∂μ) (fun i => measurable_id.sub_const _)
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hc : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) : ℝ) = 1 / 4 := by
    simp; norm_num
  have hTt : 0 ≤ (T : ℝ) * t := by positivity
  have hpos := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindY
    (c := fun _ => (‖(1 : ℝ) - 0‖₊ / 2) ^ 2) (s := Finset.univ) (fun i _ => hsub i) hTt
  have hneg := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    (hindY.comp (fun _ x => -x) (fun _ => measurable_neg))
    (c := fun _ => (‖(1 : ℝ) - 0‖₊ / 2) ^ 2) (s := Finset.univ) (fun i _ => (hsub i).neg) hTt
  have hsum : (∑ i : Fin T, (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) : ℝ)) = T * (1 / 4) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc]
  have hsum' : (((∑ i : Fin T, (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal)) : ℝ) = T * (1 / 4) := by
    rw [NNReal.coe_sum]; exact hsum
  have hexp : exp (-((T : ℝ) * t) ^ 2 / (2 * ((T : ℝ) * (1 / 4)))) = exp (-2 * T * t ^ 2) := by
    congr 1; field_simp; ring
  rw [hsum', hexp] at hpos hneg
  have hneg' : μ.real {ω | (T : ℝ) * t ≤ ∑ i, (-Y i ω)} ≤ exp (-2 * T * t ^ 2) := hneg
  have hsubset : {ω | t ≤ |(∑ i, Y i ω) / T|} ⊆
      {ω | (T : ℝ) * t ≤ ∑ i, Y i ω} ∪ {ω | (T : ℝ) * t ≤ ∑ i, (-Y i ω)} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, Set.mem_union] at hω ⊢
    rw [abs_div, abs_of_pos hTpos, le_div_iff₀ hTpos] at hω
    rcases le_abs'.1 (by rw [mul_comm]; exact hω : (T : ℝ) * t ≤ |∑ i, Y i ω|) with h | h
    · right; simp only [Finset.sum_neg_distrib]; linarith
    · left; exact h
  calc μ.real {ω | t ≤ |(∑ i, (X i ω - μ[X i])) / T|}
      ≤ μ.real ({ω | (T : ℝ) * t ≤ ∑ i, Y i ω} ∪ {ω | (T : ℝ) * t ≤ ∑ i, (-Y i ω)}) :=
        measureReal_mono hsubset
    _ ≤ _ := (measureReal_union_le _ _).trans (by linarith [hpos, hneg'])

theorem estimate_prob_fin {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N k q : ℕ} {δ : ℝ} (hN : 1 ≤ N) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (hδ : 0 < δ) (X : Fin (T8 N k q δ) → Ω → ℝ) (hm : ∀ i, Measurable (X i))
    (hb : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) (hind : iIndepFun X μ) (target : ℝ)
    (htrunc : |(∑ i, ∫ ω, X i ω ∂μ) / (T8 N k q δ : ℝ) - target| ≤ δ / (100 * N)) :
    μ.real {ω | eta1 N δ < |(∑ i, X i ω) / (T8 N k q δ : ℝ) - target|} ≤
      1 / (8 * N * k * q) := by
  have hT := T8_pos hN hk hq hδ
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hsub : {ω | eta1 N δ < |(∑ i, X i ω) / (T8 N k q δ : ℝ) - target|} ⊆
      {ω | δ / (16 * N) ≤ |(∑ i, (X i ω - ∫ ω', X i ω' ∂μ)) / (T8 N k q δ : ℝ)|} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    have e : (∑ i, (X i ω - ∫ ω', X i ω' ∂μ)) / (T8 N k q δ : ℝ) =
        (∑ i, X i ω) / (T8 N k q δ : ℝ) - (∑ i, ∫ ω', X i ω' ∂μ) / (T8 N k q δ : ℝ) := by
      rw [Finset.sum_sub_distrib, sub_div]
    rw [e]
    have h1 := abs_sub_le ((∑ i, X i ω) / (T8 N k q δ : ℝ))
      ((∑ i, ∫ ω', X i ω' ∂μ) / (T8 N k q δ : ℝ)) target
    unfold eta1 at hω
    linarith [abs_sub_comm ((∑ i, ∫ ω', X i ω' ∂μ) / (T8 N k q δ : ℝ)) target]
  refine (measureReal_mono hsub).trans ((hoeffding_avg_fin hT X hm hb hind (by positivity)).trans ?_)
  have := MlweConstants.hoeffding_T (N := (N : ℝ)) (k := k) (q := q) (δ := δ) (by exact_mod_cast hN)
    (by exact_mod_cast hk) (by exact_mod_cast hq) hδ
  unfold T8
  convert this using 3
  ring

end MlweH
