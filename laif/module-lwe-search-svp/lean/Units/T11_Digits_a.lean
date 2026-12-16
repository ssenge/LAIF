import Mathlib
import Targets.CycDefs
/-!
# Unit T11_Digits_a: truncation to binary digits of a perturbed random variable

Statement: let `Y` be a real random variable whose fractional part has density at most `2/α`, and
`Z` a random variable with `|Z - Y| ≤ ε₀`.  Then the `p`-digit truncations of `Z` and `Y` differ
with probability at most `2^{p+1} ε₀ (2/α)`; for `n` coordinates the probability that some
coordinate differs is at most `n` times this.  With `ε₀ = A 2^{-p'-1}` (centres of `p'`-digit cells
combined with weights of `ℓ_1` norm at most `A`) this gives the bound of `MlweD.trunc_prob`.
Proof: README, Lemma 8, "One residue" (the sentence on densities).
-/
open MlweTargets MeasureTheory

namespace MlweTargets


/-- If the integer parts of `z` and `y` differ and `|z - y| ≤ δ`, the fractional part of `y` lies
within `δ` of an integer. -/
lemma fract_near_of_floor_ne (y z δ : ℝ) (h : ⌊z⌋ ≠ ⌊y⌋) (hd : |z - y| ≤ δ) :
    Int.fract y < δ ∨ 1 - δ ≤ Int.fract y := by
  have h1 := abs_le.mp hd
  have hy := Int.floor_le y
  have hy' := Int.lt_floor_add_one y
  have hz := Int.floor_le z
  have hz' := Int.lt_floor_add_one z
  unfold Int.fract
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have : ⌊z⌋ + 1 ≤ ⌊y⌋ := hlt
    have : ((⌊z⌋ : ℝ) + 1) ≤ ⌊y⌋ := by exact_mod_cast this
    left; linarith
  · have : ⌊y⌋ + 1 ≤ ⌊z⌋ := hgt
    have : ((⌊y⌋ : ℝ) + 1) ≤ ⌊z⌋ := by exact_mod_cast this
    right; linarith

lemma fract_scale (p : ℕ) (y : ℝ) :
    Int.fract ((2 : ℝ) ^ p * y) = 2 ^ p * Int.fract y - ⌊(2 : ℝ) ^ p * Int.fract y⌋ := by
  have : (2 : ℝ) ^ p * y = ((2 ^ p * ⌊y⌋ : ℤ) : ℝ) + 2 ^ p * Int.fract y := by
    push_cast; unfold Int.fract; ring
  rw [this, Int.fract_intCast_add]; rfl

/-- The set of fractional parts at which a shift of size `δ / 2^p` can change the `p`-th digit. -/
noncomputable def badSet (p : ℕ) (δ : ℝ) : Set ℝ :=
  Set.Ico 0 1 ∩ ⋃ j ∈ Finset.range (2 ^ p),
    (Set.Ico ((j : ℝ) / 2 ^ p) ((j + δ) / 2 ^ p) ∪ Set.Ico ((j + 1 - δ) / 2 ^ p) ((j + 1) / 2 ^ p))

lemma badSet_meas (p : ℕ) (δ : ℝ) : MeasurableSet (badSet p δ) := by
  unfold badSet
  refine measurableSet_Ico.inter (Finset.measurableSet_biUnion _ fun j _ => ?_)
  exact measurableSet_Ico.union measurableSet_Ico

lemma badSet_sub (p : ℕ) (δ : ℝ) : badSet p δ ⊆ Set.Ico 0 1 := Set.inter_subset_left

lemma badSet_vol (p : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) : (volume (badSet p δ)).toReal ≤ 2 * δ := by
  have hp : (0 : ℝ) < 2 ^ p := by positivity
  have h1 : volume (badSet p δ) ≤ ENNReal.ofReal (2 * δ) := by
    calc volume (badSet p δ) ≤ volume (⋃ j ∈ Finset.range (2 ^ p),
        (Set.Ico ((j : ℝ) / 2 ^ p) ((j + δ) / 2 ^ p) ∪
          Set.Ico ((j + 1 - δ) / 2 ^ p) ((j + 1) / 2 ^ p))) := measure_mono Set.inter_subset_right
      _ ≤ ∑ j ∈ Finset.range (2 ^ p), volume (Set.Ico ((j : ℝ) / 2 ^ p) ((j + δ) / 2 ^ p) ∪
          Set.Ico ((j + 1 - δ) / 2 ^ p) ((j + 1) / 2 ^ p)) := measure_biUnion_finset_le _ _
      _ ≤ ∑ j ∈ Finset.range (2 ^ p), (ENNReal.ofReal (δ / 2 ^ p) + ENNReal.ofReal (δ / 2 ^ p)) := by
          refine Finset.sum_le_sum fun j _ => (measure_union_le _ _).trans ?_
          gcongr
          · rw [Real.volume_Ico]; apply ENNReal.ofReal_le_ofReal; apply le_of_eq; field_simp; ring
          · rw [Real.volume_Ico]; apply ENNReal.ofReal_le_ofReal; apply le_of_eq; field_simp; ring
      _ = ENNReal.ofReal (2 * δ) := by
          rw [Finset.sum_const, Finset.card_range, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; push_cast; field_simp; ring
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans (by rw [ENNReal.toReal_ofReal (by positivity)])

lemma fract_mem_badSet (p : ℕ) (δ y : ℝ) (h : Int.fract (2 ^ p * y) < δ ∨ 1 - δ ≤ Int.fract (2 ^ p * y)) :
    Int.fract y ∈ badSet p δ := by
  have hp : (0 : ℝ) < 2 ^ p := by positivity
  set f := Int.fract y with hf
  have f0 : 0 ≤ f := Int.fract_nonneg y
  have f1 : f < 1 := Int.fract_lt_one y
  rw [fract_scale] at h
  set j := ⌊(2 : ℝ) ^ p * f⌋ with hj
  have hj1 : (j : ℝ) ≤ 2 ^ p * f := Int.floor_le _
  have hj2 : 2 ^ p * f < j + 1 := Int.lt_floor_add_one _
  have hj0 : 0 ≤ j := Int.floor_nonneg.mpr (by positivity)
  have hjl : j < ((2 ^ p : ℕ) : ℤ) := by
    have : (j : ℝ) < 2 ^ p := by nlinarith
    exact_mod_cast this
  refine ⟨⟨f0, f1⟩, ?_⟩
  simp only [Set.mem_iUnion]
  refine ⟨j.toNat, Finset.mem_range.mpr (by omega), ?_⟩
  have hc : ((j.toNat : ℕ) : ℝ) = j := by exact_mod_cast Int.toNat_of_nonneg hj0
  rw [hc]
  rcases h with h | h
  · left
    constructor
    · rw [div_le_iff₀ hp]; linarith
    · rw [lt_div_iff₀ hp]; linarith
  · right
    constructor
    · rw [div_le_iff₀ hp]; linarith
    · rw [lt_div_iff₀ hp]; linarith

theorem trunc_agree_single {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y Z : Ω → ℝ) (hY : Measurable Y) (hZ : Measurable Z) (α ε₀ : ℝ) (p : ℕ) (hα : 0 < α)
    (hε₀ : 0 ≤ ε₀) (hclose : ∀ ω, |Z ω - Y ω| ≤ ε₀)
    (hdens : ∀ I : Set ℝ, MeasurableSet I → I ⊆ Set.Ico 0 1 →
      (P {ω | Int.fract (Y ω) ∈ I}).toReal ≤ (2 / α) * (volume I).toReal) :
    (P {ω | digitFloor p (Z ω) ≠ digitFloor p (Y ω)}).toReal ≤ 2 ^ (p + 1) * ε₀ * (2 / α) := by
  have hp : (0 : ℝ) < 2 ^ p := by positivity
  set δ : ℝ := 2 ^ p * ε₀ with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hsub : {ω | digitFloor p (Z ω) ≠ digitFloor p (Y ω)} ⊆ {ω | Int.fract (Y ω) ∈ badSet p δ} := by
    intro ω hω
    have hne : ⌊(2 : ℝ) ^ p * Z ω⌋ ≠ ⌊(2 : ℝ) ^ p * Y ω⌋ := by
      intro he; apply hω; unfold digitFloor; rw [he]
    have hcl : |2 ^ p * Z ω - 2 ^ p * Y ω| ≤ δ := by
      rw [← mul_sub, abs_mul, abs_of_pos hp]; exact mul_le_mul_of_nonneg_left (hclose ω) hp.le
    exact fract_mem_badSet p δ _ (fract_near_of_floor_ne _ _ _ hne hcl)
  have h1 := hdens (badSet p δ) (badSet_meas p δ) (badSet_sub p δ)
  have h2 := badSet_vol p δ hδ0
  have h3 : (P {ω | digitFloor p (Z ω) ≠ digitFloor p (Y ω)}).toReal ≤
      (P {ω | Int.fract (Y ω) ∈ badSet p δ}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have h4 : 0 ≤ 2 / α := by positivity
  calc _ ≤ _ := h3
    _ ≤ _ := h1
    _ ≤ (2 / α) * (2 * δ) := mul_le_mul_of_nonneg_left h2 h4
    _ = 2 ^ (p + 1) * ε₀ * (2 / α) := by rw [hδ]; ring

theorem trunc_agree_union {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (Y Z : Ω → Fin n → ℝ) (hY : ∀ i, Measurable fun ω => Y ω i)
    (hZ : ∀ i, Measurable fun ω => Z ω i) (α ε₀ : ℝ) (p : ℕ) (hα : 0 < α)
    (hε₀ : 0 ≤ ε₀) (hclose : ∀ ω i, |Z ω i - Y ω i| ≤ ε₀)
    (hdens : ∀ i (I : Set ℝ), MeasurableSet I → I ⊆ Set.Ico 0 1 →
      (P {ω | Int.fract (Y ω i) ∈ I}).toReal ≤ (2 / α) * (volume I).toReal) :
    (P {ω | ∃ i, digitFloor p (Z ω i) ≠ digitFloor p (Y ω i)}).toReal ≤
      n * (2 ^ (p + 1) * ε₀ * (2 / α)) := by
  have hs : ∀ i, (P {ω | digitFloor p (Z ω i) ≠ digitFloor p (Y ω i)}).toReal ≤
      2 ^ (p + 1) * ε₀ * (2 / α) := fun i =>
    trunc_agree_single P (fun ω => Y ω i) (fun ω => Z ω i) (hY i) (hZ i) α ε₀ p hα hε₀
      (fun ω => hclose ω i) (hdens i)
  have hset : {ω | ∃ i, digitFloor p (Z ω i) ≠ digitFloor p (Y ω i)} =
      ⋃ i ∈ (Finset.univ : Finset (Fin n)), {ω | digitFloor p (Z ω i) ≠ digitFloor p (Y ω i)} := by
    ext ω; simp
  rw [hset]
  have hle := measure_biUnion_finset_le (μ := P) (Finset.univ : Finset (Fin n))
    (fun i => {ω | digitFloor p (Z ω i) ≠ digitFloor p (Y ω i)})
  have hfin : ∑ i : Fin n, P {ω | digitFloor p (Z ω i) ≠ digitFloor p (Y ω i)} ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ => measure_ne_top _ _
  calc _ ≤ (∑ i : Fin n, P {ω | digitFloor p (Z ω i) ≠ digitFloor p (Y ω i)}).toReal :=
        ENNReal.toReal_mono hfin hle
    _ = ∑ i : Fin n, (P {ω | digitFloor p (Z ω i) ≠ digitFloor p (Y ω i)}).toReal :=
        ENNReal.toReal_sum fun i _ => measure_ne_top _ _
    _ ≤ ∑ _i : Fin n, 2 ^ (p + 1) * ε₀ * (2 / α) := Finset.sum_le_sum fun i _ => hs i
    _ = n * (2 ^ (p + 1) * ε₀ * (2 / α)) := by simp

/-- Non-vacuity: shifting by `2^{-p}` changes the truncation with probability `1` (so a bound on
`|Z - Y|` is needed), and the centre of the first cell of width `2^{-p}` truncates to its left end. -/
theorem trunc_nonvac (p : ℕ) :
    (∃ P : Measure ℝ, IsProbabilityMeasure P ∧
      (P {y | digitFloor p (y + 1 / 2 ^ p) ≠ digitFloor p y}).toReal = 1) ∧
    digitFloor p (1 / 2 ^ p + 1 / 2 ^ (p + 1)) = 1 / 2 ^ p := by
  have hp : (0 : ℝ) < 2 ^ p := by positivity
  refine ⟨⟨Measure.dirac 0, inferInstance, ?_⟩, ?_⟩
  · rw [Measure.dirac_apply_of_mem]
    · simp
    · simp only [Set.mem_setOf_eq, zero_add]
      unfold digitFloor
      have : (2 : ℝ) ^ p * (1 / 2 ^ p) = 1 := by field_simp
      rw [this]; simp
  · unfold digitFloor
    have : (2 : ℝ) ^ p * (1 / 2 ^ p + 1 / 2 ^ (p + 1)) = 3 / 2 := by
      rw [pow_succ]; field_simp; ring
    rw [this]
    have : ⌊(3 / 2 : ℝ)⌋ = 1 := by
      rw [Int.floor_eq_iff]; norm_num
    rw [this]; simp

end MlweTargets
