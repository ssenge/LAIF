import Mathlib
import MlweE
import MlweConstants
/-!
# Digit truncation of the torus `ℝ/ℤ`

A solver reads `p` binary digits of a coordinate of the torus.  Here the grid of `2^p` cells
`[j 2^{-p}, (j+1) 2^{-p})`, `0 ≤ j < 2^p`, is modelled on `[0, 1)`.

* `trunc_error`, `centre_error`: the truncation `⌊2^p b⌋ / 2^p` lies in `(b - 2^{-p}, b]`, and the centre of
  the cell is within `2^{-(p+1)}` of `b`.
* `cellMass p f j = ∫_{j 2^{-p}}^{(j+1) 2^{-p}} f`: the law on the grid of a density `f` on `[0, 1]`.
  `cellMass_sum` shows that it has total mass `∫₀¹ f`, `cellMass_one` that the uniform density gives the
  uniform law, and `tv_cellMass_le` that the statistical distance of the grid laws is at most
  half the `L¹` distance of the densities.  Consequently a smoothing bound for the continuous
  torus carries through to the grid (`smoothing_carries_through`).
* `bad_volume`, `trunc_prob_le`: if a perturbation of size at most `η` changes the truncation of a
  coordinate `x ∈ [0,1)`, then `x` lies within `η` of a grid point; the set of such `x` has measure at
  most `2^{p+1} η`, so for a density bounded by `ρ` the probability is at most `ρ 2^{p+1} η`.
  Together with `trunc_bound` of `MlweConstants`, this gives the bound `δ/(100 N)` used for
  `m N` coordinates.
-/
open MeasureTheory Set MlweE

namespace MlweLTrunc

/-! ## Rounding error -/

lemma trunc_error (p : ℕ) (b : ℝ) :
    MlweConstants.floorP p b ≤ b ∧ b < MlweConstants.floorP p b + 1 / 2 ^ p := by
  unfold MlweConstants.floorP
  have h2 : (0 : ℝ) < 2 ^ p := by positivity
  constructor
  · rw [div_le_iff₀ h2]
    have := Int.floor_le (2 ^ p * b)
    linarith
  · have := Int.lt_floor_add_one (2 ^ p * b)
    rw [← add_div, lt_div_iff₀ h2]
    linarith

lemma centre_error (p : ℕ) (b : ℝ) :
    |b - (MlweConstants.floorP p b + 1 / 2 ^ (p + 1))| ≤ 1 / 2 ^ (p + 1) := by
  obtain ⟨h1, h2⟩ := trunc_error p b
  have e : (1 : ℝ) / 2 ^ p = 2 * (1 / 2 ^ (p + 1)) := by
    rw [pow_succ]; field_simp
  rw [abs_le]
  constructor <;> linarith

/-! ## Laws on the grid -/

/-- The mass of the `j`-th cell of the grid with `2^p` cells under the density `f`. -/
noncomputable def cellMass (p : ℕ) (f : ℝ → ℝ) (j : Fin (2 ^ p)) : ℝ :=
  ∫ x in ((j : ℕ) / 2 ^ p : ℝ)..(((j : ℕ) + 1) / 2 ^ p : ℝ), f x

lemma cellMass_one (p : ℕ) (j : Fin (2 ^ p)) : cellMass p (fun _ => 1) j = ((2 ^ p : ℕ) : ℝ)⁻¹ := by
  unfold cellMass
  rw [intervalIntegral.integral_const]
  push_cast
  simp only [smul_eq_mul, mul_one]
  field_simp
  ring

lemma cellMass_sum (p : ℕ) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    ∑ j, cellMass p f j = ∫ x in (0 : ℝ)..1, f x := by
  have hN : (0 : ℝ) < 2 ^ p := by positivity
  have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := f) (a := fun j : ℕ => (j : ℝ) / 2 ^ p) (n := 2 ^ p) (fun k hk => by
      refine hf.mono_set ?_
      have hk' : (k : ℝ) + 1 ≤ 2 ^ p := by exact_mod_cast hk
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [uIcc_of_le (by gcongr; linarith), uIcc_of_le (by norm_num)]
      refine Icc_subset_Icc ?_ ?_
      · positivity
      · rw [div_le_one hN]; push_cast; linarith)
  simp only [Nat.cast_zero, zero_div] at h
  have e : ((2 ^ p : ℕ) : ℝ) / 2 ^ p = 1 := by push_cast; field_simp
  rw [e] at h
  rw [← h, ← Fin.sum_univ_eq_sum_range (fun k => ∫ x in ((k : ℕ) / 2 ^ p : ℝ)..(((k + 1 : ℕ) : ℝ) / 2 ^ p), f x)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold cellMass
  push_cast
  rfl

/-- **The statistical distance of grid laws is at most half the `L¹` distance of the densities.** -/
theorem tv_cellMass_le (p : ℕ) {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) :
    tv (cellMass p f) (cellMass p g) ≤ (∫ x in (0 : ℝ)..1, |f x - g x|) / 2 := by
  have hN : (0 : ℝ) < 2 ^ p := by positivity
  have hfg : IntervalIntegrable (fun x => |f x - g x|) volume 0 1 := (hf.sub hg).abs
  have hcell : ∀ j : Fin (2 ^ p), |cellMass p f j - cellMass p g j| ≤
      cellMass p (fun x => |f x - g x|) j := by
    intro j
    have hj : (j : ℕ) < 2 ^ p := j.2
    have hj' : ((j : ℕ) : ℝ) + 1 ≤ 2 ^ p := by exact_mod_cast hj
    have hsub : ∀ h : ℝ → ℝ, IntervalIntegrable h volume 0 1 →
        IntervalIntegrable h volume (((j : ℕ) / 2 ^ p : ℝ)) ((((j : ℕ) + 1) / 2 ^ p : ℝ)) := by
      intro h hh
      refine hh.mono_set ?_
      have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
      rw [uIcc_of_le (by gcongr; linarith), uIcc_of_le (by norm_num)]
      refine Icc_subset_Icc (by positivity) ?_
      rw [div_le_one hN]; linarith
    have hle : ((j : ℕ) / 2 ^ p : ℝ) ≤ (((j : ℕ) + 1) / 2 ^ p : ℝ) := by gcongr; linarith
    unfold cellMass
    rw [← intervalIntegral.integral_sub (hsub f hf) (hsub g hg)]
    exact intervalIntegral.abs_integral_le_integral_abs hle
  unfold tv
  have : ∑ j, |cellMass p f j - cellMass p g j| ≤ ∫ x in (0 : ℝ)..1, |f x - g x| := by
    calc _ ≤ ∑ j, cellMass p (fun x => |f x - g x|) j := Finset.sum_le_sum fun j _ => hcell j
      _ = _ := cellMass_sum p hfg
  linarith

/-- **The smoothing bound carries through the truncation**: if the density `f` of a coordinate is
within `ε` of the uniform density in the sense `(∫₀¹ |f - 1|)/2 ≤ ε`, then the law of the `p` digits
is within `ε` of the uniform law on the grid. -/
theorem smoothing_carries_through (p : ℕ) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) {ε : ℝ}
    (h : (∫ x in (0 : ℝ)..1, |f x - 1|) / 2 ≤ ε) :
    tv (cellMass p f) (fun _ : Fin (2 ^ p) => ((2 ^ p : ℕ) : ℝ)⁻¹) ≤ ε := by
  have h1 : tv (cellMass p f) (cellMass p (fun _ => 1)) ≤ ε :=
    le_trans (tv_cellMass_le p hf intervalIntegrable_const) h
  have e : cellMass p (fun _ : ℝ => (1 : ℝ)) = fun _ : Fin (2 ^ p) => ((2 ^ p : ℕ) : ℝ)⁻¹ :=
    funext (cellMass_one p)
  rwa [e] at h1

/-! ## Truncation boundaries -/

/-- The points of `[0,1)` for which a perturbation of size at most `η` can change the `p`-digit
truncation. -/
def badSet (p : ℕ) (η : ℝ) : Set ℝ :=
  {x | x ∈ Ico (0 : ℝ) 1 ∧ ∃ y : ℝ, |y - x| ≤ η ∧ ⌊2 ^ p * y⌋ ≠ ⌊2 ^ p * x⌋}

/-- A point of `badSet` is within `η` of a grid point `j / 2^p`, `0 ≤ j ≤ 2^p`. -/
lemma bad_near {p : ℕ} {η x : ℝ} (hx : x ∈ badSet p η) :
    ∃ j : ℕ, j ≤ 2 ^ p ∧ |x - (j : ℝ) / 2 ^ p| ≤ η := by
  obtain ⟨⟨hx0, hx1⟩, y, hy, hne⟩ := hx
  have hN : (0 : ℝ) < 2 ^ p := by positivity
  set X : ℝ := 2 ^ p * x with hX
  have hX0 : 0 ≤ X := by positivity
  have hX1 : X < 2 ^ p := by rw [hX]; nlinarith
  set a : ℤ := ⌊X⌋ with ha
  have ha0 : 0 ≤ a := Int.floor_nonneg.2 hX0
  have ha1 : a + 1 ≤ 2 ^ p := by
    have : a < 2 ^ p := by
      rw [ha, Int.floor_lt]; exact_mod_cast hX1
    exact_mod_cast this
  have hc : ((2 ^ p : ℕ) : ℤ) = (2 : ℤ) ^ p := by push_cast; rfl
  have hay : (a : ℝ) ≤ X := Int.floor_le X
  have hXa : X < a + 1 := Int.lt_floor_add_one X
  have hXe : (2 : ℝ) ^ p * x = X := hX.symm
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- floor of y smaller: y < a / 2^p ≤ x
    have h2 : 2 ^ p * y < a := (Int.floor_lt).1 hlt
    have hj : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast Int.toNat_of_nonneg ha0
    refine ⟨a.toNat, by omega, ?_⟩
    rw [hj]
    have h3 : y < (a : ℝ) / 2 ^ p := by rw [lt_div_iff₀ hN]; linarith
    have h4 : (a : ℝ) / 2 ^ p ≤ x := by rw [div_le_iff₀ hN]; linarith
    have h5 : y - x ≥ -η := by
      have := (abs_le.1 hy).1; linarith
    rw [abs_le]; constructor <;> [skip; skip] <;> nlinarith [abs_le.1 hy]
  · have h2 : (a : ℝ) + 1 ≤ 2 ^ p * y := by
      have h6 : a + 1 ≤ ⌊2 ^ p * y⌋ := hgt
      have h7 : ((a + 1 : ℤ) : ℝ) ≤ (⌊2 ^ p * y⌋ : ℝ) := by exact_mod_cast h6
      push_cast at h7
      linarith [Int.floor_le (2 ^ p * y)]
    have ha1' : 0 ≤ a + 1 := by omega
    have hj : (((a + 1).toNat : ℕ) : ℝ) = (a : ℝ) + 1 := by
      have := Int.toNat_of_nonneg ha1'
      have h8 : (((a + 1).toNat : ℕ) : ℝ) = ((a + 1 : ℤ) : ℝ) := by exact_mod_cast this
      rw [h8]; push_cast; ring
    refine ⟨(a + 1).toNat, by omega, ?_⟩
    rw [hj]
    have h3 : (a + 1 : ℝ) / 2 ^ p ≤ y := by rw [div_le_iff₀ hN]; linarith
    have h4 : x < (a + 1 : ℝ) / 2 ^ p := by rw [lt_div_iff₀ hN]; linarith
    rw [abs_le]; constructor <;> nlinarith [abs_le.1 hy]

/-- The measurable cover of `badSet`: windows of half-width `η` around the grid points. -/
noncomputable def cover (p : ℕ) (η : ℝ) : Set ℝ :=
  (Icc 0 η ∪ Icc (1 - η) 1 ∪ ⋃ j ∈ Finset.Ico (1 : ℕ) (2 ^ p), Icc ((j : ℝ) / 2 ^ p - η) ((j : ℝ) / 2 ^ p + η)) ∩
    Ico (0 : ℝ) 1

lemma bad_subset (p : ℕ) (η : ℝ) : badSet p η ⊆ cover p η := by
  intro x hx
  have hx' := hx
  obtain ⟨j, hj, hjx⟩ := bad_near hx'
  unfold cover
  refine ⟨?_, hx.1⟩
  have hN : (0 : ℝ) < 2 ^ p := by positivity
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · left; left
    simp only [Nat.cast_zero, zero_div, sub_zero] at hjx
    exact ⟨hx.1.1, (abs_le.1 hjx).2⟩
  · rcases lt_or_eq_of_le hj with hlt | heq
    · right
      simp only [Set.mem_iUnion]
      refine ⟨j, Finset.mem_Ico.2 ⟨hj0, hlt⟩, ?_⟩
      have := abs_le.1 hjx
      exact ⟨by linarith, by linarith⟩
    · left; right
      subst heq
      have e : (((2 ^ p : ℕ) : ℝ)) / 2 ^ p = 1 := by push_cast; field_simp
      rw [e] at hjx
      have := abs_le.1 hjx
      exact ⟨by linarith, hx.1.2.le⟩

lemma cover_measurable (p : ℕ) (η : ℝ) : MeasurableSet (cover p η) := by
  unfold cover
  refine MeasurableSet.inter (MeasurableSet.union (MeasurableSet.union measurableSet_Icc
    measurableSet_Icc) (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc))
    measurableSet_Ico

/-- **The grid points are few**: the cover has measure at most `2^{p+1} η`. -/
lemma cover_volume (p : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    volume (cover p η) ≤ ENNReal.ofReal (2 ^ (p + 1) * η) := by
  unfold cover
  refine le_trans (measure_mono inter_subset_left) ?_
  refine le_trans (measure_union_le _ _) ?_
  refine le_trans (add_le_add (measure_union_le _ _) (measure_biUnion_finset_le _ _)) ?_
  simp only [Real.volume_Icc]
  have e1 : (η - 0 : ℝ) = η := by ring
  have e2 : (1 - (1 - η) : ℝ) = η := by ring
  have hw : ∀ j : ℕ, (((j : ℝ) / 2 ^ p + η) - ((j : ℝ) / 2 ^ p - η)) = 2 * η := fun j => by ring
  simp only [e1, e2, hw, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hp1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  have hcast : (((2 ^ p - 1 : ℕ)) : ℝ) = 2 ^ p - 1 := by
    rw [Nat.cast_sub hp1]; push_cast; ring
  rw [← ENNReal.ofReal_natCast, hcast, ← ENNReal.ofReal_mul (by
    have : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
    linarith), ← ENNReal.ofReal_add hη hη, ← ENNReal.ofReal_add (by positivity) (by
    have : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
    nlinarith)]
  apply ENNReal.ofReal_le_ofReal
  have : (2 : ℝ) ^ (p + 1) = 2 * 2 ^ p := by ring
  rw [this]; nlinarith

/-- **Probability of a different truncation.**  For a density `f ≤ ρ` on `[0, 1)`, the mass of the
points where a perturbation of size at most `η` can change the `p`-digit truncation is at most
`ρ 2^{p+1} η`. -/
theorem trunc_prob_le (p : ℕ) {f : ℝ → ℝ} {ρ η : ℝ} (hρ : 0 ≤ ρ) (hη : 0 ≤ η)
    (hf : ∀ x ∈ Ico (0 : ℝ) 1, f x ≤ ρ) :
    ∫⁻ x in badSet p η, ENNReal.ofReal (f x) ≤ ENNReal.ofReal (ρ * 2 ^ (p + 1) * η) := by
  calc ∫⁻ x in badSet p η, ENNReal.ofReal (f x)
      ≤ ∫⁻ x in cover p η, ENNReal.ofReal (f x) := lintegral_mono_set (bad_subset p η)
    _ ≤ ∫⁻ _x in cover p η, ENNReal.ofReal ρ :=
        setLIntegral_mono' (cover_measurable p η) fun x hx =>
          ENNReal.ofReal_le_ofReal (hf x hx.2)
    _ = ENNReal.ofReal ρ * volume (cover p η) := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal ρ * ENNReal.ofReal (2 ^ (p + 1) * η) := by gcongr; exact cover_volume p hη
    _ = ENNReal.ofReal (ρ * 2 ^ (p + 1) * η) := by
        rw [← ENNReal.ofReal_mul hρ]; congr 1; ring

/-- **The total disagreement bound.**  With `η = A 2^{-p'-1}`, `ρ = 2/α` and `p' = p + ⌈log₂(200 m N² A/(α δ))⌉`,
`m N` coordinates have total disagreement probability at most `δ/(100 N)`: the per-coordinate bound
of `trunc_prob_le` times `m N` is the left side of `MlweConstants.trunc_bound`. -/
theorem trunc_total {m N A α δ : ℝ} (hm : 0 < m) (hN : 0 < N) (hA : 0 < A) (hα : 0 < α)
    (hδ : 0 < δ) (p : ℕ) :
    m * N * ((2 / α) * 2 ^ (p + 1) * (A / 2 ^ (p + ⌈Real.logb 2 (200 * m * N ^ 2 * A / (α * δ))⌉₊ + 1)))
      ≤ δ / (100 * N) := by
  have := MlweConstants.trunc_bound hm hN hA hα hδ p
  calc _ = m * N * 2 ^ (p + 1) * A / 2 ^ (p + ⌈Real.logb 2 (200 * m * N ^ 2 * A / (α * δ))⌉₊ + 1) *
        (2 / α) := by ring
    _ ≤ _ := this

/-! ## Non-vacuity -/

/-- Instance of `smoothing_carries_through`: the constant density `1` (with `ε = 0`). -/
example (p : ℕ) :
    tv (cellMass p (fun _ => (1 : ℝ))) (fun _ : Fin (2 ^ p) => ((2 ^ p : ℕ) : ℝ)⁻¹) ≤ 0 :=
  smoothing_carries_through p intervalIntegrable_const (ε := 0) (by simp)

/-- Without the hypothesis `(∫|f-1|)/2 ≤ ε` the conclusion fails: the density `2x` on two cells has
cell masses `1/4` and `3/4`, at statistical distance `1/4` from the uniform law. -/
lemma smoothing_fails_without_bound :
    ¬ tv (cellMass 1 (fun x : ℝ => 2 * x)) (fun _ : Fin (2 ^ 1) => ((2 ^ 1 : ℕ) : ℝ)⁻¹) ≤ 0 := by
  have h0 : cellMass 1 (fun x : ℝ => 2 * x) ⟨0, by norm_num⟩ = 1 / 4 := by
    unfold cellMass
    simp only [Fin.val_zero, Nat.cast_zero, zero_div, pow_one]
    rw [intervalIntegral.integral_const_mul, integral_id]
    norm_num
  have h1 : cellMass 1 (fun x : ℝ => 2 * x) ⟨1, by norm_num⟩ = 3 / 4 := by
    unfold cellMass
    simp only [pow_one]
    rw [intervalIntegral.integral_const_mul, integral_id]
    norm_num
  unfold tv
  show ¬ (∑ ω : Fin 2, |cellMass 1 (fun x : ℝ => 2 * x) ω - ((2 ^ 1 : ℕ) : ℝ)⁻¹|) / 2 ≤ 0
  rw [Fin.sum_univ_two]
  have e0 : cellMass 1 (fun x : ℝ => 2 * x) 0 = 1 / 4 := h0
  have e1 : cellMass 1 (fun x : ℝ => 2 * x) 1 = 3 / 4 := h1
  rw [e0, e1]
  norm_num [abs_of_neg, abs_of_pos]

/-- Without the density bound the conclusion of `trunc_prob_le` fails: the density `2` on `[0,1)`
with `ρ = 1`, `p = 0`, `η = 1/4`. -/
lemma trunc_prob_fails_without_bound :
    ¬ ∫⁻ x in badSet 0 (1 / 4), ENNReal.ofReal ((fun _ : ℝ => (2 : ℝ)) x) ≤
      ENNReal.ofReal (1 * 2 ^ (0 + 1) * (1 / 4)) := by
  intro h
  have hsub : (Ico (0 : ℝ) (1 / 4) ∪ Ico (3 / 4) 1) ⊆ badSet 0 (1 / 4) := by
    rintro x (hx | hx)
    · refine ⟨⟨hx.1, by linarith [hx.2]⟩, x - 1 / 4, by rw [abs_le]; constructor <;> linarith, ?_⟩
      simp only [pow_zero, one_mul]
      have h1 : ⌊x - 1 / 4⌋ = -1 := by
        rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith [hx.1, hx.2]
      have h2 : ⌊x⌋ = 0 := by
        rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith [hx.1, hx.2]
      rw [h1, h2]; norm_num
    · refine ⟨⟨by linarith [hx.1], hx.2⟩, x + 1 / 4, by rw [abs_le]; constructor <;> linarith, ?_⟩
      simp only [pow_zero, one_mul]
      have h1 : ⌊x + 1 / 4⌋ = 1 := by
        rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith [hx.1, hx.2]
      have h2 : ⌊x⌋ = 0 := by
        rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith [hx.1, hx.2]
      rw [h1, h2]; norm_num
  have hlow : ∫⁻ x in (Ico (0 : ℝ) (1 / 4) ∪ Ico (3 / 4) 1), ENNReal.ofReal ((fun _ : ℝ => (2 : ℝ)) x)
      ≤ ∫⁻ x in badSet 0 (1 / 4), ENNReal.ofReal ((fun _ : ℝ => (2 : ℝ)) x) :=
    lintegral_mono_set hsub
  have hdisj : Disjoint (Ico (0 : ℝ) (1 / 4)) (Ico (3 / 4) 1) := by
    rw [Set.disjoint_left]; intro x hx hx'; linarith [hx.2, hx'.1]
  have hval : ∫⁻ x in (Ico (0 : ℝ) (1 / 4) ∪ Ico (3 / 4) 1), ENNReal.ofReal ((fun _ : ℝ => (2 : ℝ)) x)
      = ENNReal.ofReal 1 := by
    rw [setLIntegral_const, measure_union hdisj measurableSet_Ico]
    simp only [Real.volume_Ico]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num
  have := le_trans (hval ▸ hlow) h
  have h3 : (1 : ℝ) ≤ 1 * 2 ^ (0 + 1) * (1 / 4) := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 this
  norm_num at h3

end MlweLTrunc

#print axioms MlweLTrunc.trunc_error
#print axioms MlweLTrunc.centre_error
#print axioms MlweLTrunc.cellMass_sum
#print axioms MlweLTrunc.tv_cellMass_le
#print axioms MlweLTrunc.smoothing_carries_through
#print axioms MlweLTrunc.trunc_prob_le
#print axioms MlweLTrunc.trunc_total
#print axioms MlweLTrunc.smoothing_fails_without_bound
#print axioms MlweLTrunc.trunc_prob_fails_without_bound
