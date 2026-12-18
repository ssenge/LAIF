import Mathlib
import U11M3_World

/-!
# Non-vacuity of the sampler vocabulary

For the parameters `N = 2, d = 1, q = 2` and the lattice `X = ℤ^2` (standard basis), the exact
sampler is accurate and the sampler returning zero is not.
-/

open MeasureTheory Real MlweC

namespace U11M3

/-- The exact sampler is accurate for every lattice datum, every number of calls and every
width interval, with statistical distance `0`. -/
theorem exactS_accurate {P : Par} [NeZero P.N] (X : ModLat P) (lo hi : ℝ) (N : ℕ) :
    Accurate X (exactS X) lo hi N := by
  intro σ _
  simp [exactS, sdM_self]

/-- Concrete parameters: `N = 2`, `d = 1`, `q = 2`. -/
noncomputable def P0 : Par := ⟨2, 1, 1, 1, 2, 1, 1 / 2, 1 / 2⟩

instance : NeZero P0.N := ⟨by decide⟩

lemma mem_lat_single {n : ℕ} (v : En n) :
    v ∈ MlweJ.lat (fun i : Fin n => (EuclideanSpace.single i (1 : ℝ) : En n)) ↔
      ∀ i, ∃ z : ℤ, v i = z := by
  constructor
  · intro h
    unfold MlweJ.lat at h
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp h
    intro i
    refine ⟨c i, ?_⟩
    rw [← hc]
    simp [Finset.sum_apply, Pi.single_apply]
  · intro h
    choose z hz using h
    have : v = ∑ i : Fin n, z i • (EuclideanSpace.single i (1 : ℝ) : En n) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply, hz]
    rw [this]
    refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

lemma sg_int (c : Fin P0.N) : ∃ s : ℤ, MlweM.sg c = s := by
  unfold MlweM.sg; split_ifs
  · exact ⟨-1, by simp⟩
  · exact ⟨1, by simp⟩

/-- The standard lattice `ℤ^2` as an `O`-module lattice for `O = ℤ[x]/(x^2 + 1)`. -/
noncomputable def stdLat : ModLat P0 where
  r := P0.n
  b := fun i => EuclideanSpace.single i (1 : ℝ)
  indep := by
    have h := (EuclideanSpace.basisFun (Fin P0.n) ℝ).toBasis.linearIndependent
    have e : (fun i : Fin P0.n => (EuclideanSpace.single i (1 : ℝ) : En P0.n)) =
        ⇑(EuclideanSpace.basisFun (Fin P0.n) ℝ).toBasis := by
      ext i : 1; simp [EuclideanSpace.basisFun_apply]
    rw [e]; exact h
  ratl := fun i j => ⟨if i = j then 1 else 0, by
    by_cases h : i = j <;> simp [h, eq_comm]⟩
  inv := by
    intro v hv
    rw [mem_lat_single] at hv ⊢
    intro i
    obtain ⟨z, hz⟩ := hv (finProdFinEquiv ((finProdFinEquiv.symm i).1 - 1, (finProdFinEquiv.symm i).2))
    obtain ⟨s, hs⟩ := sg_int (finProdFinEquiv.symm i).1
    exact ⟨s * z, by simp [xmulBlock, hz, hs]⟩


lemma q0 : (P0.q : ℝ) = 2 := by norm_num [P0]

/-- The first coordinate index. -/
def i0 : Fin P0.n := ⟨0, by decide⟩

lemma yhalf_mem : ((1 / 2 : ℝ) • (EuclideanSpace.single i0 (1 : ℝ) : En P0.n)) ∈ stdLat.Y := by
  refine ⟨EuclideanSpace.single i0 (1 : ℝ), Submodule.subset_span ⟨i0, rfl⟩, ?_⟩
  simp [q0]

lemma dgRaw_zero_singleton : dgRaw stdLat.Y 1 0 {0} = 1 := by
  rw [dgRaw, Measure.sum_apply _ (measurableSet_singleton _)]
  rw [tsum_eq_single (0 : stdLat.Y)]
  · simp [gw]
  · intro x hx
    have : ((x : stdLat.Y) : En P0.n) ≠ 0 := fun h => hx (Subtype.ext h)
    simp [this]

lemma dgRaw_univ_ge : ENNReal.ofReal (4 / 3) ≤ dgRaw stdLat.Y 1 0 Set.univ := by
  rw [dgRaw_univ]
  let y : stdLat.Y := ⟨_, yhalf_mem⟩
  have hne : (0 : stdLat.Y) ≠ y := by
    intro h
    have h2 := congrArg (fun x : stdLat.Y => (x : En P0.n) i0) h
    simp [y, i0] at h2
  refine le_trans ?_ (ENNReal.sum_le_tsum {0, y})
  rw [Finset.sum_pair hne]
  have h0 : gw 1 (((0 : stdLat.Y) : En P0.n) + 0) = 1 := by simp [gw]
  have hy : ENNReal.ofReal (1 / 3) ≤ gw 1 ((y : En P0.n) + 0) := by
    unfold gw
    apply ENNReal.ofReal_le_ofReal
    have hn : ‖(y : En P0.n)‖ = 1 / 2 := by
      simp [y, norm_smul]
    simp only [add_zero, hn]
    have h1 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg]
      have := Real.exp_one_lt_d9
      rw [inv_eq_one_div, div_le_div_iff₀ (by norm_num) (Real.exp_pos 1)]
      linarith
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have := Real.pi_lt_four
    nlinarith [Real.pi_pos]
  rw [h0]
  calc ENNReal.ofReal (4 / 3) = 1 + ENNReal.ofReal (1 / 3) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    _ ≤ _ := by gcongr

lemma dgM_zero_le : dgM stdLat.Y 1 0 {0} ≤ ENNReal.ofReal (3 / 4) := by
  have hge := dgRaw_univ_ge
  rw [dgM, Measure.smul_apply, smul_eq_mul, dgRaw_zero_singleton, mul_one]
  have : ENNReal.ofReal (3 / 4) = (ENNReal.ofReal (4 / 3))⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  rw [this]
  exact ENNReal.inv_le_inv.mpr hge

/-- The sampler returning zero is not accurate for width `1` and one call: the statistical
distance to the discrete Gaussian is at least `1/4`. -/
theorem zeroS_sd_ge : 1 / 4 ≤ sdM ((zeroS stdLat).joint 1 (fun _ => 1))
    (Measure.pi fun i : Fin 1 => dgM stdLat.Y 1 0) := by
  haveI : IsProbabilityMeasure (dgM stdLat.Y 1 0) := dgM_prob (stdLat.isLat_Y (by norm_num [P0])) one_pos 0
  haveI : IsProbabilityMeasure ((zeroS stdLat).joint 1 (fun _ => 1)) := by
    simp only [zeroS]; infer_instance
  have hA : MeasurableSet (Set.pi Set.univ fun _ : Fin 1 => ({0} : Set (En P0.n))) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_singleton _)
  have h := abs_le_sdM ((zeroS stdLat).joint 1 (fun _ => 1))
    (Measure.pi fun i : Fin 1 => dgM stdLat.Y 1 0) hA
  have h1 : ((zeroS stdLat).joint 1 (fun _ => 1)).real
      (Set.pi Set.univ fun _ : Fin 1 => ({0} : Set (En P0.n))) = 1 := by
    simp [zeroS, Measure.real, Set.mem_pi]
  have h2 : (Measure.pi fun i : Fin 1 => dgM stdLat.Y 1 0).real
      (Set.pi Set.univ fun _ : Fin 1 => ({0} : Set (En P0.n))) ≤ 3 / 4 := by
    rw [Measure.real, Measure.pi_pi]
    simp only [Finset.univ_unique, Finset.prod_singleton]
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top dgM_zero_le
    rwa [ENNReal.toReal_ofReal (by norm_num)] at this
  rw [h1] at h
  have h3 : 0 ≤ (Measure.pi fun i : Fin 1 => dgM stdLat.Y 1 0).real
      (Set.pi Set.univ fun _ : Fin 1 => ({0} : Set (En P0.n))) := measureReal_nonneg
  rw [abs_of_nonneg (by linarith)] at h
  linarith

/-- The sampler returning zero is not accurate: failing case for `Accurate`. -/
theorem zeroS_not_accurate (lo hi : ℝ) (h1 : lo ≤ 1) (h2 : 1 ≤ hi) :
    ¬ Accurate stdLat (zeroS stdLat) lo hi 1 := by
  intro h
  have := h (fun _ => 1) (fun _ => ⟨h1, h2⟩)
  have := zeroS_sd_ge
  linarith

/-- Non-vacuity of `Accurate`: it holds for the exact sampler and fails for the zero sampler. -/
theorem accurate_nonvacuous (lo hi : ℝ) (h1 : lo ≤ 1) (h2 : 1 ≤ hi) (N : ℕ) :
    Accurate stdLat (exactS stdLat) lo hi N ∧ ¬ Accurate stdLat (zeroS stdLat) lo hi 1 :=
  ⟨exactS_accurate _ _ _ _, zeroS_not_accurate lo hi h1 h2⟩

end U11M3
