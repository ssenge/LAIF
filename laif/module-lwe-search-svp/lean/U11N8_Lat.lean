import Mathlib
import U11M3_World
import U11M3_Main

/-!
# A concrete lattice datum of dimension six

`N = 2`, `d = 3`, `q = 2`, with the lattice `ℤ^6`: the sampler returning zero is not accurate.
-/

open MeasureTheory Real MlweC U11M3

namespace U11N8

/-- Concrete parameters: `N = 2`, `d = 3`, `q = 2`. -/
noncomputable def P1 : Par := ⟨2, 3, 1, 1, 2, 1, 1 / 2, 1 / 2⟩

instance : NeZero P1.N := ⟨by decide⟩

lemma sg_int1 (c : Fin P1.N) : ∃ s : ℤ, MlweM.sg c = s := by
  unfold MlweM.sg; split_ifs
  · exact ⟨-1, by simp⟩
  · exact ⟨1, by simp⟩

/-- The standard lattice `ℤ^6` as an `O`-module lattice for `O = ℤ[x]/(x^2 + 1)`. -/
noncomputable def stdLat1 : ModLat P1 where
  r := P1.n
  b := fun i => EuclideanSpace.single i (1 : ℝ)
  indep := by
    have h := (EuclideanSpace.basisFun (Fin P1.n) ℝ).toBasis.linearIndependent
    have e : (fun i : Fin P1.n => (EuclideanSpace.single i (1 : ℝ) : En P1.n)) =
        ⇑(EuclideanSpace.basisFun (Fin P1.n) ℝ).toBasis := by
      ext i : 1; simp [EuclideanSpace.basisFun_apply]
    rw [e]; exact h
  ratl := fun i j => ⟨if i = j then 1 else 0, by
    by_cases h : i = j <;> simp [h, eq_comm]⟩
  inv := by
    intro v hv
    rw [mem_lat_single] at hv ⊢
    intro i
    obtain ⟨z, hz⟩ := hv (finProdFinEquiv ((finProdFinEquiv.symm i).1 - 1, (finProdFinEquiv.symm i).2))
    obtain ⟨s, hs⟩ := sg_int1 (finProdFinEquiv.symm i).1
    exact ⟨s * z, by simp [xmulBlock, hz, hs]⟩


lemma q1 : (P1.q : ℝ) = 2 := by norm_num [P1]

/-- The first coordinate index. -/
def i1 : Fin P1.n := ⟨0, by decide⟩

lemma yhalf_mem1 : ((1 / 2 : ℝ) • (EuclideanSpace.single i1 (1 : ℝ) : En P1.n)) ∈ stdLat1.Y := by
  refine ⟨EuclideanSpace.single i1 (1 : ℝ), Submodule.subset_span ⟨i1, rfl⟩, ?_⟩
  simp [q1]

lemma dgRaw_zero_singleton1 : dgRaw stdLat1.Y 1 0 {0} = 1 := by
  rw [dgRaw, Measure.sum_apply _ (measurableSet_singleton _)]
  rw [tsum_eq_single (0 : stdLat1.Y)]
  · simp [gw]
  · intro x hx
    have : ((x : stdLat1.Y) : En P1.n) ≠ 0 := fun h => hx (Subtype.ext h)
    simp [this]

lemma dgRaw_univ_ge1 : ENNReal.ofReal (4 / 3) ≤ dgRaw stdLat1.Y 1 0 Set.univ := by
  rw [dgRaw_univ]
  let y : stdLat1.Y := ⟨_, yhalf_mem1⟩
  have hne : (0 : stdLat1.Y) ≠ y := by
    intro h
    have h2 := congrArg (fun x : stdLat1.Y => (x : En P1.n) i1) h
    simp [y, i1] at h2
  refine le_trans ?_ (ENNReal.sum_le_tsum {0, y})
  rw [Finset.sum_pair hne]
  have h0 : gw 1 (((0 : stdLat1.Y) : En P1.n) + 0) = 1 := by simp [gw]
  have hy : ENNReal.ofReal (1 / 3) ≤ gw 1 ((y : En P1.n) + 0) := by
    unfold gw
    apply ENNReal.ofReal_le_ofReal
    have hn : ‖(y : En P1.n)‖ = 1 / 2 := by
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

lemma dgM_zero_le1 : dgM stdLat1.Y 1 0 {0} ≤ ENNReal.ofReal (3 / 4) := by
  have hge := dgRaw_univ_ge1
  rw [dgM, Measure.smul_apply, smul_eq_mul, dgRaw_zero_singleton1, mul_one]
  have : ENNReal.ofReal (3 / 4) = (ENNReal.ofReal (4 / 3))⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  rw [this]
  exact ENNReal.inv_le_inv.mpr hge

/-- The sampler returning zero is not accurate for width `1` and one call: the statistical
distance to the discrete Gaussian is at least `1/4`. -/
theorem zeroS_sd_ge1 : 1 / 4 ≤ sdM ((zeroS stdLat1).joint 1 (fun _ => 1))
    (Measure.pi fun i : Fin 1 => dgM stdLat1.Y 1 0) := by
  haveI : IsProbabilityMeasure (dgM stdLat1.Y 1 0) := dgM_prob (stdLat1.isLat_Y (by norm_num [P1])) one_pos 0
  haveI : IsProbabilityMeasure ((zeroS stdLat1).joint 1 (fun _ => 1)) := by
    simp only [zeroS]; infer_instance
  have hA : MeasurableSet (Set.pi Set.univ fun _ : Fin 1 => ({0} : Set (En P1.n))) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_singleton _)
  have h := abs_le_sdM ((zeroS stdLat1).joint 1 (fun _ => 1))
    (Measure.pi fun i : Fin 1 => dgM stdLat1.Y 1 0) hA
  have h1 : ((zeroS stdLat1).joint 1 (fun _ => 1)).real
      (Set.pi Set.univ fun _ : Fin 1 => ({0} : Set (En P1.n))) = 1 := by
    simp [zeroS, Measure.real, Set.mem_pi]
  have h2 : (Measure.pi fun i : Fin 1 => dgM stdLat1.Y 1 0).real
      (Set.pi Set.univ fun _ : Fin 1 => ({0} : Set (En P1.n))) ≤ 3 / 4 := by
    rw [Measure.real, Measure.pi_pi]
    simp only [Finset.univ_unique, Finset.prod_singleton]
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top dgM_zero_le1
    rwa [ENNReal.toReal_ofReal (by norm_num)] at this
  rw [h1] at h
  have h3 : 0 ≤ (Measure.pi fun i : Fin 1 => dgM stdLat1.Y 1 0).real
      (Set.pi Set.univ fun _ : Fin 1 => ({0} : Set (En P1.n))) := measureReal_nonneg
  rw [abs_of_nonneg (by linarith)] at h
  linarith

/-- The sampler returning zero is not accurate: failing case for `Accurate`. -/
theorem zeroS_not_accurate1 (lo hi : ℝ) (h1 : lo ≤ 1) (h2 : 1 ≤ hi) :
    ¬ Accurate stdLat1 (zeroS stdLat1) lo hi 1 := by
  intro h
  have := h (fun _ => 1) (fun _ => ⟨h1, h2⟩)
  have := zeroS_sd_ge1
  linarith


end U11N8
