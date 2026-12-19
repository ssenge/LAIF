import Mathlib
import U12A5_Hyp

/-!
# Gaussian masses of ideal lattices

From the reverse Minkowski bound and the Poisson facts we derive the ideal masses at the scale
`10 (ln n + 2)` and the two bounds on `rho_s(a)` for all `s > 0`.
-/

open CycA U12A1 U12L13 NumberField RingOfIntegers Ideal MeasureTheory

namespace U12A5

lemma three_half_eq : (3 / 2 : ENNReal) = ENNReal.ofReal (3 / 2) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

/-- The ideal masses at `t0 = 10 (ln n + 2)`. -/
theorem idealMass_of_RM {K : Type*} [Field K] [NumberField K] {n q : ℕ}
    {IL : Ideal (𝓞 K) → EucLat} {ν : ℝ}
    (hRM : RevMinkowski) (hid : IdealFacts K n q IL ν) :
    IdealMass K q IL (10 * (Real.log n + 2)) := by
  intro a ha
  obtain ⟨_, h2, h3, h4, h5⟩ := hid a ha
  have hpos := nd_pos (IL a) ⊤
  refine ⟨?_, ?_⟩
  · have := hRM (IL a) (nd (IL a) ⊤) hpos h2.symm.le
    rwa [h5] at this
  · have hd := nd_pos (dualLat (IL a)) ⊤
    have := hRM (dualLat (IL a)) (nd (dualLat (IL a)) ⊤) hd h4.symm.le
    rw [rkL_dualLat, h5, h3] at this
    convert this using 2
    field_simp

/-- First bound for a single lattice from the mass at `nd / t0`. -/
theorem boundA (hM : PoissonMono) (L : EucLat) {t0 : ℝ} (ht0 : 0 < t0)
    (h1 : rho L (nd L ⊤ / t0) ⊤ ≤ 3 / 2) {s : ℝ} (hs : 0 < s) :
    rho L s ⊤ ≤ ENNReal.ofReal (3 / 2 * max 1 (t0 * s / nd L ⊤) ^ rkL L ⊤) := by
  have hna := nd_pos L ⊤
  have hs0 : 0 < nd L ⊤ / t0 := div_pos hna ht0
  have hmax : (1 : ℝ) ≤ max 1 (t0 * s / nd L ⊤) ^ rkL L ⊤ :=
    one_le_pow₀ (le_max_left _ _)
  have hge : (3 / 2 : ENNReal) ≤ ENNReal.ofReal (3 / 2 * max 1 (t0 * s / nd L ⊤) ^ rkL L ⊤) := by
    rw [three_half_eq]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  by_cases hc : s ≤ nd L ⊤ / t0
  · exact ((hM L s _ hs hc).1.trans h1).trans hge
  · push_neg at hc
    have h2 := (hM L _ s hs0 hc.le).2
    have hne : ENNReal.ofReal ((nd L ⊤ / t0) ^ rkL L ⊤) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
    have key : rho L s ⊤ * ENNReal.ofReal ((nd L ⊤ / t0) ^ rkL L ⊤) ≤
        ENNReal.ofReal (3 / 2 * max 1 (t0 * s / nd L ⊤) ^ rkL L ⊤) *
          ENNReal.ofReal ((nd L ⊤ / t0) ^ rkL L ⊤) := by
      refine h2.trans ?_
      have h3 : rho L (nd L ⊤ / t0) ⊤ * ENNReal.ofReal (s ^ rkL L ⊤) ≤
          ENNReal.ofReal (3 / 2) * ENNReal.ofReal (s ^ rkL L ⊤) := by
        gcongr
        rw [← three_half_eq]; exact h1
      refine h3.trans ?_
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e1 : s = (t0 * s / nd L ⊤) * (nd L ⊤ / t0) := by field_simp
      have e2 : (t0 * s / nd L ⊤) ≤ max 1 (t0 * s / nd L ⊤) := le_max_right _ _
      calc 3 / 2 * s ^ rkL L ⊤ = 3 / 2 * ((t0 * s / nd L ⊤) ^ rkL L ⊤ * (nd L ⊤ / t0) ^ rkL L ⊤) := by
            rw [← mul_pow, ← e1]
        _ ≤ 3 / 2 * (max 1 (t0 * s / nd L ⊤) ^ rkL L ⊤ * (nd L ⊤ / t0) ^ rkL L ⊤) := by
            gcongr
        _ = _ := by ring
    exact (ENNReal.mul_le_mul_iff_left hne ENNReal.ofReal_ne_top).1 key

/-- Both bounds on the Gaussian mass of the lattice of an ideal dividing `q`. -/
theorem lemma126a {K : Type*} [Field K] [NumberField K] {n q : ℕ}
    {IL : Ideal (𝓞 K) → EucLat} {ν t0 : ℝ}
    (hP : PoissonEq) (hM : PoissonMono) (hid : IdealFacts K n q IL ν) (ht0 : 0 < t0)
    (hIM : IdealMass K q IL t0) {a : Ideal (𝓞 K)} (ha : a ∈ divs (qI K q))
    {s : ℝ} (hs : 0 < s) :
    rho (IL a) s ⊤ ≤ ENNReal.ofReal (3 / 2 * max 1 (t0 * s / nd (IL a) ⊤) ^ n) ∧
    rho (IL a) s ⊤ ≤ ENNReal.ofReal (3 / 2 * max (s / nd (IL a) ⊤) t0 ^ n) := by
  obtain ⟨_, _, h3, _, h5⟩ := hid a ha
  obtain ⟨hm1, hm2⟩ := hIM a ha
  have hna := nd_pos (IL a) ⊤
  have A := boundA hM (IL a) ht0 hm1 hs
  rw [h5] at A
  refine ⟨A, ?_⟩
  have hd1 : 0 < 1 / s := by positivity
  have hd : rho (dualLat (IL a)) (nd (dualLat (IL a)) ⊤ / t0) ⊤ ≤ 3 / 2 := by
    rw [h3]; convert hm2 using 2; field_simp
  have B := boundA hM (dualLat (IL a)) ht0 hd hd1
  rw [rkL_dualLat, h5, h3] at B
  rw [hP (IL a) s hs, h5]
  have e : t0 * (1 / s) / (nd (IL a) ⊤)⁻¹ = t0 * nd (IL a) ⊤ / s := by field_simp
  rw [e] at B
  calc ENNReal.ofReal ((s / nd (IL a) ⊤) ^ n) * rho (dualLat (IL a)) (1 / s) ⊤
      ≤ ENNReal.ofReal ((s / nd (IL a) ⊤) ^ n) *
          ENNReal.ofReal (3 / 2 * max 1 (t0 * nd (IL a) ⊤ / s) ^ n) := by gcongr
    _ = ENNReal.ofReal (3 / 2 * max (s / nd (IL a) ⊤) t0 ^ n) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have : (s / nd (IL a) ⊤) * max 1 (t0 * nd (IL a) ⊤ / s) = max (s / nd (IL a) ⊤) t0 := by
          rw [mul_max_of_nonneg _ _ (by positivity)]
          congr 1
          · simp
          · field_simp
        rw [← this, mul_pow]; ring

end U12A5
