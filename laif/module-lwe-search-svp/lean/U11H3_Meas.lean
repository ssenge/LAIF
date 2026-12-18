import U11H3_Fiber

/-!
# Measurability of the unnormalized densities
-/

open MeasureTheory Real

namespace U11H3

variable {n N : ℕ}

theorem continuous_yvec (n N : ℕ) : Continuous fun y : Rn N => yvec n y := by
  unfold yvec
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => ?_)
  rcases a with i | j <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop

theorem measurable_expDens (D : SlotData n N) (σ : ℝ) (χ : Fin N → ℝ) (b : Fin n → Vn n) :
    Measurable fun q : Vn n × Rn N => expDens D σ χ b q.1 q.2 := by
  unfold expDens fiberMass
  refine Measurable.ennreal_tsum fun k => Measurable.ennreal_tsum fun z => ?_
  have h1 : Continuous fun p : Vn n => D.J p := (D.J).continuous_of_finiteDimensional
  have h2 : Continuous fun β : Rn N => noiseVec χ (liftVec β k) := by
    unfold noiseVec liftVec; fun_prop
  have h3 := continuous_yvec n N
  refine (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp ?_)).measurable
  exact continuous_const.mul (((h1.comp (continuous_fst.add continuous_const)).add
    ((h3.comp h2).comp continuous_snd)).norm.pow 2)

theorem measurable_noiseDens (D : SlotData n N) (χ : Fin N → ℝ) :
    Measurable fun β : Rn N => noiseDens D χ β := by
  unfold noiseDens
  refine Measurable.ennreal_tsum fun k => ?_
  have h2 : ∀ j, Continuous fun β : Rn N => liftVec β k j / D.rate χ j := by
    intro j; unfold liftVec; fun_prop
  refine (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp ?_)).measurable
  exact continuous_const.mul (continuous_finsetSum _ fun j _ => (h2 j).pow 2)

theorem measurable_expDens_comp {S : Type*} [MeasurableSpace S] (D : SlotData n N) (σ : ℝ)
    (χ : Fin N → ℝ) (b : Fin n → Vn n) {pa : S → Vn n} {bt : S → Rn N}
    (hpa : Measurable pa) (hbt : Measurable bt) :
    Measurable fun s => expDens D σ χ b (pa s) (bt s) := by
  have := (measurable_expDens D σ χ b).comp (hpa.prodMk hbt)
  exact this

theorem measurable_noiseDens_comp {S : Type*} [MeasurableSpace S] (D : SlotData n N)
    (χ : Fin N → ℝ) {bt : S → Rn N} (hbt : Measurable bt) :
    Measurable fun s => noiseDens D χ (bt s) := by
  have := (measurable_noiseDens D χ).comp hbt
  exact this

end U11H3
