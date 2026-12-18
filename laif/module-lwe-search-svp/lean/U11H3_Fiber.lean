import U11H3_Geom

/-!
# Densities of the experiment and of the pure noise law

`expDens` is the unnormalized density of a pair of the experiment (coset representative `pa`
of the lattice class and a noise point `β`, summed over the lifts `β + k`, `k ∈ ℤ^N`).
`noiseDens` is the unnormalized density of the noise law with slot rates `ς_j`, wrapped on the
same lifts. Under `Fact23a` and `LinearImages`, for `X` that is `s`-smooth with `s ≤ σ / cb`,
`expDens` lies between `(1 - ε')` and `(1 + ε')` times `det^{-1} · noiseDens`.
-/

open scoped RealInnerProductSpace ENNReal
open Real

namespace U11H3

variable {n N : ℕ}

/-- The slot noise rate `ς_j = χ_j (1 + m_j)^{1/2}`. -/
noncomputable def SlotData.rate (D : SlotData n N) (χ : Fin N → ℝ) (j : Fin N) : ℝ :=
  χ j * Real.sqrt (1 + D.m j)

/-- The Gaussian mass of the points `(0, y) + J p`, `p ∈ pa + σ^{-1} X`. -/
noncomputable def fiberMass (D : SlotData n N) (σ : ℝ) (b : Fin n → Vn n) (pa : Vn n)
    (y : Rn N) : ℝ≥0∞ :=
  ∑' z : Fin n → ℤ,
    ENNReal.ofReal (Real.exp (-π * ‖D.J (pa + σ⁻¹ • latPt b z) + yvec n y‖ ^ 2))

/-- The rescaled noise `y_j = β_j / χ_j`. -/
noncomputable def noiseVec (χ : Fin N → ℝ) (β : Rn N) : Rn N :=
  WithLp.toLp 2 (fun j => β j / χ j)

/-- The lift `β + k` of a point of the noise torus. -/
noncomputable def liftVec (β : Rn N) (k : Fin N → ℤ) : Rn N :=
  β + WithLp.toLp 2 (fun j => (k j : ℝ))

/-- Unnormalized density of a pair of the experiment. -/
noncomputable def expDens (D : SlotData n N) (σ : ℝ) (χ : Fin N → ℝ) (b : Fin n → Vn n)
    (pa : Vn n) (β : Rn N) : ℝ≥0∞ :=
  ∑' k : Fin N → ℤ, fiberMass D σ b pa (noiseVec χ (liftVec β k))

/-- Unnormalized density of the noise law with slot rates `ς`, wrapped on the torus. -/
noncomputable def noiseDens (D : SlotData n N) (χ : Fin N → ℝ) (β : Rn N) : ℝ≥0∞ :=
  ∑' k : Fin N → ℤ,
    ENNReal.ofReal (Real.exp (-π * ∑ j, (liftVec β k j / D.rate χ j) ^ 2))

/-- The factor `det^{-1}` of the lattice `σ^{-1} J X`. -/
noncomputable def detFactor (D : SlotData n N) (σ : ℝ) (b : Fin n → Vn n) : ℝ :=
  1 / latDet (scaledBasis D σ b)

theorem detFactor_pos (D : SlotData n N) {σ : ℝ} (hσ : 0 < σ) {b : Fin n → Vn n}
    (hb : LinearIndependent ℝ b) : 0 < detFactor D σ b := by
  unfold detFactor
  exact one_div_pos.2 (latDet_pos (scaledBasis_li D hσ hb))

/-- Splitting of the fibre mass into the slot Gaussian and a coset mass of the lattice
`σ^{-1} J X`. -/
theorem fiberMass_eq (D : SlotData n N) (σ : ℝ) (b : Fin n → Vn n) (pa : Vn n) (y : Rn N) :
    fiberMass D σ b pa y =
      ENNReal.ofReal (Real.exp (-π * ∑ j, y j ^ 2 / (1 + D.m j))) *
        cosetMass (scaledBasis D σ b) 1 (D.J (pa - D.T (D.tvec y))) := by
  unfold fiberMass cosetMass
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun z => ?_
  rw [norm_sq_factor]
  have h1 : D.J (pa + σ⁻¹ • latPt b z - D.T (D.tvec y)) =
      latPt (scaledBasis D σ b) z + D.J (pa - D.T (D.tvec y)) := by
    rw [← latPt_scaled, ← map_add]
    congr 1
    abel
  rw [h1]
  unfold rhoE
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  simp only [one_pow, div_one]
  ring

/-- With `X` `s`-smooth and `s ≤ σ / cb`, the lattice `σ^{-1} J X` is `1`-smooth
(`LinearImages` with `A = σ^{-1} J` and `‖A‖ ≤ cb / σ`). -/
theorem smooth_scaled (hLI : LinearImages) (D : SlotData n N) {σ : ℝ} (hσ : 0 < σ)
    {b : Fin n → Vn n} (hb : LinearIndependent ℝ b) {cb : ℝ} (hc : 0 < cb)
    (hJ : ∀ p : Vn n, ‖D.J p‖ ≤ cb * ‖p‖) {ε' s : ℝ} (hs : 0 < s) (hsm : Smooth ε' b s)
    (hsσ : s ≤ σ / cb) : Smooth ε' (scaledBasis D σ b) 1 := by
  have hμ : 0 < cb / σ := div_pos hc hσ
  have := hLI (Fin n) (Fin n ⊕ Fin N) n n b (scaledBasis D σ b) hb (scaledBasis_li D hσ hb)
    (scaledJ D σ) (cb / σ) hμ ?_ (scaledBasis_mem D σ b) ?_ ε' s hs hsm
  · refine this.mono (by positivity) ?_
    rw [div_mul_eq_mul_div, div_le_one hσ]
    rwa [le_div_iff₀ hc, mul_comm] at hsσ
  · intro x _
    have : ‖scaledJ D σ x‖ = σ⁻¹ * ‖D.J x‖ := by
      simp [scaledJ, norm_smul, hσ.le]
    rw [this]
    calc σ⁻¹ * ‖D.J x‖ ≤ σ⁻¹ * (cb * ‖x‖) := by gcongr; exact hJ x
      _ = cb / σ * ‖x‖ := by field_simp
  · intro j
    exact Submodule.subset_span ⟨j, rfl⟩

/-- Coset masses of the `1`-smooth lattice `σ^{-1} J X` along the range of `J`. -/
theorem cosetMass_bounds (hF : Fact23a) (hLI : LinearImages) (D : SlotData n N) {σ : ℝ}
    (hσ : 0 < σ) {b : Fin n → Vn n} (hb : LinearIndependent ℝ b) {cb : ℝ} (hc : 0 < cb)
    (hJ : ∀ p : Vn n, ‖D.J p‖ ≤ cb * ‖p‖) {ε' s : ℝ} (hε : 0 ≤ ε') (hs : 0 < s)
    (hsm : Smooth ε' b s) (hsσ : s ≤ σ / cb) (w : Vn n) :
    ENNReal.ofReal (detFactor D σ b * (1 - ε')) ≤ cosetMass (scaledBasis D σ b) 1 (D.J w) ∧
    cosetMass (scaledBasis D σ b) 1 (D.J w) ≤ ENNReal.ofReal (detFactor D σ b * (1 + ε')) := by
  have hsm1 := smooth_scaled hLI D hσ hb hc hJ hs hsm hsσ
  have := hF (Fin n ⊕ Fin N) n (scaledBasis D σ b) (scaledBasis_li D hσ hb) 1 one_pos
    (D.J w) (mem_span_scaledBasis D hσ hb w)
  have hdf : (1 : ℝ) ^ n / latDet (scaledBasis D σ b) = detFactor D σ b := by
    simp [detFactor]
  rw [hdf] at this
  have hdf0 := (detFactor_pos D hσ hb).le
  obtain ⟨h1, h2⟩ := this
  constructor
  · refine le_trans ?_ h1
    rw [ENNReal.ofReal_mul hdf0]
    refine mul_le_mul_right ?_ _
    calc ENNReal.ofReal (1 - ε') ≤ 1 - ENNReal.ofReal ε' := by
          rw [ENNReal.ofReal_sub 1 hε]; simp
      _ ≤ 1 - dualMass (scaledBasis D σ b) 1 := tsub_le_tsub_left hsm1 _
  · refine le_trans h2 ?_
    rw [ENNReal.ofReal_mul hdf0]
    refine mul_le_mul_right ?_ _
    calc 1 + dualMass (scaledBasis D σ b) 1 ≤ 1 + ENNReal.ofReal ε' := by
          gcongr; exact hsm1
      _ = ENNReal.ofReal (1 + ε') := by rw [ENNReal.ofReal_add zero_le_one hε]; simp

/-- The slot Gaussian in the rescaled noise coordinates is the Gaussian of the slot rates. -/
theorem slot_gauss_eq (D : SlotData n N) {χ : Fin N → ℝ} (hχ : ∀ j, 0 < χ j) (v : Rn N) :
    ∑ j, (noiseVec χ v) j ^ 2 / (1 + D.m j) = ∑ j, (v j / D.rate χ j) ^ 2 := by
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : 0 < 1 + D.m j := by have := D.hm j; positivity
  have h2 : Real.sqrt (1 + D.m j) ^ 2 = 1 + D.m j := Real.sq_sqrt h1.le
  have h3 : Real.sqrt (1 + D.m j) ≠ 0 := (Real.sqrt_pos.2 h1).ne'
  have := (hχ j).ne'
  simp only [noiseVec, SlotData.rate]
  simp only [div_pow, mul_pow, h2]
  field_simp

/-- **Pointwise density comparison.** Under `Fact23a`, `LinearImages`, `X` `s`-smooth at level
`ε'` with `s ≤ σ / c̄` and `‖J‖ ≤ c̄`, the density of a pair of the experiment lies between
`det^{-1}(1 - ε')` and `det^{-1}(1 + ε')` times the density of the noise law with slot rates
`ς_j`. -/
theorem expDens_bounds (hF : Fact23a) (hLI : LinearImages) (D : SlotData n N) {σ : ℝ}
    (hσ : 0 < σ) {χ : Fin N → ℝ} (hχ : ∀ j, 0 < χ j) {b : Fin n → Vn n}
    (hb : LinearIndependent ℝ b) {cb : ℝ} (hc : 0 < cb) (hJ : ∀ p : Vn n, ‖D.J p‖ ≤ cb * ‖p‖)
    {ε' s : ℝ} (hε : 0 ≤ ε') (hs : 0 < s) (hsm : Smooth ε' b s) (hsσ : s ≤ σ / cb)
    (pa : Vn n) (β : Rn N) :
    ENNReal.ofReal (detFactor D σ b * (1 - ε')) * noiseDens D χ β ≤ expDens D σ χ b pa β ∧
    expDens D σ χ b pa β ≤ ENNReal.ofReal (detFactor D σ b * (1 + ε')) * noiseDens D χ β := by
  have key : ∀ k : Fin N → ℤ,
      fiberMass D σ b pa (noiseVec χ (liftVec β k)) =
        ENNReal.ofReal (Real.exp (-π * ∑ j, (liftVec β k j / D.rate χ j) ^ 2)) *
          cosetMass (scaledBasis D σ b) 1
            (D.J (pa - D.T (D.tvec (noiseVec χ (liftVec β k))))) := by
    intro k
    rw [fiberMass_eq, ← slot_gauss_eq D hχ]
  unfold expDens noiseDens
  constructor
  · rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun k => ?_
    rw [key k, mul_comm]
    exact mul_le_mul_right
      (cosetMass_bounds hF hLI D hσ hb hc hJ hε hs hsm hsσ _).1 _
  · rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun k => ?_
    rw [key k, mul_comm (ENNReal.ofReal (detFactor D σ b * (1 + ε')))]
    exact mul_le_mul_right
      (cosetMass_bounds hF hLI D hσ hb hc hJ hε hs hsm hsσ _).2 _

end U11H3
