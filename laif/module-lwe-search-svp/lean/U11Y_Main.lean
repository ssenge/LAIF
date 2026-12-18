import U11Y_Seg
import U11Y_Deriv
import U11G_Main
import U11H3_Main

/-!
# Step 5 for a concrete slot segment

The slot model of a segment is assembled from the geometry of the slot plane, the maps `Γ_μ`
read off from the expectation functionals of the derivative formula, and the function
`ln F(c_μ)`. The step-5 lemmas of the slot model follow with the norm bound from the
second-moment difference bound, and with the comparison of `ln F` and `ln F₀` from the
comparison of the experiment law with the noise law.
-/

noncomputable section

open Real MeasureTheory Set ENNReal

namespace U11Y
open U11G

variable {n N : ℕ}

/-- The slot model of a segment: the geometry `G`, the maps `Γ_μ` with matrices
`2π (E[Φ Σ g g^T]/F - E[Σ g g^T])` in a basis of `E`, and `ln F(c_μ) = ln (E_μ Φ_μ)`. -/
def slotModelOfSegment (G : Geom n N) (rd : RotData G) {m : ℕ}
    (Ex : ℝ → (U11J.Samp m (dimE n N) → ℝ) →ₗ[ℝ] ℝ) (Φ : ℝ → U11J.Samp m (dimE n N) → ℝ)
    (h57 : U11J.Lemma57 Ex (fun _ => -(mat (bE n N) G.Ei)) Φ)
    (hpos : ∀ μ ∈ Icc 0 (hh N), 0 < Ex μ (Φ μ))
    (hh0 : 0 ≤ hh N)
    (GamCont : ∀ a c, ContinuousOn (fun μ => U11J.Gam (Ex μ) (Φ μ) a c) (Icc 0 (hh N)))
    (hcomm : ∀ μ ∈ Icc 0 (hh N), GamCLM Ex Φ μ ∘L rd.R = rd.R ∘L GamCLM Ex Φ μ)
    (lnF0 : ℝ → ℝ) (spanX : Submodule ℝ (VS n)) (Smooth : Prop) : SlotModel n N :=
  G.toModel rd (GamCLM Ex Φ) (GamCLM_sa Ex Φ) (ofMat_cont _ GamCont) hcomm
    (fun μ => Real.log (Ex μ (Φ μ))) lnF0 spanX Smooth
    (lnF_deriv_of_lemma57 G Ex Φ h57 hh0 hpos)

/-- The data of the comparison of the experiment law with the noise law at one parameter
(Proposition 20.9(c) for slot triples). -/
structure H3Pt (n N : ℕ) (S : Type) [MeasurableSpace S] where
  D : U11H3.SlotData n N
  σ : ℝ
  hσ : 0 < σ
  χ : Fin N → ℝ
  hχ : ∀ j, 0 < χ j
  b : Fin n → U11H3.Vn n
  hb : LinearIndependent ℝ b
  cb : ℝ
  hc : 0 < cb
  hJ : ∀ p : U11H3.Vn n, ‖D.J p‖ ≤ cb * ‖p‖
  ε' : ℝ
  hε : 0 ≤ ε'
  hε3 : ε' ≤ 1 / 3
  s : ℝ
  hs : 0 < s
  hsm : U11H3.Smooth ε' b s
  hsσ : s ≤ σ / cb
  ν : Measure S
  pa : S → U11H3.Vn n
  bt : S → U11H3.Rn N
  hpa : Measurable pa
  hbt : Measurable bt
  K : ℝ≥0∞
  K0 : ℝ≥0∞
  hP : IsProbabilityMeasure (U11H3.expLaw ν K D σ χ b pa bt)
  hP0 : IsProbabilityMeasure (U11H3.noiseLaw ν K0 D χ bt)
  m : ℕ
  φ : (Fin m → S) → ℝ
  hφ : Measurable φ
  h0 : ∀ x, 0 ≤ φ x
  h1 : ∀ x, φ x ≤ 1

namespace H3Pt
variable {S : Type} [MeasurableSpace S]

/-- The acceptance probability of the experiment law. -/
def F (p : H3Pt n N S) : ℝ := U11H3.accProb (U11H3.expLaw p.ν p.K p.D p.σ p.χ p.b p.pa p.bt) p.φ

/-- The acceptance probability of the noise law. -/
def F0 (p : H3Pt n N S) : ℝ := U11H3.accProb (U11H3.noiseLaw p.ν p.K0 p.D p.χ p.bt) p.φ

/-- `|ln F - ln F₀| ≤ 3 m ε'` at one parameter. -/
theorem abs_log_le (hF : U11H3.Fact23a) (hLI : U11H3.LinearImages) (p : H3Pt n N S) :
    |Real.log p.F - Real.log p.F0| ≤ 3 * p.m * p.ε' :=
  (U11H3.prop209c_slot hF hLI p.D p.hσ p.hχ p.hb p.hc p.hJ p.hε p.hε3 p.hs p.hsm p.hsσ p.ν
    p.hpa p.hbt p.hP p.hP0 p.hφ p.h0 p.h1).2.2.2

end H3Pt

/-- **Proposition 20.9(c) for the slot model of a segment.** If at every parameter of the segment
the quantities `ln F` and `ln F₀` of the slot model are those of an experiment law and a noise law
to which the comparison applies, then `|ln F - ln F₀| ≤ 3 m' ε'` along the segment. -/
theorem prop209c_of_h3 {S : Type} [MeasurableSpace S] (hF : U11H3.Fact23a)
    (hLI : U11H3.LinearImages) (M : SlotModel n N) (m' : ℝ) (ε' : ℝ) (hm' : 0 ≤ m')
    (hpt : M.Smooth → ∀ μ ∈ Icc 0 (hh N), ∃ p : H3Pt n N S, (p.m : ℝ) = m' ∧ p.ε' ≤ ε' ∧
      M.lnF μ = Real.log p.F ∧ M.lnF0 μ = Real.log p.F0) :
    M.Prop209c m' ε' := by
  intro hsm μ hμ
  obtain ⟨p, hm, hε, h1, h2⟩ := hpt hsm μ hμ
  rw [h1, h2]
  refine (p.abs_log_le hF hLI).trans ?_
  rw [hm]
  have := mul_le_mul_of_nonneg_left hε hm'
  linarith

/-- **Step 5(e) for a concrete slot segment.** The `[1]`-statements `Fact23a`, `LinearImages`
(both forms), `Cor54a`, `Lemma205` and the derivative formula `Lemma57` for the path with
`Ṁ M^{-1} = -E_i` are arguments. The remaining hypotheses are the named links `hlinkΓ`
(the maps read from the derivative formula are the second-moment differences of the models),
`hcomm` (commutation with the rotation), `GamCont` (continuity in the parameter) and `hpt`
(the identification of `ln F`, `ln F₀` with the acceptance probabilities of the two laws). -/
theorem lemma5e_of_segment {S : Type} [MeasurableSpace S]
    (hF : U11H3.Fact23a) (hLI3 : U11H3.LinearImages)
    (hLI : U11H2.LinearImages (VS n) (ES n N)) (hC : U11H2.Cor54a (ES n N))
    (hL : U11H2.Lemma205 (ES n N))
    (G : Geom n N) (rd : RotData G) {m : ℕ}
    (Ex : ℝ → (U11J.Samp m (dimE n N) → ℝ) →ₗ[ℝ] ℝ) (Φ : ℝ → U11J.Samp m (dimE n N) → ℝ)
    (h57 : U11J.Lemma57 Ex (fun _ => -(mat (bE n N) G.Ei)) Φ)
    (hpos : ∀ μ ∈ Icc 0 (hh N), 0 < Ex μ (Φ μ))
    (GamCont : ∀ a c, ContinuousOn (fun μ => U11J.Gam (Ex μ) (Φ μ) a c) (Icc 0 (hh N)))
    (hcomm : ∀ μ ∈ Icc 0 (hh N), GamCLM Ex Φ μ ∘L rd.R = rd.R ∘L GamCLM Ex Φ μ)
    (lnF0 : ℝ → ℝ) (Smooth : Prop) (X' : Submodule ℤ (VS n))
    (hX'top : Submodule.span ℝ (X' : Set (VS n)) = ⊤)
    (seg : ℝ → U11H2.Triple (VS n) (ES n N))
    (hlinkΓ : ∀ μ ∈ Icc 0 (hh N), GamCLM Ex Φ μ = segΓ seg μ)
    (hJseg : ∀ μ ∈ Icc 0 (hh N), G.J μ = (seg μ).J)
    {ε σ₀ : ℝ} {nr m' : ℕ} (hε0 : 0 < ε) (hε1 : ε < 1) (hε' : U11H2.epsP ε nr ≤ 1 / 2)
    (hσ₀ : 0 < σ₀)
    (hm : ∀ μ, 0 ≤ μ → μ ≤ hh N → (seg μ).D.m = m')
    (hwidth : ∀ μ, 0 ≤ μ → μ ≤ hh N → (seg μ).σ = σ₀)
    (hcbar : ∀ μ, 0 ≤ μ → μ ≤ hh N → (seg μ).cbar ≤ Real.sqrt 2)
    (hX'X : ∀ μ, 0 ≤ μ → μ ≤ hh N → X' ≤ (seg μ).X)
    (hrk : U11H2.rk X' ≤ nr) (hsm : U11H2.SmoothAt ε (σ₀ / 2) X')
    (hpt : Smooth → ∀ μ ∈ Icc 0 (hh N), ∃ p : H3Pt n N S, (p.m : ℝ) = m' ∧
      p.ε' ≤ U11H2.epsP ε nr ∧
      Real.log (Ex μ (Φ μ)) = Real.log p.F ∧ lnF0 μ = Real.log p.F0)
    {ϖ C : ℝ} (hn : 16 ≤ n) (h2N : 2 * N ≤ n) (hN : 2 ≤ N) (hϖ : 0 < ϖ) (hC12 : 12 ≤ C)
    (hm'0 : (0 : ℝ) < m') (hε0' : 0 < U11H2.epsP ε nr)
    (hε'' : U11H2.epsP ε nr ≤ ϖ / (C * n ^ 3 * m' * hh N))
    (hSmooth : Smooth)
    (hgap : ϖ ≤ |lnF0 (hh N) - lnF0 0|) :
    (slotModelOfSegment G rd Ex Φ h57 hpos (SlotModel.hh_pos hN).le GamCont hcomm lnF0
      (Submodule.span ℝ (X' : Set (VS n))) Smooth).Decodable ϖ := by
  set M := slotModelOfSegment G rd Ex Φ h57 hpos (SlotModel.hh_pos hN).le GamCont hcomm lnF0
      (Submodule.span ℝ (X' : Set (VS n))) Smooth with hM
  have hb : M.Prop209b (m' : ℝ) (U11H2.epsP ε nr) :=
    prop209b_of_seg hLI hC hL seg M hε0 hε1 hε' hσ₀ hm hwidth hcbar X' hX'X hrk hsm
      (fun μ hμ => hlinkΓ μ hμ) (fun μ hμ => hJseg μ hμ) rfl
  have hc : M.Prop209c (m' : ℝ) (U11H2.epsP ε nr) :=
    prop209c_of_h3 hF hLI3 M (m' : ℝ) _ (Nat.cast_nonneg _) hpt
  exact M.lemma5e hn h2N hN hϖ hC12 hm'0 hε0' hε'' hb hc hSmooth hX'top hgap

end U11Y
