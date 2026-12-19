import Mathlib
import U11N4_Main
import U11G_NonVac
import U11N4_Step2

/-!
# Non-vacuity and failing cases of the nearly orthogonal vector theorem

`n = 16`, `N = 2`, `ϖ = m' = 1`, `C = 10^5`, `ε' = 1 / (C n³ h)`, `ε₀ = 1/4`.
The slot segment `segA` is `exModel 0 1` with the zero span in place of the full span: it is not
decodable (`Θ = 0 < θ₀`), `J = 0`, `ln F ≡ 0` and `ln F₀(ς_μ) = μ/h`. The means of the second step
are `G_false = 0` and `G_true = (1/16) I`, with `ln F` at the end triples equal to `ln F₀`.
-/

open Finset

namespace U11N4

open U11G

/-- The segment: `exModel 0 1` with the zero span. It is not decodable. -/
noncomputable def segA : SlotModel 16 2 := { exModel 0 1 with spanX := ⊥ }

/-- The decodable segment `exModel (1/h) 1`. -/
noncomputable def segD : SlotModel 16 2 := exModel (1 / hh 2) 1

/-- The accuracy parameter `ε' = 1 / (10^5 · 16³ · h)`. -/
noncomputable def epsNV : ℝ := 1 / (100000 * ((16 : ℕ) : ℝ) ^ 3 * 1 * hh 2)

theorem epsNV_pos : 0 < epsNV := by
  have := hh2_ge
  unfold epsNV; positivity

/-- The mean matrices: `0` at `μ₀` and `(1/16) I` at `h`. -/
noncomputable def GmA : Bool → Mat 16 := fun b =>
  if b then Matrix.diagonal (fun _ => (1 / 16 : ℝ)) else 0

/-- The values of `ln F` at the end triples: `ln F₀(ς_μ) = μ/h`. -/
noncomputable def lnFendA (s : ℝ) : Bool → ℝ := fun b => (s) * NearOrthModel.mu (N := 2) b

/-- The model with the given segment, means and draw (a single draw of weight one). -/
noncomputable def mkModel (seg : SlotModel 16 2) (Gm : Bool → Mat 16) (lnFend : Bool → ℝ)
    (Θ' : ℝ) (W' : ES 16 2 →L[ℝ] VS 16) (G' : Bool → Mat 16) : NearOrthModel 16 2 where
  seg := seg
  ϖ := 1
  σ0 := 1
  σplus := 1
  Ω := Unit
  wt := fun _ => 1
  wt_nonneg := fun _ => zero_le_one
  wt_sum := by simp
  Θ' := fun _ => Θ'
  W' := fun _ => W'
  G' := fun _ => G'
  Gm := Gm
  lnFend := lnFend

theorem segA_Θ : segA.Θ = 0 := by
  have h := exModel_Θ 0 1
  rw [show (0:ℝ) ^ 2 = 0 by norm_num] at h
  exact h

theorem segD_Θ : segD.Θ = (1 / hh 2) ^ 2 := exModel_Θ (1 / hh 2) 1

theorem theta0_pos : 0 < theta0 2 1 := by
  have := hh2_ge
  unfold theta0; positivity

theorem segA_nd : ¬ segA.Decodable 1 := by
  rintro ⟨h1, -⟩
  rw [segA_Θ] at h1
  have := theta0_pos
  linarith

theorem segA_b : segA.Prop209b 1 epsNV := by
  intro μ _ w _
  have : segA.J μ w = 0 := by simp [segA, exModel]
  rw [this]
  simp only [map_zero, norm_zero]
  have := epsNV_pos
  positivity

theorem segD_b : segD.Prop209b 1 epsNV := exModel_b _ _ _ _ zero_le_one epsNV_pos.le

theorem frob_zero : U11G.frob (0 : ES 16 2 →L[ℝ] VS 16) = 0 := by
  simp [U11G.frob]

theorem segD_W : segD.W = 0 := by
  simp [SlotModel.W, segD, exModel]

theorem segA_gap : (1 : ℝ) ≤ |segA.lnF0 (hh 2) - segA.lnF0 0| := by
  have := hh2_ge
  simp only [segA, exModel]
  rw [show 1 / hh 2 * hh 2 - 1 / hh 2 * 0 = 1 by field_simp; ring]; simp

theorem segD_gap : (1 : ℝ) ≤ |segD.lnF0 (hh 2) - segD.lnF0 0| := by
  have := hh2_ge
  simp only [segD, exModel]
  rw [show 1 / hh 2 * hh 2 - 1 / hh 2 * 0 = 1 by field_simp; ring]; simp

theorem trace_GmA (b : Bool) :
    Matrix.trace (GmA b) = lnFendA (1 / hh 2) b - segA.lnF (NearOrthModel.mu (N := 2) b) := by
  have := hh2_ge
  have hne : hh 2 ≠ 0 := by positivity
  cases b
  · simp [GmA, lnFendA, NearOrthModel.mu, segA, exModel]
  · simp [GmA, lnFendA, NearOrthModel.mu, segA, exModel, Matrix.trace_diagonal]
    field_simp

theorem NearOrth_zero (S : Submodule ℝ (Vsp 16)) : ¬ NearOrth 16 S 0 := fun h => h.1 rfl

theorem pickMax_zero {n : ℕ} {ι : Type*} (score : ι → ℝ) (val : ι → Vsp n)
    (h : ∀ j, val j = 0) : pickMax score val = 0 := by
  classical
  unfold pickMax
  split_ifs with hc
  · exact h _
  · rfl

/-! ### The instance: exact means, `n = 16`, `N = 2` -/

/-- Exact draws for the non-decodable segment. -/
noncomputable def goodModel : NearOrthModel 16 2 :=
  mkModel segA GmA (lnFendA (1 / hh 2)) segA.Θ segA.W GmA

theorem good_of_exact (M : NearOrthModel 16 2) (ω : M.Ω) (h1 : M.Θ' ω = M.seg.Θ)
    (h2 : M.W' ω = M.seg.W) (h3 : ∀ b, M.G' ω b = M.Gm b) (hϖ : 0 < M.ϖ) : M.Good ω := by
  have hθ : 0 ≤ M.θ0 := by unfold NearOrthModel.θ0; unfold theta0; positivity
  have he : 0 ≤ U11F.eps2 M.θ0 16 := by unfold U11F.eps2; positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, sub_self, abs_zero]; exact he
  · rw [h2, sub_self, frob_zero]; exact he
  · intro b
    rw [h3 b, sub_self]
    have : frobM (0 : Mat 16) = 0 := by simp [frobM]
    rw [this]
    have : (0:ℝ) < M.ϖ / (100 * ((16:ℕ) : ℝ) ^ 2) := by positivity
    exact this.le

theorem goodModel_Good (ω : goodModel.Ω) : goodModel.Good ω :=
  good_of_exact _ ω rfl rfl (fun _ => rfl) one_pos

theorem goodModel_mom : I_NearMoM goodModel.wt goodModel.Good (1 / 4) := by
  unfold I_NearMoM
  have : ∀ ω : goodModel.Ω, goodModel.Good ω := goodModel_Good
  simp [this]

/-- Non-vacuity: every hypothesis of `nearProb_ge` holds for `goodModel`, which therefore returns
a nonzero nearly orthogonal vector with probability at least `3/4`. -/
theorem goodModel_prob : 1 - 1 / 4 ≤ goodModel.nearOrthProb := by
  have hε : epsNV ≤ goodModel.ϖ / (100000 * ((16 : ℕ) : ℝ) ^ 3 * 1 * hh 2) := le_rfl
  refine goodModel.nearProb_ge (m' := 1) (ε' := epsNV) (C := 100000) (ρ := 1) (σmin := 1)
    (by norm_num) (by norm_num) (by norm_num) one_pos (by norm_num) epsNV_pos.le le_rfl hε
    segA_nd le_rfl le_rfl segA_gap segA_b ?_ ?_ ?_ goodModel_mom
  · intro _ b
    exact trace_GmA b
  · intro _ b
    simp [goodModel, mkModel, lnFendA, segA, exModel]
    have := epsNV_pos
    positivity
  · intro _ b w hw
    have hw0 : w = 0 := by simpa [goodModel, mkModel, segA] using hw
    subst hw0
    have h0 : vecM (goodModel.Gm b) 0 = 0 := by ext k; simp [vecM]
    rw [h0]
    simp

/-- The returned vector of the instance is nonzero for some draw. -/
theorem goodModel_nonzero : ∃ ω, goodModel.output ω ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have h := goodModel_prob
  unfold NearOrthModel.nearOrthProb at h
  have : ∀ ω, (if NearOrth 16 goodModel.seg.spanX (goodModel.output ω) then goodModel.wt ω else 0) = 0 := by
    intro ω
    rw [hcon ω]
    simp [NearOrth_zero]
  simp [this] at h
  norm_num at h

/-! ### Failing case (a): the segment is decodable -/

/-- Exact draws for the decodable segment: the algorithm returns the zero vector. -/
noncomputable def failDec : NearOrthModel 16 2 :=
  mkModel segD 0 (fun b => 1 / hh 2 * NearOrthModel.mu (N := 2) b) segD.Θ segD.W 0

theorem failDec_output (ω : failDec.Ω) : failDec.output ω = 0 := by
  classical
  have hnp : ¬ failDec.Pass ω := by
    rintro ⟨-, h2⟩
    have : failDec.Θ' ω = (1 / hh 2) ^ 2 := segD_Θ
    have hW : failDec.W' ω = 0 := segD_W
    rw [hW, frob_zero, this] at h2
    have := hh2_ge
    have hpos : 0 < (1 / hh 2) ^ 2 / (50 * Real.sqrt ((16 : ℕ) : ℝ)) := by positivity
    linarith
  have : failDec.output ω = failDec.step2 ω := by simp [NearOrthModel.output, hnp]
  rw [this]
  unfold NearOrthModel.step2
  apply pickMax_zero
  intro b
  apply pickMax_zero
  intro k
  ext i
  simp [failDec, mkModel, colM]

theorem failDec_prob : failDec.nearOrthProb = 0 := by
  unfold NearOrthModel.nearOrthProb
  simp [failDec_output, NearOrth_zero]

/-- Without `¬ Decodable` the conclusion fails: the segment `segD` is decodable, the draws are
exact, all other hypotheses of the theorem hold, and the probability is `0 < 3/4`. -/
theorem fails_without_not_decodable :
    segD.Decodable failDec.ϖ ∧ failDec.Good () ∧ I_NearMoM failDec.wt failDec.Good (1 / 4) ∧
      ¬ (1 - 1 / 4 ≤ failDec.nearOrthProb) := by
  have hdec : segD.Decodable 1 := by
    have h := hh2_ge
    have := lemma5e_nonvacuous
    unfold SlotModel.Decodable
    rw [segD_Θ]
    constructor
    · unfold theta0
      have h1 : (0.4 : ℝ) * (1 / (2 * hh 2)) ^ 2 ≤ (1 / hh 2) ^ 2 := by
        rw [div_pow, div_pow, mul_pow]; field_simp; nlinarith
      exact h1
    · have hne : hh 2 ≠ 0 := by positivity
      have hA : segD.A = 0 := by simp [SlotModel.A, segD, exModel]
      rw [hA]
      simp [SlotModel.slotNorm, segD, exModel]
  have hgood : failDec.Good () := good_of_exact failDec () rfl rfl (fun _ => rfl) one_pos
  refine ⟨hdec, hgood, ?_, ?_⟩
  · unfold I_NearMoM
    have : ∀ ω : failDec.Ω, failDec.Good ω := fun _ => hgood
    simp [this]
  · rw [failDec_prob]; norm_num

/-! ### Failing case (b): the closeness hypothesis is dropped -/

/-- Draws that are all zero for the non-decodable segment: the algorithm returns the zero vector. -/
noncomputable def failMom : NearOrthModel 16 2 :=
  mkModel segA GmA (lnFendA (1 / hh 2)) 0 0 0

theorem failMom_output (ω : failMom.Ω) : failMom.output ω = 0 := by
  classical
  have hnp : ¬ failMom.Pass ω := by
    rintro ⟨h1, -⟩
    have : failMom.Θ' ω = 0 := rfl
    rw [this] at h1
    have : 0 < failMom.θ0 := by unfold NearOrthModel.θ0; exact theta0_pos
    linarith
  have : failMom.output ω = failMom.step2 ω := by simp [NearOrthModel.output, hnp]
  rw [this]
  unfold NearOrthModel.step2
  apply pickMax_zero
  intro b
  apply pickMax_zero
  intro k
  ext i
  simp [failMom, mkModel, colM]

theorem failMom_prob : failMom.nearOrthProb = 0 := by
  unfold NearOrthModel.nearOrthProb
  simp [failMom_output, NearOrth_zero]

/-- Without the closeness hypothesis the conclusion fails: the segment is not decodable, all other
hypotheses hold as in `goodModel`, the draws are all zero, the closeness hypothesis is false, and
the probability is `0 < 3/4`. -/
theorem fails_without_closeness :
    ¬ failMom.seg.Decodable failMom.ϖ ∧ ¬ I_NearMoM failMom.wt failMom.Good (1 / 4) ∧
      ¬ (1 - 1 / 4 ≤ failMom.nearOrthProb) := by
  refine ⟨segA_nd, ?_, ?_⟩
  · intro h
    unfold I_NearMoM at h
    have hbad : ¬ failMom.Good () := by
      rintro ⟨-, -, h3⟩
      have h4 := h3 true
      have h5 := abs_entry_le (failMom.G' () true - failMom.Gm true) 0 0
      have h6 : (failMom.G' () true - failMom.Gm true) 0 0 = -(1 / 16) := by
        simp [failMom, mkModel, GmA]
      have h7 : failMom.ϖ / (100 * ((16 : ℕ) : ℝ) ^ 2) = 1 / 25600 := by
        norm_num [failMom, mkModel]
      rw [h6] at h5
      rw [h7] at h4
      rw [abs_neg, abs_of_pos (by norm_num)] at h5
      linarith
    have hall : ∀ ω : failMom.Ω, ¬ failMom.Good ω := fun ω => hbad
    classical
    have hsum : ∑ ω, (if failMom.Good ω then 0 else failMom.wt ω) = 1 := by
      rw [Finset.sum_congr rfl (fun ω _ => if_neg (hall ω))]
      exact failMom.wt_sum
    rw [hsum] at h
    norm_num at h
  · rw [failMom_prob]; norm_num

/-! ### Non-vacuity and failing case of the real arithmetic -/

theorem epsNV_small : 3 * epsNV ≤ 1 / 4 := by
  have h := hh2_ge
  unfold epsNV
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  norm_num
  nlinarith

theorem trace_GmA_true : Matrix.trace (GmA true) = 1 := by
  simp [GmA, Matrix.trace_diagonal]

theorem GmA_diag (l : Fin 16) : GmA true l l = 1 / 16 := by
  simp [GmA, Matrix.diagonal_apply_eq]

/-- Non-vacuity of `nearly_orthogonal_step2`: with exact matrices `G' = G`, `n = 16`, `ϖ = m' = 1`,
`C = 10^5`, `ε' = epsNV`, `h = hh 2` all hypotheses hold, and the column of `G'_true` of largest
diagonal entry has norm at least `0.24 / 16`. -/
theorem step2_nonvac : 0.24 * 1 / ((16 : ℕ) : ℝ) ≤ ‖colM (GmA true) 0‖ := by
  have h1 := one_le_hh (N := 2) (by norm_num)
  have heh := exp_hh_le (n := 16) (N := 2) (by norm_num) (by norm_num)
  have := nearly_orthogonal_step2 (n := 16) (N := 2) (by norm_num) (by norm_num) (ϖ := 1)
    (h := hh 2) (m' := 1) (ε' := epsNV) (C := 100000) one_pos h1 one_pos epsNV_pos.le
    (by norm_num) le_rfl heh ⊥ GmA GmA
    (fun b => by
      rw [sub_self]
      have : frobM (0 : Mat 16) = 0 := by simp [frobM]
      rw [this]; positivity)
    ⟨true, by rw [trace_GmA_true]; have := epsNV_small; have := epsNV_pos; rw [abs_one]; linarith⟩
    (fun b w hw => by
      have hw0 : w = 0 := by simpa using hw
      subst hw0
      have h0 : vecM (GmA b) 0 = 0 := by ext k; simp [vecM]
      rw [h0]; simp)
    true
    (fun b' => by
      cases b'
      · simp [GmA]
      · exact le_rfl)
    0 (fun l => by rw [GmA_diag, GmA_diag])
  exact this.1

/-- Failing case of `nearly_orthogonal_step2` without closeness: with `G' = 0` all hypotheses except
the closeness hold, and the conclusion fails. -/
theorem step2_fails_without_closeness :
    ¬ (∀ b, frobM ((0 : Bool → Mat 16) b - GmA b) ≤ 1 / (100 * ((16 : ℕ) : ℝ) ^ 2)) ∧
      ¬ (0.24 * 1 / ((16 : ℕ) : ℝ) ≤ ‖colM ((0 : Bool → Mat 16) true) 0‖) := by
  constructor
  · intro h
    have h4 := h true
    have h5 := abs_entry_le ((0 : Bool → Mat 16) true - GmA true) 0 0
    have h6 : ((0 : Bool → Mat 16) true - GmA true) 0 0 = -(1 / 16) := by
      simp [GmA]
    rw [h6] at h5
    rw [abs_neg, abs_of_pos (by norm_num)] at h5
    have h7 : (1 : ℝ) / (100 * ((16 : ℕ) : ℝ) ^ 2) = 1 / 25600 := by norm_num
    rw [h7] at h4
    linarith
  · intro h
    have : colM ((0 : Bool → Mat 16) true) 0 = 0 := by ext i; simp [colM]
    rw [this, norm_zero] at h
    norm_num at h

end U11N4
