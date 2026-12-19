import Mathlib
import U11N8_Main
import U11N8_Lat

/-!
# Non-vacuity and failing cases of the accuracy of the next sampler
-/

open MeasureTheory U11M2 U11M3 MlweC
open scoped ENNReal

namespace U11N8

/-- The failure probability of a decoder on a discrete group is nonnegative. -/
lemma f_nonneg {m : ℕ} {Λ : AddSubgroup (Eu m)} (D : Decoder Λ) (G : AddSubgroup (Eu m))
    [DiscreteTopology G] {s : ℝ} (hs : 0 < s) : 0 ≤ D.f G s := by
  unfold Decoder.f
  have hp : ∀ e, D.pE e ≤ 1 := fun e => by
    haveI := D.prob e
    exact prob_le_one
  have h1 : D.SE G s ≤ 1 := by
    unfold Decoder.SE successProb
    calc ∑' e : G, dGauss s G e.1 * D.pE e.1 ≤ ∑' e : G, dGauss s G e.1 * 1 :=
          ENNReal.tsum_le_tsum (fun e => by gcongr; exact hp _)
      _ = 1 := by simp [dGauss_tsum_eq_one G hs]
  have : D.S G s ≤ 1 := by
    unfold Decoder.S
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top h1
  linarith

/-- The decoder returning its input, for the trivial group. -/
noncomputable def idDec (m : ℕ) : Decoder (⊥ : AddSubgroup (Eu m)) where
  out e := Measure.dirac e
  prob _ := Measure.dirac.isProbabilityMeasure
  coset e w hw := by rw [AddSubgroup.mem_bot.1 hw, add_zero]

/-- The decoder returning its input or the input shifted by a unit vector, each with
probability `1/2`, for the trivial group. -/
noncomputable def halfDec : Decoder (⊥ : AddSubgroup (Eu 1)) where
  out e := (2⁻¹ : ℝ≥0∞) • Measure.dirac e +
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (e + EuclideanSpace.single 0 (1 : ℝ))
  prob _ := ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
  coset e w hw := by rw [AddSubgroup.mem_bot.1 hw, add_zero]

lemma SE_bot {m : ℕ} {Λ : AddSubgroup (Eu m)} (D : Decoder Λ) {s : ℝ} (hs : 0 < s) :
    D.SE ⊥ s = D.pE 0 := by
  have h1 : ∑' e : (⊥ : AddSubgroup (Eu m)), dGauss s ⊥ e.1 = 1 := dGauss_tsum_eq_one ⊥ hs
  have hz : ∀ e : (⊥ : AddSubgroup (Eu m)), e.1 = 0 := fun e => AddSubgroup.mem_bot.1 e.2
  unfold Decoder.SE successProb
  simp only [hz] at h1 ⊢
  rw [ENNReal.tsum_mul_right, h1, one_mul]

lemma idDec_S {m : ℕ} {s : ℝ} (hs : 0 < s) : (idDec m).S ⊥ s = 1 := by
  unfold Decoder.S
  rw [SE_bot _ hs]
  simp [Decoder.pE, idDec]

lemma halfDec_S {s : ℝ} (hs : 0 < s) : halfDec.S ⊥ s = 1 / 2 := by
  unfold Decoder.S
  rw [SE_bot _ hs]
  have hne : (0 : Eu 1) + EuclideanSpace.single 0 (1 : ℝ) ≠ 0 := by
    intro h
    have := congrArg (fun v : Eu 1 => v 0) h
    simp at this
  simp [Decoder.pE, halfDec, Measure.dirac_apply' _ (measurableSet_singleton _), hne]

/-- The ideal oracle: independent discrete Gaussians. -/
noncomputable def qsIdeal {P : Par} [NeZero P.N] (X : ModLat P) {m : ℕ}
    {Gd : AddSubgroup (Eu m)} : ∀ (_ : Decoder Gd) (_ : ℝ) (N : ℕ), (Fin N → ℝ) →
      Measure (Fin N → En P.n) :=
  fun _ _ _ r => Measure.pi fun j => dgM X.L (r j) 0

lemma pi_dg_prob {P : Par} [NeZero P.N] (X : ModLat P) {N : ℕ} {r : Fin N → ℝ}
    (hr : ∀ j, 0 < r j) : IsProbabilityMeasure (Measure.pi fun j => dgM X.L (r j) 0) := by
  haveI : ∀ j, IsProbabilityMeasure (dgM X.L (r j) 0) := fun j => dgM_prob X.isLat_L (hr j) 0
  infer_instance

/-- The ideal oracle satisfies the statement of the sampling theorem. -/
theorem ideal_thm196b {P : Par} [NeZero P.N] (X : ModLat P) (R : ℝ) {m : ℕ}
    {Gd : AddSubgroup (Eu m)} (G : AddSubgroup (Eu m)) [DiscreteTopology G] :
    I_Thm196b X R G (qsIdeal (Gd := Gd) X) := by
  intro D s N r hs _ h1 _
  have hr : ∀ j, 0 < r j := fun j => lt_of_lt_of_le (by positivity) (h1 j)
  haveI := pi_dg_prob X hr
  refine ⟨this, ?_⟩
  have h0 : sdM (qsIdeal (Gd := Gd) X D s N r) (Measure.pi fun j => dgM X.L (r j) 0) = 0 :=
    sdM_self _
  rw [h0]
  have := f_nonneg D G hs
  positivity

open Classical in
/-- The oracle that returns the point mass at `0` as soon as the bound of the sampling theorem
is at least `1`. -/
noncomputable def qsCut {P : Par} [NeZero P.N] (X : ModLat P) {m : ℕ}
    {Gd : AddSubgroup (Eu m)} (G : AddSubgroup (Eu m)) : ∀ (_ : Decoder Gd) (_ : ℝ) (N : ℕ),
      (Fin N → ℝ) → Measure (Fin N → En P.n) :=
  fun D s N r => if 1 ≤ 3 * D.f G s * Real.sqrt N + N * 2 ^ (-(P.n : ℝ)) then Measure.dirac 0
    else Measure.pi fun j => dgM X.L (r j) 0

/-- The oracle with the cut satisfies the statement of the sampling theorem. -/
theorem cut_thm196b {P : Par} [NeZero P.N] (X : ModLat P) (R : ℝ) {m : ℕ}
    {Gd : AddSubgroup (Eu m)} (G : AddSubgroup (Eu m)) [DiscreteTopology G] :
    I_Thm196b X R G (qsCut (Gd := Gd) X G) := by
  intro D s N r hs _ h1 _
  have hr : ∀ j, 0 < r j := fun j => lt_of_lt_of_le (by positivity) (h1 j)
  haveI := pi_dg_prob X hr
  unfold qsCut
  by_cases hc : 1 ≤ 3 * D.f G s * Real.sqrt N + N * 2 ^ (-(P.n : ℝ))
  · rw [if_pos hc]
    haveI : IsProbabilityMeasure (Measure.dirac (0 : Fin N → En P.n)) := inferInstance
    exact ⟨this, (sdM_le_one _ _).trans hc⟩
  · rw [if_neg hc]
    refine ⟨this, ?_⟩
    have h0 : sdM (Measure.pi fun j => dgM X.L (r j) 0) (Measure.pi fun j => dgM X.L (r j) 0) = 0 :=
      sdM_self _
    rw [h0]
    have := f_nonneg D G hs
    positivity

/-- For every `σ ≥ 0` below `hi`, the discretization condition holds at width `q σ` for a large
enough `R`. -/
lemma discr_exists {P : Par} [NeZero P.N] (X : ModLat P) (q hi : ℝ) (hq : 0 ≤ q) :
    ∃ R : ℝ, ∀ σ, 0 ≤ σ → σ ≤ hi → Discr X R (q * σ) := by
  refine ⟨4 * Real.sqrt P.n * (q * max hi 0) *
    ∑ j : Fin X.r, ‖InnerProductSpace.gramSchmidt ℝ X.b j‖, fun σ h0 h1 j => ?_⟩
  have hs : ‖InnerProductSpace.gramSchmidt ℝ X.b j‖ ≤
      ∑ j : Fin X.r, ‖InnerProductSpace.gramSchmidt ℝ X.b j‖ :=
    Finset.single_le_sum (f := fun j : Fin X.r => ‖InnerProductSpace.gramSchmidt ℝ X.b j‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  have hσ : σ ≤ max hi 0 := h1.trans (le_max_left _ _)
  have := Real.sqrt_nonneg (P.n : ℝ)
  have hn := norm_nonneg (InnerProductSpace.gramSchmidt ℝ X.b j)
  calc 4 * Real.sqrt P.n * (q * σ) * ‖InnerProductSpace.gramSchmidt ℝ X.b j‖
      ≤ 4 * Real.sqrt P.n * (q * max hi 0) * ‖InnerProductSpace.gramSchmidt ℝ X.b j‖ := by gcongr
    _ ≤ _ := by gcongr

/-- Non-vacuity of `accurate_next`: the oracle of independent Gaussians, the decoder returning
its input, `N = 1`, `n = 6`, `q = 2`, widths `1/2`: every hypothesis holds. -/
theorem nonvac_accurate_next (hsd : I_sd_map) :
    ∃ R : ℝ, I_Thm196b stdLat1 R (⊥ : AddSubgroup (Eu 1)) (qsIdeal (Gd := ⊥) stdLat1) ∧
      Accurate stdLat1 (next (qsIdeal (Gd := ⊥) stdLat1) (idDec 1) 1) (1 / 2) (1 / 2) 1 := by
  obtain ⟨R, hR⟩ := discr_exists stdLat1 (P1.q : ℝ) (1 / 2) (by positivity)
  have hS : 0 < (idDec 1).S ⊥ 1 := by rw [idDec_S one_pos]; norm_num
  have hf : (idDec 1).f ⊥ 1 = 0 := by unfold Decoder.f; rw [idDec_S one_pos]; norm_num
  refine ⟨R, ideal_thm196b stdLat1 R _, ?_⟩
  refine accurate_next stdLat1 R (⊥ : AddSubgroup (Eu 1)) (qsIdeal (Gd := ⊥) stdLat1) hsd
    (ideal_thm196b stdLat1 R _) (idDec 1) (s := 1) (f0 := 1 / 3072) (N := 1) one_pos
    (by norm_num [P1]) (by rw [hf]; norm_num) (by norm_num) le_rfl ?_ hS ?_ (fun σ h1 h2 => hR σ ?_ h2)
  · have h6 : (P1.n : ℝ) = 6 := by norm_num [P1, Par.n]
    have h64 : (2 : ℝ) ^ (-(6 : ℝ)) = 1 / 64 := by
      rw [Real.rpow_neg (by norm_num), show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [h6, h64]; norm_num
  · norm_num [P1]
  · linarith

/-- Failing case of the budget: with `f0 = 1/(30 N)`, `N = 1`, `n = 5` the hypotheses
`N 2^{-n} ≤ 1/32` and `1 ≤ N` hold, and `3 f0 √N + N 2^{-n} = 1/10 + 1/32 > 1/16`. -/
theorem sd_budget_fails :
    (1 / 30 : ℝ) ≤ 1 / (30 * 1) ∧ (1 : ℝ) * 2 ^ (-(5 : ℝ)) ≤ 1 / 32 ∧
      ¬ (3 * (1 / 30 : ℝ) * Real.sqrt 1 + 1 * 2 ^ (-(5 : ℝ)) ≤ 1 / 16) := by
  have h32 : (2 : ℝ) ^ (-(5 : ℝ)) = 1 / 32 := by
    rw [Real.rpow_neg (by norm_num), show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  refine ⟨by norm_num, by rw [h32]; norm_num, ?_⟩
  rw [h32]; norm_num

/-- With `f0 = 1/(300 N)` the budget still holds, since `3/300 + 1/32 < 1/16`; it fails first
for `f0 √N > 1/96`. -/
theorem sd_budget_300 {f0 N n : ℝ} (hf : f0 ≤ 1 / (300 * N)) (hN1 : 1 ≤ N)
    (hn : N * 2 ^ (-n) ≤ 1 / 32) : 3 * f0 * Real.sqrt N + N * 2 ^ (-n) ≤ 1 / 16 := by
  have hs1 : 1 ≤ Real.sqrt N := by rw [Real.one_le_sqrt]; exact hN1
  have hs2 : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (by linarith)
  have hNp : 0 < N := by linarith
  have h1 : f0 * N ≤ 1 / 300 := by
    calc f0 * N ≤ 1 / (300 * N) * N := mul_le_mul_of_nonneg_right hf hNp.le
      _ = 1 / 300 := by field_simp
  rcases le_or_gt 0 f0 with hf0 | hf0
  · have h2 : f0 * Real.sqrt N ≤ f0 * N := by
      apply mul_le_mul_of_nonneg_left _ hf0
      nlinarith
    nlinarith
  · nlinarith

/-- The first hypothesis `D.f ≤ f0` of `accurate_next` cannot be dropped: the oracle with the cut
satisfies the sampling theorem, the decoder `halfDec` has success probability `1/2`, all other
hypotheses hold for the lattice datum of dimension six, and the next sampler is not accurate. -/
theorem round_needs_small_f :
    ∃ R : ℝ, I_Thm196b stdLat1 R (⊥ : AddSubgroup (Eu 1)) (qsCut (Gd := ⊥) stdLat1 ⊥) ∧
      0 < halfDec.S ⊥ 1 ∧ halfDec.f ⊥ 1 = 1 / 2 ∧
      (∀ σ, 1 ≤ σ → σ ≤ 1 → Discr stdLat1 R ((P1.q : ℝ) * σ)) ∧
      (1 : ℝ) * 2 ^ (-(P1.n : ℝ)) ≤ 1 / 32 ∧ 1 / (1 : ℝ) ≤ (P1.q : ℝ) * 1 ∧
      ¬ Accurate stdLat1 (next (qsCut (Gd := ⊥) stdLat1 ⊥) halfDec 1) 1 1 1 := by
  obtain ⟨R, hR⟩ := discr_exists stdLat1 (P1.q : ℝ) 1 (by positivity)
  have hS : halfDec.S ⊥ 1 = 1 / 2 := halfDec_S one_pos
  have hf : halfDec.f ⊥ 1 = 1 / 2 := by unfold Decoder.f; rw [hS]; norm_num
  have h6 : (P1.n : ℝ) = 6 := by norm_num [P1, Par.n]
  have h64 : (2 : ℝ) ^ (-(6 : ℝ)) = 1 / 64 := by
    rw [Real.rpow_neg (by norm_num), show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  refine ⟨R, cut_thm196b stdLat1 R _, by rw [hS]; norm_num, hf,
    fun σ h1 h2 => hR σ (by linarith) h2, by rw [h6, h64]; norm_num, by norm_num [P1], ?_⟩
  intro h
  have hcond : 1 ≤ 3 * halfDec.f ⊥ 1 * Real.sqrt ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * 2 ^ (-(P1.n : ℝ)) := by
    rw [hf, h6, h64]; norm_num
  have hj : (next (X := stdLat1) (qsCut (Gd := ⊥) stdLat1 ⊥) halfDec 1).joint 1 (fun _ => 1) =
      (zeroS stdLat1).joint 1 (fun _ => 1) := by
    simp only [next, zeroS, qsCut]
    rw [if_pos hcond, Measure.map_dirac' (f := fun v : Fin 1 → En P1.n => (P1.q : ℝ)⁻¹ • v)
      (measurable_const_smul _) 0]
    simp
  have := h (fun _ => 1) (fun _ => ⟨le_rfl, le_rfl⟩)
  rw [hj] at this
  have := zeroS_sd_ge1
  linarith

end U11N8
