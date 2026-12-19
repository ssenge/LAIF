import U11M6g_Slot
import U11M6g_Ex4

/-!
# The slot KG identity

For a finite-dimensional real inner product space `E = V ⊕ ℝ^N` with an orthogonal rotation
`R = R_V ⊕ R_{ℝ^N}` satisfying `R^N = -1`, a slot projection `P` onto
`S_j = ker(R^2 - 2 cos θ_j R + 1)`, the slot noise projection `E_i` onto `P(0 ⊕ ℝ^N)`, a
slot-segment offset path `ū_μ = u_0 - (1 - e^{-μ}) P_i u_0`, and a map `ip` whose adjoint maps
the slot idempotent `e` to `P_i u`:

1. `KG_abstract`: if `Γ` commutes with `R` and satisfies `E_i Γ E_i = (1/2) t E_i`, then
   `K^T Γ (0, e) = (1/2) t e^{-μ} P_i u_0 + J_μ^T Γ (0, e)`.
2. `KG_of_lemma3b`: for a self-adjoint `Γ` commuting with `R` (`N ≥ 2`, `2 j + 1 < N`), both
   `E_i Γ E_i = (1/2) tr(E_i Γ) E_i` and the identity for `K^T Γ (0, e)` hold.
3. Concrete `N = 4, n = 4` examples: an instance in which every hypothesis holds and all three
   terms of the identity are nonzero, and two instances (`Γ_swap4` and the orthogonal projection
   `Γ_proj1_4` onto `(0, e_1)`) showing that commutativity with `R` cannot be omitted.
-/

noncomputable section

open scoped RealInnerProductSpace
open U11G

namespace U11M6

/-- Abstract slot identity: if `Γ` commutes with `R` and satisfies `E_i Γ E_i = (1/2) t E_i`,
then `K^T Γ (0, e) = (1/2) t e^{-μ} P_i u_0 + J_μ^T Γ (0, e)`. -/
theorem KG_abstract {n N : ℕ}
    {R P : ES n N →ₗ[ℝ] ES n N} {Ei Γ : ES n N →L[ℝ] ES n N}
    {Pi : VS n →L[ℝ] VS n} {ip : VS n → VS n →L[ℝ] RN N}
    {c t μ : ℝ} {e : RN N} {u0 : VS n} {e_coord : ES n N}
    (hR_split : Commute R (projR n N).toLinearMap)
    (hc : Commute Γ.toLinearMap R)
    (hP : U11V2.IsOrthProj P (U11V2.slotSpace R c))
    (he_coord : (WithLp.ofLp e_coord).1 = 0)
    (hnoise : ∀ r : RN N, WithLp.toLp 2 ((0 : VS n), r) ∈ U11V2.coordPart R e_coord)
    (hEi : U11V2.IsOrthProj Ei.toLinearMap ((U11V2.coordPart R e_coord).map P))
    (hEi_e : Ei (WithLp.toLp 2 ((0 : VS n), e)) = WithLp.toLp 2 ((0 : VS n), e))
    (hEG : Ei ∘L Γ ∘L Ei = ((1 / 2 : ℝ) * t) • Ei)
    (hPi_idem : Pi ∘L Pi = Pi)
    (hip_e : ∀ u w : VS n, inner ℝ (ip u w) e = inner ℝ w (Pi u)) :
    ContinuousLinearMap.adjoint (Kmap n N) (Γ (WithLp.toLp 2 ((0 : VS n), e))) =
      ((1 / 2 : ℝ) * t * Real.exp (-μ)) • Pi u0 +
        ContinuousLinearMap.adjoint (Jμ ip Pi u0 μ) (Γ (WithLp.toLp 2 ((0 : VS n), e))) := by
  have hadj_e : ContinuousLinearMap.adjoint (ip (ubar Pi u0 μ)) e = Pi (ubar Pi u0 μ) := by
    apply ext_inner_right ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm, hip_e, real_inner_comm]
  have hsnd := snd_Gamma_e0 hR_split hc hP he_coord hnoise hEi hEi_e hEG
  rw [Jμ, adjoint_Kmap_eq (ip (ubar Pi u0 μ)), hsnd, map_smul, hadj_e, Pi_ubar hPi_idem, smul_smul]

/-- Combined slot block compression and `K^T Γ (0, e)` identity from Lemma 3(b) for a
self-adjoint `Γ` commuting with the orthogonal rotation `R` (`R^N = -1`, `N ≥ 2`, `2 j + 1 < N`). -/
theorem KG_of_lemma3b {n N : ℕ} (hN : 2 ≤ N)
    {R P : ES n N →ₗ[ℝ] ES n N} {Ei Γ : ES n N →L[ℝ] ES n N}
    {Pi : VS n →L[ℝ] VS n} {ip : VS n → VS n →L[ℝ] RN N}
    {j : ℕ} {μ : ℝ} {e : RN N} {u0 : VS n} (e_coord : ES n N)
    (hRN : R ^ N = -1)
    (hR : ∀ a b, inner ℝ (R a) (R b) = inner ℝ a b)
    (hR_split : Commute R (projR n N).toLinearMap)
    (hsa : IsSelfAdjoint Γ)
    (hc : Commute Γ.toLinearMap R)
    (hj : 2 * j + 1 < N)
    (hP : U11V2.IsOrthProj P (U11V2.slotSpace R (Real.cos (U11V2.theta N j))))
    (he_coord : (WithLp.ofLp e_coord).1 = 0)
    (hnoise : ∀ r : RN N, WithLp.toLp 2 ((0 : VS n), r) ∈ U11V2.coordPart R e_coord)
    (hEi : U11V2.IsOrthProj Ei.toLinearMap ((U11V2.coordPart R e_coord).map P))
    (hEi_e : Ei (WithLp.toLp 2 ((0 : VS n), e)) = WithLp.toLp 2 ((0 : VS n), e))
    (hPi_idem : Pi ∘L Pi = Pi)
    (hip_e : ∀ u w : VS n, inner ℝ (ip u w) e = inner ℝ w (Pi u)) :
    (Ei ∘L Γ ∘L Ei = ((1 / 2 : ℝ) * trE (Ei ∘L Γ)) • Ei) ∧
    (ContinuousLinearMap.adjoint (Kmap n N) (Γ (WithLp.toLp 2 ((0 : VS n), e))) =
      ((1 / 2 : ℝ) * trE (Ei ∘L Γ) * Real.exp (-μ)) • Pi u0 +
        ContinuousLinearMap.adjoint (Jμ ip Pi u0 μ) (Γ (WithLp.toLp 2 ((0 : VS n), e)))) := by
  have hEG := EGE_of_lemma3b hN e_coord hRN hR hsa hc hj hP hEi
  exact ⟨hEG, KG_abstract hR_split hc hP he_coord hnoise hEi hEi_e hEG hPi_idem hip_e⟩

/-- Concrete instance in dimension `N = 4`, `n = 4`, slot `j = 0`: every hypothesis of
`KG_of_lemma3b` and `KG_abstract` holds, `tr(E_0 Γ) = 2`, `√(N/2) ‖e‖ = 1`, `tr(E_0) = 2`,
and at `μ = 1` all three terms of the identity are nonzero. -/
theorem KG_nonvacuous :
    ∃ (R P : ES 4 4 →ₗ[ℝ] ES 4 4) (Ei Γ : ES 4 4 →L[ℝ] ES 4 4)
      (Pi : VS 4 →L[ℝ] VS 4) (ip : VS 4 → VS 4 →L[ℝ] RN 4)
      (e : RN 4) (u0 : VS 4) (e_coord : ES 4 4),
      R ^ 4 = -1 ∧
      (∀ a b, inner ℝ (R a) (R b) = inner ℝ a b) ∧
      Commute R (projR 4 4).toLinearMap ∧
      IsSelfAdjoint Γ ∧
      Commute Γ.toLinearMap R ∧
      U11V2.IsOrthProj P (U11V2.slotSpace R (Real.cos (U11V2.theta 4 0))) ∧
      (WithLp.ofLp e_coord).1 = 0 ∧
      (∀ r : RN 4, WithLp.toLp 2 ((0 : VS 4), r) ∈ U11V2.coordPart R e_coord) ∧
      U11V2.IsOrthProj Ei.toLinearMap ((U11V2.coordPart R e_coord).map P) ∧
      Ei (WithLp.toLp 2 ((0 : VS 4), e)) = WithLp.toLp 2 ((0 : VS 4), e) ∧
      Real.sqrt ((4 : ℕ) / 2 : ℝ) * ‖e‖ = 1 ∧
      trE Ei = 2 ∧
      IsSelfAdjoint Pi ∧
      Pi ∘L Pi = Pi ∧
      (∀ u w : VS 4, inner ℝ (ip u w) e = inner ℝ w (Pi u)) ∧
      trE (Ei ∘L Γ) = 2 ∧
      (Ei ∘L Γ ∘L Ei = ((1 / 2 : ℝ) * trE (Ei ∘L Γ)) • Ei) ∧
      (∀ μ : ℝ,
        ContinuousLinearMap.adjoint (Kmap 4 4) (Γ (WithLp.toLp 2 ((0 : VS 4), e))) =
          ((1 / 2 : ℝ) * trE (Ei ∘L Γ) * Real.exp (-μ)) • Pi u0 +
            ContinuousLinearMap.adjoint (Jμ ip Pi u0 μ) (Γ (WithLp.toLp 2 ((0 : VS 4), e)))) ∧
      ContinuousLinearMap.adjoint (Kmap 4 4) (Γ (WithLp.toLp 2 ((0 : VS 4), e))) ≠ 0 ∧
      ((1 / 2 : ℝ) * trE (Ei ∘L Γ) * Real.exp (-(1 : ℝ))) • Pi u0 ≠ 0 ∧
      ContinuousLinearMap.adjoint (Jμ ip Pi u0 1) (Γ (WithLp.toLp 2 ((0 : VS 4), e))) ≠ 0 := by
  refine ⟨R4, P4, Ei4, Γ_good4, Pi4, moduleIp R0_4, e4, MlweM.pw 4 0, e_coord4,
    R4_pow4, R4_orth, R4_split, Γ_good4_sa, Γ_good4_comm, hP4, he_coord4, hnoise4, hEi4,
    Ei4_e4, e4_norm, trE_Ei4, Pi4_sa, Pi4_idem, moduleIp4_e4, trE_Ei4_Γ_good4, ?_, ?_, ?_, ?_, ?_⟩
  · exact EGE_of_lemma3b (by norm_num) e_coord4 R4_pow4 R4_orth Γ_good4_sa Γ_good4_comm
      (by norm_num) hP4 hEi4
  · intro μ
    exact (KG_of_lemma3b (by norm_num) e_coord4 R4_pow4 R4_orth R4_split Γ_good4_sa Γ_good4_comm
      (by norm_num) hP4 he_coord4 hnoise4 hEi4 Ei4_e4 Pi4_idem moduleIp4_e4).2
  · rw [Γ_good4_e4, adjoint_Kmap]
    exact e4_ne_zero
  · rw [trE_Ei4_Γ_good4]
    have hPi_u0 : Pi4 (MlweM.pw 4 0) = e4 := rfl
    rw [hPi_u0]
    refine smul_ne_zero (ne_of_gt ?_) e4_ne_zero
    have hexp : 0 < Real.exp (-(1 : ℝ)) := Real.exp_pos _
    linarith
  · rw [Γ_good4_e4, Jμ, adjoint_JofIp, adjoint_moduleIp, WithLp.ofLp_toLp]
    dsimp only
    rw [moduleT_e4, Pi_ubar Pi4_idem]
    have hPi_u0 : Pi4 (MlweM.pw 4 0) = e4 := rfl
    rw [hPi_u0]
    have hsub : e4 - Real.exp (-(1 : ℝ)) • e4 = (1 - Real.exp (-(1 : ℝ))) • e4 := by
      rw [sub_smul, one_smul]
    rw [hsub]
    refine smul_ne_zero (ne_of_gt ?_) e4_ne_zero
    have hlt : Real.exp (-(1 : ℝ)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    linarith

/-- Necessity of commutativity with `R`: for `N = 4`, `n = 4`, `Γ_swap4` satisfies every
hypothesis of `KG_abstract` (including self-adjointness and `E_0 Γ E_0 = (1/2) tr(E_0 Γ) E_0`)
and of `KG_of_lemma3b` except `Commute Γ.toLinearMap R`, and the `K^T Γ (0, e)` identity fails
for every `μ : ℝ`. -/
theorem KG_fails_without_commute :
    ∃ (R P : ES 4 4 →ₗ[ℝ] ES 4 4) (Ei Γ : ES 4 4 →L[ℝ] ES 4 4)
      (Pi : VS 4 →L[ℝ] VS 4) (ip : VS 4 → VS 4 →L[ℝ] RN 4)
      (e : RN 4) (u0 : VS 4) (e_coord : ES 4 4),
      R ^ 4 = -1 ∧
      (∀ a b, inner ℝ (R a) (R b) = inner ℝ a b) ∧
      Commute R (projR 4 4).toLinearMap ∧
      IsSelfAdjoint Γ ∧
      U11V2.IsOrthProj P (U11V2.slotSpace R (Real.cos (U11V2.theta 4 0))) ∧
      (WithLp.ofLp e_coord).1 = 0 ∧
      (∀ r : RN 4, WithLp.toLp 2 ((0 : VS 4), r) ∈ U11V2.coordPart R e_coord) ∧
      U11V2.IsOrthProj Ei.toLinearMap ((U11V2.coordPart R e_coord).map P) ∧
      Ei (WithLp.toLp 2 ((0 : VS 4), e)) = WithLp.toLp 2 ((0 : VS 4), e) ∧
      Pi ∘L Pi = Pi ∧
      (∀ u w : VS 4, inner ℝ (ip u w) e = inner ℝ w (Pi u)) ∧
      (Ei ∘L Γ ∘L Ei = ((1 / 2 : ℝ) * trE (Ei ∘L Γ)) • Ei) ∧
      ¬ Commute Γ.toLinearMap R ∧
      (∀ μ : ℝ,
        ContinuousLinearMap.adjoint (Kmap 4 4) (Γ (WithLp.toLp 2 ((0 : VS 4), e))) ≠
          ((1 / 2 : ℝ) * trE (Ei ∘L Γ) * Real.exp (-μ)) • Pi u0 +
            ContinuousLinearMap.adjoint (Jμ ip Pi u0 μ) (Γ (WithLp.toLp 2 ((0 : VS 4), e)))) := by
  have hEG : Ei4 ∘L Γ_swap4 ∘L Ei4 = ((1 / 2 : ℝ) * trE (Ei4 ∘L Γ_swap4)) • Ei4 := by
    rw [Ei4_Γ_swap4_Ei4, trE_Ei4_Γ_swap4, mul_zero]
    apply ContinuousLinearMap.ext
    intro x
    apply es_ext
    · change (0 : VS 4) = (0 : ℝ) • (WithLp.ofLp (Ei4 x)).1
      rw [zero_smul]
    · change (0 : RN 4) = (0 : ℝ) • (WithLp.ofLp (Ei4 x)).2
      rw [zero_smul]
  have hne : ∀ μ : ℝ,
      ContinuousLinearMap.adjoint (Kmap 4 4) (Γ_swap4 (WithLp.toLp 2 ((0 : VS 4), e4))) ≠
        ((1 / 2 : ℝ) * trE (Ei4 ∘L Γ_swap4) * Real.exp (-μ)) • Pi4 (MlweM.pw 4 0) +
          ContinuousLinearMap.adjoint (Jμ (moduleIp R0_4) Pi4 (MlweM.pw 4 0) μ)
            (Γ_swap4 (WithLp.toLp 2 ((0 : VS 4), e4))) := by
    intro μ h
    rw [Γ_swap4_e4, trE_Ei4_Γ_swap4, adjoint_Kmap, Jμ, adjoint_JofIp, adjoint_moduleIp,
      WithLp.ofLp_toLp] at h
    dsimp only at h
    rw [moduleT_e1_4] at h
    have hp1 : p1_4 (ubar Pi4 (MlweM.pw 4 0) μ) = e1_4 := by
      unfold ubar
      rw [map_sub, map_smul]
      change e1_4 - (1 - Real.exp (-μ)) • p1_4 (p0_4 (MlweM.pw 4 0)) = e1_4
      rw [p1_4_p0_4, smul_zero, sub_zero]
    rw [hp1] at h
    simp only [mul_zero, zero_mul, zero_smul, zero_add, zero_sub] at h
    exact e1_4_ne_zero (neg_eq_zero.1 h.symm)
  have hnc : ¬ Commute Γ_swap4.toLinearMap R4 := by
    intro hc
    exact hne 0 (KG_abstract R4_split hc hP4 he_coord4 hnoise4 hEi4 Ei4_e4 hEG Pi4_idem
      moduleIp4_e4)
  exact ⟨R4, P4, Ei4, Γ_swap4, Pi4, moduleIp R0_4, e4, MlweM.pw 4 0, e_coord4,
    R4_pow4, R4_orth, R4_split, Γ_swap4_sa, hP4, he_coord4, hnoise4, hEi4, Ei4_e4,
    Pi4_idem, moduleIp4_e4, hEG, hnc, hne⟩

/-- Orthogonal projection onto `(0, e_1)` in dimension `N = 4`: `Γ_proj1_4` is a self-adjoint
projection satisfying every hypothesis of `KG_of_lemma3b` except commutativity with `R`, and
the `K^T Γ (0, e)` identity fails for every `μ : ℝ`. -/
theorem KG_fails_proj_e1 :
    ∃ (R P : ES 4 4 →ₗ[ℝ] ES 4 4) (Ei Γ : ES 4 4 →L[ℝ] ES 4 4)
      (Pi : VS 4 →L[ℝ] VS 4) (ip : VS 4 → VS 4 →L[ℝ] RN 4)
      (e : RN 4) (u0 : VS 4) (e_coord : ES 4 4),
      R ^ 4 = -1 ∧
      (∀ a b, inner ℝ (R a) (R b) = inner ℝ a b) ∧
      Commute R (projR 4 4).toLinearMap ∧
      IsSelfAdjoint Γ ∧
      Γ ∘L Γ = Γ ∧
      U11V2.IsOrthProj P (U11V2.slotSpace R (Real.cos (U11V2.theta 4 0))) ∧
      (WithLp.ofLp e_coord).1 = 0 ∧
      (∀ r : RN 4, WithLp.toLp 2 ((0 : VS 4), r) ∈ U11V2.coordPart R e_coord) ∧
      U11V2.IsOrthProj Ei.toLinearMap ((U11V2.coordPart R e_coord).map P) ∧
      Ei (WithLp.toLp 2 ((0 : VS 4), e)) = WithLp.toLp 2 ((0 : VS 4), e) ∧
      Pi ∘L Pi = Pi ∧
      (∀ u w : VS 4, inner ℝ (ip u w) e = inner ℝ w (Pi u)) ∧
      ¬ Commute Γ.toLinearMap R ∧
      (∀ μ : ℝ,
        ContinuousLinearMap.adjoint (Kmap 4 4) (Γ (WithLp.toLp 2 ((0 : VS 4), e))) ≠
          ((1 / 2 : ℝ) * trE (Ei ∘L Γ) * Real.exp (-μ)) • Pi u0 +
            ContinuousLinearMap.adjoint (Jμ ip Pi u0 μ) (Γ (WithLp.toLp 2 ((0 : VS 4), e)))) := by
  have hne : ∀ μ : ℝ,
      ContinuousLinearMap.adjoint (Kmap 4 4) (Γ_proj1_4 (WithLp.toLp 2 ((0 : VS 4), e4))) ≠
        ((1 / 2 : ℝ) * trE (Ei4 ∘L Γ_proj1_4) * Real.exp (-μ)) • Pi4 (MlweM.pw 4 0) +
          ContinuousLinearMap.adjoint (Jμ (moduleIp R0_4) Pi4 (MlweM.pw 4 0) μ)
            (Γ_proj1_4 (WithLp.toLp 2 ((0 : VS 4), e4))) := by
    intro μ h
    rw [Γ_proj1_4_e4, trE_Ei4_Γ_proj1_4, adjoint_Kmap, Jμ, adjoint_JofIp, adjoint_moduleIp,
      WithLp.ofLp_toLp] at h
    dsimp only at h
    rw [map_smul, moduleT_pw0] at h
    have h0 := congrArg (fun v : VS 4 => v 0) h
    have hPi0 : (Pi4 (MlweM.pw 4 0)) 0 = 1 / 2 := e4_0
    have hpw0 : (MlweM.pw 4 0) 0 = 1 := by simp [pw4_apply]
    simp only [ubar, PiLp.zero_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, hPi0, hpw0] at h0
    linarith [Real.exp_pos (-μ)]
  have hnc : ¬ Commute Γ_proj1_4.toLinearMap R4 := by
    intro hc
    exact hne 0 (KG_of_lemma3b (by norm_num) e_coord4 R4_pow4 R4_orth R4_split Γ_proj1_4_sa hc
      (by norm_num) hP4 he_coord4 hnoise4 hEi4 Ei4_e4 Pi4_idem moduleIp4_e4).2
  exact ⟨R4, P4, Ei4, Γ_proj1_4, Pi4, moduleIp R0_4, e4, MlweM.pw 4 0, e_coord4,
    R4_pow4, R4_orth, R4_split, Γ_proj1_4_sa, Γ_proj1_4_idem, hP4, he_coord4, hnoise4, hEi4,
    Ei4_e4, Pi4_idem, moduleIp4_e4, hnc, hne⟩

end U11M6
