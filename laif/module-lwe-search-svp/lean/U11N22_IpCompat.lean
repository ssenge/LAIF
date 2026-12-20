import Mathlib
import U11N19_Def

/-!
# Slot rotation orbit, inner-product alignment, and `IpCompatStmt`

Analyzes `U11N19.IpCompatStmt S` (that is, `U11N19.IpSlotCompat S.E`) for `S : U11N19.SolverExp n N`:

1. For every `E : U11M6.Exp n N`, the vector `(0, E.e)` lies in the slot space
   `U11V2.slotSpace E.R (cos (theta N E.j))`, so its cyclic orbit
   `U11V2.coordPart E.R (toES n N (0, E.e))` is contained in that slot space, is fixed by `E.P`,
   lies inside the noise subspace `0 ⊕ ℝ^N`, and has dimension exactly `2` (from `E.Ei_tr = 2`
   and `E.hEi`).
2. When `N = 2`, the cyclic orbit equals the entire noise subspace `0 ⊕ ℝ^2`, discharging the
   first conjunct of `U11N19.IpSlotCompat E` unconditionally (`hnoise_of_N_eq_two`).
3. When `3 ≤ N`, the two-dimensional cyclic orbit cannot contain the `N`-dimensional noise
   subspace `0 ⊕ ℝ^N`, so `U11N19.IpSlotCompat E` and `U11N19.IpCompatStmt S` are provably false
   (`not_ipSlotCompat_of_three_le`).
4. For the second conjunct `⟪E.ipm (E.Pi E.u0) w, E.e⟫ = ⟪w, E.Pi E.u0⟫`, proves the exact
   characterization in terms of the difference `(S.slotData 0).T E.e - (S.slotData μ).T E.e` and
   discharges it from the slot adjoint alignment hypothesis `SlotAdjointAlign S`.
-/

noncomputable section

open Finset Classical Real Set
open scoped RealInnerProductSpace

namespace U11N22

/-! ## Cyclic orbit of `(0, E.e)` and dimension analysis -/

/-- The noise subspace `0 ⊕ ℝ^N` inside `U11G.ES n N`. -/
def noiseSub (n N : ℕ) : Submodule ℝ (U11G.ES n N) where
  carrier := {x | (U11M6.ofES n N x).1 = 0}
  add_mem' := fun {a b} ha hb => by
    change (U11M6.ofES n N (a + b)).1 = 0
    have : (U11M6.ofES n N (a + b)).1 = (U11M6.ofES n N a).1 + (U11M6.ofES n N b).1 := rfl
    rw [this, ha, hb, add_zero]
  zero_mem' := rfl
  smul_mem' := fun c {x} hx => by
    change c • (U11M6.ofES n N x).1 = 0
    rw [hx, smul_zero]

/-- Linear embedding `r ↦ toES n N (0, r)` of `U11G.RN N` into `U11G.ES n N`. -/
def embNoise (n N : ℕ) : U11G.RN N →ₗ[ℝ] U11G.ES n N where
  toFun r := U11M6.toES n N (0, r)
  map_add' r s := by
    apply (WithLp.ext_iff 2).2
    exact Prod.ext (by simp [U11M6.toES]) (by simp [U11M6.toES])
  map_smul' c r := by
    apply (WithLp.ext_iff 2).2
    exact Prod.ext (by simp [U11M6.toES]) (by simp [U11M6.toES])

lemma embNoise_injective (n N : ℕ) : Function.Injective (embNoise n N) := by
  intro r₁ r₂ h
  have h2 := congrArg (fun x => (WithLp.ofLp x).2) h
  simpa [embNoise, U11M6.toES] using h2

/-- Linear equivalence between `U11G.RN N` and `noiseSub n N`. -/
def embNoiseEquiv (n N : ℕ) : U11G.RN N ≃ₗ[ℝ] noiseSub n N :=
  LinearEquiv.ofBijective ((embNoise n N).codRestrict (noiseSub n N) (fun _ => rfl))
    ⟨fun r₁ r₂ h => by
       have h' := congrArg Subtype.val h
       exact embNoise_injective n N h',
     by
       rintro ⟨x, hx⟩
       have h1 : (U11M6.ofES n N x).1 = 0 := hx
       have heq : x = U11M6.toES n N (0, (U11M6.ofES n N x).2) := by
         apply (WithLp.ext_iff 2).2
         exact Prod.ext h1 rfl
       exact ⟨(U11M6.ofES n N x).2, Subtype.ext heq.symm⟩⟩

lemma finrank_noiseSub (n N : ℕ) : Module.finrank ℝ (noiseSub n N) = N := by
  rw [← (embNoiseEquiv n N).finrank_eq, finrank_euclideanSpace_fin]

/-- For every `E : U11M6.Exp n N`, the cyclic orbit of `(0, E.e)` under `E.R` lies in the noise
subspace `noiseSub n N`. -/
theorem coordPart_le_noiseSub {n N : ℕ} (E : U11M6.Exp n N) :
    U11V2.coordPart E.R (U11M6.toES n N (0, E.e)) ≤ noiseSub n N := by
  unfold U11V2.coordPart
  rw [Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : (U11M6.ofES n N ((⇑E.R)^[k] (U11M6.toES n N (0, E.e)))).1 = 0 := ih
    have heq : (⇑E.R)^[k] (U11M6.toES n N (0, E.e)) =
        U11M6.toES n N (0, (U11M6.ofES n N ((⇑E.R)^[k] (U11M6.toES n N (0, E.e)))).2) := by
      apply (WithLp.ext_iff 2).2
      exact Prod.ext h1 rfl
    show (U11M6.ofES n N ((⇑E.R)^[k + 1] (U11M6.toES n N (0, E.e)))).1 = 0
    rw [Function.iterate_succ_apply', heq]
    exact E.R_N_fst _

/-- For every `E : U11M6.Exp n N`, the vector `(0, E.e)` lies in the slot space
`U11V2.slotSpace E.R (cos (theta N E.j))`. -/
theorem e0_mem_slotSpace {n N : ℕ} (E : U11M6.Exp n N) :
    U11M6.toES n N (0, E.e) ∈ U11V2.slotSpace E.R (Real.cos (U11V2.theta N E.j)) := by
  have hm := E.hEi.1 (U11M6.toES n N (0, E.e))
  change E.Ei (U11M6.toES n N (0, E.e)) ∈ _ at hm
  rw [E.Ei_e] at hm
  obtain ⟨z, _, hPz⟩ := Submodule.mem_map.1 hm
  rw [← hPz]
  exact E.hP.1 z

/-- For every `E : U11M6.Exp n N`, the cyclic orbit of `(0, E.e)` under `E.R` lies in the slot
space `U11V2.slotSpace E.R (cos (theta N E.j))`. -/
theorem coordPart_le_slotSpace {n N : ℕ} (E : U11M6.Exp n N) :
    U11V2.coordPart E.R (U11M6.toES n N (0, E.e)) ≤
      U11V2.slotSpace E.R (Real.cos (U11V2.theta N E.j)) := by
  unfold U11V2.coordPart
  rw [Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  induction k with
  | zero => exact e0_mem_slotSpace E
  | succ k ih =>
    show (⇑E.R)^[k + 1] (U11M6.toES n N (0, E.e)) ∈ _
    rw [Function.iterate_succ_apply']
    exact U11V2.R_mem ih

/-- Since `E.P` acts as the identity on `slotSpace E.R (cos (theta N E.j))`, the image of
`coordPart E.R (toES n N (0, E.e))` under `E.P` equals `coordPart E.R (toES n N (0, E.e))`. -/
theorem coordPart_map_P_eq_self {n N : ℕ} (E : U11M6.Exp n N) :
    (U11V2.coordPart E.R (U11M6.toES n N (0, E.e))).map E.P =
      U11V2.coordPart E.R (U11M6.toES n N (0, E.e)) := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    rw [E.hP.2.1 x (coordPart_le_slotSpace E hx)]
    exact hx
  · intro x hx
    exact Submodule.mem_map.2 ⟨x, hx, E.hP.2.1 x (coordPart_le_slotSpace E hx)⟩

/-- For every `E : U11M6.Exp n N`, the cyclic orbit of `(0, E.e)` has real dimension exactly `2`,
because `E.Ei` is an orthogonal projection onto it with trace `2`. -/
theorem finrank_coordPart_eq_two {n N : ℕ} (E : U11M6.Exp n N) :
    Module.finrank ℝ (U11V2.coordPart E.R (U11M6.toES n N (0, E.e))) = 2 := by
  have hEiW : U11V2.IsOrthProj E.Ei.toLinearMap
      (U11V2.coordPart E.R (U11M6.toES n N (0, E.e))) := by
    have h := E.hEi
    rwa [coordPart_map_P_eq_self E] at h
  have hproj : LinearMap.IsProj (U11V2.coordPart E.R (U11M6.toES n N (0, E.e)))
      E.Ei.toLinearMap := ⟨hEiW.1, hEiW.2.1⟩
  have htr : LinearMap.trace ℝ (U11G.ES n N) E.Ei.toLinearMap =
      (Module.finrank ℝ (U11V2.coordPart E.R (U11M6.toES n N (0, E.e))) : ℝ) :=
    hproj.trace
  have h2 : (Module.finrank ℝ (U11V2.coordPart E.R (U11M6.toES n N (0, E.e))) : ℝ) = 2 := by
    rw [← htr]
    exact E.Ei_tr
  exact_mod_cast h2

/-- When `N = 2`, the cyclic orbit of `(0, E.e)` under `E.R` contains every noise vector `(0, r)`,
discharging the first conjunct of `U11N19.IpSlotCompat E` unconditionally. -/
theorem hnoise_of_N_eq_two {n : ℕ} (E : U11M6.Exp n 2) :
    ∀ r : U11G.RN 2,
      U11M6.toES n 2 (0, r) ∈ U11V2.coordPart E.R (U11M6.toES n 2 (0, E.e)) := by
  have heq : U11V2.coordPart E.R (U11M6.toES n 2 (0, E.e)) = noiseSub n 2 :=
    Submodule.eq_of_le_of_finrank_eq (coordPart_le_noiseSub E)
      ((finrank_coordPart_eq_two E).trans (finrank_noiseSub n 2).symm)
  intro r
  rw [heq]
  rfl

/-- Impossibility of `U11N19.IpSlotCompat` for `3 ≤ N`: the cyclic orbit of `(0, E.e)` has real
dimension `2`, so it cannot contain the `N`-dimensional noise subspace `0 ⊕ ℝ^N`. -/
theorem not_ipSlotCompat_of_three_le {n N : ℕ} (hN : 3 ≤ N) (E : U11M6.Exp n N) :
    ¬ U11N19.IpSlotCompat E := by
  rintro ⟨hnoise, _⟩
  let f : U11G.RN N →ₗ[ℝ] U11V2.coordPart E.R (U11M6.toES n N (0, E.e)) :=
    { toFun := fun r => ⟨U11M6.toES n N (0, r), hnoise r⟩
      map_add' := fun r s => Subtype.ext ((embNoise n N).map_add r s)
      map_smul' := fun c r => Subtype.ext ((embNoise n N).map_smul c r) }
  have hf : Function.Injective f := fun r₁ r₂ h =>
    embNoise_injective n N (congrArg Subtype.val h)
  have hle : Module.finrank ℝ (U11G.RN N) ≤
      Module.finrank ℝ (U11V2.coordPart E.R (U11M6.toES n N (0, E.e))) :=
    (LinearMap.finrank_range_of_inj hf).symm.le.trans (Submodule.finrank_le _)
  rw [finrank_euclideanSpace_fin, finrank_coordPart_eq_two E] at hle
  omega

/-- Impossibility of `U11N19.IpCompatStmt S` for every `S : U11N19.SolverExp n N` with `3 ≤ N`. -/
theorem not_ipCompatStmt_of_three_le {n N : ℕ} (hN : 3 ≤ N) (S : U11N19.SolverExp n N) :
    ¬ U11N19.IpCompatStmt S :=
  not_ipSlotCompat_of_three_le hN S.E

/-! ## Inner-product compatibility via `S.slotData` and `SlotAdjointAlign` -/

/-- Noise-span compatibility hypothesis: the rotation orbit of `(0, S.E.e)` contains `0 ⊕ ℝ^N`.
Holds unconditionally for `N = 2` (`hnoise_of_N_eq_two`) and is impossible for `3 ≤ N`
(`not_ipCompatStmt_of_three_le`). -/
def NoiseSpanCompat {n N : ℕ} (S : U11N19.SolverExp n N) : Prop :=
  ∀ r : U11G.RN N, U11M6.toES n N (0, r) ∈ U11V2.coordPart S.E.R (U11M6.toES n N (0, S.E.e))

/-- Slot adjoint alignment for `S : U11N19.SolverExp n N`: at every path parameter `μ` of the slot
segment `[0, hh N]`, the adjoint map `(S.slotData μ).T` sends the slot vector `S.E.e` to
`S.E.Pi (S.E.ubar μ)`. -/
def SlotAdjointAlign {n N : ℕ} (S : U11N19.SolverExp n N) : Prop :=
  ∀ μ ∈ Set.Icc (0 : ℝ) (U11G.hh N), (S.slotData μ).T S.E.e = S.E.Pi (S.E.ubar μ)

/-- The slot length `hh N` is positive for `0 < N`. -/
theorem hh_pos_of_pos {N : ℕ} (hN : 0 < N) : 0 < U11G.hh N := by
  unfold U11G.hh
  apply Real.log_pos
  have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * (N : ℝ) by linarith)
  have hn := Real.sqrt_nonneg (2 * (N : ℝ))
  have h2 : (1 : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) := by nlinarith
  linarith

/-- Algebraic identity expressing `(1 - e^{-μ}) ⟪E.ipm (E.Pi E.u0) w, E.e⟫` via the difference
of the adjoints `(S.slotData 0).T E.e - (S.slotData μ).T E.e`, for `μ` in the slot segment. -/
theorem scaled_ipm_inner_e_eq {n N : ℕ} (S : U11N19.SolverExp n N) (μ : ℝ)
    (hμ : μ ∈ Set.Icc (0 : ℝ) (U11G.hh N)) (w : U11G.VS n) :
    (1 - Real.exp (-μ)) * inner ℝ (S.E.ipm (S.E.Pi S.E.u0) w) S.E.e =
      inner ℝ w ((S.slotData 0).T S.E.e - (S.slotData μ).T S.E.e) := by
  have hubar : S.E.ubar 0 - S.E.ubar μ = (1 - Real.exp (-μ)) • S.E.Pi S.E.u0 := by
    simp only [U11M6.Exp.ubar, U11M6.ubarOf, neg_zero, Real.exp_zero, sub_self, zero_smul,
      sub_zero, sub_sub_cancel]
  have h1 : (1 - Real.exp (-μ)) * inner ℝ (S.E.ipm (S.E.Pi S.E.u0) w) S.E.e =
      inner ℝ (S.E.ipm (S.E.ubar 0 - S.E.ubar μ) w) S.E.e := by
    rw [hubar, map_smul, ContinuousLinearMap.smul_apply, real_inner_smul_left]
  rw [h1, map_sub, ContinuousLinearMap.sub_apply, inner_sub_left,
    ← S.hslotData_ip 0 (U11N19.mem_win_zero (hμ.1.trans hμ.2)) w, ← S.hslotData_ip μ hμ w,
    (S.slotData 0).hadj w S.E.e, (S.slotData μ).hadj w S.E.e, inner_sub_right]

/-- Exact characterization of the second conjunct of `U11N19.IpCompatStmt S` at any nonzero `μ`:
`∀ w, ⟪E.ipm (E.Pi E.u0) w, E.e⟫ = ⟪w, E.Pi E.u0⟫` holds if and only if
`(S.slotData 0).T E.e - (S.slotData μ).T E.e = (1 - e^{-μ}) • E.Pi E.u0`, for `μ` in the slot
segment. -/
theorem ip_inner_e_iff_slotData_diff {n N : ℕ} (S : U11N19.SolverExp n N) {μ : ℝ} (hμ : μ ≠ 0)
    (hmem : μ ∈ Set.Icc (0 : ℝ) (U11G.hh N)) :
    (∀ w : U11G.VS n,
      inner ℝ (S.E.ipm (S.E.Pi S.E.u0) w) S.E.e = inner ℝ w (S.E.Pi S.E.u0)) ↔
    (S.slotData 0).T S.E.e - (S.slotData μ).T S.E.e = (1 - Real.exp (-μ)) • S.E.Pi S.E.u0 := by
  have hc : 1 - Real.exp (-μ) ≠ 0 := by
    intro h
    have hexp : Real.exp (-μ) = 1 := by linarith
    have hneg : -μ = 0 := (Real.exp_eq_one_iff _).1 hexp
    exact hμ (neg_eq_zero.1 hneg)
  constructor
  · intro hip
    apply ext_inner_left ℝ
    intro w
    rw [← scaled_ipm_inner_e_eq S μ hmem w, hip w, real_inner_smul_right]
  · intro hdiff w
    have h := scaled_ipm_inner_e_eq S μ hmem w
    rw [hdiff, real_inner_smul_right] at h
    exact mul_left_cancel₀ hc h

/-- Discharges the second conjunct of `U11N19.IpCompatStmt S` from `SlotAdjointAlign S`. -/
theorem ip_inner_e_of_slotAdjointAlign {n N : ℕ} (S : U11N19.SolverExp n N)
    (halign : SlotAdjointAlign S) :
    ∀ w : U11G.VS n,
      inner ℝ (S.E.ipm (S.E.Pi S.E.u0) w) S.E.e = inner ℝ w (S.E.Pi S.E.u0) := by
  have hNpos : 0 < N := by
    have := S.activeCoord.isLt
    omega
  have hpos : 0 < U11G.hh N := hh_pos_of_pos hNpos
  have hmem : U11G.hh N ∈ Set.Icc (0 : ℝ) (U11G.hh N) := U11N19.mem_win_hh hpos.le
  rw [ip_inner_e_iff_slotData_diff S (μ := U11G.hh N) hpos.ne' hmem]
  rw [halign 0 (U11N19.mem_win_zero hpos.le), halign (U11G.hh N) hmem]
  have hPi2 : S.E.Pi (S.E.Pi S.E.u0) = S.E.Pi S.E.u0 := by
    simpa using DFunLike.congr_fun S.E.Pi_idem S.E.u0
  have h0 : S.E.Pi (S.E.ubar 0) = S.E.Pi S.E.u0 := by
    simp [U11M6.Exp.ubar, U11M6.ubarOf]
  have h1 : S.E.Pi (S.E.ubar (U11G.hh N)) = Real.exp (-U11G.hh N) • S.E.Pi S.E.u0 := by
    simp only [U11M6.Exp.ubar, U11M6.ubarOf, map_sub, map_smul, hPi2]
    rw [sub_smul, one_smul, sub_sub_cancel]
  rw [h0, h1, sub_smul, one_smul]

/-- For `N = 2`, proves `U11N19.IpCompatStmt S` and `U11N11.I_KG S.E` from `SlotAdjointAlign S`
alone (the noise-span conjunct is discharged unconditionally by `hnoise_of_N_eq_two`). -/
theorem ipCompatStmt_of_N_eq_two {n : ℕ} (S : U11N19.SolverExp n 2)
    (halign : SlotAdjointAlign S) :
    U11N19.IpCompatStmt S ∧ U11N11.I_KG S.E := by
  have hip : U11N19.IpCompatStmt S :=
    ⟨hnoise_of_N_eq_two S.E, ip_inner_e_of_slotAdjointAlign S halign⟩
  exact ⟨hip, U11N19.kg_of_ipSlotCompat S.E hip⟩

/-- For general `N`, proves `U11N19.IpCompatStmt S` and `U11N11.I_KG S.E` from
`NoiseSpanCompat S` and `SlotAdjointAlign S`. -/
theorem ipCompatStmt_of_hyp {n N : ℕ} (S : U11N19.SolverExp n N)
    (hnoise : NoiseSpanCompat S) (halign : SlotAdjointAlign S) :
    U11N19.IpCompatStmt S ∧ U11N11.I_KG S.E := by
  have hip : U11N19.IpCompatStmt S :=
    ⟨hnoise, ip_inner_e_of_slotAdjointAlign S halign⟩
  exact ⟨hip, U11N19.kg_of_ipSlotCompat S.E hip⟩

end U11N22

end
