import Mathlib
import U11G_Model
import U11V2_Main

/-!
# Slot coordinates, adjoint identities, and rotation projections

Basic linear operators on the orthogonal sum `E = V ⊕ ℝ^N` (`ES n N`): the identification `toES`,
the noise projection `projR`, the coordinate inclusion `Kmap`, the slot-segment offset path `ubar`,
the offset-coupled map `JofIp` / `Jμ`, and the module-action pair `moduleIp` / `moduleT`.

Proves the adjoint relation `K^T x = ip^T x_R + J^T x` and the reduction of the noise component of
`Γ (0, e)` to `(1/2) t e` under commutation with the rotation `R` and the block identity
`E_i Γ E_i = (1/2) t E_i`.
-/

noncomputable section

open scoped RealInnerProductSpace
open U11G

namespace U11M6

section Basic

variable {n N : ℕ}

/-- Extensionality for vectors in `ES n N = WithLp 2 (VS n × RN N)`. -/
lemma es_ext {x y : ES n N}
    (h1 : (WithLp.ofLp x).1 = (WithLp.ofLp y).1)
    (h2 : (WithLp.ofLp x).2 = (WithLp.ofLp y).2) : x = y :=
  (WithLp.ext_iff 2).2 (Prod.ext h1 h2)

/-- Continuous linear equivalence between `VS n × RN N` and `ES n N`. -/
def toES (n N : ℕ) : (VS n × RN N) ≃L[ℝ] ES n N :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (VS n) (RN N)).symm

@[simp] lemma toES_apply (p : VS n × RN N) : toES n N p = WithLp.toLp 2 p := rfl

@[simp] lemma toES_symm_apply (x : ES n N) : (toES n N).symm x = WithLp.ofLp x := rfl

/-- Orthogonal projection of `E = V ⊕ ℝ^N` onto the noise summand `0 ⊕ ℝ^N`. -/
def projR (n N : ℕ) : ES n N →L[ℝ] ES n N :=
  (toES n N).toContinuousLinearMap ∘L
    ((0 : ES n N →L[ℝ] VS n).prod (WithLp.sndL 2 ℝ (VS n) (RN N)))

@[simp] lemma projR_apply (x : ES n N) :
    projR n N x = WithLp.toLp 2 ((0 : VS n), (WithLp.ofLp x).2) := rfl

lemma projR_isSymmetric (n N : ℕ) : (projR n N).toLinearMap.IsSymmetric := by
  intro x y
  simp only [ContinuousLinearMap.coe_coe, projR_apply, WithLp.prod_inner_apply,
    inner_zero_left, inner_zero_right, zero_add]

lemma projR_eq_self_iff {x : ES n N} : projR n N x = x ↔ (WithLp.ofLp x).1 = 0 := by
  constructor
  · intro h
    have h1 := congrArg (fun z => (WithLp.ofLp z).1) h
    simpa only [projR_apply, WithLp.ofLp_toLp] using h1.symm
  · intro h
    exact es_ext h.symm rfl

/-- The inclusion `K w = (w, 0)` of `V` into `E = V ⊕ ℝ^N`. -/
def Kmap (n N : ℕ) : VS n →L[ℝ] ES n N :=
  (toES n N).toContinuousLinearMap ∘L
    ((ContinuousLinearMap.id ℝ (VS n)).prod (0 : VS n →L[ℝ] RN N))

@[simp] lemma Kmap_apply (w : VS n) : Kmap n N w = WithLp.toLp 2 (w, (0 : RN N)) := rfl

/-- The adjoint of `K` projects `E = V ⊕ ℝ^N` onto `V`. -/
theorem adjoint_Kmap (x : ES n N) :
    ContinuousLinearMap.adjoint (Kmap n N) x = (WithLp.ofLp x).1 := by
  apply ext_inner_right ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left, Kmap_apply, WithLp.prod_inner_apply,
    WithLp.ofLp_toLp]
  dsimp only
  rw [inner_zero_right, add_zero]

/-- The slot-segment offset path `ū_μ = u_0 - (1 - e^{-μ}) P_i u_0`, scaling only slot `i`. -/
def ubar (Pi : VS n →L[ℝ] VS n) (u0 : VS n) (μ : ℝ) : VS n :=
  u0 - (1 - Real.exp (-μ)) • Pi u0

/-- The slot-`i` component of `ū_μ` scales by `e^{-μ}`. -/
theorem Pi_ubar {Pi : VS n →L[ℝ] VS n} (hPi : Pi ∘L Pi = Pi) (u0 : VS n) (μ : ℝ) :
    Pi (ubar Pi u0 μ) = Real.exp (-μ) • Pi u0 := by
  have hPi2 : Pi (Pi u0) = Pi u0 := by
    simpa using DFunLike.congr_fun hPi u0
  unfold ubar
  rw [map_sub, map_smul, hPi2, sub_smul, one_smul, sub_sub_cancel]

/-- The embedding `J w = (w, -ip w)` of `V` into `E = V ⊕ ℝ^N`. -/
def JofIp (ip : VS n →L[ℝ] RN N) : VS n →L[ℝ] ES n N :=
  (toES n N).toContinuousLinearMap ∘L
    ((ContinuousLinearMap.id ℝ (VS n)).prod (-ip))

@[simp] lemma JofIp_apply (ip : VS n →L[ℝ] RN N) (w : VS n) :
    JofIp ip w = WithLp.toLp 2 (w, -ip w) := rfl

/-- The parameter-dependent embedding `J_μ w = (w, -ip (ū_μ) w)`. -/
def Jμ (ip : VS n → VS n →L[ℝ] RN N) (Pi : VS n →L[ℝ] VS n) (u0 : VS n) (μ : ℝ) :
    VS n →L[ℝ] ES n N :=
  JofIp (ip (ubar Pi u0 μ))

/-- The adjoint of `J` satisfies `J^T (y, r) = y - ip^T r`. -/
theorem adjoint_JofIp (ip : VS n →L[ℝ] RN N) (x : ES n N) :
    ContinuousLinearMap.adjoint (JofIp ip) x =
      (WithLp.ofLp x).1 - ContinuousLinearMap.adjoint ip (WithLp.ofLp x).2 := by
  apply ext_inner_right ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left, JofIp_apply, WithLp.prod_inner_apply,
    WithLp.ofLp_toLp]
  dsimp only
  rw [inner_neg_right, ← ContinuousLinearMap.adjoint_inner_left, inner_sub_left, sub_eq_add_neg]

/-- Slot form of the adjoint relation: `K^T x = ip^T x_R + J^T x`. -/
theorem adjoint_Kmap_eq (ip : VS n →L[ℝ] RN N) (x : ES n N) :
    ContinuousLinearMap.adjoint (Kmap n N) x =
      ContinuousLinearMap.adjoint ip (WithLp.ofLp x).2 +
        ContinuousLinearMap.adjoint (JofIp ip) x := by
  rw [adjoint_Kmap, adjoint_JofIp]
  abel

end Basic

section ModuleAction

variable {n N : ℕ}

/-- Action of a noise vector `r ∈ ℝ^N` on `u ∈ V` via powers of `R_V`: `r ↦ ∑_k r_k R_V^k u`. -/
def moduleT (RV : VS n →ₗ[ℝ] VS n) (u : VS n) : RN N →L[ℝ] VS n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun r => ∑ k : Fin N, r k • (RV ^ k.val) u
      map_add' := fun r s => by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c r => by
        simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }

@[simp] lemma moduleT_apply (RV : VS n →ₗ[ℝ] VS n) (u : VS n) (r : RN N) :
    moduleT RV u r = ∑ k : Fin N, r k • (RV ^ k.val) u := rfl

/-- The module inner product `w ↦ (⟨w, R_V^k u⟩)_{k < N}` from `V` to `ℝ^N`. -/
def moduleIp (RV : VS n →ₗ[ℝ] VS n) (u : VS n) : VS n →L[ℝ] RN N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => WithLp.toLp 2 (fun k : Fin N => inner ℝ w ((RV ^ k.val) u))
      map_add' := fun w1 w2 => by
        ext k
        simp [inner_add_left]
      map_smul' := fun c w => by
        ext k
        simp [real_inner_smul_left] }

@[simp] lemma moduleIp_apply (RV : VS n →ₗ[ℝ] VS n) (u w : VS n) (k : Fin N) :
    moduleIp RV u w k = inner ℝ w ((RV ^ k.val) u) := rfl

/-- Adjoint identity between `moduleIp` and `moduleT`. -/
theorem moduleIp_inner (RV : VS n →ₗ[ℝ] VS n) (u w : VS n) (r : RN N) :
    inner ℝ (moduleIp RV u w) r = inner ℝ w (moduleT RV u r) := by
  rw [PiLp.inner_apply]
  simp only [moduleIp_apply, moduleT_apply, Real.inner_apply, inner_sum, real_inner_smul_right]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- `moduleT RV u` is the adjoint of `moduleIp RV u`. -/
theorem adjoint_moduleIp (RV : VS n →ₗ[ℝ] VS n) (u : VS n) :
    ContinuousLinearMap.adjoint (moduleIp (N := N) RV u) = moduleT (N := N) RV u := by
  apply ContinuousLinearMap.ext
  intro r
  apply ext_inner_right ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm, moduleIp_inner, real_inner_comm]

/-- The noise-only embedding `w ↦ (0, -ip w)` of `V` into `E = V ⊕ ℝ^N`. -/
def Jnoise (ip : VS n →L[ℝ] RN N) : VS n →L[ℝ] ES n N :=
  (toES n N).toContinuousLinearMap ∘L
    ((0 : VS n →L[ℝ] VS n).prod (-ip))

@[simp] lemma Jnoise_apply (ip : VS n →L[ℝ] RN N) (w : VS n) :
    Jnoise ip w = WithLp.toLp 2 ((0 : VS n), -ip w) := rfl

/-- Explicit affine-exponential decomposition of `J_μ` for `moduleIp` along the slot segment. -/
theorem Jμ_moduleIp_eq (N : ℕ) (RV : VS n →ₗ[ℝ] VS n) (Pi : VS n →L[ℝ] VS n) (u0 : VS n) :
    Jμ (moduleIp (N := N) RV) Pi u0 =
      fun μ => JofIp (moduleIp (N := N) RV (u0 - Pi u0)) +
        Real.exp (-μ) • Jnoise (moduleIp (N := N) RV (Pi u0)) := by
  funext μ
  apply ContinuousLinearMap.ext
  intro w
  apply es_ext
  · simp only [Jμ, JofIp_apply, Jnoise_apply, add_apply, smul_apply,
      WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_toLp, Prod.fst_add, Prod.smul_fst,
      smul_zero, add_zero]
  · ext k
    have hub : ubar Pi u0 μ = (u0 - Pi u0) + Real.exp (-μ) • Pi u0 := by
      unfold ubar
      rw [sub_smul, one_smul]
      abel
    simp only [Jμ, JofIp_apply, Jnoise_apply, add_apply, smul_apply,
      WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_toLp, Prod.snd_add, Prod.smul_snd,
      PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, moduleIp_apply, hub,
      map_add, map_smul, inner_add_right, real_inner_smul_right]
    ring

private lemma continuous_affine_exp {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E) :
    Continuous (fun μ : ℝ => A + Real.exp (-μ) • B) := by
  rw [Metric.continuous_iff]
  intro a ε hε
  have hexp : Continuous (fun μ : ℝ => Real.exp (-μ)) :=
    Real.continuous_exp.comp continuous_neg
  have hpos : 0 < ‖B‖ + 1 := by positivity
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 hexp a (ε / (‖B‖ + 1)) (div_pos hε hpos)
  refine ⟨δ, hδ, fun b hb => ?_⟩
  rw [dist_eq_norm]
  have hsub : (A + Real.exp (-b) • B) - (A + Real.exp (-a) • B) =
      (Real.exp (-b) - Real.exp (-a)) • B := by
    rw [sub_smul]
    abel
  rw [hsub, norm_smul, ← dist_eq_norm]
  have hlt : dist (Real.exp (-b)) (Real.exp (-a)) * (‖B‖ + 1) < ε :=
    (lt_div_iff₀ hpos).1 (h b hb)
  have hle : dist (Real.exp (-b)) (Real.exp (-a)) * ‖B‖ ≤
      dist (Real.exp (-b)) (Real.exp (-a)) * (‖B‖ + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) dist_nonneg
  linarith

/-- Continuity of `μ ↦ J_μ` for the module inner product along the slot segment. -/
theorem continuous_Jμ_moduleIp (N : ℕ) (RV : VS n →ₗ[ℝ] VS n) (Pi : VS n →L[ℝ] VS n) (u0 : VS n) :
    Continuous (Jμ (moduleIp (N := N) RV) Pi u0) := by
  rw [Jμ_moduleIp_eq]
  exact continuous_affine_exp
    (JofIp (moduleIp (N := N) RV (u0 - Pi u0)))
    (Jnoise (moduleIp (N := N) RV (Pi u0)))

end ModuleAction

section SlotAlgebra

variable {n N : ℕ}

/-- The slot projection `P` commutes with the noise projection `projR` when `R` respects the
orthogonal splitting `E = V ⊕ ℝ^N`. -/
theorem P_comm_projR {R P : ES n N →ₗ[ℝ] ES n N} {c : ℝ}
    (hR_split : Commute R (projR n N).toLinearMap)
    (hP : U11V2.IsOrthProj P (U11V2.slotSpace R c)) (w : ES n N) :
    P (projR n N w) = projR n N (P w) :=
  U11V2.proj_comm hP (projR n N).toLinearMap (fun y => projR n N y)
    (fun _ hx => U11V2.Gam_mem hR_split.symm hx)
    (fun _ hy => U11V2.Gam_mem hR_split.symm hy)
    (fun a _ _ => projR_isSymmetric n N a _) w

/-- Every element of the cyclic noise subspace `coordPart R e_coord` has zero `V`-component. -/
theorem coordPart_fst_eq_zero {R : ES n N →ₗ[ℝ] ES n N} {e_coord : ES n N}
    (hR_split : Commute R (projR n N).toLinearMap)
    (he_coord : (WithLp.ofLp e_coord).1 = 0)
    {z : ES n N} (hz : z ∈ U11V2.coordPart R e_coord) :
    (WithLp.ofLp z).1 = 0 := by
  have hmem : ∀ k : ℕ, (WithLp.ofLp ((⇑R)^[k] e_coord)).1 = 0 := by
    intro k
    induction k with
    | zero => exact he_coord
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h1 : projR n N ((⇑R)^[k] e_coord) = (⇑R)^[k] e_coord := projR_eq_self_iff.2 ih
      have h2 : R ((⇑R)^[k] e_coord) = projR n N (R ((⇑R)^[k] e_coord)) := by
        conv_lhs => rw [← h1]
        exact U11V2.comm_apply hR_split ((⇑R)^[k] e_coord)
      exact projR_eq_self_iff.1 h2.symm
  unfold U11V2.coordPart at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    exact hmem k
  | zero => rfl
  | add x y _ _ hx hy => rw [WithLp.ofLp_add, Prod.fst_add, hx, hy, add_zero]
  | smul a x _ hx => rw [WithLp.ofLp_smul, Prod.smul_fst, hx, smul_zero]

/-- The slot noise projection `E_i` maps every vector into the noise subspace `0 ⊕ ℝ^N`. -/
theorem Ei_fst_eq_zero {R P : ES n N →ₗ[ℝ] ES n N} {Ei : ES n N →L[ℝ] ES n N}
    {c : ℝ} {e_coord : ES n N}
    (hR_split : Commute R (projR n N).toLinearMap)
    (hP : U11V2.IsOrthProj P (U11V2.slotSpace R c))
    (he_coord : (WithLp.ofLp e_coord).1 = 0)
    (hEi : U11V2.IsOrthProj Ei.toLinearMap ((U11V2.coordPart R e_coord).map P))
    (w : ES n N) : (WithLp.ofLp (Ei w)).1 = 0 := by
  obtain ⟨z, hz, hPz⟩ := Submodule.mem_map.1 (hEi.1 w)
  have hPz' : P z = Ei w := hPz
  have hz0 : projR n N z = z := projR_eq_self_iff.2 (coordPart_fst_eq_zero hR_split he_coord hz)
  have h1 : projR n N (Ei w) = Ei w := by
    rw [← hPz', ← P_comm_projR hR_split hP z, hz0]
  exact projR_eq_self_iff.1 h1

/-- The slot noise projection `E_i` annihilates the `V`-summand `V ⊕ 0`. -/
theorem Ei_vanish_V {R P : ES n N →ₗ[ℝ] ES n N} {Ei : ES n N →L[ℝ] ES n N}
    {c : ℝ} {e_coord : ES n N}
    (hR_split : Commute R (projR n N).toLinearMap)
    (hP : U11V2.IsOrthProj P (U11V2.slotSpace R c))
    (he_coord : (WithLp.ofLp e_coord).1 = 0)
    (hEi : U11V2.IsOrthProj Ei.toLinearMap ((U11V2.coordPart R e_coord).map P))
    (v : VS n) : Ei (WithLp.toLp 2 (v, (0 : RN N))) = 0 := by
  apply ext_inner_right ℝ
  intro w
  rw [inner_zero_left]
  have hsym := hEi.2.2 (WithLp.toLp 2 (v, (0 : RN N))) w
  change inner ℝ (Ei (WithLp.toLp 2 (v, (0 : RN N)))) w =
    inner ℝ (WithLp.toLp 2 (v, (0 : RN N))) (Ei w) at hsym
  rw [hsym, WithLp.prod_inner_apply, WithLp.ofLp_toLp]
  dsimp only
  rw [Ei_fst_eq_zero hR_split hP he_coord hEi w, inner_zero_right, inner_zero_left, add_zero]

/-- Every noise vector in the slot component `S_j` is fixed by `E_i`. -/
theorem Ei_eq_self_of_mem_slotSpace {R P : ES n N →ₗ[ℝ] ES n N}
    {Ei : ES n N →L[ℝ] ES n N} {c : ℝ} {e_coord : ES n N}
    (hP : U11V2.IsOrthProj P (U11V2.slotSpace R c))
    (hnoise : ∀ r : RN N, WithLp.toLp 2 ((0 : VS n), r) ∈ U11V2.coordPart R e_coord)
    (hEi : U11V2.IsOrthProj Ei.toLinearMap ((U11V2.coordPart R e_coord).map P))
    {r : RN N} (hr : WithLp.toLp 2 ((0 : VS n), r) ∈ U11V2.slotSpace R c) :
    Ei (WithLp.toLp 2 ((0 : VS n), r)) = WithLp.toLp 2 ((0 : VS n), r) := by
  have h1 : P (WithLp.toLp 2 ((0 : VS n), r)) = WithLp.toLp 2 ((0 : VS n), r) := hP.2.1 _ hr
  have h2 : WithLp.toLp 2 ((0 : VS n), r) ∈ (U11V2.coordPart R e_coord).map P :=
    Submodule.mem_map.2 ⟨WithLp.toLp 2 ((0 : VS n), r), hnoise r, h1⟩
  exact hEi.2.1 _ h2

/-- Under commutation with `R` and the block compression identity `E_i Γ E_i = (1/2) t E_i`,
the noise component of `Γ (0, e)` equals `(1/2) t e`. -/
theorem snd_Gamma_e0 {R P : ES n N →ₗ[ℝ] ES n N} {Ei Γ : ES n N →L[ℝ] ES n N}
    {c t : ℝ} {e : RN N} {e_coord : ES n N}
    (hR_split : Commute R (projR n N).toLinearMap)
    (hc : Commute Γ.toLinearMap R)
    (hP : U11V2.IsOrthProj P (U11V2.slotSpace R c))
    (he_coord : (WithLp.ofLp e_coord).1 = 0)
    (hnoise : ∀ r : RN N, WithLp.toLp 2 ((0 : VS n), r) ∈ U11V2.coordPart R e_coord)
    (hEi : U11V2.IsOrthProj Ei.toLinearMap ((U11V2.coordPart R e_coord).map P))
    (hEi_e : Ei (WithLp.toLp 2 ((0 : VS n), e)) = WithLp.toLp 2 ((0 : VS n), e))
    (hEG : Ei ∘L Γ ∘L Ei = ((1 / 2 : ℝ) * t) • Ei) :
    (WithLp.ofLp (Γ (WithLp.toLp 2 ((0 : VS n), e)))).2 = ((1 / 2 : ℝ) * t) • e := by
  set e0 : ES n N := WithLp.toLp 2 ((0 : VS n), e)
  have he0_mem : e0 ∈ U11V2.slotSpace R c := by
    have hm : Ei e0 ∈ (U11V2.coordPart R e_coord).map P := hEi.1 e0
    rw [hEi_e] at hm
    obtain ⟨z, _, hPz⟩ := Submodule.mem_map.1 hm
    rw [← hPz]
    exact hP.1 z
  have hΓe0_mem : Γ e0 ∈ U11V2.slotSpace R c := U11V2.Gam_mem hc he0_mem
  have hproj_mem :
      WithLp.toLp 2 ((0 : VS n), (WithLp.ofLp (Γ e0)).2) ∈ U11V2.slotSpace R c :=
    U11V2.Gam_mem hR_split.symm hΓe0_mem
  have hEi_proj : Ei (projR n N (Γ e0)) = projR n N (Γ e0) :=
    Ei_eq_self_of_mem_slotSpace hP hnoise hEi hproj_mem
  have hsplit : Γ e0 = WithLp.toLp 2 ((WithLp.ofLp (Γ e0)).1, (0 : RN N)) + projR n N (Γ e0) := by
    apply es_ext
    · simp only [WithLp.ofLp_add, Prod.fst_add, projR_apply, add_zero]
    · simp only [WithLp.ofLp_add, Prod.snd_add, projR_apply, zero_add]
  have hEi_Γe0_lhs : Ei (Γ e0) = projR n N (Γ e0) := by
    conv_lhs => rw [hsplit]
    rw [map_add, Ei_vanish_V hR_split hP he_coord hEi, zero_add, hEi_proj]
  have hEi_Γe0_rhs : Ei (Γ e0) = ((1 / 2 : ℝ) * t) • e0 := by
    have h1 := DFunLike.congr_fun hEG e0
    simp only [ContinuousLinearMap.comp_apply, smul_apply, hEi_e] at h1
    exact h1
  have hEq : projR n N (Γ e0) = ((1 / 2 : ℝ) * t) • e0 := hEi_Γe0_lhs.symm.trans hEi_Γe0_rhs
  have h2 := congrArg (fun z => (WithLp.ofLp z).2) hEq
  simpa only [projR_apply, WithLp.ofLp_smul, Prod.smul_snd, e0, WithLp.ofLp_toLp] using h2

/-- Continuous-linear-map form of the slot block compression identity from Lemma 3(b). -/
theorem EGE_of_lemma3b (hN : 2 ≤ N) {R P : ES n N →ₗ[ℝ] ES n N}
    {Ei Γ : ES n N →L[ℝ] ES n N} (e_coord : ES n N)
    (hRN : R ^ N = -1) (hR : ∀ a b, inner ℝ (R a) (R b) = inner ℝ a b)
    (hsa : IsSelfAdjoint Γ) (hc : Commute Γ.toLinearMap R)
    {j : ℕ} (hj : 2 * j + 1 < N)
    (hP : U11V2.IsOrthProj P (U11V2.slotSpace R (Real.cos (U11V2.theta N j))))
    (hEi : U11V2.IsOrthProj Ei.toLinearMap ((U11V2.coordPart R e_coord).map P)) :
    Ei ∘L Γ ∘L Ei = ((1 / 2 : ℝ) * trE (Ei ∘L Γ)) • Ei := by
  have hΓsym : Γ.toLinearMap.IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hsa
  have h4 := (U11V2.lemma3b hN e_coord hRN hR hΓsym hc hj hP hEi).2.2.2
  have htr : LinearMap.trace ℝ (ES n N) (Ei.toLinearMap * Γ.toLinearMap) = trE (Ei ∘L Γ) := rfl
  rw [htr] at h4
  apply ContinuousLinearMap.ext
  intro x
  exact LinearMap.congr_fun h4 x

end SlotAlgebra

end U11M6
