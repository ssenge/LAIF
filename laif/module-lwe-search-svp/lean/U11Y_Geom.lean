import U11G_Model
import U11H2_Main
import U11Y_Rot

/-!
# Geometry of a slot segment

The slot plane is the span of an orthonormal pair `a, b` of `R^N`, embedded in `E = V ⊕ R^N` as
`(0, a), (0, b)`; `E_i` is the orthogonal projection onto it. The offset map
`ip0 p = ⟨p, ū₀⟩` goes from `V` to `R^N`; `J_μ p = (p, -(1 - (1 - e^{-μ}) E') ip0 p)` and
`K p = (p, -(1 - E') ip0 p)`, where `E'` is the plane projection of `R^N`. The identity for
`K^T Γ (0, e)` follows from `E_i Γ E_i = (1/2) t E_i` and `E_i (0,e) = (0,e)`.
-/

noncomputable section

open Real MeasureTheory Set

namespace U11Y
open U11G

/-- The vector `(x, y)` of `E = V ⊕ R^N`. -/
abbrev vec {n N : ℕ} (x : VS n) (y : RN N) : ES n N := WithLp.toLp 2 (x, y)

theorem inner_mk {n N : ℕ} (x x' : VS n) (y y' : RN N) :
    inner ℝ (vec x y : ES n N) (vec x' y') = inner ℝ x x' + inner ℝ y y' := by
  simp [vec, WithLp.prod_inner_apply]

theorem cont_sub_exp {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (K L : V →L[ℝ] W) :
    Continuous fun μ : ℝ => K - Real.exp (-μ) • L := by
  have h : Continuous fun μ : ℝ => Real.exp (-μ) := by fun_prop
  exact continuous_const.sub (h.smul continuous_const)

/-- Concrete geometric data of a slot: orthonormal plane basis `a, b` of `R^N`, the angle data
`c = cos θ`, `s = sin θ`, the slot subspace `Vi` of `V`, the offset `u0`, the offset map `ip0`,
with `ip0^T e = P_i u0` for the plane vector `e = (2/N)^{1/2} a`. -/
structure Geom (n N : ℕ) where
  a : RN N
  b : RN N
  ha : ‖a‖ = 1
  hb : ‖b‖ = 1
  hab : inner ℝ a b = 0
  hN : 0 < N
  Vi : Submodule ℝ (VS n)
  u0 : VS n
  ip0 : VS n →L[ℝ] RN N
  hT : ContinuousLinearMap.adjoint ip0 (Real.sqrt (2 / N) • a) = Vi.starProjection u0

namespace Geom
variable {n N : ℕ} (G : Geom n N)

/-- The plane vector `e`. -/
def e : RN N := Real.sqrt (2 / N) • G.a

/-- The plane projection of `R^N`. -/
def Epl : RN N →L[ℝ] RN N := proj2 G.a G.b

/-- The slot projection `E_i` of `E`. -/
def Ei : ES n N →L[ℝ] ES n N := proj2 (vec 0 G.a) (vec 0 G.b)

/-- `K p = (p, -(1 - E') ip0 p)`. -/
def K : VS n →L[ℝ] ES n N := U11H2.slotJ ((1 - G.Epl) ∘L G.ip0)

/-- `L0 p = (0, E' ip0 p)`. -/
def L0 : VS n →L[ℝ] ES n N :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (VS n) (RN N)).symm.toContinuousLinearMap ∘L
    (0 : VS n →L[ℝ] VS n).prod (G.Epl ∘L G.ip0)

/-- `J_μ = K - e^{-μ} L0`, which is `p ↦ (p, -(1 - (1 - e^{-μ}) E') ip0 p)`. -/
def J (μ : ℝ) : VS n →L[ℝ] ES n N := G.K - Real.exp (-μ) • G.L0

theorem J_cont : Continuous G.J := by
  exact cont_sub_exp G.K G.L0

theorem K_apply (p : VS n) : G.K p = vec p (-((1 - G.Epl) (G.ip0 p))) := by
  simp [K, U11H2.slotJ, vec]

theorem L0_apply (p : VS n) : G.L0 p = vec 0 (G.Epl (G.ip0 p)) := by
  simp [L0, vec]

theorem J_apply (μ : ℝ) (p : VS n) :
    G.J μ p = vec p (-((1 - G.Epl) (G.ip0 p)) - Real.exp (-μ) • G.Epl (G.ip0 p)) := by
  simp only [J, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, K_apply, L0_apply]
  simp only [vec]
  rw [← WithLp.toLp_smul, ← WithLp.toLp_sub]
  congr 1
  ext <;> simp


theorem norm_vec0 (y : RN N) : ‖(vec 0 y : ES n N)‖ = ‖y‖ := by
  simp [vec, WithLp.prod_norm_eq_of_L2]

theorem inner_vec0 (y y' : RN N) : inner ℝ (vec (0 : VS n) y : ES n N) (vec 0 y') = inner ℝ y y' := by
  simpa using inner_mk (0 : VS n) 0 y y'

theorem inner_vec_left (x : VS n) (y : RN N) (w : ES n N) :
    inner ℝ (vec x y : ES n N) w = inner ℝ x (WithLp.ofLp w).1 + inner ℝ y (WithLp.ofLp w).2 := by
  simp [vec, WithLp.prod_inner_apply]

theorem Ei_sa : IsSelfAdjoint G.Ei := proj2_sa _ _

theorem Ei_idem : G.Ei ∘L G.Ei = G.Ei :=
  proj2_idem (by rw [norm_vec0]; exact G.ha) (by rw [norm_vec0]; exact G.hb)
    (by rw [inner_vec0]; exact G.hab)

theorem Ei_tr : trE G.Ei = 2 := by
  have h := trace_proj2_comp (a := (vec 0 G.a : ES n N)) (b := vec 0 G.b)
    (by rw [norm_vec0]; exact G.ha) (by rw [norm_vec0]; exact G.hb)
    (by rw [inner_vec0]; exact G.hab) (ContinuousLinearMap.id ℝ _)
  unfold trE Ei
  simp only [ContinuousLinearMap.coe_id'] at h
  simp [G.ha, G.hb] at h
  rw [h]; norm_num

/-- The slot projection `P_i` of `V`. -/
def Pi : VS n →L[ℝ] VS n := G.Vi.starProjection

theorem Pi_sa : IsSelfAdjoint G.Pi := isSelfAdjoint_starProjection _

theorem Pi_idem : G.Pi ∘L G.Pi = G.Pi := by
  have := G.Vi.isIdempotentElem_starProjection
  exact this.eq

theorem e_norm : Real.sqrt ((N : ℝ) / 2) * ‖G.e‖ = 1 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast G.hN
  unfold e
  rw [norm_smul, G.ha, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_one,
    ← Real.sqrt_mul (by positivity)]
  rw [show (N : ℝ) / 2 * (2 / N) = 1 by field_simp]
  simp

theorem Ei_e : G.Ei (vec 0 G.e) = vec 0 G.e := by
  have haa : inner ℝ G.a G.a = 1 := by rw [real_inner_self_eq_norm_sq, G.ha]; norm_num
  have hba : inner ℝ G.b G.a = 0 := by rw [real_inner_comm]; exact G.hab
  have h0 : (vec 0 G.e : ES n N) = Real.sqrt (2 / N) • vec 0 G.a := by
    simp only [e, vec]
    rw [← WithLp.toLp_smul]; congr 1; ext <;> simp
  rw [h0, map_smul]
  unfold Ei
  rw [proj2_apply, inner_vec0, inner_vec0, haa, hba]
  simp

theorem Pi_u0 : G.ip0.adjoint G.e = G.Pi G.u0 := G.hT

theorem Ei_apply (w : ES n N) : G.Ei w = vec 0 (G.Epl (WithLp.ofLp w).2) := by
  unfold Ei Epl
  rw [proj2_apply, proj2_apply, inner_vec_left, inner_vec_left]
  simp only [vec]
  rw [← WithLp.toLp_smul, ← WithLp.toLp_smul, ← WithLp.toLp_add]
  congr 1
  ext <;> simp

theorem Epl_sa_inner (x y : RN N) : inner ℝ (G.Epl x) y = inner ℝ x (G.Epl y) :=
  proj2_symm _ _ _ _

/-- `K^T Γ (0, e) = (1/2) t e^{-μ} P_i ū₀ + J_μ^T Γ (0, e)` from `E_i Γ E_i = (1/2) t E_i`. -/
theorem KG_of_EGE {Γ : ES n N →L[ℝ] ES n N} {t : ℝ} (μ : ℝ)
    (hE : G.Ei ∘L Γ ∘L G.Ei = ((1 / 2 : ℝ) * t) • G.Ei) :
    ContinuousLinearMap.adjoint G.K (Γ (vec 0 G.e)) =
      ((1 / 2 : ℝ) * t * Real.exp (-μ)) • G.Pi G.u0 +
        ContinuousLinearMap.adjoint (G.J μ) (Γ (vec 0 G.e)) := by
  set w := Γ (vec 0 G.e) with hw
  have h1 : G.Ei w = ((1 / 2 : ℝ) * t) • vec 0 G.e := by
    have := congrArg (fun T => T (vec 0 G.e)) hE
    simp only [ContinuousLinearMap.comp_apply, Ei_e, ContinuousLinearMap.smul_apply] at this
    rw [this]
  rw [Ei_apply] at h1
  have h2 : G.Epl (WithLp.ofLp w).2 = ((1 / 2 : ℝ) * t) • G.e := by
    have := congrArg (fun v : ES n N => (WithLp.ofLp v).2) h1
    simpa [vec] using this
  refine ext_inner_left ℝ (fun p => ?_)
  rw [ContinuousLinearMap.adjoint_inner_right, inner_add_right, inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right]
  have hKJ : G.K p = G.J μ p + vec 0 (Real.exp (-μ) • G.Epl (G.ip0 p)) := by
    rw [K_apply, J_apply]
    simp only [vec]
    rw [← WithLp.toLp_smul, ← WithLp.toLp_add]
    congr 1
    ext <;> simp
  rw [hKJ, inner_add_left, inner_vec_left 0 (Real.exp (-μ) • G.Epl (G.ip0 p)) w]
  have h3 : inner ℝ (0 : VS n) (WithLp.ofLp w).1 = 0 := inner_zero_left _
  rw [h3, zero_add, inner_smul_left, RCLike.conj_to_real, Epl_sa_inner, h2, inner_smul_right,
    ← G.Pi_u0, ContinuousLinearMap.adjoint_inner_right]
  simp only [Real.exp_neg]
  ring

end Geom

/-- The rotation `R = x ⊕ x` of the module structure restricted to the slot plane: an isometry of
`E` that rotates the plane `span {(0,a), (0,b)}` by an angle with nonzero sine. -/
structure RotData {n N : ℕ} (G : Geom n N) where
  R : ES n N →L[ℝ] ES n N
  c : ℝ
  s : ℝ
  hs : s ≠ 0
  hcs : c ^ 2 + s ^ 2 = 1
  hRa : R (vec 0 G.a) = c • vec 0 G.a + s • vec 0 G.b
  hRb : R (vec 0 G.b) = (-s) • vec 0 G.a + c • vec 0 G.b
  hRR : ContinuousLinearMap.adjoint R ∘L R = 1

namespace Geom
variable {n N : ℕ} (G : Geom n N)

/-- `E_i Γ E_i = (1/2) tr(E_i Γ) E_i` for a self-adjoint `Γ` commuting with the rotation. -/
theorem EGE_of_comm (rd : RotData G) {Γ : ES n N →L[ℝ] ES n N} (hsa : IsSelfAdjoint Γ)
    (hcomm : Γ ∘L rd.R = rd.R ∘L Γ) :
    G.Ei ∘L Γ ∘L G.Ei = ((1 / 2 : ℝ) * trE (G.Ei ∘L Γ)) • G.Ei :=
  compress_scalar (by rw [norm_vec0]; exact G.ha) (by rw [norm_vec0]; exact G.hb)
    (by rw [inner_vec0]; exact G.hab) rd.hs rd.hcs rd.hRa rd.hRb rd.hRR hsa hcomm

/-- The slot model assembled from the geometry, a family `Γ_μ` of self-adjoint maps commuting with
the rotation and continuous in `μ`, and a function `ln F` with derivative `tr(E_i Γ_μ)`. -/
def toModel (rd : RotData G) (Γ : ℝ → ES n N →L[ℝ] ES n N)
    (Γ_sa : ∀ μ, IsSelfAdjoint (Γ μ)) (Γ_cont : ContinuousOn Γ (Icc 0 (hh N)))
    (hcomm : ∀ μ ∈ Icc 0 (hh N), Γ μ ∘L rd.R = rd.R ∘L Γ μ)
    (lnF lnF0 : ℝ → ℝ) (spanX : Submodule ℝ (VS n)) (Smooth : Prop)
    (lnF_deriv : ∀ μ ∈ Icc 0 (hh N),
      HasDerivWithinAt lnF (trE (G.Ei ∘L Γ μ)) (Icc 0 (hh N)) μ) : SlotModel n N where
  Ei := G.Ei
  Pi := G.Pi
  e := G.e
  u0 := G.u0
  K := G.K
  J := G.J
  Γ := Γ
  t := fun μ => trE (G.Ei ∘L Γ μ)
  lnF := lnF
  lnF0 := lnF0
  spanX := spanX
  Smooth := Smooth
  Ei_sa := G.Ei_sa
  Ei_idem := G.Ei_idem
  Ei_tr := G.Ei_tr
  Pi_sa := G.Pi_sa
  Pi_idem := G.Pi_idem
  Ei_e := G.Ei_e
  e_norm := G.e_norm
  Γ_sa := Γ_sa
  Γ_cont := Γ_cont
  J_cont := G.J_cont.continuousOn
  t_def := fun _ => rfl
  EGE := fun μ hμ => G.EGE_of_comm rd (Γ_sa μ) (hcomm μ hμ)
  KG := fun μ hμ => G.KG_of_EGE μ (G.EGE_of_comm rd (Γ_sa μ) (hcomm μ hμ))
  lnF_deriv := lnF_deriv

end Geom
end U11Y
