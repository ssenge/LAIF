import Mathlib
import U11M6a_Exp
import U11M6f_Gauss

/-!
# Block structure of the rotation on the sample space

The rotation `R` of the experiment maps the lattice points of `V` to lattice points. Together with
`R` being an isometry this makes `R` a block diagonal map on `V ⊕ R^N`, preserving `V` and `R^N`.
Further, the projection `E_i` commutes with `R`.
-/

noncomputable section

open Real MeasureTheory Set U11G U11H3
open scoped RealInnerProductSpace

namespace U11M6

variable {n N : ℕ}

theorem toES_add (x y : VS n × RN N) : toES n N (x + y) = toES n N x + toES n N y := rfl

theorem toES_smul (c : ℝ) (x : VS n × RN N) : toES n N (c • x) = c • toES n N x := rfl

theorem ofES_toES (x : VS n × RN N) : ofES n N (toES n N x) = x := rfl

theorem toES_ofES (x : ES n N) : toES n N (ofES n N x) = x := rfl

theorem ofES_add (x y : ES n N) : ofES n N (x + y) = ofES n N x + ofES n N y := rfl

theorem ofES_smul (c : ℝ) (x : ES n N) : ofES n N (c • x) = c • ofES n N x := rfl

theorem ofES_zero : ofES n N (0 : ES n N) = 0 := rfl

theorem toES_zero : toES n N (0 : VS n × RN N) = 0 := rfl

theorem inner_ES (x y : ES n N) :
    ⟪x, y⟫ = ⟪(ofES n N x).1, (ofES n N y).1⟫ + ⟪(ofES n N x).2, (ofES n N y).2⟫ := by
  simp [ofES, WithLp.prod_inner_apply]

namespace Exp

variable (E : Exp n N)

theorem R_norm (x : ES n N) : ‖E.R x‖ = ‖x‖ := by
  have h := E.hR x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  have := sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.1 h
  exact this

theorem R_injective : Function.Injective E.R := by
  intro x y h
  have : ‖E.R (x - y)‖ = ‖x - y‖ := E.R_norm _
  rw [map_sub, h, sub_self, norm_zero] at this
  exact sub_eq_zero.1 (norm_eq_zero.1 this.symm)

/-- `R` is surjective since `R * (-R^(N-1)) = 1`. -/
theorem R_surjective (hN : 1 ≤ N) : Function.Surjective E.R := by
  intro y
  refine ⟨-(E.R ^ (N - 1)) y, ?_⟩
  have h : E.R ^ N = -1 := E.hRN
  have h2 : E.R * (E.R ^ (N - 1)) = E.R ^ N := by
    rw [← pow_succ' E.R (N - 1), Nat.sub_add_cancel hN]
  have h3 := congrArg (fun T : ES n N →ₗ[ℝ] ES n N => T y) h2
  simp only [Module.End.mul_apply] at h3
  rw [map_neg, h] at *
  simp only [h, LinearMap.neg_apply, Module.End.one_apply] at h3
  rw [h3]; simp

theorem span_b : Submodule.span ℝ (Set.range E.b) = ⊤ :=
  E.hb.span_eq_top_of_card_eq_finrank' (by simp)

theorem b_eq_latPt (i : Fin n) : E.b i = latPt E.b (Pi.single i 1) := by
  simp [latPt, Pi.single_apply]

/-- `R` maps `V ⊕ 0` into `V ⊕ 0`. -/
theorem R_V_snd (v : VS n) : (ofES n N (E.R (toES n N (v, 0)))).2 = 0 := by
  have hv : v ∈ Submodule.span ℝ (Set.range E.b) := by rw [E.span_b]; trivial
  obtain ⟨ρ, hρ⟩ := E.hRY
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [E.b_eq_latPt i, hρ]
    rfl
  | zero => 
    have : toES n N ((0 : VS n), (0 : RN N)) = 0 := rfl
    rw [this, map_zero]; rfl
  | add x y _ _ hx hy =>
    have : toES n N (x + y, (0 : RN N)) = toES n N (x, 0) + toES n N (y, 0) := by
      rw [← toES_add]; simp
    rw [this, map_add, ofES_add]
    simp [hx, hy]
  | smul c x _ hx =>
    have : toES n N (c • x, (0 : RN N)) = c • toES n N (x, 0) := by
      rw [← toES_smul]; simp
    rw [this, map_smul, ofES_smul]
    simp [hx]

theorem toES_split (v : VS n) (r : RN N) :
    toES n N (v, r) = toES n N (v, 0) + toES n N (0, r) := by
  rw [← toES_add]; simp

/-- The `V`-block of `R`. -/
def Alin : VS n →ₗ[ℝ] VS n where
  toFun v := (ofES n N (E.R (toES n N (v, 0)))).1
  map_add' x y := by
    have : toES n N (x + y, (0 : RN N)) = toES n N (x, 0) + toES n N (y, 0) := by
      rw [← toES_add]; simp
    rw [this, map_add, ofES_add]; rfl
  map_smul' c x := by
    have : toES n N (c • x, (0 : RN N)) = c • toES n N (x, 0) := by
      rw [← toES_smul]; simp
    rw [this, map_smul, ofES_smul]; rfl

/-- The `R^N`-block of `R`. -/
def Blin : RN N →ₗ[ℝ] RN N where
  toFun r := (ofES n N (E.R (toES n N (0, r)))).2
  map_add' x y := by
    have : toES n N ((0 : VS n), x + y) = toES n N (0, x) + toES n N (0, y) := by
      rw [← toES_add]; simp
    rw [this, map_add, ofES_add]; rfl
  map_smul' c x := by
    have : toES n N ((0 : VS n), c • x) = c • toES n N (0, x) := by
      rw [← toES_smul]; simp
    rw [this, map_smul, ofES_smul]; rfl

theorem norm_ES_sq (x : ES n N) : ‖x‖ ^ 2 = ‖(ofES n N x).1‖ ^ 2 + ‖(ofES n N x).2‖ ^ 2 := by
  rw [ofES, WithLp.prod_norm_sq_eq_of_L2]
  rfl

theorem R_V (v : VS n) : ofES n N (E.R (toES n N (v, 0))) = (E.Alin v, 0) :=
  Prod.ext rfl (by simpa using E.R_V_snd v)

theorem Alin_norm (v : VS n) : ‖E.Alin v‖ = ‖v‖ := by
  have h := E.R_norm (toES n N (v, 0))
  have h2 := norm_ES_sq (E.R (toES n N (v, 0)))
  have h3 := norm_ES_sq (toES n N (v, 0))
  rw [E.R_V] at h2
  rw [h] at h2
  rw [h3] at h2
  simp only [ofES_toES, norm_zero] at h2
  simp at h2
  exact h2.symm

theorem Alin_surj : Function.Surjective E.Alin := by
  rw [← LinearMap.injective_iff_surjective]
  intro x y h
  have : ‖E.Alin (x - y)‖ = ‖x - y‖ := E.Alin_norm _
  rw [map_sub, h, sub_self, norm_zero] at this
  exact sub_eq_zero.1 (norm_eq_zero.1 this.symm)

theorem R_N_fst (r : RN N) : (ofES n N (E.R (toES n N (0, r)))).1 = 0 := by
  set z := (ofES n N (E.R (toES n N (0, r)))).1 with hz
  obtain ⟨v, hv⟩ := E.Alin_surj z
  have h1 := E.hR (toES n N (0, r)) (toES n N (v, 0))
  rw [inner_ES, inner_ES, E.R_V] at h1
  simp only [ofES_toES] at h1
  rw [← hz, hv] at h1
  simpa [ofES, toES] using h1

theorem R_block (v : VS n) (r : RN N) :
    ofES n N (E.R (toES n N (v, r))) = (E.Alin v, E.Blin r) := by
  rw [toES_split, map_add, ofES_add, E.R_V]
  ext
  · simp [E.R_N_fst]
  · simp [Blin]

theorem Blin_norm (r : RN N) : ‖E.Blin r‖ = ‖r‖ := by
  have h := E.R_norm (toES n N (0, r))
  have h2 := norm_ES_sq (E.R (toES n N (0, r)))
  have h3 := norm_ES_sq (toES n N ((0 : VS n), r))
  have h4 := E.R_block 0 r
  rw [h4] at h2
  rw [h] at h2
  rw [h3] at h2
  simp only [ofES_toES, norm_zero, map_zero] at h2
  simp at h2
  exact h2.symm

/-- The `R^N`-block as a linear isometry. -/
def BIso : RN N →ₗᵢ[ℝ] RN N where
  toLinearMap := E.Blin
  norm_map' := E.Blin_norm

theorem Alin_cont : Continuous E.Alin := LinearMap.continuous_of_finiteDimensional _

theorem Blin_cont : Continuous E.Blin := LinearMap.continuous_of_finiteDimensional _

theorem Alin_latPt (z : Fin n → ℤ) :
    ∃ ρ : (Fin n → ℤ) ≃ (Fin n → ℤ), E.Alin (latPt E.b z) = latPt E.b (ρ z) := by
  obtain ⟨ρ, hρ⟩ := E.hRY
  refine ⟨ρ, ?_⟩
  have h := E.R_V (latPt E.b z)
  rw [hρ z] at h
  have := congrArg Prod.fst h
  simpa [ofES, toES] using this.symm

theorem map_νY : (νY E.b).map E.Alin = νY E.b := by
  obtain ⟨ρ, hρ⟩ := E.hRY
  have hA : ∀ z, E.Alin (latPt E.b z) = latPt E.b (ρ z) := fun z => by
    have h := E.R_V (latPt E.b z)
    rw [hρ z] at h
    have := congrArg Prod.fst h
    simpa [ofES, toES] using this.symm
  unfold νY
  rw [Measure.map_sum E.Alin_cont.measurable.aemeasurable]
  simp_rw [Measure.map_dirac' E.Alin_cont.measurable, hA]
  ext s hs
  rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs]
  exact Equiv.tsum_eq ρ (fun z => Measure.dirac (latPt E.b z) s)

theorem map_vol : (volume : Measure (RN N)).map E.Blin = volume := by
  have h := (E.BIso.toLinearIsometryEquiv rfl).measurePreserving
  exact h.map_eq

theorem map_ν1 : (ν1 E.b N).map (Prod.map E.Alin E.Blin) = ν1 E.b N := by
  unfold ν1
  rw [← Measure.map_prod_map _ _ E.Alin_cont.measurable E.Blin_cont.measurable,
    E.map_νY, E.map_vol]

theorem rot_eq (y : Fin E.m → VS n × RN N) :
    (fun i => ofES n N (E.R (toES n N (y i)))) = fun i => Prod.map E.Alin E.Blin (y i) := by
  funext i
  exact E.R_block (y i).1 (y i).2

/-- The rotation permutes the sample measure. -/
theorem gmeas_rot :
    (νm E.b N E.m).map (fun y i => ofES n N (E.R (toES n N (y i)))) = νm E.b N E.m := by
  have hsf : SigmaFinite (ν1 E.b N) := Gc.sigmaFinite_ν1 E.hb
  have hmeas : Measurable (Prod.map E.Alin E.Blin) :=
    (E.Alin_cont.prodMap E.Blin_cont).measurable
  have : (fun y : Fin E.m → VS n × RN N => fun i => ofES n N (E.R (toES n N (y i)))) =
      fun y i => Prod.map E.Alin E.Blin (y i) := by
    funext y; exact E.rot_eq y
  rw [this]
  unfold νm
  have hs2 : ∀ i : Fin E.m, SigmaFinite ((ν1 E.b N).map (Prod.map E.Alin E.Blin)) := by
    intro i; rw [E.map_ν1]; exact hsf
  rw [Measure.pi_map_pi (hμ := hs2) (fun _ => hmeas.aemeasurable)]
  simp_rw [E.map_ν1]

theorem R_inv (hN : 1 ≤ N) (y : ES n N) : E.R (-((E.R ^ (N - 1)) y)) = y := by
  obtain ⟨x, hx⟩ := E.R_surjective hN y
  have h := E.hRN
  have h2 : E.R * (E.R ^ (N - 1)) = E.R ^ N := by
    rw [← pow_succ' E.R (N - 1), Nat.sub_add_cancel hN]
  have h3 := congrArg (fun T : ES n N →ₗ[ℝ] ES n N => T y) h2
  simp only [Module.End.mul_apply, h, LinearMap.neg_apply, Module.End.one_apply] at h3
  rw [map_neg, h3]; simp

theorem coordPart_R {c : ES n N}
    (hc : c ∈ U11V2.coordPart E.R (toES n N (0, E.e))) :
    E.R c ∈ U11V2.coordPart E.R (toES n N (0, E.e)) := by
  unfold U11V2.coordPart at *
  induction hc using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    apply Submodule.subset_span
    exact ⟨k + 1, by show (⇑E.R)^[k + 1] _ = E.R ((⇑E.R)^[k] _); rw [Function.iterate_succ_apply']⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

theorem S_R {x : ES n N}
    (hx : x ∈ (U11V2.coordPart E.R (toES n N (0, E.e))).map E.P) :
    E.R x ∈ (U11V2.coordPart E.R (toES n N (0, E.e))).map E.P := by
  obtain ⟨c, hc, rfl⟩ := hx
  refine ⟨E.R c, E.coordPart_R hc, ?_⟩
  exact U11V2.P_comm_R E.hR E.hP c

theorem S_Rpow (k : ℕ) {x : ES n N}
    (hx : x ∈ (U11V2.coordPart E.R (toES n N (0, E.e))).map E.P) :
    (E.R ^ k) x ∈ (U11V2.coordPart E.R (toES n N (0, E.e))).map E.P := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact E.S_R ih

/-- The projection `E_i` commutes with `R`. -/
theorem Ei_comm_R (hN : 1 ≤ N) (x : ES n N) : E.Ei (E.R x) = E.R (E.Ei x) := by
  have := U11V2.proj_comm E.hEi E.R (fun y => -((E.R ^ (N - 1)) y))
    (fun _ hx => E.S_R hx) (fun _ hy => Submodule.neg_mem _ (E.S_Rpow _ hy))
    (fun a y _ => by
      rw [← E.hR a (-((E.R ^ (N - 1)) y)), E.R_inv hN y]) x
  exact this

theorem Mμ_comm_R (hN : 1 ≤ N) (a : ℝ) (x : ES n N) :
    Mμ E.Ei a (E.R x) = E.R (Mμ E.Ei a x) := by
  rw [Mμ_apply, Mμ_apply, E.Ei_comm_R hN, map_add, map_smul]

theorem norm_Mμ_R (hN : 1 ≤ N) (a : ℝ) (x : ES n N) :
    ‖Mμ E.Ei a (E.R x)‖ = ‖Mμ E.Ei a x‖ := by
  rw [E.Mμ_comm_R hN, E.R_norm]

include E in
theorem N_pos : 1 ≤ N := by have := E.hj; omega

/-- The weight is invariant under the rotation. -/
theorem wt_rot (μ : ℝ) (y : Fin E.m → VS n × RN N) :
    wt E.Ei μ (fun i => ofES n N (E.R (toES n N (y i)))) = wt E.Ei μ y := by
  unfold wt
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toES_ofES, E.norm_Mμ_R (N_pos E)]

end Exp

end U11M6
