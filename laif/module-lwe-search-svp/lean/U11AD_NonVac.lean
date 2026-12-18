import Mathlib
import U11AD_Slot
import U11AD_Dec
import U11AD_Lattice
import U11AD_Gamma
import U11AD_Prop209

/-!
# Non-vacuity of the adapters

Concrete instances in which the hypotheses hold, and cases in which the conclusion fails once a
hypothesis is dropped.
-/

open scoped ENNReal
open Real

namespace U11AD

/-! ### Decodability -/

/-- A decodable segment: `θ₀ = 1`, `Θ = 1`, `A = 1/2`, `u = 1`. -/
theorem dec_instance : U11D.Dec (1 : ℝ) 1 (1 / 2 : ℝ) 1 := by
  unfold U11D.Dec
  norm_num

/-- Decodability fails when `Θ` is below `0.4 θ₀`. -/
theorem dec_fails_small_theta : ¬ U11D.Dec (1 : ℝ) 0 (1 / 2 : ℝ) 1 := by
  unfold U11D.Dec
  norm_num

/-- Decodability fails when the offset is far from `(2/Θ) A`. -/
theorem dec_fails_offset : ¬ U11D.Dec (1 : ℝ) 1 (0 : ℝ) 1 := by
  unfold U11D.Dec
  norm_num

/-! ### Slot spaces -/

/-- A map `ES 1 0 → R^1` with Frobenius norm `1`. -/
noncomputable def W1 : U11G.ES 1 0 →L[ℝ] U11G.VS 1 :=
  ofEsp (ContinuousLinearMap.id ℝ (U11F.Esp 1 0))

theorem frob_W1 : U11G.frob W1 = 1 := by
  unfold W1
  rw [frob_ofEsp]
  have h : U11F.frob (ContinuousLinearMap.id ℝ (U11F.Esp 1 0)) ^ 2 = 1 := by
    rw [U11F.frob_sq]
    simp [U11F.col]
  have h0 := U11F.frob_nonneg (ContinuousLinearMap.id ℝ (U11F.Esp 1 0))
  nlinarith

/-- The transport of a non-zero Frobenius norm is non-zero (the instance is non-degenerate). -/
theorem frob_toEsp_W1 : U11F.frob (toEsp W1) = 1 := by
  rw [frob_toEsp, frob_W1]

/-- Reparametrizing the domain by a non-isometry changes the Frobenius norm: precomposing
with the scaling by `2` doubles it, so isometry of `esIso` is what makes `frob_comp` hold. -/
theorem frob_scaled_domain :
    U11F.frob (toEsp W1 ∘L ((2 : ℝ) • ContinuousLinearMap.id ℝ (U11F.Esp 1 0))) ≠
      U11G.frob W1 := by
  have h : toEsp W1 ∘L ((2 : ℝ) • ContinuousLinearMap.id ℝ (U11F.Esp 1 0)) = (2 : ℝ) • toEsp W1 := by
    ext y; simp
  have hc : U11F.colVec ((2 : ℝ) • toEsp W1) = (2 : ℝ) • U11F.colVec (toEsp W1) := by
    ext k : 1; simp [U11F.colVec, U11F.col]
  rw [h]
  unfold U11F.frob
  rw [hc, norm_smul]
  have := frob_toEsp_W1
  unfold U11F.frob at this
  rw [this, frob_W1]
  norm_num

/-! ### Smoothness -/

/-- The empty basis in dimension one. -/
def b0 : Fin 0 → U11H3.EuI (Fin 1) := Fin.elim0

/-- The one-vector basis in dimension one. -/
noncomputable def b1 : Fin 1 → U11H3.EuI (Fin 1) := fun _ => EuclideanSpace.single 0 1

theorem smoothAt_b0 : U11H2.SmoothAt 0 1 (latOf b0) := by
  intro W hW
  have hsub : ∀ y ∈ (W : Set (U11H3.EuI (Fin 1))), y = 0 := by
    intro y hy
    have := hW hy
    rw [dualIn_eq_dualSet] at this
    have h1 := this.1
    simpa [b0] using h1
  unfold U11H2.rho
  have : ∀ y : (W : Set (U11H3.EuI (Fin 1))),
      ENNReal.ofReal (Real.exp (-π * ‖(y : U11H3.EuI (Fin 1))‖ ^ 2 / (1 / (1 : ℝ)) ^ 2)) ≤
        if (y : U11H3.EuI (Fin 1)) = 0 then 1 else 0 := by
    intro y
    simp [hsub y y.2]
  calc _ ≤ ∑' y : (W : Set (U11H3.EuI (Fin 1))), (if (y : U11H3.EuI (Fin 1)) = 0 then (1 : ℝ≥0∞) else 0) :=
        ENNReal.tsum_le_tsum this
    _ ≤ 1 := by
        have : ∀ y : (W : Set (U11H3.EuI (Fin 1))), (if (y : U11H3.EuI (Fin 1)) = 0 then (1 : ℝ≥0∞) else 0)
            = if y = ⟨0, W.zero_mem⟩ then 1 else 0 := by
          intro y
          by_cases h : (y : U11H3.EuI (Fin 1)) = 0
          · have : y = ⟨0, W.zero_mem⟩ := Subtype.ext h
            simp [h, this]
          · have : y ≠ ⟨0, W.zero_mem⟩ := fun e => h (congrArg Subtype.val e)
            simp [h, this]
        simp_rw [this]
        rw [tsum_ite_eq]
    _ = ENNReal.ofReal ((1 + 0) ^ U11H2.rk W) := by simp

/-- The conclusion of `smoothAt_to_smooth` for the empty lattice at width one. -/
theorem smoothAt_to_smooth_instance :
    U11H3.Smooth ((1 + 0) ^ U11H2.rk (latOf b0) - 1) b0 1 :=
  smoothAt_to_smooth b0 le_rfl smoothAt_b0

/-- Without the hypothesis the conclusion fails: the lattice `Z` in dimension one is not smooth at
level `0`, whatever the width. -/
theorem not_smooth_b1 (s : ℝ) : ¬ U11H3.Smooth 0 b1 s := by
  intro h
  unfold U11H3.Smooth U11H3.dualMass at h
  have hmem : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ∈
      {w : U11H3.EuI (Fin 1) | w ∈ U11H3.dualSet b1 ∧ w ≠ 0} := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact Submodule.subset_span ⟨0, rfl⟩
    · intro i; exact ⟨1, by simp [b1]⟩
    · intro h0
      have := congrArg (fun v : U11H3.EuI (Fin 1) => v 0) h0
      simp at this
  have h1 := ENNReal.le_tsum (f := fun w : {w : U11H3.EuI (Fin 1) // w ∈ U11H3.dualSet b1 ∧ w ≠ 0} =>
    ENNReal.ofReal (Real.exp (-π * s ^ 2 * ‖w.1‖ ^ 2))) ⟨_, hmem⟩
  have h2 := h1.trans h
  have h3 := (ENNReal.ofReal_le_ofReal_iff (le_refl (0 : ℝ))).1 h2
  exact absurd h3 (not_le.2 (Real.exp_pos _))

theorem dualMass_b0 (s : ℝ) : U11H3.dualMass b0 s = 0 := by
  unfold U11H3.dualMass
  have : IsEmpty {w : U11H3.EuI (Fin 1) // w ∈ U11H3.dualSet b0 ∧ w ≠ 0} := by
    refine ⟨fun ⟨w, hw, hne⟩ => hne ?_⟩
    simpa [b0] using hw.1
  exact tsum_empty

/-- Instance of `smooth_eta` (trivial space): the hypotheses hold and the conclusion is true. -/
theorem smooth_eta_instance :
    MlweJ.eta (MlweJ.lat (Fin.elim0 : Fin 0 → U11H3.EuI (Fin 0))) 0 ≤ ENNReal.ofReal 1 := by
  refine smooth_eta (Fin.elim0 : Fin 0 → U11H3.EuI (Fin 0)) ?_ one_pos ?_
  · exact Subsingleton.elim _ _
  · unfold U11H3.Smooth U11H3.dualMass
    have : IsEmpty {w : U11H3.EuI (Fin 0) // w ∈ U11H3.dualSet (Fin.elim0 : Fin 0 → U11H3.EuI (Fin 0)) ∧ w ≠ 0} :=
      ⟨fun ⟨w, _, hne⟩ => hne (Subsingleton.elim _ _)⟩
    simp

/-- Without the spanning hypothesis the conclusion of `smooth_eta` fails: the empty lattice in
dimension one is smooth at level `0`, but every width is excluded from the set defining `η`. -/
theorem smooth_eta_needs_span :
    U11H3.Smooth 0 b0 1 ∧ ¬ MlweJ.eta (MlweJ.lat b0) 0 ≤ ENNReal.ofReal 1 := by
  refine ⟨?_, ?_⟩
  · unfold U11H3.Smooth; rw [dualMass_b0]; exact zero_le
  · have hempty : MlweJ.smoothSet (MlweJ.lat b0) 0 = ∅ := by
      ext t
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨s, hs, -, hg⟩
      have hmem : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ∈
          {y : MlweJ.E 1 | y ∈ MlweJ.dualSet (MlweJ.lat b0) ∧ y ≠ 0} := by
        refine ⟨?_, ?_⟩
        · intro x hx
          have : x = 0 := by simpa [MlweJ.lat, b0] using hx
          exact ⟨0, by simp [this]⟩
        · intro h0
          have := congrArg (fun v : MlweJ.E 1 => v 0) h0
          simp at this
      have h1 := ENNReal.le_tsum (f := fun w : {y : MlweJ.E 1 // y ∈ MlweJ.dualSet (MlweJ.lat b0) ∧ y ≠ 0} =>
        ENNReal.ofReal (Real.exp (-π * s ^ 2 * ‖w.1‖ ^ 2))) ⟨_, hmem⟩
      have h2 : ENNReal.ofReal (Real.exp (-π * s ^ 2 * ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ ^ 2))
          ≤ ENNReal.ofReal 0 := h1.trans hg
      have h3 := (ENNReal.ofReal_le_ofReal_iff (le_refl (0 : ℝ))).1 h2
      exact absurd h3 (not_le.2 (Real.exp_pos _))
    unfold MlweJ.eta
    rw [hempty, _root_.sInf_empty]
    simp

end U11AD
