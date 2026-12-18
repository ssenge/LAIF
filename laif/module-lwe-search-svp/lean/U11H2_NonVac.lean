import Mathlib
import U11H2_Main

/-!
# Non-vacuity

In the zero-dimensional space all three named hypotheses hold (every lattice is `{0}`), a
parameter triple with the trivial lattice `X' = {0}` exists, and the conclusion of the main
theorem holds for it. Without the second-moment bound the conclusion fails: an arbitrary
self-adjoint map violates it on the lattice `Z` in `R`.
-/

open Real MeasureTheory

noncomputable section

namespace U11H2

abbrev Z0 := EuclideanSpace ℝ (Fin 0)

section Sub

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Subsingleton E]

theorem rho_le_one (r : ℝ) (S : Set E) : rho r S ≤ 1 := by
  unfold rho
  by_cases h : Nonempty S
  · obtain ⟨y0⟩ := h
    rw [tsum_eq_single y0]
    · have : ‖(y0 : E)‖ = 0 := by rw [Subsingleton.elim (y0 : E) 0]; simp
      simp [this]
    · intro y hy
      exact absurd (Subtype.ext (Subsingleton.elim _ _)) hy
  · rw [not_nonempty_iff] at h
    simp

theorem smooth_all (ε s : ℝ) (L : Submodule ℤ E) : SmoothAt ε s L := by
  intro W _
  have h0 : rk W = 0 := by
    unfold rk
    exact Module.finrank_zero_of_subsingleton
  rw [h0]
  simpa using rho_le_one (1 / s) (W : Set E)

theorem rk_zero (L : Submodule ℤ E) : rk L = 0 := by
  unfold rk
  exact Module.finrank_zero_of_subsingleton

end Sub

theorem linearImages_Z0 : LinearImages Z0 Z0 := by
  intro ε s μ L A L' _ _ _ _ _ _ _ _ _
  exact smooth_all _ _ _

theorem cor54a_Z0 : Cor54a Z0 := by
  intro ε s μ σ L _ _ _ _ _ h1 _ _
  rw [rk_zero] at h1
  exact absurd h1 (by norm_num)

theorem lemma205_Z0 : Lemma205 Z0 := by
  intro D L' _ _ _ w _
  have : w = 0 := Subsingleton.elim _ _
  subst this
  simp

/-- The model on the zero-dimensional space: no samples, the trivial group. -/
def model0 : Model Z0 where
  m := 0
  G := ⊥
  hG := by simp
  Λ := ⊥
  hΛ := ⟨1, one_pos, fun x hx hx0 => absurd (by simpa using hx) hx0⟩
  hΛG := fun x _ => by simp [Subsingleton.elim x 0]
  μ := Measure.dirac 0
  hμ := by
    have hsub : Subsingleton (⊥ : AddSubgroup Z0) := inferInstance
    haveI : (Measure.dirac (0 : (⊥ : AddSubgroup Z0))).IsAddLeftInvariant := by
      refine ⟨fun g => ?_⟩
      rw [Measure.map_dirac' (measurable_const_add g)]
      rw [show g + 0 = 0 from Subsingleton.elim _ _]
    haveI : (Measure.dirac (0 : (⊥ : AddSubgroup Z0))).IsOpenPosMeasure := by
      refine ⟨fun U _ hne => ?_⟩
      obtain ⟨x, hx⟩ := hne
      rw [show x = 0 from Subsingleton.elim _ _] at hx
      rw [Measure.dirac_apply_of_mem hx]
      simp
    refine ⟨Measure.dirac (0 : (⊥ : AddSubgroup Z0)), 1, ⟨⟩, ?_⟩
    have hf : (fun g : (⊥ : AddSubgroup Z0) => gaussW (g : Z0)) = fun _ => 1 := by
      funext g
      have : (g : Z0) = 0 := Subsingleton.elim _ _
      simp [gaussW, this]
    rw [hf, show (fun _ : (⊥ : AddSubgroup Z0) => (1 : ENNReal)) = (1 : (⊥ : AddSubgroup Z0) → ENNReal) from rfl,
      withDensity_one, Measure.map_dirac' measurable_subtype_coe]
    simp
  Φ := fun _ => 1
  hΦm := measurable_const
  hΦ01 := fun _ => ⟨zero_le_one, le_rfl⟩
  hΦinv := fun _ _ _ _ => rfl
  Γ := 0
  hΓ := fun w y => by simp

/-- A parameter triple on the zero-dimensional space with the trivial lattice. -/
def triple0 : Triple Z0 Z0 where
  D := model0
  σ := 2
  hσ := by norm_num
  cbar := 1
  J := ContinuousLinearMap.id ℝ Z0
  hJup := ContinuousLinearMap.norm_id_le
  hJlow := fun _ => le_rfl
  X := ⊥
  hX := ⟨1, one_pos, fun x hx hx0 => absurd (by simpa using hx) hx0⟩
  hΛ := fun v _ => by
    show _ ∈ (⊥ : Submodule ℤ Z0)
    rw [show (2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ Z0) v = 0 from Subsingleton.elim _ _]
    exact Submodule.zero_mem _
  hΦ := fun _ => by
    show (1 / 2 : ℝ) ≤ 1
    norm_num

/-- Non-vacuity: the three named hypotheses hold on the zero-dimensional space, and for the
triple above, with the trivial lattice `X' = {0}`, the conclusion of the main theorem holds. -/
theorem prop209b_nonvacuous :
    LinearImages Z0 Z0 ∧ Cor54a Z0 ∧ Lemma205 Z0 ∧
    (∀ w ∈ Submodule.span ℝ ((⊥ : Submodule ℤ Z0) : Set Z0),
      ‖triple0.D.Γ (triple0.J w)‖ ≤ 21 * triple0.D.m * (epsP (1 / 2) 0) ^ ((1 : ℝ) ^ 2) *
        ‖triple0.J w‖) := by
  refine ⟨linearImages_Z0, cor54a_Z0, lemma205_Z0, ?_⟩
  refine prop209b linearImages_Z0 cor54a_Z0 lemma205_Z0 triple0 (ε := 1 / 2) (s := 1)
    (κ := 1) (n := 0) (by norm_num) (by norm_num) (by simp [epsP]) le_rfl one_pos ⊥ bot_le
    (by simp [rk]) (smooth_all _ _ _) ?_
  show Real.sqrt 2 * 1 * 1 * 1 ≤ 2
  have : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  linarith

/-- Without the second-moment bound (Lemma 20.5) the conclusion fails: on the lattice `Z` in
`R` (a lattice, with `ε' = 1/2`, `m = 1`, `κ = 1`), the self-adjoint map `100 · id` violates
the bound `‖Γ w‖ ≤ 21 m ε'^{κ²} ‖w‖`. -/
theorem bound_fails_without_lemma205 :
    IsLat (Submodule.span ℤ {(1 : ℝ)}) ∧
    ∃ Γ : ℝ →ₗ[ℝ] ℝ, ¬ ∀ w ∈ Submodule.span ℝ ((Submodule.span ℤ {(1 : ℝ)} : Submodule ℤ ℝ) : Set ℝ),
      ‖Γ w‖ ≤ 21 * (1 : ℕ) * (1 / 2 : ℝ) ^ ((1 : ℝ) ^ 2) * ‖w‖ := by
  refine ⟨⟨1, one_pos, fun x hx hx0 => ?_⟩, (100 : ℝ) • LinearMap.id, fun h => ?_⟩
  · obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have hz : z ≠ 0 := fun h0 => hx0 (by simp [h0])
    have : (1 : ℝ) ≤ |(z : ℝ)| := by
      have : (1 : ℤ) ≤ |z| := Int.one_le_abs hz
      exact_mod_cast this
    simpa [Real.norm_eq_abs, abs_smul] using this
  · have hw : (1 : ℝ) ∈ Submodule.span ℝ ((Submodule.span ℤ {(1 : ℝ)} : Submodule ℤ ℝ) : Set ℝ) :=
      Submodule.subset_span (Submodule.mem_span_singleton_self _)
    have := h 1 hw
    norm_num at this

end U11H2

end
