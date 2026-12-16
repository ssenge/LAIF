import Mathlib
import CycB

/-!
# Lemma 5: rank-one submodules from the first term

Setting. `O' ⊆ O` rings with fraction fields `F' ⊆ F`, `V` a two-dimensional `F`-space, `M ⊆ V` an
`O`-lattice of rank two with `deg M = 0`, `X1 ⊆ M` an `O'`-submodule (the first term of the canonical
filtration of `Res M`), `μ1 = μ(X1)` and `ρ = ½ ln r'` with `r' = [F : F']`.

Cited results (named hypotheses, never axioms):
* `SlopeMax`, `SlopeQuot`, `SlopeSub`: the slope inequality [1, Lemma 10.6] for the nonzero `O`-linear map
  `X1 ⊗_{O'} O → M` (and its composite with `M → M/ℓ`, and its corestriction to `ℓ`), where `X1 ⊗ O` is
  semistable of slope `μ1` by Lemma 4(b), together with additivity of degrees along `0 → ℓ → M → M/ℓ → 0`
  [1, Lemma 10.5].
* `IndexMono`: a sublattice of finite index has degree at most that of the larger lattice [1, Lemma 10.5 (Index)].

Proved here: the base-change map is nonzero, the composite to `M/ℓ` is nonzero exactly when `X1 ⊄ ℓ`,
the saturation of a positive-degree rank-one sublattice, and the assembly of the conclusion.
-/

open TensorProduct

namespace U12L5

section Setup

variable {O' O F V : Type*} [CommRing O'] [CommRing O] [Field F] [Algebra O' O] [Algebra O F]
  [AddCommGroup V] [Module F V] [Module O V] [IsScalarTower O F V]
  [Module O' V] [IsScalarTower O' O V]

/-- The rank of an `O`-submodule of `V`: the dimension of its `F`-span. -/
noncomputable def rk (F : Type*) [Field F] [Module F V] [Module O V] (N : Submodule O V) : ℕ :=
  Module.finrank F (Submodule.span F (N : Set V))

/-- The multiplication map `O ⊗_{O'} X1 → V`, `a ⊗ y ↦ a y`. -/
noncomputable def baseChange (X1 : Submodule O' V) : O ⊗[O'] X1 →ₗ[O] V :=
  LinearMap.liftBaseChange O X1.subtype

lemma baseChange_tmul (X1 : Submodule O' V) (a : O) (y : X1) :
    baseChange (O := O) X1 (a ⊗ₜ y) = a • (y : V) := by
  simp [baseChange]

lemma baseChange_mem (X1 : Submodule O' V) (M : Submodule O V) (hX : ∀ y ∈ X1, y ∈ M)
    (ℓ : Submodule O V) (hℓ : ∀ y ∈ X1, y ∈ ℓ) (x : O ⊗[O'] X1) :
    baseChange (O := O) X1 x ∈ ℓ := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a y => rw [baseChange_tmul]; exact ℓ.smul_mem a (hℓ y y.2)
  | add x y hx hy => rw [map_add]; exact ℓ.add_mem hx hy

/-- The map `X1 ⊗ O → M`. -/
noncomputable def toM (X1 : Submodule O' V) (M : Submodule O V) (hX : ∀ y ∈ X1, y ∈ M) :
    O ⊗[O'] X1 →ₗ[O] M :=
  (baseChange (O := O) X1).codRestrict M (baseChange_mem X1 M hX M hX)

/-- The composite `X1 ⊗ O → M → M/ℓ`. -/
noncomputable def toQuot (X1 : Submodule O' V) (M : Submodule O V) (hX : ∀ y ∈ X1, y ∈ M)
    (ℓ : Submodule O V) : O ⊗[O'] X1 →ₗ[O] M ⧸ ℓ.comap M.subtype :=
  (ℓ.comap M.subtype).mkQ ∘ₗ toM X1 M hX

lemma baseChange_ne_zero (X1 : Submodule O' V) (hne : X1 ≠ ⊥) :
    baseChange (O := O) X1 ≠ 0 := by
  intro h
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have := baseChange_tmul (O := O) X1 1 ⟨y, hy⟩
  rw [h] at this
  simp at this
  exact hy0 this.symm

lemma toQuot_ne_zero (X1 : Submodule O' V) (M : Submodule O V) (hX : ∀ y ∈ X1, y ∈ M)
    (ℓ : Submodule O V) (hn : ¬ ∀ y ∈ X1, y ∈ ℓ) : toQuot X1 M hX ℓ ≠ 0 := by
  intro h
  push Not at hn
  obtain ⟨y, hy, hyℓ⟩ := hn
  have := LinearMap.congr_fun h ((1 : O) ⊗ₜ ⟨y, hy⟩)
  simp only [toQuot, LinearMap.comp_apply, toM, LinearMap.codRestrict_apply, baseChange_tmul,
    one_smul, LinearMap.zero_apply] at this
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
  rw [Submodule.mem_comap, Submodule.subtype_apply, LinearMap.codRestrict_apply, baseChange_tmul, one_smul] at this
  exact hyℓ this

lemma toQuot_eq_zero_of_subset (X1 : Submodule O' V) (M : Submodule O V) (hX : ∀ y ∈ X1, y ∈ M)
    (ℓ : Submodule O V) (hs : ∀ y ∈ X1, y ∈ ℓ) : toQuot X1 M hX ℓ = 0 := by
  refine LinearMap.ext fun x => ?_
  simp only [toQuot, LinearMap.comp_apply, toM, LinearMap.zero_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply,
    LinearMap.codRestrict_apply]
  exact baseChange_mem X1 M hX ℓ hs x

/-- **[1, Lemma 10.6], first use.** If `f : X1 ⊗ O → M` is nonzero with mean `ln ‖f‖_v ≤ ν` and
`X1 ⊗ O` is semistable of slope `μ1`, then `μmax(M) ≥ μ1 - ν`: some nonzero sublattice of `M` has slope
at least `μ1 - ν`. -/
def SlopeMax (X1 : Submodule O' V) (M : Submodule O V) (deg : Submodule O V → ℝ) (μ1 ν : ℝ) : Prop :=
  baseChange (O := O) X1 ≠ 0 →
    ∃ N : Submodule O V, N ≤ M ∧ N ≠ ⊥ ∧ μ1 - ν ≤ deg N / (rk F N : ℝ)

/-- **[1, Lemma 10.6], second use, with additivity [1, Lemma 10.5].** For a saturated rank-one `ℓ ⊆ M`
with `deg M = 0`, `M/ℓ` has degree `-deg ℓ` and rank one, and the composite `X1 ⊗ O → M/ℓ` has norm at
most that of `f`; if it is nonzero, `μ1 - ν ≤ -deg ℓ`. -/
def SlopeQuot (X1 : Submodule O' V) (M : Submodule O V) (hX : ∀ y ∈ X1, y ∈ M)
    (deg : Submodule O V → ℝ) (μ1 ν : ℝ) : Prop :=
  ∀ ℓ : Submodule O V, ℓ ≤ M → CycB.Saturated F M ℓ → CycB.IsLine F (ℓ : Set V) →
    toQuot X1 M hX ℓ ≠ 0 → μ1 - ν ≤ -deg ℓ

/-- **[1, Lemma 10.6], third use.** For a rank-one `ℓ ⊆ M` containing `f(X1 ⊗ O)`, the corestriction
`X1 ⊗ O → ℓ` is nonzero of norm at most that of `f`, so `μ1 - ν ≤ deg ℓ`. -/
def SlopeSub (X1 : Submodule O' V) (M : Submodule O V) (deg : Submodule O V → ℝ) (μ1 ν : ℝ) : Prop :=
  ∀ ℓ : Submodule O V, ℓ ≤ M → CycB.Saturated F M ℓ → CycB.IsLine F (ℓ : Set V) →
    baseChange (O := O) X1 ≠ 0 → (∀ y ∈ X1, y ∈ ℓ) → μ1 - ν ≤ deg ℓ

/-- **[1, Lemma 10.5 (Index)].** Among sublattices of `M` with the same `F`-span, degree is monotone. -/
def IndexMono (M : Submodule O V) (deg : Submodule O V → ℝ) : Prop :=
  ∀ N N' : Submodule O V, N ≤ N' → N' ≤ M →
    Submodule.span F (N : Set V) = Submodule.span F (N' : Set V) → deg N ≤ deg N'

/-- Existence of a saturated rank-one sublattice of positive degree. -/
lemma exists_line (hdim : Module.finrank F V = 2) (M : Submodule O V)
    (hspan : Submodule.span F (M : Set V) = ⊤) (deg : Submodule O V → ℝ) (hdeg : deg M = 0)
    (hidx : IndexMono (F := F) M deg) (t : ℝ) (ht : 0 < t)
    (N : Submodule O V) (hNM : N ≤ M) (hN : N ≠ ⊥) (hs : t ≤ deg N / (rk F N : ℝ)) :
    ∃ ℓ0 : Submodule O V, ℓ0 ≤ M ∧ CycB.Saturated F M ℓ0 ∧ CycB.IsLine F (ℓ0 : Set V) ∧
      0 < deg ℓ0 := by
  have : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  have hpos : 0 < rk F N := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
    unfold rk
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    exact ⟨⟨x, Submodule.subset_span hx⟩, fun h => hx0 (by simpa using congrArg Subtype.val h)⟩
  have hle : rk F N ≤ 2 := by
    unfold rk; rw [← hdim]; exact Submodule.finrank_le _
  have hposR : (0 : ℝ) < rk F N := by exact_mod_cast hpos
  have hdN : t * rk F N ≤ deg N := by rwa [le_div_iff₀ hposR] at hs
  interval_cases h : rk F N
  · -- rank one
    set ℓ0 : Submodule O V := M ⊓ (Submodule.span F (N : Set V)).restrictScalars O with hℓ0
    have hNℓ : N ≤ ℓ0 := le_inf hNM (fun x hx => Submodule.subset_span hx)
    have hℓM : ℓ0 ≤ M := inf_le_left
    have hsp : Submodule.span F (ℓ0 : Set V) = Submodule.span F (N : Set V) := by
      apply le_antisymm
      · apply Submodule.span_le.mpr
        intro x hx; exact hx.2
      · exact Submodule.span_mono hNℓ
    refine ⟨ℓ0, hℓM, ?_, ?_, ?_⟩
    · unfold CycB.Saturated
      rw [hsp]; ext x; simp [hℓ0]
    · unfold CycB.IsLine; rw [hsp]; exact h
    · have := hidx N ℓ0 hNℓ hℓM hsp.symm
      simp at hdN
      linarith
  · -- rank two: contradiction
    exfalso
    have hspN : Submodule.span F (N : Set V) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [hdim]; exact h
    have := hidx N M hNM le_rfl (by rw [hspN, hspan])
    linarith

end Setup

section Main

variable {O' O F V : Type*} [CommRing O'] [CommRing O] [Field F] [Algebra O' O] [Algebra O F]
  [AddCommGroup V] [Module F V] [Module O V] [IsScalarTower O F V]
  [Module O' V] [IsScalarTower O' O V]

/-- **Lemma 5 (rank-one submodules from the first term).** Let `r' = [F : F']`, `M` a lattice of rank two
over `O` with `deg M = 0`, `X1 ⊆ M` the first term of the canonical filtration of `Res M`, and `ν` the mean
of `ln ‖f‖_v` for `f : X1 ⊗ O → M` with `ν ≤ ½ ln r'` (Lemma 4(c)). If `μ(X1) > ½ ln r'`, then `F · X1`
is a line, `ℓ0 = M ∩ F · X1` is a saturated submodule of rank one, `X1 ⊆ ℓ0` and
`deg ℓ0 ≥ μ(X1) - ½ ln r'`. -/
theorem lemma5 (r' : ℕ) (hdim : Module.finrank F V = 2) (M : Submodule O V)
    (hspan : Submodule.span F (M : Set V) = ⊤)
    (X1 : Submodule O' V) (hX : ∀ y ∈ X1, y ∈ M) (hX1ne : X1 ≠ ⊥)
    (deg : Submodule O V → ℝ) (hdeg : deg M = 0) (μ1 ν : ℝ)
    (hν : ν ≤ Real.log r' / 2) (hμ : Real.log r' / 2 < μ1)
    (hidx : IndexMono (F := F) M deg)
    (hmax : SlopeMax (F := F) X1 M deg μ1 ν)
    (hquot : SlopeQuot (F := F) X1 M hX deg μ1 ν)
    (hsub : SlopeSub (F := F) X1 M deg μ1 ν) :
    CycB.IsLine F (X1 : Set V) ∧
    ∃ ℓ0 : Submodule O V, ℓ0 ≤ M ∧ CycB.Saturated F M ℓ0 ∧ CycB.IsLine F (ℓ0 : Set V) ∧
      (X1 : Set V) ⊆ ℓ0 ∧
      (ℓ0 : Set V) = (M : Set V) ∩ (Submodule.span F (X1 : Set V) : Set V) ∧
      μ1 - Real.log r' / 2 ≤ deg ℓ0 := by
  have hf := baseChange_ne_zero (O := O) X1 hX1ne
  obtain ⟨N, hNM, hNne, hNs⟩ := hmax hf
  have h0 : 0 < μ1 - ν := by linarith
  obtain ⟨ℓ1, h1M, h1s, h1l, h1p⟩ := exists_line hdim M hspan deg hdeg hidx (μ1 - ν) h0 N hNM hNne hNs
  refine CycB.lemma5 F (M : Submodule O V) X1.toAddSubgroup (fun y hy => hX y hy)
    (fun h => hX1ne (by
      ext y; have := congrArg (fun S : AddSubgroup V => y ∈ S) h; simpa using this)) deg μ1 (Real.log r' / 2) hμ
    ⟨ℓ1, h1M, h1s, h1l, by
      -- positivity of the degree from `deg ℓ1 > 0`
      exact h1p⟩ ?_ ?_
  · intro ℓ hℓM hℓs hℓl hn
    have hn' : ¬ ∀ y ∈ X1, y ∈ ℓ := fun h => hn (fun y hy => h y hy)
    have := hquot ℓ hℓM hℓs hℓl (toQuot_ne_zero X1 M hX ℓ hn')
    linarith
  · intro ℓ hℓM hℓs hℓl hsubset
    have := hsub ℓ hℓM hℓs hℓl hf (fun y hy => hsubset hy)
    linarith

end Main

end U12L5
