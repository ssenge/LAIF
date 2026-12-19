import Mathlib
import CycA
import U12A1_Defs
import U12Y2_Hyp
import U12Y2_Sub
import U12Y2_Prim

/-!
# Terms of a canonical chain are stable under isometries

A canonical chain is unique, and the image of a canonical chain under an isometry of the lattice
onto itself is again canonical; so every term of the canonical chain is fixed by every isometry,
in particular it is stable under the action of `ζ` of a module lattice.
-/

open CycA U12A1 Polynomial

namespace U12Y2

/-- `ζ` is invertible as `ζ^c = 1`. -/
noncomputable def zetaEquivC {L : EucLat} {c k : ℕ} (M : ModLat L c k) (hc : 0 < c) :
    L.Λ ≃ₗ[ℤ] L.Λ :=
  have h : M.ζ ^ c = 1 := by
    have h1 := congrArg (fun p => aeval M.ζ p) (cyclotomic.dvd_X_pow_sub_one c ℤ).choose_spec
    simp only [map_mul, M.root, zero_mul, map_sub, map_pow, aeval_X, map_one] at h1
    exact sub_eq_zero.mp h1
  LinearEquiv.ofLinear M.ζ (M.ζ ^ (c - 1))
    (by
      have e : M.ζ * M.ζ ^ (c - 1) = 1 := by rw [← pow_succ', Nat.sub_add_cancel hc, h]
      exact e)
    (by
      have e : M.ζ ^ (c - 1) * M.ζ = 1 := by rw [← pow_succ, Nat.sub_add_cancel hc, h]
      exact e)

theorem zetaEquivC_apply {L : EucLat} {c k : ℕ} (M : ModLat L c k) (hc : 0 < c) (x : L.Λ) :
    zetaEquivC M hc x = M.ζ x := rfl

section Map

variable {L : EucLat} (φ : L.Λ ≃ₗ[ℤ] L.Λ) (hφ : ∀ x y, L.B (φ x) (φ y) = L.B x y)
include hφ

theorem rkL_map (W : Submodule ℤ L.Λ) : rkL L (W.map (φ : L.Λ →ₗ[ℤ] L.Λ)) = rkL L W :=
  (φ.submoduleMap W).finrank_eq.symm

theorem nd_map (W : Submodule ℤ L.Λ) : nd L (W.map (φ : L.Λ →ₗ[ℤ] L.Λ)) = nd L W := by
  unfold nd; rw [rkL_map φ hφ, detSq_map L φ hφ]

theorem ndQ_map (V W : Submodule ℤ L.Λ) :
    ndQ L (V.map (φ : L.Λ →ₗ[ℤ] L.Λ)) (W.map (φ : L.Λ →ₗ[ℤ] L.Λ)) = ndQ L V W := by
  unfold ndQ; rw [rkL_map φ hφ, rkL_map φ hφ, detSq_map L φ hφ, detSq_map L φ hφ]

omit hφ in
theorem isPrim_map {W : Submodule ℤ L.Λ} (h : IsPrim W) :
    IsPrim (W.map (φ : L.Λ →ₗ[ℤ] L.Λ)) := by
  rintro x ⟨n, hn, hx⟩
  obtain ⟨w, hw, hwx⟩ := hx
  refine ⟨φ.symm x, h _ ⟨n, hn, ?_⟩, by simp⟩
  have : n • φ.symm x = φ.symm (n • x) := by simp
  rw [this, ← hwx]
  simpa using hw

theorem map_lt_map_iff (V W : Submodule ℤ L.Λ) :
    V.map (φ : L.Λ →ₗ[ℤ] L.Λ) < W.map (φ : L.Λ →ₗ[ℤ] L.Λ) ↔ V < W :=
  (Submodule.orderIsoMapComap φ).lt_iff_lt

omit hφ in
theorem map_le_map_iff' (V W : Submodule ℤ L.Λ) :
    V.map (φ : L.Λ →ₗ[ℤ] L.Λ) ≤ W.map (φ : L.Λ →ₗ[ℤ] L.Λ) ↔ V ≤ W :=
  (Submodule.orderIsoMapComap φ).le_iff_le

theorem semistable_map {V W : Submodule ℤ L.Λ} (h : SemistableQ L V W) :
    SemistableQ L (V.map (φ : L.Λ →ₗ[ℤ] L.Λ)) (W.map (φ : L.Λ →ₗ[ℤ] L.Λ)) := by
  intro U hVU hUW
  have e : U = (U.comap (φ : L.Λ →ₗ[ℤ] L.Λ)).map (φ : L.Λ →ₗ[ℤ] L.Λ) :=
    ((Submodule.orderIsoMapComap φ).apply_symm_apply U).symm
  rw [e] at hVU hUW ⊢
  rw [ndQ_map φ hφ, ndQ_map φ hφ]
  exact h _ ((map_lt_map_iff φ hφ _ _).1 hVU) ((map_le_map_iff' φ _ _).1 hUW)

/-- The image of a chain under an isometry. -/
def mapChain (C : Chain L) : Chain L :=
  ⟨C.s, fun i => (C.X i).map (φ : L.Λ →ₗ[ℤ] L.Λ)⟩

theorem mapChain_canon {C : Chain L} (hC : IsCanonChain L C) :
    IsCanonChain L (mapChain φ C) := by
  obtain ⟨h0, hs, hmid, hnd⟩ := hC
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [mapChain, h0]
  · simp only [mapChain, hs]
    rw [Submodule.map_top]
    exact LinearMap.range_eq_top.mpr φ.surjective
  · intro i hi
    obtain ⟨a, b, c⟩ := hmid i hi
    exact ⟨(map_lt_map_iff φ hφ _ _).2 a, isPrim_map φ b, semistable_map φ hφ c⟩
  · intro i hi
    simp only [mapChain]
    rw [ndQ_map φ hφ, ndQ_map φ hφ]
    exact hnd i hi

end Map

/-- Every term of the canonical chain of `L` is fixed by every isometry of `L` onto itself. -/
theorem chain_fixed (hU : CanonUnique) {L : EucLat} (C : Chain L) (hC : IsCanonChain L C)
    (φ : L.Λ ≃ₗ[ℤ] L.Λ) (hφ : ∀ x y, L.B (φ x) (φ y) = L.B x y) (i : ℕ) (hi : i ≤ C.s) :
    (C.X i).map (φ : L.Λ →ₗ[ℤ] L.Λ) = C.X i :=
  (hU L (mapChain φ C) C (mapChain_canon φ hφ hC) hC).2 i hi

/-- The terms of the canonical chain of a module lattice are `ζ`-stable. -/
theorem chain_stable (hU : CanonUnique) {L : EucLat} {c k : ℕ} (M : ModLat L c k) (hc : 0 < c)
    (C : Chain L) (hC : IsCanonChain L C) (i : ℕ) (hi : i ≤ C.s) : Stable M (C.X i) := by
  intro x hx
  have := chain_fixed hU C hC (zetaEquivC M hc) (fun x y => M.iso x y) i hi
  rw [← this]
  exact ⟨x, hx, rfl⟩

end U12Y2
