import Mathlib
import CycA
import U12T1_Gram
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
/-! Canonical filtration of a Euclidean lattice.

The degree of a sublattice `N` is `-(1/2) log det(Gram N)` (minus the logarithm of the covolume).
A filtration `0 = F 0 < F 1 < ... < F r = Λ` by saturated sublattices is canonical when every
successive quotient is semistable and the slopes of the quotients decrease strictly.
Everything is defined from the Euclidean lattice alone; isometries map canonical filtrations
to canonical filtrations.
-/
open CycA

namespace U12T1

variable {L : EucLat}

/-- Degree of a sublattice: minus the logarithm of its covolume. -/
noncomputable def deg (L : EucLat) (N : Submodule ℤ L.Λ) : ℝ :=
  -(1 / 2) * Real.log (gramDet L N : ℝ)

/-- Rank of a sublattice. -/
noncomputable def rk (N : Submodule ℤ L.Λ) : ℝ := (Module.finrank ℤ N : ℝ)

/-- A sublattice is saturated when it is closed under division by nonzero integers. -/
def Saturated (N : Submodule ℤ L.Λ) : Prop :=
  ∀ (n : ℤ) (x : L.Λ), n ≠ 0 → n • x ∈ N → x ∈ N

/-- Slope of the quotient `B / A` for `A ≤ B`. -/
noncomputable def qslope (L : EucLat) (A B : Submodule ℤ L.Λ) : ℝ :=
  (deg L B - deg L A) / (rk B - rk A)

/-- `F` is the canonical filtration of the Euclidean lattice `L`: `F 0 = 0`, from some index `r`
on `F i = Λ`, for `i < r` the step `F i < F (i+1)` is between saturated sublattices, the quotient
`F(i+1)/F i` is semistable (no intermediate sublattice has larger slope), and the slopes of the
quotients decrease strictly. -/
def IsHN (L : EucLat) (F : ℕ → Submodule ℤ L.Λ) : Prop :=
  F 0 = ⊥ ∧ ∃ r : ℕ, (∀ i, r ≤ i → F i = ⊤) ∧ (∀ i, i ≤ r → Saturated (F i)) ∧
    (∀ i, i < r → F i < F (i + 1)) ∧
    (∀ i, i < r → ∀ G : Submodule ℤ L.Λ, F i < G → G ≤ F (i + 1) →
        qslope L (F i) G ≤ qslope L (F i) (F (i + 1))) ∧
    (∀ i, i + 1 < r → qslope L (F (i + 1)) (F (i + 2)) < qslope L (F i) (F (i + 1)))

theorem deg_map (φ : L.Λ ≃ₗ[ℤ] L.Λ) (hφ : ∀ x y, L.B (φ x) (φ y) = L.B x y)
    (N : Submodule ℤ L.Λ) : deg L (N.map (φ : L.Λ →ₗ[ℤ] L.Λ)) = deg L N := by
  simp [deg, gramDet_map φ hφ]

theorem rk_map (φ : L.Λ ≃ₗ[ℤ] L.Λ) (N : Submodule ℤ L.Λ) :
    rk (N.map (φ : L.Λ →ₗ[ℤ] L.Λ)) = rk N := by
  simp [rk, finrank_map]

theorem qslope_map (φ : L.Λ ≃ₗ[ℤ] L.Λ) (hφ : ∀ x y, L.B (φ x) (φ y) = L.B x y)
    (A B : Submodule ℤ L.Λ) :
    qslope L (A.map (φ : L.Λ →ₗ[ℤ] L.Λ)) (B.map (φ : L.Λ →ₗ[ℤ] L.Λ)) = qslope L A B := by
  simp [qslope, deg_map φ hφ, rk_map]

theorem saturated_map (φ : L.Λ ≃ₗ[ℤ] L.Λ) {N : Submodule ℤ L.Λ} (h : Saturated N) :
    Saturated (N.map (φ : L.Λ →ₗ[ℤ] L.Λ)) := by
  intro n y hn hy
  obtain ⟨z, hz, hzy⟩ := hy
  obtain ⟨x, rfl⟩ := φ.surjective y
  have : n • x = z := φ.injective (by simpa using hzy.symm)
  exact ⟨x, h n x hn (this ▸ hz), rfl⟩

theorem map_le_map (φ : L.Λ ≃ₗ[ℤ] L.Λ) {A B : Submodule ℤ L.Λ} :
    A.map (φ : L.Λ →ₗ[ℤ] L.Λ) ≤ B.map (φ : L.Λ →ₗ[ℤ] L.Λ) ↔ A ≤ B :=
  Submodule.map_le_map_iff_of_injective φ.injective A B

theorem map_lt_map (φ : L.Λ ≃ₗ[ℤ] L.Λ) {A B : Submodule ℤ L.Λ} :
    A.map (φ : L.Λ →ₗ[ℤ] L.Λ) < B.map (φ : L.Λ →ₗ[ℤ] L.Λ) ↔ A < B := by
  simp only [lt_iff_le_not_ge, map_le_map]

/-- Every sublattice is the image of its preimage under an automorphism. -/
theorem map_comap_aut (φ : L.Λ ≃ₗ[ℤ] L.Λ) (G : Submodule ℤ L.Λ) :
    (G.comap (φ : L.Λ →ₗ[ℤ] L.Λ)).map (φ : L.Λ →ₗ[ℤ] L.Λ) = G :=
  Submodule.map_comap_eq_of_surjective φ.surjective G

/-- Isometries map the canonical filtration to a canonical filtration. -/
theorem isHN_map (φ : L.Λ ≃ₗ[ℤ] L.Λ) (hφ : ∀ x y, L.B (φ x) (φ y) = L.B x y)
    {F : ℕ → Submodule ℤ L.Λ} (h : IsHN L F) :
    IsHN L (fun i => (F i).map (φ : L.Λ →ₗ[ℤ] L.Λ)) := by
  obtain ⟨h0, r, hr, hsat, hlt, hss, hdec⟩ := h
  refine ⟨by simp [h0], r, fun i hi => by simp [hr i hi], fun i hi => saturated_map φ (hsat i hi),
    fun i hi => (map_lt_map φ).2 (hlt i hi), ?_, ?_⟩
  · intro i hi G hG1 hG2
    rw [← map_comap_aut φ G] at hG1 hG2 ⊢
    rw [map_lt_map] at hG1
    rw [map_le_map] at hG2
    simp only [qslope_map φ hφ]
    exact hss i hi _ hG1 hG2
  · intro i hi
    simp only [qslope_map φ hφ]
    exact hdec i hi

end U12T1
