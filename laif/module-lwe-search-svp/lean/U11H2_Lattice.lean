import Mathlib

/-!
# Lattices, Gaussian masses of dual lattices and smoothness

Generic versions (for any finite-dimensional real inner product space) of the notions used in
the statement of the properties of the experiment functions: a lattice is a discrete additive
subgroup, the dual lattice lives in the real span, `rho r S` is the Gaussian mass
`sum_{y in S} exp(-pi ‖y‖^2 / r^2)`, and a lattice is `s`-smooth relative to `eps` if the mass
`rho_{1/s}(W)` of every sublattice `W` of the dual is at most `(1 + eps)^(rank W)`.

Two classical statements enter as named hypotheses: the behaviour of smoothness under linear
images (`LinearImages`) and the bound for the dual mass of a scaled smooth lattice
(`Cor54a`).
-/

open Real

noncomputable section

namespace U11H2

section Lat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A lattice: an additive subgroup with a positive minimal norm (equivalently, a discrete
subgroup). -/
def IsLat (L : Submodule ℤ E) : Prop := ∃ r : ℝ, 0 < r ∧ ∀ x ∈ L, x ≠ 0 → r ≤ ‖x‖

/-- The rank of a lattice: the dimension of its real span. -/
def rk (L : Submodule ℤ E) : ℕ := Module.finrank ℝ (Submodule.span ℝ (L : Set E))

/-- The dual lattice, taken inside the real span of the lattice. -/
def dualIn (L : Submodule ℤ E) : Set E :=
  {y | y ∈ Submodule.span ℝ (L : Set E) ∧ ∀ x ∈ L, ∃ z : ℤ, inner ℝ y x = (z : ℝ)}

/-- The Gaussian mass `rho_r(S) = sum_{y in S} exp(-pi ‖y‖^2 / r^2)`, in `[0, infinity]`. -/
def rho (r : ℝ) (S : Set E) : ENNReal :=
  ∑' y : S, ENNReal.ofReal (Real.exp (-π * ‖(y : E)‖ ^ 2 / r ^ 2))

/-- Smoothness at `s` relative to `eps`: `rho_{1/s}(W) <= (1 + eps)^(rank W)` for every
sublattice `W` of the dual lattice. -/
def SmoothAt (ε s : ℝ) (L : Submodule ℤ E) : Prop :=
  ∀ W : Submodule ℤ E, (W : Set E) ⊆ dualIn L →
    rho (1 / s) (W : Set E) ≤ ENNReal.ofReal ((1 + ε) ^ rk W)

/-- The image of a lattice under a real scalar. -/
def scaleSub (c : ℝ) (L : Submodule ℤ E) : Submodule ℤ E :=
  L.map ((c • (LinearMap.id : E →ₗ[ℝ] E)).restrictScalars ℤ)

theorem mem_scaleSub {c : ℝ} {L : Submodule ℤ E} {y : E} :
    y ∈ scaleSub c L ↔ ∃ x ∈ L, c • x = y := by
  unfold scaleSub
  simp [Submodule.mem_map]

theorem smul_mem_scaleSub {c : ℝ} {L : Submodule ℤ E} {x : E} (hx : x ∈ L) :
    c • x ∈ scaleSub c L := mem_scaleSub.2 ⟨x, hx, rfl⟩

theorem isLat_mono {L L' : Submodule ℤ E} (h : L' ≤ L) (hL : IsLat L) : IsLat L' := by
  obtain ⟨r, hr, hmin⟩ := hL
  exact ⟨r, hr, fun x hx hx0 => hmin x (h hx) hx0⟩

end Lat

section Img

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The image of a lattice under a real linear map. -/
def imgSub (A : V →L[ℝ] E) (L : Submodule ℤ V) : Submodule ℤ E :=
  L.map ((A : V →ₗ[ℝ] E).restrictScalars ℤ)

theorem mem_imgSub {A : V →L[ℝ] E} {L : Submodule ℤ V} {y : E} :
    y ∈ imgSub A L ↔ ∃ x ∈ L, A x = y := by
  unfold imgSub
  simp [Submodule.mem_map]

theorem imgSub_isLat {A : V →L[ℝ] E} (hA : ∀ w, ‖w‖ ≤ ‖A w‖) {L : Submodule ℤ V}
    (hL : IsLat L) : IsLat (imgSub A L) := by
  obtain ⟨r, hr, hmin⟩ := hL
  refine ⟨r, hr, fun y hy hy0 => ?_⟩
  obtain ⟨x, hx, rfl⟩ := mem_imgSub.1 hy
  have hx0 : x ≠ 0 := fun h => hy0 (by simp [h])
  exact (hmin x hx hx0).trans (hA x)

theorem scaleSub_isLat {c : ℝ} (hc : c ≠ 0) {L : Submodule ℤ E} (hL : IsLat L) :
    IsLat (scaleSub c L) := by
  obtain ⟨r, hr, hmin⟩ := hL
  refine ⟨|c| * r, mul_pos (abs_pos.2 hc) hr, fun y hy hy0 => ?_⟩
  obtain ⟨x, hx, rfl⟩ := mem_scaleSub.1 hy
  have hx0 : x ≠ 0 := fun h => hy0 (by simp [h])
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hmin x hx hx0) (abs_nonneg c)

end Img

/-- Named hypothesis (smoothness under linear images; Lemma 3.2 of the source, `Linear images`):
if `Λ` is `s`-smooth, `A` is a linear map of norm at most `μ`, and `Λ'` is a lattice with
`A Λ ⊆ Λ' ⊆ span (A Λ)`, then `Λ'` is `μ s`-smooth (relative to the same `ε`). -/
def LinearImages (V E : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∀ (ε s μ : ℝ) (L : Submodule ℤ V) (A : V →L[ℝ] E) (L' : Submodule ℤ E),
    0 < ε → ε < 1 → 0 < s → IsLat L → IsLat L' → SmoothAt ε s L → ‖A‖ ≤ μ →
    (∀ x ∈ L, A x ∈ L') → (L' : Set E) ⊆ Submodule.span ℝ (A '' (L : Set V)) →
    SmoothAt ε (μ * s) L'

/-- Named hypothesis (smooth lattices, Corollary 5.4(a) of the source): if `Λ` is `s`-smooth
of rank `r ≥ 1`, `ε' = (1 + ε)^r - 1`, `μ ≥ 1` and `σ ≥ √2 μ s`, then
`rho_{√2}((σ⁻¹ Λ)* \ {0}) ≤ ε'^(μ^2)`. -/
def Cor54a (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∀ (ε s μ σ : ℝ) (L : Submodule ℤ E),
    0 < ε → ε < 1 → 0 < s → 1 ≤ μ → IsLat L → 1 ≤ rk L → SmoothAt ε s L →
    Real.sqrt 2 * μ * s ≤ σ →
    rho (Real.sqrt 2) (dualIn (scaleSub σ⁻¹ L) \ {0}) ≤
      ENNReal.ofReal (((1 + ε) ^ rk L - 1) ^ (μ ^ 2))

end U11H2

end
