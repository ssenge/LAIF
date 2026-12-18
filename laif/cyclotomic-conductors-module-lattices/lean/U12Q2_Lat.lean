import Mathlib
import U12Q2_Defs
import U12Q2_Basic

/-!
# DilateReduce for module lattices: images and primitivity of lattices
-/

open Finset InnerProductSpace Submodule

namespace U12Q2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma mem_img {T : E →ₗ[ℝ] E} {Λ : Submodule ℤ E} {x : E} : x ∈ img T Λ ↔ ∃ y ∈ Λ, T y = x := by
  unfold img; simp [Submodule.mem_map]

lemma img_le_img {T : E →ₗ[ℝ] E} {Λ Λ' : Submodule ℤ E} (h : Λ ≤ Λ') : img T Λ ≤ img T Λ' := by
  intro x hx; obtain ⟨y, hy, rfl⟩ := mem_img.1 hx; exact mem_img.2 ⟨y, h hy, rfl⟩

lemma img_comp (f g : E →ₗ[ℝ] E) (Λ : Submodule ℤ E) : img (f ∘ₗ g) Λ = img f (img g Λ) := by
  ext x; simp only [mem_img, LinearMap.comp_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨g y, ⟨y, hy, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩

lemma img_refl (Λ : Submodule ℤ E) : img (LinearEquiv.refl ℝ E : E ≃ₗ[ℝ] E).toLinearMap Λ = Λ := by
  ext x; simp [mem_img]

lemma img_symm_img (A : E ≃ₗ[ℝ] E) (Λ : Submodule ℤ E) :
    img A.symm.toLinearMap (img A.toLinearMap Λ) = Λ := by
  ext x; simp only [mem_img]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
  · intro hx; exact ⟨A x, ⟨x, hx, rfl⟩, by simp⟩

lemma img_img_symm (A : E ≃ₗ[ℝ] E) (Λ : Submodule ℤ E) :
    img A.toLinearMap (img A.symm.toLinearMap Λ) = Λ := by
  ext x; simp only [mem_img]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
  · intro hx; exact ⟨A.symm x, ⟨x, hx, rfl⟩, by simp⟩

lemma img_lat (T : E →ₗ[ℝ] E) (B : ℕ → E) (r : ℕ) : img T (lat B r) = lat (fun i => T (B i)) r := by
  unfold img lat
  rw [Submodule.map_span, ← Set.image_comp]; rfl

lemma isBasis_comp {T : E →ₗ[ℝ] E} (hT : Function.Injective T) {B : ℕ → E} {r : ℕ} (h : IsBasis B r) :
    IsBasis (fun i => T (B i)) r := by
  have h' : LinearIndependent ℝ (fun i : Set.Iio r => B i) := h
  exact LinearIndependent.map' h' T (LinearMap.ker_eq_bot.2 hT)

lemma span_img (A : E ≃ₗ[ℝ] E) (Λ : Submodule ℤ E) (x : E) :
    x ∈ span ℝ (img A.toLinearMap Λ : Set E) ↔ A.symm x ∈ span ℝ (Λ : Set E) := by
  constructor
  · intro hx
    refine Submodule.span_induction (p := fun x _ => A.symm x ∈ span ℝ (Λ : Set E)) ?_ ?_ ?_ ?_ hx
    · intro y hy; obtain ⟨z, hz, rfl⟩ := mem_img.1 hy; simpa using subset_span hz
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro a x _ hx; rw [map_smul]; exact Submodule.smul_mem _ _ hx
  · intro hx
    have : A (A.symm x) ∈ span ℝ (img A.toLinearMap Λ : Set E) := by
      refine Submodule.span_induction (p := fun x _ => A x ∈ span ℝ (img A.toLinearMap Λ : Set E)) ?_ ?_ ?_ ?_ hx
      · intro y hy; exact subset_span (mem_img.2 ⟨y, hy, rfl⟩)
      · simp
      · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
      · intro a x _ hx; rw [map_smul]; exact Submodule.smul_mem _ _ hx
    simpa using this

lemma prim_img (A : E ≃ₗ[ℝ] E) {N M : Submodule ℤ E} (h : Prim N M) :
    Prim (img A.toLinearMap N) (img A.toLinearMap M) := by
  refine ⟨img_le_img h.1, ?_⟩
  intro x hx hxs
  obtain ⟨m, hm, rfl⟩ := mem_img.1 hx
  have := (span_img A N (A m)).1 hxs
  simp only [LinearEquiv.symm_apply_apply] at this
  exact mem_img.2 ⟨m, h.2 m hm this, rfl⟩

lemma prim_trans {N M L : Submodule ℤ E} (h1 : Prim N M) (h2 : Prim M L) : Prim N L := by
  refine ⟨h1.1.trans h2.1, fun x hx hxs => ?_⟩
  have : x ∈ span ℝ (M : Set E) := span_mono (fun y hy => h1.1 hy) hxs
  exact h1.2 x (h2.2 x hx this) hxs

lemma hasBasis_img {A : E ≃ₗ[ℝ] E} {X : Submodule ℤ E} (h : HasBasis X) : HasBasis (img A.toLinearMap X) := by
  obtain ⟨B, r, hB, rfl⟩ := h
  exact ⟨_, r, isBasis_comp A.injective hB, (img_lat _ _ _).symm⟩

lemma span_le_of_le {M N : Submodule ℤ E} (h : M ≤ N) : span ℝ (M : Set E) ≤ span ℝ (N : Set E) :=
  span_mono h

lemma finiteDimensional_span_lat (B : ℕ → E) (r : ℕ) : FiniteDimensional ℝ (span ℝ (lat B r : Set E)) := by
  unfold lat
  rw [Submodule.span_span_of_tower]
  exact FiniteDimensional.span_of_finite ℝ ((Set.finite_Iio r).image B)

lemma rk_le_of_le {B : ℕ → E} {r : ℕ} (hB : IsBasis B r) {N : Submodule ℤ E} (h : N ≤ lat B r) : rk N ≤ r := by
  have := finiteDimensional_span_lat B r
  have h2 := Submodule.finrank_mono (span_le_of_le h)
  have h3 := rk_lat hB
  unfold rk at *
  omega

end U12Q2
