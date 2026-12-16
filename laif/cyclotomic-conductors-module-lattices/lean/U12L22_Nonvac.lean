import Mathlib
import CycA
import CycF
import U12L22_Main

/-!
# Lemma 22: non-vacuity

The lattice `Z` with `ζ = id` is a module lattice of conductor `1` and rank `1`. For `q = 2` all hypotheses of
Lemma 22 hold, the conclusions are nontrivial, and (b) fails for a generator tuple whose determinant is not
prime to `q`.
-/

open Polynomial Finset

namespace U12L22

noncomputable section

/-- The lattice `Z` with the product form. -/
def Zlat : CycA.EucLat where
  Λ := ℤ
  B := (LinearMap.mul ℤ ℤ).compr₂ (Int.castAddHom ℚ).toIntLinearMap
  symm := fun x y => by simp [mul_comm]
  pos := fun x hx => by
    simp only [LinearMap.compr₂_apply, LinearMap.mul_apply']
    have : (x : ℚ) ≠ 0 := by exact_mod_cast hx
    simpa using mul_self_pos.2 this

/-- `Z` with `ζ = id` is a module lattice of conductor `1` and rank `1`. -/
def Zmod1 : CycA.ModLat Zlat 1 1 where
  ζ := LinearMap.id
  iso := fun _ _ => rfl
  root := by simp [cyclotomic_one, Module.End.one_eq_id]
  rank := by
    show Module.finrank ℤ ℤ = 1 * Nat.totient 1
    simp

instance : NeZero (1 : ℕ) := ⟨one_ne_zero⟩

instance : Unique (Fin (Nat.totient 1)) := by rw [Nat.totient_one]; infer_instance

instance : Unique (Fin 1 × Fin (Nat.totient 1)) :=
  ⟨⟨(0, default)⟩, fun a => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

/-- A `Z`-basis of `Z` indexed by `Fin 1 × Fin (φ 1)`. -/
def Zbasis : Module.Basis (Fin 1 × Fin (Nat.totient 1)) ℤ Zlat.Λ :=
  Module.Basis.singleton _ ℤ

lemma det_one : (Dmat Zmod1 Zbasis (fun _ => (1 : ℤ))).det = 1 := by
  rw [Matrix.det_unique]
  simp only [Dmat, Matrix.of_apply]
  show ((Module.Basis.singleton (Fin 1 × Fin (Nat.totient 1)) ℤ).repr ((1:ℤ))) default = 1
  first | rfl | exact Module.Basis.singleton_repr _ _ _ _

lemma det_zero : (Dmat Zmod1 Zbasis (fun _ => (0 : ℤ))).det = 0 := by
  rw [Matrix.det_unique]
  simp only [Dmat, Matrix.of_apply]
  show ((Module.Basis.singleton (Fin 1 × Fin (Nat.totient 1)) ℤ).repr ((0:ℤ))) default = 0
  first | rfl | exact Module.Basis.singleton_repr _ _ _ _

instance : NeZero (2 : ℕ) := ⟨two_ne_zero⟩

/-- The hypotheses of Lemma 22 hold for `Z`, `q = 2`, and (b) gives a bijection. -/
theorem lemma22_instance :
    IsCoprime (Dmat Zmod1 Zbasis (fun _ => (1 : ℤ))).det ((2 : ℕ) : ℤ) ∧
    Function.Bijective (Psi Zmod1 2 (fun i => toR Zmod1 ((fun _ => (1 : ℤ)) i))) ∧
    Nonempty (MQ Zmod1 2 ≃ₗ[Rq 1 2] (Fin 1 → Rq 1 2)) := by
  have h1 : IsCoprime (Dmat Zmod1 Zbasis (fun _ => (1 : ℤ))).det ((2 : ℕ) : ℤ) := by
    rw [det_one]; exact isCoprime_one_left
  have := lemma22 (L := Zlat) (c := 1) (k := 1) 2 le_rfl Zmod1 Zbasis
  exact ⟨h1, this.2.2.2.2.2 _ h1, this.1⟩

/-- Without the coprimality hypothesis the conclusion of (b) fails: for `g = 0` the
determinant is `0`, which is not prime to `2`. -/
lemma not_coprime_zero : ¬ IsCoprime (Dmat Zmod1 Zbasis (fun _ => (0 : ℤ))).det ((2 : ℕ) : ℤ) := by
  rw [det_zero]
  intro h
  rw [isCoprime_zero_left] at h
  have := Int.isUnit_iff.1 h
  norm_num at this

lemma psi_zero [NeZero c] (M : CycA.ModLat L c k) (q : ℕ) : psi M q (0 : RMod M) = 0 := by
  ext x
  show Submodule.Quotient.mk (psi0 M q 0 x) = 0
  have : psi0 M q 0 x = 0 := Subtype.ext (by
    show (x : RQ c) • locQ M (0 : RMod M) = 0
    simp)
  rw [this]; rfl

instance nontrivialQinv : Nontrivial (QinvQuot (fR 1) 2) := by
  have h : Nontrivial (Rq 1 2) := by
    rw [← Finite.one_lt_card_iff_nontrivial]
    rw [natCard_Rq (c := 1) 2]; norm_num
  exact (thetaR_bijective (c := 1) 2 two_ne_zero).1.nontrivial

/-- Without the coprimality hypothesis, the map in (b) is not injective, for `g = 0`. -/
theorem lemma22b_fails_without_coprime :
    ¬ IsCoprime (Dmat Zmod1 Zbasis (fun _ => (0 : ℤ))).det ((2 : ℕ) : ℤ) ∧
    ¬ Function.Bijective (Psi Zmod1 2 (fun i => toR Zmod1 ((fun _ => (0 : ℤ)) i))) := by
  refine ⟨not_coprime_zero, fun hb => ?_⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne (QinvQuot (fR 1) 2)
  have h0 : ∀ x : Fin 1 → QinvQuot (fR 1) 2,
      Psi Zmod1 2 (fun i => toR Zmod1 ((fun _ => (0 : ℤ)) i)) x = 0 := by
    intro x
    have h : (fun i : Fin 1 => toR Zmod1 ((fun _ => (0 : ℤ)) i)) = fun _ => (0 : RMod Zmod1) := rfl
    rw [h]
    simp [Psi, psi_zero]
  have := hb.1 (a₁ := fun _ => a) (a₂ := fun _ => b) (by rw [h0, h0])
  exact hab (congrFun this 0)

open Classical in
/-- The proportion in Lemma 13(b) is at most `1`, so no bound above `1` can hold:
dropping the hypothesis `Lemma13b` from the last clause of the main theorem gives a false
statement. -/
lemma lemma13b_two_false (A : Type*) [CommRing A] [Fintype A] [Nonempty A] (k : ℕ) :
    ¬ CycF.Lemma13b A k 2 := by
  intro h
  unfold CycF.Lemma13b at h
  have hpos : (0 : ℝ) < (Fintype.card A : ℝ) ^ (k * k) := by positivity
  rw [le_div_iff₀ hpos] at h
  have hle : ((Finset.univ.filter fun G : Matrix (Fin k) (Fin k) A => IsUnit G.det).card : ℝ) ≤
      (Fintype.card A : ℝ) ^ (k * k) := by
    have := Finset.card_filter_le (Finset.univ : Finset (Matrix (Fin k) (Fin k) A))
      (fun G => IsUnit G.det)
    have hc : Fintype.card (Matrix (Fin k) (Fin k) A) = Fintype.card A ^ (k * k) := by
      show Fintype.card (Fin k → Fin k → A) = _
      simp [Fintype.card_fun, pow_mul]
    rw [Finset.card_univ, hc] at this
    exact_mod_cast this
  linarith

open Classical in
/-- The hypothesis `Lemma13b` is satisfiable with a positive bound, for `R_2` over `Z`. -/
lemma lemma13b_satisfiable : ∃ bound : ℝ, 0 < bound ∧ CycF.Lemma13b (Rq 1 2) 1 bound := by
  refine ⟨_, ?_, le_refl _⟩
  have h1 : 0 < (Finset.univ.filter fun G : Matrix (Fin 1) (Fin 1) (Rq 1 2) => IsUnit G.det).card :=
    Finset.card_pos.2 ⟨1, by simp⟩
  have h2 : (0 : ℝ) < (Fintype.card (Rq 1 2) : ℝ) ^ (1 * 1) := by
    have : 0 < Fintype.card (Rq 1 2) := Fintype.card_pos
    positivity
  positivity

end

end U12L22
