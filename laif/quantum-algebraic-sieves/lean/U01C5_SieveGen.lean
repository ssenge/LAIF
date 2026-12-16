import Mathlib
import U01C5_SieveNV

/-!
The generic sieve polynomial over the field with two elements: non-vanishing and degree.
-/

namespace U01C5

open Finset MvPolynomial
open scoped Classical

noncomputable section

variable {U : Type*} [Fintype U] [LinearOrder U]
variable {L : Type*} [Fintype L]

/-- Variables: `x_A`, `y_S`, `z_{u,l}`. -/
abbrev Var (U L : Type*) := Finset U ⊕ Finset U ⊕ (U × L)

/-- The generic sieve polynomial. -/
def Qgen (R : Type*) [CommRing R] [CharP R 2] (F : Finset (Finset U)) (U1 : Finset U) (p0 p1 p2 : ℕ) : MvPolynomial (Var U L) R :=
  Qc F U1 p0 p1 p2 (fun A => X (Sum.inl A)) (fun T => X (Sum.inr (Sum.inl T)))
    (fun u l => X (Sum.inr (Sum.inr (u, l))))

lemma map_Qc {R R' : Type*} [CommRing R] [CharP R 2] [CommRing R'] [CharP R' 2] (f : R →+* R')
    (F : Finset (Finset U)) (U1 : Finset U) (p0 p1 p2 : ℕ)
    (x y : Finset U → R) (z : U → L → R) :
    f (Qc F U1 p0 p1 p2 x y z) = Qc F U1 p0 p1 p2 (fun A => f (x A)) (fun T => f (y T))
      (fun u l => f (z u l)) := by
  simp [Qc, psi, lsum, yw, map_sum, map_prod, map_mul, map_pow]

/-- The generic sieve polynomial is nonzero when a packing of the type exists. -/
theorem Qgen_ne_zero (R : Type*) [CommRing R] [CharP R 2] [Nontrivial R] (F : Finset (Finset U)) (U1 : Finset U) (p0 p1 p2 : ℕ)
    (hF : ∀ A ∈ F, A.card = 4) (hL : Fintype.card L = 4 * p0 + 3 * p1 + 2 * p2)
    (𝒜 : Finset (Finset U)) (hP : PackingData F U1 p0 p1 p2 𝒜) :
    Qgen R (L := L) F U1 p0 p1 p2 ≠ 0 := by
  obtain ⟨ι, hι⟩ := exists_pre F U1 p0 p1 p2 𝒜 hP
  obtain ⟨z, hz⟩ := Qc_indicator (R := R) F U1 p0 p1 p2 hF hL 𝒜 ι hP hι
  intro h0
  let a : Var U L → R := fun v => match v with
    | Sum.inl A => xstar R 𝒜 A
    | Sum.inr (Sum.inl T) => ystar R U1 ι T
    | Sum.inr (Sum.inr (u, l)) => z u l
  have := map_Qc (MvPolynomial.eval a) F U1 p0 p1 p2 (fun A => (X (Sum.inl A) : MvPolynomial (Var U L) R))
    (fun T => X (Sum.inr (Sum.inl T))) (fun u l => X (Sum.inr (Sum.inr (u, l))))
  have hQ : MvPolynomial.eval a (Qgen R (L := L) F U1 p0 p1 p2) = 1 := by
    unfold Qgen
    rw [this]
    simpa [a] using hz
  rw [h0] at hQ
  simp at hQ

lemma totalDegree_X_sq {R : Type*} [CommRing R] [Nontrivial R] (v : Var U L) :
    ((X v : MvPolynomial (Var U L) R) ^ 2).totalDegree ≤ 2 := by
  refine (totalDegree_pow _ _).trans ?_
  rw [totalDegree_X]

/-- Total degree of the generic sieve polynomial. -/
theorem Qgen_totalDegree_le (R : Type*) [CommRing R] [CharP R 2] [Nontrivial R] (F : Finset (Finset U)) (U1 : Finset U) (p0 p1 p2 : ℕ)
    (hF : ∀ A ∈ F, A.card = 4) (hL : Fintype.card L = 4 * p0 + 3 * p1 + 2 * p2) :
    (Qgen R (L := L) F U1 p0 p1 p2).totalDegree ≤
      2 * (p0 + p1 + p2) + 2 * U1.card + 2 * (4 * p0 + 3 * p1 + 2 * p2) := by
  unfold Qgen Qc
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun q hq => ?_)
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hq
  obtain ⟨_, hpre⟩ := hq
  refine (totalDegree_mul _ _).trans ?_
  refine add_le_add ((totalDegree_mul _ _).trans (add_le_add ?_ ?_)) ?_
  · refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ A ∈ q.1, ((X (Sum.inl A) : MvPolynomial (Var U L) R) ^ 2).totalDegree
        ≤ ∑ A ∈ q.1, 2 := Finset.sum_le_sum fun A _ => totalDegree_X_sq _
      _ = 2 * q.1.card := by rw [Finset.sum_const]; simp [mul_comm]
      _ = 2 * (p0 + p1 + p2) := by rw [pre_card F U1 p0 p1 p2 q.1 q.2 hpre]
  · unfold yw
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i ∈ U1.filter (fun i => i ≤ q.2 i),
          ((X (Sum.inr (Sum.inl {i, q.2 i})) : MvPolynomial (Var U L) R) ^ 2).totalDegree
        ≤ ∑ i ∈ U1.filter (fun i => i ≤ q.2 i), 2 := Finset.sum_le_sum fun A _ => totalDegree_X_sq _
      _ = 2 * (U1.filter (fun i => i ≤ q.2 i)).card := by rw [Finset.sum_const]; simp [mul_comm]
      _ ≤ 2 * U1.card := Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)
  · unfold psi
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun J _ => ?_)
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ d ∈ slots U1 q.1, (lsum (fun u l => (X (Sum.inr (Sum.inr (u, l))) :
          MvPolynomial (Var U L) R)) J d.2).totalDegree
        ≤ ∑ d ∈ slots U1 q.1, 2 := by
          refine Finset.sum_le_sum fun d _ => ?_
          unfold lsum
          exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ => totalDegree_X_sq _)
      _ = 2 * (slots U1 q.1).card := by rw [Finset.sum_const]; simp [mul_comm]
      _ = 2 * (4 * p0 + 3 * p1 + 2 * p2) := by
          rw [pre_slots_card F U1 p0 p1 p2 hF q.1 q.2 hpre]

end

end U01C5
