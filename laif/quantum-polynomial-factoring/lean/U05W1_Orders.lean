import U05W1_Count

/-!
# The shape statistic as a function of coefficient vectors over `Fin q`
-/

open Polynomial

namespace U05W1

/-- A field with `q` elements. -/
structure FData (q : ℕ) where
  F : Type
  [fld : Field F]
  [fin : Fintype F]
  card : Fintype.card F = q

theorem fdata_nonempty {q : ℕ} (hq : IsPrimePow q) : Nonempty (FData q) := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Finite (GaloisField p k) := inferInstance
  letI : Fintype (GaloisField p k) := Fintype.ofFinite _
  refine ⟨⟨GaloisField p k, ?_⟩⟩
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card p k hk.ne'

open scoped Classical in
/-- Chosen field of order `q`. -/
noncomputable def fieldOf (q : ℕ) (hq : IsPrimePow q) : FData q := Classical.choice (fdata_nonempty hq)

/-- Chosen bijection `Fin q ≃ F`. -/
noncomputable def idx {q : ℕ} (D : FData q) : Fin q ≃ D.F :=
  letI := D.fin
  Fintype.equivOfCardEq ((Fintype.card_fin q).trans D.card.symm)

open scoped Classical in
/-- The lcm of the parts of the factorization shape of `X^n + Σ x_i X^i` over a field of order `q`
(identified with `Fin q`); the value is `1` when `q` is not a prime power. -/
noncomputable def shapeOrders : U05CM.ShapeOrders := fun n q x =>
  if h : IsPrimePow q then
    letI := (fieldOf q h).fld
    lcmParts (shapeMultiset (polyOf n (fun i => idx (fieldOf q h) (x i))))
  else 1

theorem shapeOrders_of_pow {n q : ℕ} (hq : IsPrimePow q) (x : Fin n → Fin q) :
    letI := (fieldOf q hq).fld
    shapeOrders n q x = lcmParts (shapeMultiset (polyOf n (fun i => idx (fieldOf q hq) (x i)))) := by
  unfold shapeOrders
  rw [dif_pos hq]

theorem count_shapeOrders {n q : ℕ} (hq : IsPrimePow q) (τ : ℝ) :
    letI := (fieldOf q hq).fld
    letI := (fieldOf q hq).fin
    ((Finset.univ.filter fun x : Fin n → Fin q =>
        U05CM.cutoff n τ < Real.log (shapeOrders n q x)).card : ℝ) =
      (q : ℝ) ^ n * ∑ l ∈ Phi n τ, w n (fieldOf q hq).F l := by
  classical
  letI := (fieldOf q hq).fld
  letI := (fieldOf q hq).fin
  have h1 := count_by_shape (fieldOf q hq).F n τ
  have hcard : (Fintype.card (fieldOf q hq).F : ℝ) = q := by
    rw [(fieldOf q hq).card]
  rw [hcard] at h1
  rw [← h1]
  congr 1
  let E : (Fin n → Fin q) ≃ (Fin n → (fieldOf q hq).F) := Equiv.arrowCongr (Equiv.refl _) (idx (fieldOf q hq))
  refine Finset.card_equiv E ?_
  intro x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, shapeOrders_of_pow hq, U05CM.cutoff]
  rfl

end U05W1
