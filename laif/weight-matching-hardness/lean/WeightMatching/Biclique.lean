import Mathlib

/-!
# The weight-matching objective of two hidden layers contains balanced bicliques

Two multilayer perceptrons with two hidden layers of width `n` have weight matrices
`W₁, W₂, W₃` and `W₁', W₂', W₃'`. Hidden units of the second network are permuted by `σ₁, σ₂`.
Up to terms that do not depend on the permutations, the inner product of the two weight
vectors is `⟨W₂, P₂ W₂' P₁ᵀ⟩`. Here the matrix `A` plays the role of `W₂` and the block matrix
`block n k` the role of `W₂'`.
-/

open Finset

namespace WeightMatching

/-- Entrywise inner product of two square matrices. -/
def inner {n : ℕ} (A B : Fin n → Fin n → ℕ) : ℕ := ∑ a, ∑ b, A a b * B a b

/-- Rows permuted by `σ`, columns permuted by `τ`: the matrix `P_σ B P_τᵀ`. -/
def permuted {n : ℕ} (B : Fin n → Fin n → ℕ) (σ τ : Equiv.Perm (Fin n)) : Fin n → Fin n → ℕ :=
  fun a b => B (σ.symm a) (τ.symm b)

/-- The `k × k` all-ones block in the upper left corner. -/
def block (n k : ℕ) : Fin n → Fin n → ℕ := fun i j => if i.val < k ∧ j.val < k then 1 else 0

/-- The inner product with a permuted matrix, written over the original index set. -/
theorem inner_permuted {n : ℕ} (A B : Fin n → Fin n → ℕ) (σ τ : Equiv.Perm (Fin n)) :
    inner A (permuted B σ τ) = ∑ i, ∑ j, A (σ i) (τ j) * B i j := by
  unfold inner permuted
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp τ]
  simp

/-- Overlap of `A` with the block after permuting rows by `σ` and columns by `τ`. -/
def overlap {n : ℕ} (k : ℕ) (A : Fin n → Fin n → ℕ) (σ τ : Equiv.Perm (Fin n)) : ℕ :=
  inner A (permuted (block n k) σ τ)

theorem overlap_eq {n : ℕ} (k : ℕ) (A : Fin n → Fin n → ℕ) (σ τ : Equiv.Perm (Fin n)) :
    overlap k A σ τ = ∑ i : Fin n, ∑ j : Fin n, if i.val < k ∧ j.val < k then A (σ i) (τ j) else 0 := by
  unfold overlap
  rw [inner_permuted]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold block
  split_ifs <;> simp

/-- The first `k` indices of `Fin n` number `k` when `k ≤ n`. -/
theorem card_lt (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.val < k)).card = k := by
  have := Fin.card_filter_val_lt (n := n) (m := k)
  rw [this]; exact Nat.min_eq_right hk

/-- The overlap as one sum over index pairs. -/
theorem overlap_eq' {n : ℕ} (k : ℕ) (A : Fin n → Fin n → ℕ) (σ τ : Equiv.Perm (Fin n)) :
    overlap k A σ τ = ∑ p : Fin n × Fin n, if p.1.val < k ∧ p.2.val < k then A (σ p.1) (τ p.2) else 0 := by
  rw [overlap_eq]
  exact (Fintype.sum_prod_type' _).symm

/-- The block has `k * k` cells. -/
theorem sum_block (n k : ℕ) (hk : k ≤ n) :
    (∑ p : Fin n × Fin n, if p.1.val < k ∧ p.2.val < k then 1 else 0 : ℕ) = k * k := by
  have h : (Finset.univ.filter (fun p : Fin n × Fin n => p.1.val < k ∧ p.2.val < k)) =
      (Finset.univ.filter (fun i : Fin n => i.val < k)) ×ˢ (Finset.univ.filter (fun i : Fin n => i.val < k)) := by
    ext p; simp
  rw [Finset.sum_boole, h, Finset.card_product, card_lt n k hk]
  simp

/-- A 0/1 matrix overlaps the `k × k` block in at most `k * k` cells. -/
theorem overlap_le {n k : ℕ} (hk : k ≤ n) (A : Fin n → Fin n → ℕ) (hA : ∀ a b, A a b ≤ 1)
    (σ τ : Equiv.Perm (Fin n)) : overlap k A σ τ ≤ k * k := by
  rw [overlap_eq', ← sum_block n k hk]
  refine Finset.sum_le_sum fun p _ => ?_
  split_ifs
  · exact hA _ _
  · exact le_rfl

/-- The overlap is `k * k` exactly when the cells of `A` at the permuted block are all ones. -/
theorem overlap_eq_iff {n k : ℕ} (hk : k ≤ n) (A : Fin n → Fin n → ℕ) (hA : ∀ a b, A a b ≤ 1)
    (σ τ : Equiv.Perm (Fin n)) :
    overlap k A σ τ = k * k ↔ ∀ i j : Fin n, i.val < k → j.val < k → A (σ i) (τ j) = 1 := by
  rw [overlap_eq', ← sum_block n k hk]
  have hle : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin n)),
      (if p.1.val < k ∧ p.2.val < k then A (σ p.1) (τ p.2) else 0) ≤
        (if p.1.val < k ∧ p.2.val < k then 1 else 0) := by
    intro p _; split_ifs
    · exact hA _ _
    · exact le_rfl
  rw [Finset.sum_eq_sum_iff_of_le hle]
  constructor
  · intro h i j hi hj
    have := h (i, j) (Finset.mem_univ _)
    simpa [hi, hj] using this
  · intro h p _
    by_cases hp : p.1.val < k ∧ p.2.val < k
    · simp [hp, h p.1 p.2 hp.1 hp.2]
    · simp [hp]

/-- A permutation sending the first `k` indices into a given `k`-set. -/
theorem exists_perm_into {n k : ℕ} (hk : k ≤ n) (S : Finset (Fin n)) (hS : S.card = k) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, i.val < k → σ i ∈ S := by
  have hc : Fintype.card {x : Fin n // x.val < k} = Fintype.card {x : Fin n // x ∈ S} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, card_lt n k hk]
    simp [hS]
  let e : {x : Fin n // x.val < k} ≃ {x : Fin n // x ∈ S} := Fintype.equivOfCardEq hc
  refine ⟨e.extendSubtype, fun i hi => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e i hi]
  exact (e ⟨i, hi⟩).2

/-- **Core of the reduction.** For a 0/1 matrix `A`, some pair of permutations makes `A` overlap the
`k × k` block in `k * k` cells if and only if `A` has a `k × k` all-ones submatrix, i.e. the
bipartite graph with biadjacency matrix `A` contains the balanced biclique `K_{k,k}`. -/
theorem exists_overlap_iff_biclique {n k : ℕ} (hk : k ≤ n) (A : Fin n → Fin n → ℕ)
    (hA : ∀ a b, A a b ≤ 1) :
    (∃ σ τ : Equiv.Perm (Fin n), overlap k A σ τ = k * k) ↔
      ∃ S T : Finset (Fin n), S.card = k ∧ T.card = k ∧ ∀ a ∈ S, ∀ b ∈ T, A a b = 1 := by
  constructor
  · rintro ⟨σ, τ, h⟩
    rw [overlap_eq_iff hk A hA] at h
    refine ⟨(Finset.univ.filter (fun i : Fin n => i.val < k)).image σ,
      (Finset.univ.filter (fun i : Fin n => i.val < k)).image τ, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ σ.injective, card_lt n k hk]
    · rw [Finset.card_image_of_injective _ τ.injective, card_lt n k hk]
    · intro a ha b hb
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      obtain ⟨i, hi, rfl⟩ := ha
      obtain ⟨j, hj, rfl⟩ := hb
      exact h i j hi hj
  · rintro ⟨S, T, hS, hT, h⟩
    obtain ⟨σ, hσ⟩ := exists_perm_into hk S hS
    obtain ⟨τ, hτ⟩ := exists_perm_into hk T hT
    exact ⟨σ, τ, (overlap_eq_iff hk A hA σ τ).2 fun i j hi hj => h _ (hσ i hi) _ (hτ j hj)⟩

/-- Content: the all-ones matrix reaches `k * k`, so the bound of `overlap_le` is attained. -/
example (n k : ℕ) (hk : k ≤ n) : ∃ σ τ : Equiv.Perm (Fin n), overlap k (fun _ _ => 1) σ τ = k * k :=
  ⟨1, 1, (overlap_eq_iff hk _ (fun _ _ => le_rfl) 1 1).2 fun _ _ _ _ => rfl⟩

/-- Content: the zero matrix never reaches `k * k` for `k ≥ 1`, so the notion can fail. -/
example (n k : ℕ) (hk : k ≤ n) (hk1 : 1 ≤ k) :
    ¬ ∃ σ τ : Equiv.Perm (Fin n), overlap k (fun _ _ => 0) σ τ = k * k := by
  rintro ⟨σ, τ, h⟩
  rw [overlap_eq_iff hk _ (fun _ _ => Nat.zero_le _)] at h
  have := h ⟨0, by omega⟩ ⟨0, by omega⟩ (by simp; omega) (by simp; omega)
  simp at this

end WeightMatching
