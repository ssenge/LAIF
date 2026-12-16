import Mathlib

/-!
Tools for the run statement of the algebraic sieves: the zero test over a finite field, the
pairing lemma, the label sieve and the sum of distinct monomials, all in characteristic two.
-/

open Finset MvPolynomial

namespace U01C10

section ZeroTest

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Zero test over an arbitrary finite index type: a nonzero polynomial of total degree at most `D`
vanishes at at most a `D / |F|` fraction of the points of `F ^ σ`. -/
theorem zero_test (Q : MvPolynomial σ F) (hQ : Q ≠ 0) :
    ((Finset.univ.filter (fun p : σ → F => eval p Q = 0)).card : ℚ≥0)
      / ((Fintype.card F : ℚ≥0) ^ Fintype.card σ) ≤ (Q.totalDegree : ℚ≥0) / Fintype.card F := by
  classical
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let Q' : MvPolynomial (Fin (Fintype.card σ)) F := rename e Q
  have hQ' : Q' ≠ 0 := by
    intro h
    exact hQ ((rename_injective e e.injective) (by simpa [Q'] using h))
  have key := MvPolynomial.schwartz_zippel_totalDegree hQ' (Finset.univ : Finset F)
  have hdeg : (Q'.totalDegree : ℚ≥0) ≤ Q.totalDegree := by
    exact_mod_cast totalDegree_rename_le e Q
  have key2 : _ ≤ (Q.totalDegree : ℚ≥0) / (Finset.univ : Finset F).card :=
    key.trans (by gcongr)
  have hcard : (Finset.univ.filter (fun p : σ → F => eval p Q = 0)).card =
      (Fintype.piFinset (fun _ : Fin (Fintype.card σ) => (Finset.univ : Finset F)) |>.filter
        (fun f => eval f Q' = 0)).card := by
    refine Finset.card_bij (fun p _ => fun i => p (e.symm i)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
        implies_true] at hp ⊢
      have : eval (fun i => p (e.symm i)) Q' = eval p Q := by
        have h2 : (fun i => p (e.symm i)) ∘ e = p := by funext s; simp
        simp only [Q', eval_rename, h2]
      simpa [this] using hp
    · intro p _ q _ h
      funext s
      have := congrFun h (e s)
      simpa using this
    · intro f hf
      refine ⟨fun s => f (e s), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
          implies_true] at hf ⊢
        have : eval f Q' = eval (fun s => f (e s)) Q := by
          simp only [Q', eval_rename]; rfl
        simpa [this] using hf
      · funext i; simp
  rw [hcard]
  simpa using key2

end ZeroTest

section Pairing

variable {R B : Type*} [CommRing B] [CharP B 2]

/-- Pairing lemma: a sum over a finite set with a fixed point free involution preserving the summand
vanishes in characteristic two. -/
theorem pairing_sum (s : Finset R) (φ : R → R) (hmem : ∀ x ∈ s, φ x ∈ s)
    (hinv : ∀ x ∈ s, φ (φ x) = x) (hne : ∀ x ∈ s, φ x ≠ x) (m : R → B)
    (hm : ∀ x ∈ s, m (φ x) = m x) : ∑ x ∈ s, m x = 0 := by
  refine Finset.sum_involution (fun x _ => φ x) ?_ ?_ ?_ ?_
  · intro a ha
    rw [hm a ha, ← two_mul]
    have : (2 : B) = 0 := CharTwo.two_eq_zero
    simp [this]
  · intro a ha _; exact hne a ha
  · intro a ha; exact hmem a ha
  · intro a ha; exact hinv a ha

end Pairing

section LabelSieve

variable {K X B : Type*} [DecidableEq K] [CommRing B] [CharP B 2]

/-- Label sieve: summing over all subsets `I` of the label set `K` the terms whose label set avoids
`I` leaves exactly the terms whose label set is all of `K`. -/
theorem label_sieve (K' : Finset K) (Xs : Finset X) (S : X → Finset K) (hS : ∀ x ∈ Xs, S x ⊆ K')
    (m : X → B) :
    ∑ I ∈ K'.powerset, ∑ x ∈ Xs.filter (fun x => Disjoint (S x) I), m x
      = ∑ x ∈ Xs.filter (fun x => S x = K'), m x := by
  classical
  have h1 : ∀ I : Finset K, ∑ x ∈ Xs.filter (fun x => Disjoint (S x) I), m x
      = ∑ x ∈ Xs, if Disjoint (S x) I then m x else 0 := by
    intro I; rw [Finset.sum_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  have h2 : ∑ I ∈ K'.powerset, (if Disjoint (S x) I then m x else 0)
      = ((K' \ S x).powerset.card : ℕ) • m x := by
    rw [← Finset.sum_filter, Finset.sum_const]
    congr 2
    ext I
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2.symm⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2.symm⟩
  rw [h2, Finset.card_powerset]
  by_cases hk : S x = K'
  · simp [hk]
  · have hne : 0 < (K' \ S x).card := by
      rw [Finset.card_pos]
      refine Finset.sdiff_nonempty.mpr ?_
      intro hsub
      exact hk (Finset.Subset.antisymm (hS x hx) hsub)
    have : (2 : ℕ) ^ (K' \ S x).card • m x = 0 := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hne.ne'
      have h2 : (2 : B) = 0 := CharTwo.two_eq_zero
      rw [hj, nsmul_eq_mul]
      push_cast
      rw [pow_succ, h2]; simp
    simp [hk, this]

end LabelSieve

end U01C10
