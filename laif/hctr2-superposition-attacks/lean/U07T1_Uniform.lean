import Mathlib

/-!
# Uniformity of a permutation under a derived key

An ideal cipher with key set `Kk` and block set `B` is a function `P : Kk → Perm B`, drawn
uniformly. A derived key `F L (P L)` depends on the master key `L` and on the permutation under `L`
only. If the derived key differs from `L`, the permutation under it is uniform and independent:
for every set `A` of permutations, the number of pairs `(L, P)` with `F L (P L) ≠ L` and
`P (F L (P L)) ∈ A` is at most `|A| / (card B)!` times the number of all pairs.
-/

open Finset

namespace U07T1

variable {Kk B : Type*} [Fintype Kk] [DecidableEq Kk] [Fintype B] [DecidableEq B]

/-- Number of ideal ciphers with prescribed permutation `π` at key `L` and a permutation in `A`
at another key `k`. -/
theorem card_two_keys (L k : Kk) (hne : k ≠ L) (π : Equiv.Perm B) (A : Finset (Equiv.Perm B)) :
    (univ.filter fun P : Kk → Equiv.Perm B => P L = π ∧ P k ∈ A).card =
      A.card * (Fintype.card B).factorial ^ (Fintype.card Kk - 2) := by
  classical
  let g : Kk → Equiv.Perm B → ℕ := fun i x =>
    if i = L then (if x = π then 1 else 0) else if i = k then (if x ∈ A then 1 else 0) else 1
  have h1 : (univ.filter fun P : Kk → Equiv.Perm B => P L = π ∧ P k ∈ A).card =
      ∑ P : Kk → Equiv.Perm B, ∏ i, g i (P i) := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl (fun P _ => ?_)
    by_cases h : P L = π ∧ P k ∈ A
    · rw [if_pos h]
      symm
      refine Finset.prod_eq_one (fun i _ => ?_)
      by_cases hi : i = L
      · subst hi; simp [g, h.1]
      · by_cases hk : i = k
        · subst hk; simp [g, hi, h.2]
        · simp [g, hi, hk]
    · rw [if_neg h]
      symm
      obtain h | h := not_and_or.1 h
      · exact Finset.prod_eq_zero (Finset.mem_univ L) (by simp [g, h])
      · exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [g, hne, h])
  have h2 : ∑ P : Kk → Equiv.Perm B, ∏ i, g i (P i) = ∏ i, ∑ x : Equiv.Perm B, g i x := by
    rw [Finset.prod_univ_sum]
    simp [Fintype.piFinset_univ]
  have h3 : ∀ i, ∑ x : Equiv.Perm B, g i x =
      if i = L then 1 else if i = k then A.card else (Fintype.card B).factorial := by
    intro i
    by_cases hi : i = L
    · simp [g, hi]
    · by_cases hk : i = k
      · simp [g, hi, hk, Finset.sum_boole]
      · simp [g, hi, hk, Fintype.card_perm]
  rw [h1, h2]
  simp_rw [h3]
  have hL : L ∈ (univ : Finset Kk) := mem_univ _
  rw [← Finset.mul_prod_erase _ _ hL]
  have hk' : k ∈ (univ : Finset Kk).erase L := by simp [hne]
  rw [← Finset.mul_prod_erase _ _ hk']
  have e1 : ∀ i ∈ ((univ : Finset Kk).erase L).erase k,
      (if i = L then 1 else if i = k then A.card else (Fintype.card B).factorial) =
        (Fintype.card B).factorial := by
    intro i hi
    simp only [Finset.mem_erase] at hi
    simp [hi.1, hi.2.1]
  rw [Finset.prod_congr rfl e1, Finset.prod_const]
  have hc : (((univ : Finset Kk).erase L).erase k).card = Fintype.card Kk - 2 := by
    rw [Finset.card_erase_of_mem hk', Finset.card_erase_of_mem hL, Finset.card_univ]; omega
  simp [hc, hne]

/-- **Uniformity of the permutation under a derived key.** -/
theorem derived_uniform (F : Kk → Equiv.Perm B → Kk) (A : Finset (Equiv.Perm B)) :
    (univ.filter fun ω : Kk × (Kk → Equiv.Perm B) =>
        F ω.1 (ω.2 ω.1) ≠ ω.1 ∧ ω.2 (F ω.1 (ω.2 ω.1)) ∈ A).card *
        (Fintype.card B).factorial ≤
      A.card * Fintype.card (Kk × (Kk → Equiv.Perm B)) := by
  classical
  set N := (Fintype.card B).factorial with hN
  set m := Fintype.card Kk with hm
  have hcardΩ : Fintype.card (Kk × (Kk → Equiv.Perm B)) = m * N ^ m := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_perm]
  set Bad := (univ.filter fun ω : Kk × (Kk → Equiv.Perm B) =>
        F ω.1 (ω.2 ω.1) ≠ ω.1 ∧ ω.2 (F ω.1 (ω.2 ω.1)) ∈ A) with hBad
  have hfib : ∀ L : Kk, (univ.filter fun P : Kk → Equiv.Perm B =>
        F L (P L) ≠ L ∧ P (F L (P L)) ∈ A).card ≤ N * (A.card * N ^ (m - 2)) := by
    intro L
    rw [Finset.card_eq_sum_card_fiberwise (f := fun P : Kk → Equiv.Perm B => P L)
      (t := (univ : Finset (Equiv.Perm B))) (fun _ _ => mem_univ _)]
    have hle : ∀ π : Equiv.Perm B, ((univ.filter fun P : Kk → Equiv.Perm B =>
        F L (P L) ≠ L ∧ P (F L (P L)) ∈ A).filter (fun P => P L = π)).card ≤
        A.card * N ^ (m - 2) := by
      intro π
      by_cases h : F L π = L
      · have : ((univ.filter fun P : Kk → Equiv.Perm B =>
            F L (P L) ≠ L ∧ P (F L (P L)) ∈ A).filter (fun P => P L = π)) = ∅ := by
          ext P
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          rintro ⟨⟨h1, -⟩, h2⟩
          exact h1 (by rw [h2]; exact h)
        rw [this]; simp
      · rw [← card_two_keys L (F L π) h π A]
        apply Finset.card_le_card
        intro P hP
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
        obtain ⟨⟨-, h2⟩, h3⟩ := hP
        subst h3
        exact ⟨rfl, h2⟩
    calc _ ≤ ∑ π : Equiv.Perm B, A.card * N ^ (m - 2) := Finset.sum_le_sum (fun π _ => hle π)
      _ = N * (A.card * N ^ (m - 2)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, smul_eq_mul]
  have hBadEq : Bad.card = ∑ L : Kk, (univ.filter fun P : Kk → Equiv.Perm B =>
        F L (P L) ≠ L ∧ P (F L (P L)) ∈ A).card := by
    rw [hBad, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun L _ => ?_)
    rw [Finset.card_filter]
  have hbound : Bad.card ≤ m * (N * (A.card * N ^ (m - 2))) := by
    rw [hBadEq]
    calc _ ≤ ∑ L : Kk, N * (A.card * N ^ (m - 2)) := Finset.sum_le_sum (fun L _ => hfib L)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [hcardΩ]
  by_cases hm2 : 2 ≤ m
  · calc Bad.card * N ≤ m * (N * (A.card * N ^ (m - 2))) * N := Nat.mul_le_mul_right _ hbound
      _ = A.card * (m * N ^ m) := by
        have : N ^ m = N ^ (m - 2) * N * N := by
          rw [← pow_succ, ← pow_succ, ← Nat.sub_add_cancel hm2]; simp
        rw [this]; ring
  · have : Bad = ∅ := by
      ext ω
      simp only [hBad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      rintro ⟨h1, -⟩
      have hm' : 2 ≤ Fintype.card Kk := by
        rw [← hm]
        exact Fintype.one_lt_card_iff.2 ⟨_, _, h1⟩
      exact hm2 hm'
    rw [this]; simp

end U07T1
