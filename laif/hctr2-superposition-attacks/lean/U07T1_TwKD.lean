import Mathlib
import HctrE
import U07T1_Uniform

/-!
# Theorem 1 for HCTR2 with a derived key

The master key `L` is drawn from the key set `Kk = (Fin m → K)` (`m` blocks of `K`), the ideal
cipher is a uniform `P : Kk → Perm K`. For fixed distinct inputs `a_0, ..., a_{m-1}` the derived
key is the concatenation `F L π = (π a_0, ..., π a_{m-1})` where `π = P L`. Two properties are
used: the derived key depends on `(L, P L)` only, and `Pr[F L (P L) = L] ≤ 2^-127`.
Outside the bad set `{F L (P L) = L} ∪ {Δ(P_{F L (P L)}) ≥ 2n}`, of fraction below `2^-126`,
Simon's procedure recovers the hash key of the inner HCTR2 instance for every inner tweak.
-/

open Finset

namespace U07T1

section Counting
variable {Kk B : Type*} [Fintype Kk] [DecidableEq Kk] [Fintype B] [DecidableEq B]

/-- Number of ideal ciphers whose permutation at the key `L` lies in a set `A'`. -/
theorem card_one_key (L : Kk) (A' : Finset (Equiv.Perm B)) :
    (univ.filter fun P : Kk → Equiv.Perm B => P L ∈ A').card =
      A'.card * (Fintype.card B).factorial ^ (Fintype.card Kk - 1) := by
  classical
  let g : Kk → Equiv.Perm B → ℕ := fun i x => if i = L then (if x ∈ A' then 1 else 0) else 1
  have h1 : (univ.filter fun P : Kk → Equiv.Perm B => P L ∈ A').card =
      ∑ P : Kk → Equiv.Perm B, ∏ i, g i (P i) := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl (fun P _ => ?_)
    by_cases h : P L ∈ A'
    · rw [if_pos h]
      symm
      refine Finset.prod_eq_one (fun i _ => ?_)
      by_cases hi : i = L
      · subst hi; simp [g, h]
      · simp [g, hi]
    · rw [if_neg h]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ L) (by simp [g, h])
  have h2 : ∑ P : Kk → Equiv.Perm B, ∏ i, g i (P i) = ∏ i, ∑ x : Equiv.Perm B, g i x := by
    rw [Finset.prod_univ_sum]
    simp [Fintype.piFinset_univ]
  have h3 : ∀ i, ∑ x : Equiv.Perm B, g i x =
      if i = L then A'.card else (Fintype.card B).factorial := by
    intro i
    by_cases hi : i = L
    · simp [g, hi, Finset.sum_boole]
    · simp [g, hi, Fintype.card_perm]
  rw [h1, h2]
  simp_rw [h3]
  have hL : L ∈ (univ : Finset Kk) := mem_univ _
  rw [← Finset.mul_prod_erase _ _ hL]
  have e1 : ∀ i ∈ (univ : Finset Kk).erase L,
      (if i = L then A'.card else (Fintype.card B).factorial) = (Fintype.card B).factorial := by
    intro i hi
    simp [(Finset.mem_erase.1 hi).1]
  rw [Finset.prod_congr rfl e1, Finset.prod_const, Finset.card_erase_of_mem hL, Finset.card_univ]
  simp

/-- Counting the pairs `(L, P)` for which the derived key is `L` itself: if for every `L` the
fraction of `π` with `F L π = L` is at most `1/c`, so is the fraction of such pairs. -/
theorem derived_eq_count (F : Kk → Equiv.Perm B → Kk) (c : ℕ)
    (h : ∀ L, (univ.filter fun π : Equiv.Perm B => F L π = L).card * c ≤
      (Fintype.card B).factorial) :
    (univ.filter fun ω : Kk × (Kk → Equiv.Perm B) => F ω.1 (ω.2 ω.1) = ω.1).card * c ≤
      Fintype.card (Kk × (Kk → Equiv.Perm B)) := by
  classical
  set N := (Fintype.card B).factorial
  set m := Fintype.card Kk
  rcases isEmpty_or_nonempty Kk with hK | hK
  · have : (univ.filter fun ω : Kk × (Kk → Equiv.Perm B) => F ω.1 (ω.2 ω.1) = ω.1) = ∅ := by
      ext ω; exact (hK.false ω.1).elim
    rw [this]; simp
  have hm : 1 ≤ m := Fintype.card_pos
  have hcardΩ : Fintype.card (Kk × (Kk → Equiv.Perm B)) = m * N ^ m := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_perm]
  have hsum : (univ.filter fun ω : Kk × (Kk → Equiv.Perm B) => F ω.1 (ω.2 ω.1) = ω.1).card =
      ∑ L : Kk, (univ.filter fun π : Equiv.Perm B => F L π = L).card * N ^ (m - 1) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun L _ => ?_)
    rw [← card_one_key L (univ.filter fun π : Equiv.Perm B => F L π = L), Finset.card_filter]
    simp
  rw [hsum, hcardΩ, Finset.sum_mul]
  calc _ ≤ ∑ L : Kk, N * N ^ (m - 1) := by
        refine Finset.sum_le_sum (fun L _ => ?_)
        calc _ = ((univ.filter fun π : Equiv.Perm B => F L π = L).card * c) * N ^ (m - 1) := by ring
          _ ≤ N * N ^ (m - 1) := Nat.mul_le_mul_right _ (h L)
    _ = m * N ^ m := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← pow_succ' N (m - 1),
          Nat.sub_add_cancel hm]

end Counting


theorem combine_bounds (B1 B2 Ω : ℕ) (h1 : B1 * 2 ^ 127 ≤ Ω) (h2 : B2 * 2 ^ 460 < Ω) :
    (B1 + B2) * 2 ^ 126 < Ω := by
  have e1 : (2 : ℕ) ^ 127 = 2 * 2 ^ 126 := by rw [← pow_succ']
  have e2 : (2 : ℕ) ^ 460 = 2 ^ 126 * 2 ^ 334 := by rw [← pow_add]
  have hy : 2 ≤ (2 : ℕ) ^ 334 := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 334 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  rw [e1] at h1
  rw [e2] at h2
  generalize (2 : ℕ) ^ 126 = x at *
  generalize (2 : ℕ) ^ 334 = y at *
  nlinarith [Nat.zero_le (B2 * x)]

section Derivation
open SimonHCTR.Simon
variable {K : Type*} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]

/-- The derived key: the images of the fixed distinct inputs `a_i` under the permutation. -/
def derive {m : ℕ} (a : Fin m → K) (_L : Fin m → K) (π : Equiv.Perm K) : Fin m → K :=
  fun i => π (a i)

/-- The derived key equals the master key for at most a fraction `2^-127` of the permutations. -/
theorem derive_eq_le (hcard : Fintype.card K = 2 ^ 128) {m : ℕ} (hm : 1 ≤ m) (a : Fin m → K)
    (ha : Function.Injective a) (L : Fin m → K) :
    (univ.filter fun π : Equiv.Perm K => derive a L π = L).card * 2 ^ 127 ≤
      (Fintype.card K).factorial := by
  by_cases hL : Function.Injective L
  · have h1 := HctrA.card_perm_prescribed (V := K) a L ha hL
    have h2 : (univ.filter fun π : Equiv.Perm K => derive a L π = L) =
        univ.filter fun π : Equiv.Perm K => ∀ j, π (a j) = L j := by
      ext π; simp [derive, funext_iff]
    rw [h2]
    have h1' : (univ.filter fun π : Equiv.Perm K => ∀ j, π (a j) = L j).card ≤
        (Fintype.card K - Fintype.card (Fin m)).factorial := by convert h1
    refine le_trans (Nat.mul_le_mul h1' (le_refl (2 ^ 127))) ?_
    rw [Fintype.card_fin]
    have h3 : (Fintype.card K - m).factorial ≤ (Fintype.card K - 1).factorial :=
      Nat.factorial_le (by omega)
    have h4 : Fintype.card K = (Fintype.card K - 1) + 1 := by
      have : 0 < Fintype.card K := Fintype.card_pos
      omega
    calc _ ≤ (Fintype.card K - 1).factorial * 2 ^ 127 := Nat.mul_le_mul_right _ h3
      _ ≤ (Fintype.card K - 1).factorial * Fintype.card K := by
          apply Nat.mul_le_mul_left; rw [hcard]; exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
      _ = (Fintype.card K).factorial := by
          conv_rhs => rw [h4, Nat.factorial_succ, ← h4]
          ring
  · have : (univ.filter fun π : Equiv.Perm K => derive a L π = L) = ∅ := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h
      apply hL
      intro i j hij
      have h1 : π (a i) = π (a j) := by
        have := congrFun h i; have := congrFun h j; simp_all [derive]
      exact ha (π.injective h1)
    rw [this]; simp


/-- The bad set of HCTR2 with a derived key: the derived key equals the master key, or the derived
permutation has differential `Δ ≥ 2n`. -/
def BadD {m : ℕ} (a : Fin m → K) (ω : (Fin m → K) × ((Fin m → K) → Equiv.Perm K)) : Prop :=
  derive a ω.1 (ω.2 ω.1) = ω.1 ∨
    2 * 128 ≤ HctrC.deltaMax (ω.2 (derive a ω.1 (ω.2 ω.1)))

open Classical in
/-- The fraction of bad pairs (master key, ideal cipher) is below `2^-126`. -/
theorem badD_small (hcard : Fintype.card K = 2 ^ 128) {m : ℕ} (hm : 1 ≤ m) (a : Fin m → K)
    (ha : Function.Injective a) :
    (univ.filter fun ω : (Fin m → K) × ((Fin m → K) → Equiv.Perm K) => BadD a ω).card *
        2 ^ 126 <
      Fintype.card ((Fin m → K) × ((Fin m → K) → Equiv.Perm K)) := by
  set Ω := Fintype.card ((Fin m → K) × ((Fin m → K) → Equiv.Perm K)) with hΩ
  set N := (Fintype.card K).factorial with hN
  have hNpos : 0 < N := Nat.factorial_pos _
  have hΩpos : 0 < Ω := Fintype.card_pos
  have hB1 := derived_eq_count (B := K) (Kk := Fin m → K) (derive a) (2 ^ 127)
    (fun L => derive_eq_le hcard hm a ha L)
  set A : Finset (Equiv.Perm K) := univ.filter fun π => 2 * 128 ≤ HctrC.deltaMax π with hA
  have hAtail : A.card * 2 ^ 460 < N := by
    simpa [hA, hN, Fintype.card_perm] using (HctrE.thm1_hctr2 hcard).1
  have hB2 := derived_uniform (B := K) (Kk := Fin m → K) (derive a) A
  have hsub : (univ.filter fun ω : (Fin m → K) × ((Fin m → K) → Equiv.Perm K) => BadD a ω) ⊆
      (univ.filter fun ω : (Fin m → K) × ((Fin m → K) → Equiv.Perm K) =>
        derive a ω.1 (ω.2 ω.1) = ω.1) ∪
      (univ.filter fun ω : (Fin m → K) × ((Fin m → K) → Equiv.Perm K) =>
        derive a ω.1 (ω.2 ω.1) ≠ ω.1 ∧ ω.2 (derive a ω.1 (ω.2 ω.1)) ∈ A) := by
    intro ω hω
    obtain ⟨-, hω⟩ := Finset.mem_filter.1 hω
    refine Finset.mem_union.2 ?_
    by_cases h : derive a ω.1 (ω.2 ω.1) = ω.1
    · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    · refine Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ _, h, ?_⟩)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hω.resolve_left h⟩
  have hcu := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  set B1 := (univ.filter fun ω : (Fin m → K) × ((Fin m → K) → Equiv.Perm K) =>
        derive a ω.1 (ω.2 ω.1) = ω.1).card
  set B2 := (univ.filter fun ω : (Fin m → K) × ((Fin m → K) → Equiv.Perm K) =>
        derive a ω.1 (ω.2 ω.1) ≠ ω.1 ∧ ω.2 (derive a ω.1 (ω.2 ω.1)) ∈ A).card
  have hB2' : B2 * 2 ^ 460 < Ω := by
    by_contra hge
    have hge := not_lt.1 hge
    have h1 : Ω * N ≤ B2 * 2 ^ 460 * N := Nat.mul_le_mul_right _ hge
    have h2 : B2 * 2 ^ 460 * N ≤ A.card * 2 ^ 460 * Ω := by
      calc B2 * 2 ^ 460 * N = (B2 * N) * 2 ^ 460 := by ring
        _ ≤ (A.card * Ω) * 2 ^ 460 := Nat.mul_le_mul_right _ hB2
        _ = _ := by ring
    have h3 : A.card * 2 ^ 460 * Ω < N * Ω := Nat.mul_lt_mul_of_pos_right hAtail hΩpos
    have h4 : Ω * N ≤ A.card * 2 ^ 460 * Ω := h1.trans h2
    rw [mul_comm Ω N] at h4
    exact absurd (lt_of_le_of_lt h4 h3) (lt_irrefl _)
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hcu) (combine_bounds B1 B2 Ω hB1 hB2')

end Derivation

end U07T1
