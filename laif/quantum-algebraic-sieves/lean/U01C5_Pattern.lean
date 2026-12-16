import Mathlib
import U01C5_Prob

/-!
The number of subsets of a disjoint union of four-element blocks with a prescribed pattern,
weighted by `ρ^|Y| (T-ρ)^(N-|Y|)`, by the multinomial theorem.
-/

namespace U01C5

open Finset MvPolynomial
open scoped Classical

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The local factor: weight times the variable of the intersection size (zero beyond two). -/
noncomputable def psi3 (T ρ : ℕ) (k : ℕ) : MvPolynomial (Fin 3) ℕ :=
  if h : k < 3 then monomial (Finsupp.single ⟨k, h⟩ 1) (ρ ^ k * (T - ρ) ^ (4 - k)) else 0

/-- The pattern vector of a family `s` with sizes `k`: how many members have size `0,1,2`. -/
noncomputable def cnt3 {ι : Type*} (s : Finset ι) (k : ι → ℕ) : Fin 3 →₀ ℕ :=
  ∑ a ∈ s, if h : k a < 3 then Finsupp.single ⟨k a, h⟩ 1 else 0

lemma cnt3_apply {ι : Type*} (s : Finset ι) (k : ι → ℕ) (i : Fin 3) :
    cnt3 s k i = (s.filter fun a => k a = i.val).card := by
  classical
  unfold cnt3
  rw [Finset.sum_apply', Finset.card_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : k a < 3
  · rw [dif_pos h, Finsupp.single_apply]
    by_cases hk : k a = i.val
    · rw [if_pos hk, if_pos (Fin.ext hk)]
    · rw [if_neg hk, if_neg (fun e => hk (congrArg Fin.val e))]
  · rw [dif_neg h]
    have : ¬ k a = i.val := by have := i.2; omega
    rw [if_neg this]; rfl

/-- Product of the local factors. -/
lemma prod_psi3 {ι : Type*} [DecidableEq ι] (s : Finset ι) (T ρ : ℕ) (k : ι → ℕ) :
    ∏ a ∈ s, psi3 T ρ (k a) =
      if ∀ a ∈ s, k a < 3 then
        monomial (cnt3 s k) (∏ a ∈ s, ρ ^ k a * (T - ρ) ^ (4 - k a))
      else 0 := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, false_imp_iff, implies_true, ite_true]
    have : cnt3 (∅ : Finset ι) k = 0 := by simp [cnt3]
    rw [this]; rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih]
    by_cases h1 : k a < 3
    · by_cases h2 : ∀ b ∈ s, k b < 3
      · have h3 : ∀ b ∈ insert a s, k b < 3 := by
          intro b hb; rcases Finset.mem_insert.1 hb with rfl | hb; exact h1; exact h2 b hb
        rw [if_pos h2, if_pos h3, Finset.prod_insert ha, psi3, dif_pos h1, monomial_mul_monomial]
        have : cnt3 (insert a s) k = Finsupp.single ⟨k a, h1⟩ 1 + cnt3 s k := by
          unfold cnt3; rw [Finset.sum_insert ha, dif_pos h1]
        rw [this]
      · have h3 : ¬ ∀ b ∈ insert a s, k b < 3 := fun h => h2 fun b hb => h b (Finset.mem_insert_of_mem hb)
        rw [if_neg h2, if_neg h3, mul_zero]
    · have h3 : ¬ ∀ b ∈ insert a s, k b < 3 := fun h => h1 (h a (Finset.mem_insert_self _ _))
      rw [if_neg h3, psi3, dif_neg h1, zero_mul]


lemma sum_card_inter (ℬ : Finset (Finset U))
    (hd : ∀ A ∈ ℬ, ∀ B ∈ ℬ, A ≠ B → Disjoint A B) (S : Finset U) (hS : S ⊆ ℬ.biUnion id) :
    ∑ A ∈ ℬ, (S ∩ A).card = S.card := by
  have : S = ℬ.biUnion (fun A => S ∩ A) := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · intro hu
      have := hS hu
      simp only [Finset.mem_biUnion, id] at this
      obtain ⟨A, hA, huA⟩ := this
      exact ⟨A, hA, hu, huA⟩
    · rintro ⟨A, _, hu, _⟩; exact hu
  conv_rhs => rw [this]
  rw [Finset.card_biUnion]
  intro A hA B hB hAB
  exact Finset.disjoint_of_subset_left Finset.inter_subset_right
    (Finset.disjoint_of_subset_right Finset.inter_subset_right (hd A hA B hB hAB))

lemma cnt3_eq_iff (ℬ : Finset (Finset U)) (S : Finset U) (p0 p1 p2 : ℕ) :
    cnt3 ℬ (fun A => (S ∩ A).card) = Finsupp.equivFunOnFinite.symm ![p0, p1, p2] ↔
      (ℬ.filter fun A => (S ∩ A).card = 0).card = p0 ∧
      (ℬ.filter fun A => (S ∩ A).card = 1).card = p1 ∧
      (ℬ.filter fun A => (S ∩ A).card = 2).card = p2 := by
  constructor
  · intro h
    have h0 := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h
    have h1 := congrArg (fun f : Fin 3 →₀ ℕ => f 1) h
    have h2 := congrArg (fun f : Fin 3 →₀ ℕ => f 2) h
    simp only [cnt3_apply] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  · rintro ⟨h0, h1, h2⟩
    ext i
    rw [cnt3_apply]
    fin_cases i
    · exact h0
    · exact h1
    · exact h2


/-- Local sum over the subsets of a four-element block. -/
lemma block_sum (A : Finset U) (hA : A.card = 4) (T ρ : ℕ) :
    ∑ Y ∈ A.powerset, psi3 T ρ Y.card =
      ∑ i : Fin 3, (Nat.choose 4 i.val * ρ ^ i.val * (T - ρ) ^ (4 - i.val)) • (X i : MvPolynomial (Fin 3) ℕ) := by
  rw [Finset.sum_powerset_apply_card, hA]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.sum_univ_three, psi3]
  simp [X, smul_monomial, Nat.choose]
  simp only [mul_assoc]


lemma weight_eq (ℬ : Finset (Finset U))
    (hd : ∀ A ∈ ℬ, ∀ B ∈ ℬ, A ≠ B → Disjoint A B) (h4 : ∀ A ∈ ℬ, A.card = 4)
    (S : Finset U) (hS : S ⊆ ℬ.biUnion id) (T ρ : ℕ) :
    ∏ B ∈ ℬ, ρ ^ (S ∩ B).card * (T - ρ) ^ (4 - (S ∩ B).card) =
      ρ ^ S.card * (T - ρ) ^ ((ℬ.biUnion id).card - S.card) := by
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    sum_card_inter ℬ hd S hS]
  congr 2
  have hX : (ℬ.biUnion id).card = ∑ B ∈ ℬ, B.card := by
    rw [show ℬ.biUnion id = ℬ.biUnion (fun x => x) from rfl, Finset.card_biUnion hd]
  have hle : ∀ B ∈ ℬ, (S ∩ B).card ≤ 4 := fun B hB => by
    rw [← h4 B hB]; exact Finset.card_le_card Finset.inter_subset_right
  have : ∑ B ∈ ℬ, (4 - (S ∩ B).card) + ∑ B ∈ ℬ, (S ∩ B).card = ∑ B ∈ ℬ, B.card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun B hB => by have := hle B hB; have := h4 B hB; omega
  rw [sum_card_inter ℬ hd S hS] at this
  omega

lemma lhs_term (ℬ : Finset (Finset U))
    (hd : ∀ A ∈ ℬ, ∀ B ∈ ℬ, A ≠ B → Disjoint A B) (h4 : ∀ A ∈ ℬ, A.card = 4)
    (p0 p1 p2 T ρ : ℕ) (S : Finset U) (hS : S ⊆ ℬ.biUnion id) :
    (∏ B ∈ ℬ, psi3 T ρ (S ∩ B).card).coeff (Finsupp.equivFunOnFinite.symm ![p0, p1, p2]) =
      if EP ℬ p0 p1 p2 S then ρ ^ S.card * (T - ρ) ^ ((ℬ.biUnion id).card - S.card) else 0 := by
  classical
  have hEP : EP ℬ p0 p1 p2 S ↔ (∀ A ∈ ℬ, (S ∩ A).card ≤ 2) ∧
      (ℬ.filter fun A => (S ∩ A).card = 0).card = p0 ∧
      (ℬ.filter fun A => (S ∩ A).card = 1).card = p1 ∧
      (ℬ.filter fun A => (S ∩ A).card = 2).card = p2 := by
    unfold EP; simp only [Finset.inter_comm _ S]
  rw [prod_psi3, ← weight_eq ℬ hd h4 S hS T ρ]
  by_cases hlt : ∀ B ∈ ℬ, (S ∩ B).card < 3
  · rw [if_pos hlt, coeff_monomial]
    have hiff : cnt3 ℬ (fun B => (S ∩ B).card) = Finsupp.equivFunOnFinite.symm ![p0, p1, p2] ↔
        EP ℬ p0 p1 p2 S := by
      rw [cnt3_eq_iff, hEP]
      constructor
      · intro h; exact ⟨fun B hB => by have := hlt B hB; omega, h⟩
      · intro h; exact h.2
    by_cases h : EP ℬ p0 p1 p2 S
    · rw [if_pos (hiff.2 h), if_pos h]
    · rw [if_neg (fun e => h (hiff.1 e)), if_neg h]
  · rw [if_neg hlt, if_neg]
    · simp
    · intro h
      apply hlt
      intro B hB
      have := ((hEP.1 h).1) B hB; omega


lemma multinomial_val (p0 p1 p2 : ℕ) :
    (Finsupp.equivFunOnFinite.symm ![p0, p1, p2] : Fin 3 →₀ ℕ).multinomial =
      (p0 + p1 + p2).choose (p1 + p2) * (p1 + p2).choose p2 := by
  rw [Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)]
  have hspec := Nat.multinomial_spec (Finset.univ : Finset (Fin 3))
    (⇑(Finsupp.equivFunOnFinite.symm ![p0, p1, p2] : Fin 3 →₀ ℕ))
  simp only [Fin.prod_univ_three, Fin.sum_univ_three, Finsupp.equivFunOnFinite_symm_apply_apply] at hspec ⊢
  have hM : (Nat.multinomial Finset.univ ⇑(Finsupp.equivFunOnFinite.symm ![p0, p1, p2] : Fin 3 →₀ ℕ)) =
      Nat.multinomial (Finset.univ : Finset (Fin 3)) ![p0, p1, p2] := rfl
  rw [hM] at hspec ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hspec
  set M := Nat.multinomial (Finset.univ : Finset (Fin 3)) ![p0, p1, p2] with hMdef
  have h1 := Nat.choose_mul_factorial_mul_factorial (show p1 + p2 ≤ p0 + p1 + p2 by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show p2 ≤ p1 + p2 by omega)
  rw [show p0 + p1 + p2 - (p1 + p2) = p0 by omega] at h1
  rw [show p1 + p2 - p2 = p1 by omega] at h2
  have hpos : 0 < p0.factorial * p1.factorial * p2.factorial := by positivity
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  calc M * (p0.factorial * p1.factorial * p2.factorial)
      = (p0.factorial * p1.factorial * p2.factorial) * M := by ring
    _ = (p0 + p1 + p2).factorial := hspec
    _ = (p0 + p1 + p2).choose (p1 + p2) * (p1 + p2).factorial * p0.factorial := by rw [← h1]
    _ = (p0 + p1 + p2).choose (p1 + p2) * ((p1 + p2).choose p2 * p2.factorial * p1.factorial) * p0.factorial := by
        rw [← h2]
    _ = _ := by ring


/-- Weighted number of patterns of a packing, by the multinomial theorem. -/
theorem sum_pattern (ℬ : Finset (Finset U))
    (hd : ∀ A ∈ ℬ, ∀ B ∈ ℬ, A ≠ B → Disjoint A B) (h4 : ∀ A ∈ ℬ, A.card = 4)
    (p0 p1 p2 : ℕ) (hp : ℬ.card = p0 + p1 + p2) (T ρ : ℕ) :
    ∑ Y ∈ (ℬ.biUnion id).powerset,
        (if EP ℬ p0 p1 p2 Y then ρ ^ Y.card * (T - ρ) ^ ((ℬ.biUnion id).card - Y.card) else 0) =
      ((p0 + p1 + p2).choose (p1 + p2) * (p1 + p2).choose p2 * 4 ^ p1 * 6 ^ p2) *
        ρ ^ (p1 + 2 * p2) * (T - ρ) ^ (4 * p0 + 3 * p1 + 2 * p2) := by
  set d : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![p0, p1, p2] with hd'
  have e1 := sum_powerset_blocks ℬ hd (fun _ Y => psi3 T ρ Y.card)
  have e2 : ∏ B ∈ ℬ, ∑ Y ∈ B.powerset, psi3 T ρ Y.card =
      (∑ i : Fin 3, (Nat.choose 4 i.val * ρ ^ i.val * (T - ρ) ^ (4 - i.val)) •
        (X i : MvPolynomial (Fin 3) ℕ)) ^ (p0 + p1 + p2) := by
    rw [Finset.prod_congr rfl (fun B hB => block_sum B (h4 B hB) T ρ), Finset.prod_const, hp]
  rw [e2] at e1
  have hc := congrArg (fun q : MvPolynomial (Fin 3) ℕ => q.coeff d) e1
  simp only [coeff_sum] at hc
  rw [coeff_linearCombination_X_pow_of_fintype] at hc
  have hsum : (d.sum fun _ m => m) = p0 + p1 + p2 := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp [Fin.sum_univ_three, hd']
  rw [if_pos hsum, multinomial_val, Finsupp.prod_fintype _ _ (by simp)] at hc
  simp only [Fin.prod_univ_three, hd', Finsupp.equivFunOnFinite_symm_apply_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hc
  have hlhs : ∑ S ∈ (ℬ.biUnion id).powerset, (∏ B ∈ ℬ, psi3 T ρ (S ∩ B).card).coeff d =
      ∑ Y ∈ (ℬ.biUnion id).powerset,
        (if EP ℬ p0 p1 p2 Y then ρ ^ Y.card * (T - ρ) ^ ((ℬ.biUnion id).card - Y.card) else 0) :=
    Finset.sum_congr rfl fun S hS =>
      lhs_term ℬ hd h4 p0 p1 p2 T ρ S (Finset.mem_powerset.1 hS)
  rw [← hlhs, hc]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_id]
  norm_num [Nat.choose]
  ring


/-- Exact number of label assignments for which a packing has the prescribed pattern. -/
theorem card_event_eq (ℬ : Finset (Finset U))
    (hd : ∀ A ∈ ℬ, ∀ B ∈ ℬ, A ≠ B → Disjoint A B) (h4 : ∀ A ∈ ℬ, A.card = 4)
    (p0 p1 p2 : ℕ) (hp : ℬ.card = p0 + p1 + p2) (T ρ : ℕ) (hρ : ρ ≤ T) :
    (Finset.univ.filter fun r : U → Fin T => EP ℬ p0 p1 p2 (part T ρ r)).card =
      ((p0 + p1 + p2).choose (p1 + p2) * (p1 + p2).choose p2 * 4 ^ p1 * 6 ^ p2) *
        ρ ^ (p1 + 2 * p2) * (T - ρ) ^ (4 * p0 + 3 * p1 + 2 * p2) *
        T ^ (Fintype.card U - 4 * (p0 + p1 + p2)) := by
  rw [card_event ℬ p0 p1 p2 T ρ hρ, sum_marginal ℬ p0 p1 p2 T ρ hρ, sum_pattern ℬ hd h4 p0 p1 p2 hp T ρ]
  have hX : (ℬ.biUnion id).card = 4 * (p0 + p1 + p2) := by
    rw [show ℬ.biUnion id = ℬ.biUnion (fun x => x) from rfl, Finset.card_biUnion hd,
      Finset.sum_congr rfl h4, Finset.sum_const, hp]
    simp [mul_comm]
  rw [hX]; ring

end U01C5
