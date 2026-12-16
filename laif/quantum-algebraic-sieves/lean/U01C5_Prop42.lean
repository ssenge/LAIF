import Mathlib
import U01C5_SieveGen
import U01C5_SZ
import U01C5_Pattern

/-!
Success probability of one evaluation of the sieve value at a random partition and a random
point of the field.
-/

namespace U01C5

open Finset MvPolynomial
open scoped Classical

noncomputable section

variable {U : Type*} [Fintype U] [LinearOrder U]

/-- The sieve value at the partition `part T ρ r` and the point `a`. -/
def runVal (K : Type*) [CommRing K] [CharP K 2] (F : Finset (Finset U)) (p0 p1 p2 T ρ : ℕ)
    (r : U → Fin T) (a : Var U (Fin (4 * p0 + 3 * p1 + 2 * p2)) → K) : K :=
  Qc F (part T ρ r) p0 p1 p2 (fun A => a (Sum.inl A)) (fun S => a (Sum.inr (Sum.inl S)))
    (fun u l => a (Sum.inr (Sum.inr (u, l))))

lemma eval_Qgen (K : Type*) [CommRing K] [CharP K 2] (F : Finset (Finset U)) (U1 : Finset U)
    (p0 p1 p2 : ℕ) (a : Var U (Fin (4 * p0 + 3 * p1 + 2 * p2)) → K) :
    MvPolynomial.eval a (Qgen K (L := Fin (4 * p0 + 3 * p1 + 2 * p2)) F U1 p0 p1 p2) =
      Qc F U1 p0 p1 p2 (fun A => a (Sum.inl A)) (fun S => a (Sum.inr (Sum.inl S)))
        (fun u l => a (Sum.inr (Sum.inr (u, l)))) := by
  unfold Qgen
  rw [map_Qc (MvPolynomial.eval a)]
  simp

lemma four_p_le (ℬ : Finset (Finset U)) (h4 : ∀ A ∈ ℬ, A.card = 4)
    (hd : ∀ A ∈ ℬ, ∀ B ∈ ℬ, A ≠ B → Disjoint A B) :
    4 * ℬ.card ≤ Fintype.card U := by
  have h1 : (ℬ.biUnion id).card = ∑ A ∈ ℬ, A.card := by
    refine Finset.card_biUnion ?_
    intro A hA B hB hAB
    exact hd A hA B hB hAB
  have h2 : ∑ A ∈ ℬ, A.card = 4 * ℬ.card := by
    rw [Finset.sum_congr rfl h4]; simp [mul_comm]
  rw [← h2, ← h1]
  exact Finset.card_le_univ _

/-- Packing data from a pattern. -/
lemma packingData_of_EP (F : Finset (Finset U)) (ℬ : Finset (Finset U)) (hB : ℬ ⊆ F)
    (hd : ∀ A ∈ ℬ, ∀ B ∈ ℬ, A ≠ B → Disjoint A B) (p0 p1 p2 : ℕ) (S : Finset U)
    (h : EP ℬ p0 p1 p2 S) : PackingData F S p0 p1 p2 ℬ :=
  ⟨hB, hd, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- The success probability of one evaluation, in counted form. -/
theorem prop42 (K : Type*) [Field K] [Fintype K] [CharP K 2] (F : Finset (Finset U))
    (hF : ∀ A ∈ F, A.card = 4) (p0 p1 p2 T ρ : ℕ) (hρ : ρ ≤ T)
    (hK : 16 * Fintype.card U ≤ Fintype.card K)
    (ℬ : Finset (Finset U)) (hB : ℬ ⊆ F)
    (hd : ∀ A ∈ ℬ, ∀ B ∈ ℬ, A ≠ B → Disjoint A B) (hc : ℬ.card = p0 + p1 + p2) :
    (7 / 10 : ℝ) *
        ((Finset.univ.filter fun r : U → Fin T => EP ℬ p0 p1 p2 (part T ρ r)).card : ℝ) *
        (Fintype.card K : ℝ) ^ Fintype.card (Var U (Fin (4 * p0 + 3 * p1 + 2 * p2))) ≤
      ((Finset.univ.filter fun q : (U → Fin T) × (Var U (Fin (4 * p0 + 3 * p1 + 2 * p2)) → K) =>
        runVal K F p0 p1 p2 T ρ q.1 q.2 ≠ 0).card : ℝ) := by
  set V := Var U (Fin (4 * p0 + 3 * p1 + 2 * p2))
  have hcnt : (Finset.univ.filter fun q : (U → Fin T) × (V → K) =>
        runVal K F p0 p1 p2 T ρ q.1 q.2 ≠ 0).card =
      ∑ r : U → Fin T, (Finset.univ.filter fun a : V → K => runVal K F p0 p1 p2 T ρ r a ≠ 0).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.card_filter]
  rw [hcnt]
  push_cast
  set E := Finset.univ.filter fun r : U → Fin T => EP ℬ p0 p1 p2 (part T ρ r)
  have hn := four_p_le ℬ (fun A hA => hF A (hB hA)) hd
  rw [hc] at hn
  have hKpos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  calc (7 / 10 : ℝ) * (E.card : ℝ) * (Fintype.card K : ℝ) ^ Fintype.card V
      = ∑ r ∈ E, (7 / 10 : ℝ) * (Fintype.card K : ℝ) ^ Fintype.card V := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ r ∈ E, ((Finset.univ.filter fun a : V → K => runVal K F p0 p1 p2 T ρ r a ≠ 0).card : ℝ) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hEP : EP ℬ p0 p1 p2 (part T ρ r) := (Finset.mem_filter.1 hr).2
        have hP := packingData_of_EP F ℬ hB hd p0 p1 p2 _ hEP
        have hL : Fintype.card (Fin (4 * p0 + 3 * p1 + 2 * p2)) = 4 * p0 + 3 * p1 + 2 * p2 := by simp
        have hne := Qgen_ne_zero K (L := Fin (4 * p0 + 3 * p1 + 2 * p2)) F (part T ρ r) p0 p1 p2 hF hL ℬ hP
        have hdeg := Qgen_totalDegree_le K (L := Fin (4 * p0 + 3 * p1 + 2 * p2)) F (part T ρ r) p0 p1 p2 hF hL
        have hsz := szero (Qgen K (L := Fin (4 * p0 + 3 * p1 + 2 * p2)) F (part T ρ r) p0 p1 p2) hne _ hdeg
        have hpart : ((part T ρ r).card : ℝ) ≤ Fintype.card U := by
          exact_mod_cast Finset.card_le_univ _
        have hnr : (4 : ℝ) * (p0 + p1 + p2) ≤ Fintype.card U := by exact_mod_cast hn
        have hKr : (16 : ℝ) * Fintype.card U ≤ Fintype.card K := by exact_mod_cast hK
        have hfrac : ((2 * (p0 + p1 + p2) + 2 * (part T ρ r).card + 2 * (4 * p0 + 3 * p1 + 2 * p2) : ℕ) : ℝ)
            / Fintype.card K ≤ 3 / 10 := by
          rw [div_le_iff₀ hKpos]
          push_cast
          have h0 : (0 : ℝ) ≤ (p0 : ℝ) := by positivity
          have h1 : (0 : ℝ) ≤ (p1 : ℝ) := by positivity
          have h2 : (0 : ℝ) ≤ (p2 : ℝ) := by positivity
          nlinarith
        have hpow : (0 : ℝ) ≤ (Fintype.card K : ℝ) ^ Fintype.card V := by positivity
        refine le_trans ?_ (hsz.trans_eq ?_)
        · exact mul_le_mul_of_nonneg_right (by linarith) hpow
        · have h := fun a => eval_Qgen K F (part T ρ r) p0 p1 p2 a
          simp only [h, runVal]
          refine congrArg Nat.cast (Finset.card_nbij' id id ?_ ?_ ?_ ?_)
          · intro a ha; exact Finset.mem_filter.2 ⟨by simp, (Finset.mem_filter.1 ha).2⟩
          · intro a ha; exact Finset.mem_filter.2 ⟨by simp, (Finset.mem_filter.1 ha).2⟩
          · intro a _; rfl
          · intro a _; rfl
    _ ≤ ∑ r : U → Fin T, ((Finset.univ.filter fun a : V → K => runVal K F p0 p1 p2 T ρ r a ≠ 0).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)

end

end U01C5
