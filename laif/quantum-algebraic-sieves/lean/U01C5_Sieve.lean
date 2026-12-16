import Mathlib
import U01C5_IE

/-!
The sieve value as a sum over prepackings, and its two key properties:
it vanishes unless the family contains a packing, and it is a sum of products of squares.
-/

namespace U01C5

open Finset
open scoped Classical

noncomputable section

variable {U : Type*} [Fintype U] [LinearOrder U]
variable {L : Type*} [Fintype L]
variable {R : Type*} [CommRing R] [CharP R 2]

/-- The slots `(A, u)` with `u ∈ A \ U1`, `A ∈ 𝒜`. -/
def slots (U1 : Finset U) (𝒜 : Finset (Finset U)) : Finset (Finset U × U) :=
  (𝒜 ×ˢ (Finset.univ : Finset U)).filter fun d => d.2 ∈ d.1 \ U1

/-- Sum of squared label variables over the labels outside `J`. -/
def lsum (z : U → L → R) (J : Finset L) (u : U) : R := ∑ l ∈ Jᶜ, z u l ^ 2

/-- Inclusion-exclusion sum for the family `𝒜`. -/
def psi (U1 : Finset U) (z : U → L → R) (𝒜 : Finset (Finset U)) : R :=
  ∑ J : Finset L, ∏ d ∈ slots U1 𝒜, lsum z J d.2

lemma card_slots (U1 : Finset U) (𝒜 : Finset (Finset U)) :
    (slots U1 𝒜).card = ∑ A ∈ 𝒜, (A \ U1).card := by
  unfold slots
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Finset.card_filter]
  congr 1
  ext u; simp

lemma psi_eq (U1 : Finset U) (z : U → L → R) (𝒜 : Finset (Finset U))
    (hcard : (slots U1 𝒜).card = Fintype.card L) :
    psi U1 z 𝒜 = ∑ f ∈ (Finset.univ.filter fun f : (slots U1 𝒜) → L => Function.Bijective f),
      ∏ d : (slots U1 𝒜), z (d.1.2) (f d) ^ 2 := by
  unfold psi
  have h1 : ∀ J : Finset L, ∏ d ∈ slots U1 𝒜, lsum z J d.2 =
      ∏ d : (slots U1 𝒜), ∑ l ∈ Jᶜ, z (d.1.2) l ^ 2 := by
    intro J
    exact (Finset.prod_coe_sort (slots U1 𝒜) (fun d => lsum z J d.2)).symm
  simp_rw [h1]
  have hc : Fintype.card (slots U1 𝒜) = Fintype.card L := by rw [Fintype.card_coe]; exact hcard
  exact ie_char_two (fun (d : slots U1 𝒜) l => z (d.1.2) l ^ 2) hc

/-- If two slots share a point, the inclusion-exclusion sum vanishes. -/
lemma psi_eq_zero_of_shared (U1 : Finset U) (z : U → L → R) (𝒜 : Finset (Finset U))
    (hcard : (slots U1 𝒜).card = Fintype.card L)
    (d1 d2 : Finset U × U) (h1 : d1 ∈ slots U1 𝒜) (h2 : d2 ∈ slots U1 𝒜)
    (hne : d1 ≠ d2) (hu : d1.2 = d2.2) : psi U1 z 𝒜 = 0 := by
  rw [psi_eq U1 z 𝒜 hcard]
  exact sum_bij_eq_zero_of_row_eq (fun (d : (slots U1 𝒜)) l => z (d.1.2) l ^ 2) ⟨d1, h1⟩ ⟨d2, h2⟩
    (fun h => hne (congrArg Subtype.val h)) (by funext l; simp [hu])

/-- A prepacking of type `(p0,p1,p2)`: members meeting `U1` in a set `{i, ι i}`, pairwise
disjoint traces, and prescribed numbers of members meeting `U1` in `0, 1, 2` points. -/
def IsPre (F : Finset (Finset U)) (U1 : Finset U) (p0 p1 p2 : ℕ)
    (𝒜 : Finset (Finset U)) (ι : Equiv.Perm U) : Prop :=
  𝒜 ⊆ F ∧ ι * ι = 1 ∧ (∀ u, u ∉ U1 → ι u = u) ∧
  (∀ A ∈ 𝒜, A ∩ U1 = ∅ ∨ ∃ i ∈ U1, A ∩ U1 = {i, ι i}) ∧
  (∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → Disjoint (A ∩ U1) (B ∩ U1)) ∧
  (𝒜.filter fun A => (A ∩ U1).card = 0).card = p0 ∧
  (𝒜.filter fun A => (A ∩ U1).card = 1).card = p1 ∧
  (𝒜.filter fun A => (A ∩ U1).card = 2).card = p2

/-- The weight of the involution: squares of the `y` variables of its orbits. -/
def yw (U1 : Finset U) (y : Finset U → R) (ι : Equiv.Perm U) : R :=
  ∏ i ∈ U1.filter (fun i => i ≤ ι i), y {i, ι i} ^ 2

/-- The sieve value `Q`, as a sum over prepackings. -/
def Qc (F : Finset (Finset U)) (U1 : Finset U) (p0 p1 p2 : ℕ)
    (x y : Finset U → R) (z : U → L → R) : R :=
  ∑ q ∈ (F.powerset ×ˢ (Finset.univ : Finset (Equiv.Perm U))).filter
      (fun q => IsPre F U1 p0 p1 p2 q.1 q.2),
    (∏ A ∈ q.1, x A ^ 2) * yw U1 y q.2 * psi U1 z q.1

lemma trace_card_le (F : Finset (Finset U)) (U1 : Finset U) (p0 p1 p2 : ℕ)
    (𝒜 : Finset (Finset U)) (ι : Equiv.Perm U) (h : IsPre F U1 p0 p1 p2 𝒜 ι) :
    ∀ A ∈ 𝒜, (A ∩ U1).card ≤ 2 := by
  intro A hA
  rcases h.2.2.2.1 A hA with h0 | ⟨i, _, hi⟩
  · rw [h0]; simp
  · rw [hi]; exact (Finset.card_insert_le _ _).trans (by simp)

lemma pre_card (F : Finset (Finset U)) (U1 : Finset U) (p0 p1 p2 : ℕ)
    (𝒜 : Finset (Finset U)) (ι : Equiv.Perm U) (h : IsPre F U1 p0 p1 p2 𝒜 ι) :
    𝒜.card = p0 + p1 + p2 := by
  have hm : ∀ A ∈ 𝒜, (A ∩ U1).card ∈ Finset.range 3 := fun A hA => by
    have := trace_card_le F U1 p0 p1 p2 𝒜 ι h A hA; simp; omega
  rw [Finset.card_eq_sum_card_fiberwise hm]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2]

lemma pre_slots_card (F : Finset (Finset U)) (U1 : Finset U) (p0 p1 p2 : ℕ)
    (hF : ∀ A ∈ F, A.card = 4)
    (𝒜 : Finset (Finset U)) (ι : Equiv.Perm U) (h : IsPre F U1 p0 p1 p2 𝒜 ι) :
    (slots U1 𝒜).card = 4 * p0 + 3 * p1 + 2 * p2 := by
  rw [card_slots]
  have hm : ∀ A ∈ 𝒜, (A ∩ U1).card ∈ Finset.range 3 := fun A hA => by
    have := trace_card_le F U1 p0 p1 p2 𝒜 ι h A hA; simp; omega
  have hA : ∀ A ∈ 𝒜, (A \ U1).card = 4 - (A ∩ U1).card := fun A hA => by
    have h4 := hF A (h.1 hA)
    have := Finset.card_sdiff_add_card_inter A U1
    omega
  rw [Finset.sum_congr rfl hA]
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have e0 : ∑ A ∈ 𝒜.filter (fun A => (A ∩ U1).card = 0), (4 - (A ∩ U1).card) = 4 * p0 := by
    rw [Finset.sum_congr rfl (fun A hA => by rw [(Finset.mem_filter.1 hA).2]), Finset.sum_const,
      h.2.2.2.2.2.1]; simp [mul_comm]
  have e1 : ∑ A ∈ 𝒜.filter (fun A => (A ∩ U1).card = 1), (4 - (A ∩ U1).card) = 3 * p1 := by
    rw [Finset.sum_congr rfl (fun A hA => by rw [(Finset.mem_filter.1 hA).2]), Finset.sum_const,
      h.2.2.2.2.2.2.1]; simp [mul_comm]
  have e2 : ∑ A ∈ 𝒜.filter (fun A => (A ∩ U1).card = 2), (4 - (A ∩ U1).card) = 2 * p2 := by
    rw [Finset.sum_congr rfl (fun A hA => by rw [(Finset.mem_filter.1 hA).2]), Finset.sum_const,
      h.2.2.2.2.2.2.2]; simp [mul_comm]
  rw [e0, e1, e2]

/-- No false positives: a nonzero sieve value forces a packing. -/
theorem packing_of_Qc_ne_zero (F : Finset (Finset U)) (U1 : Finset U) (p0 p1 p2 : ℕ)
    (hF : ∀ A ∈ F, A.card = 4) (hL : Fintype.card L = 4 * p0 + 3 * p1 + 2 * p2)
    (x y : Finset U → R) (z : U → L → R) (hQ : Qc F U1 p0 p1 p2 x y z ≠ 0) :
    ∃ 𝒜 ⊆ F, 𝒜.card = p0 + p1 + p2 ∧ ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → Disjoint A B := by
  unfold Qc at hQ
  obtain ⟨q, hq, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hQ
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hq
  obtain ⟨_, hpre⟩ := hq
  have hpsi : psi U1 z q.1 ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
  have hcs : (slots U1 q.1).card = Fintype.card L := by
    rw [pre_slots_card F U1 p0 p1 p2 hF q.1 q.2 hpre, hL]
  refine ⟨q.1, hpre.1, pre_card F U1 p0 p1 p2 q.1 q.2 hpre, ?_⟩
  intro A hA B hB hAB
  rw [Finset.disjoint_left]
  intro u huA huB
  by_cases hu : u ∈ U1
  · exact Finset.disjoint_left.1 (hpre.2.2.2.2.1 A hA B hB hAB)
      (Finset.mem_inter.2 ⟨huA, hu⟩) (Finset.mem_inter.2 ⟨huB, hu⟩)
  · apply hpsi
    refine psi_eq_zero_of_shared U1 z q.1 hcs (A, u) (B, u) ?_ ?_ ?_ rfl
    · simp [slots, hA, huA, hu]
    · simp [slots, hB, huB, hu]
    · intro h; exact hAB (congrArg Prod.fst h)

end

end U01C5
