import Mathlib
import U01C3_Count
import U01C3_Path

open Finset

namespace U01C3

open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

/-- Colour of position `i` of a path under the set `V1`: `true` iff the vertex lies in `V1`. -/
def colour (V1 : Finset V) (π : Fin k → V) : Fin k → Bool := fun i => decide (π i ∈ V1)

theorem count_ofFn (c : Fin k → Bool) :
    (List.ofFn c).count true = (univ.filter (fun i => c i = true)).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.count_cons, ih (fun i => c i.succ)]
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    cases h : c 0 <;> simp [h, add_comm]

theorem nx_succ {k : ℕ} (j : Fin k) (h : j.val + 1 < k) : nx j.succ = (nx j).succ := by
  rw [nx_val h]
  have h' : j.succ.val + 1 < k + 1 := by simp; omega
  rw [nx_val h']
  rfl

theorem adj_ofFn (c : Fin k → Bool) :
    adj (List.ofFn c) =
      (univ.filter (fun i : Fin k => i.val + 1 < k ∧ c i = false ∧ c (nx i) = false)).card := by
  induction k with
  | zero => simp [adj]
  | succ k ih =>
    rw [List.ofFn_succ]
    have e := ih (fun i => c i.succ)
    rw [Finset.card_filter, Fin.sum_univ_succ]
    have e2 : ∑ j : Fin k, (if j.succ.val + 1 < k + 1 ∧ c j.succ = false ∧ c (nx j.succ) = false
        then 1 else 0) = ∑ j : Fin k, (if j.val + 1 < k ∧ c j.succ = false ∧ c (nx j).succ = false
        then 1 else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j.val + 1 < k
      · rw [nx_succ j hj]; simp [hj]
      · simp [hj]
    rw [e2]
    have e3 := e
    rw [Finset.card_filter] at e3
    cases k with
    | zero => 
      cases h0 : c 0 <;> simp [adj, h0]
    | succ k =>
      have h0 : nx (0 : Fin (k + 1 + 1)) = (0 : Fin (k + 1)).succ := by
        rw [nx_val (by simp)]; rfl
      have hl : (List.ofFn (fun i : Fin (k + 1) => c i.succ)).head? = some (c (0 : Fin (k + 1)).succ) := by
        rw [List.ofFn_succ]; rfl
      cases hc : c 0
      · rw [adj_cons_false, hl, ← e3, h0]
        simp [hc, add_comm]
      · rw [adj_cons_true, ← e3]
        simp [hc]


theorem card_Bset_colour (V1 : Finset V) (π : Fin k → V) :
    (Bset V1 π).card =
      (univ.filter (fun i : Fin k => i.val + 1 < k ∧ colour V1 π i = false ∧
        colour V1 π (nx i) = false)).card := by
  congr 1
  ext i
  simp [Bset, Steps, edge, colour, Sym2.mem_iff, and_assoc]

theorem card_Aset_colour (V1 : Finset V) (π : Fin k → V) :
    (Aset V1 π).card = (univ.filter (fun i : Fin k => colour V1 π i = true)).card := by
  congr 1

/-- The colourings of the `k` positions with `a` ones and `b` adjacent pairs of twos. -/
noncomputable def colourSet (k a b : ℕ) : Finset (Fin k → Bool) :=
  univ.filter (fun c => (univ.filter (fun i => c i = true)).card = a ∧
    (univ.filter (fun i : Fin k => i.val + 1 < k ∧ c i = false ∧ c (nx i) = false)).card = b)

theorem card_colourSet (k a b : ℕ) : (colourSet k a b).card = Tc k a b := by
  unfold colourSet Tc
  refine Finset.card_bij (fun c _ => List.ofFn c) (fun c hc => ?_) (fun c _ d _ h => ?_)
    (fun l hl => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hc
    simp only [mem_filter, mem_words, List.length_ofFn, count_ofFn, adj_ofFn]
    exact ⟨trivial, hc⟩
  · exact List.ofFn_injective h
  · simp only [mem_filter, mem_words] at hl
    obtain ⟨hlen, h1, h2⟩ := hl
    subst hlen
    refine ⟨fun i => l.get i, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      rw [← count_ofFn, ← adj_ofFn, List.ofFn_get]
      exact ⟨h1, h2⟩
    · exact List.ofFn_get l


theorem card_fibre {π : Fin k → V} (hπ : Function.Injective π) (c : Fin k → Bool) :
    ((univ : Finset (Finset V)).filter (fun V1 => colour V1 π = c)).card
      = 2 ^ (Fintype.card V - k) := by
  set R : Finset V := univ.image π with hR
  have hRc : R.card = k := by
    rw [hR, Finset.card_image_of_injective _ hπ]; simp
  set T : Finset V := (univ.filter (fun i => c i = true)).image π with hT
  have hcard : (Rᶜ).powerset.card = 2 ^ (Fintype.card V - k) := by
    rw [Finset.card_powerset, Finset.card_compl, hRc]
  rw [← hcard]
  symm
  refine Finset.card_bij (fun S _ => T ∪ S) (fun S hS => ?_) (fun S hS S' hS' h => ?_) (fun V1 hV1 => ?_)
  · simp only [mem_powerset] at hS
    have hS2 : ∀ x ∈ S, x ∉ R := fun x hx => Finset.mem_compl.1 (hS hx)
    simp only [mem_filter, mem_univ, true_and]
    funext i
    simp only [colour, mem_union, hT, mem_image, mem_filter, mem_univ, true_and]
    have hi : π i ∈ R := by simp [hR]
    have : π i ∉ S := fun h => hS2 (π i) h hi
    simp only [this, or_false]
    cases hci : c i
    · simp only [decide_eq_false_iff_not, not_exists, not_and]
      intro j hj hji
      have := hπ hji
      subst this
      simp [hci] at hj
    · simp only [decide_eq_true_eq]
      exact ⟨i, hci, rfl⟩
  · simp only [mem_powerset] at hS hS'
    have hS2 : ∀ x ∈ S, x ∉ R := fun x hx => Finset.mem_compl.1 (hS hx)
    have hS2' : ∀ x ∈ S', x ∉ R := fun x hx => Finset.mem_compl.1 (hS' hx)
    have hTR : ∀ x ∈ T, x ∈ R := by
      intro x hx
      simp only [hT, mem_image] at hx
      obtain ⟨j, -, rfl⟩ := hx
      simp [hR]
    ext x
    constructor
    · intro hx
      have h1 : x ∈ T ∪ S := mem_union_right _ hx
      rw [h] at h1
      rcases mem_union.1 h1 with h2 | h2
      · exact absurd (hTR x h2) (hS2 x hx)
      · exact h2
    · intro hx
      have h1 : x ∈ T ∪ S' := mem_union_right _ hx
      rw [← h] at h1
      rcases mem_union.1 h1 with h2 | h2
      · exact absurd (hTR x h2) (hS2' x hx)
      · exact h2
  · simp only [mem_filter, mem_univ, true_and] at hV1
    refine ⟨V1.filter (fun x => x ∉ R), ?_, ?_⟩
    · simp only [mem_powerset, Finset.subset_iff, mem_filter, mem_compl]
      exact fun x hx => hx.2
    · ext x
      simp only [mem_union, mem_filter, hT, mem_image, mem_univ, true_and]
      constructor
      · rintro (⟨j, hj, rfl⟩ | ⟨hx, -⟩)
        · have := congrFun hV1 j
          simp only [colour] at this
          rw [hj] at this
          simpa using this.symm
        · exact hx
      · intro hx
        by_cases hxR : x ∈ R
        · left
          simp only [hR, mem_image, mem_univ, true_and] at hxR
          obtain ⟨j, rfl⟩ := hxR
          refine ⟨j, ?_, rfl⟩
          have := congrFun hV1 j
          simp only [colour] at this
          rw [← this]; simpa using hx
        · exact Or.inr ⟨hx, hxR⟩


/-- The sets `V1` admissible for a path: exactly `k1` path vertices in `V1` and exactly `l2`
steps with both ends outside `V1`. -/
noncomputable def admSets (π : Fin k → V) (k1 l2 : ℕ) : Finset (Finset V) :=
  univ.filter (fun V1 => (Aset V1 π).card = k1 ∧ (Bset V1 π).card = l2)

theorem card_admSets {π : Fin k → V} (hπ : Function.Injective π) (k1 l2 : ℕ) :
    (admSets π k1 l2).card = 2 ^ (Fintype.card V - k) * Tc k k1 l2 := by
  unfold admSets
  have hmaps : ∀ V1 ∈ (univ : Finset (Finset V)).filter
      (fun V1 => (Aset V1 π).card = k1 ∧ (Bset V1 π).card = l2),
      colour V1 π ∈ colourSet k k1 l2 := by
    intro V1 hV1
    simp only [mem_filter, mem_univ, true_and] at hV1
    simp only [colourSet, mem_filter, mem_univ, true_and]
    rw [← card_Aset_colour, ← card_Bset_colour]; exact hV1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have : ∀ c ∈ colourSet k k1 l2,
      (((univ : Finset (Finset V)).filter
        (fun V1 => (Aset V1 π).card = k1 ∧ (Bset V1 π).card = l2)).filter
          (fun V1 => colour V1 π = c)).card = 2 ^ (Fintype.card V - k) := by
    intro c hc
    rw [← card_fibre hπ c, Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro V1 _
    simp only [colourSet, mem_filter, mem_univ, true_and] at hc
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rw [card_Aset_colour, card_Bset_colour, h]; exact hc
  rw [Finset.sum_congr rfl this, Finset.sum_const, card_colourSet, smul_eq_mul, mul_comm]

/-- For `c = k - k1 ≥ 1`, the number of admissible sets, in closed form. -/
theorem card_admSets_closed {π : Fin k → V} (hπ : Function.Injective π) (k1 l2 : ℕ)
    (hk1 : k1 + 1 ≤ k) :
    (admSets π k1 l2).card =
      2 ^ (Fintype.card V - k) * ((k1 + 1).choose (k - k1 - l2) * (k - k1 - 1).choose l2) := by
  rw [card_admSets hπ]
  have h := count_words k1 (k - k1) l2
  rw [show k1 + (k - k1) = k by omega] at h
  rw [h]
  unfold Tcl
  rw [if_neg (by omega)]

end U01C3
