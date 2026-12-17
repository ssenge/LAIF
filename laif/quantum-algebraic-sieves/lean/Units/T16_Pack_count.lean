import Targets.Common

/-!
# T16: the probability of the packing partition, count of subsets

Let `V` be a finite set that is the disjoint union of `p` blocks `B i` of size `q`, and let
`p0 + p1 + p2 = p`.  The number of subsets `U1 ⊆ V` such that exactly `p0` blocks meet `U1` in `0`
elements, exactly `p1` blocks in `1` element and exactly `p2` blocks in `2` elements is
`C(p, p0) C(p - p0, p1) q^{p1} C(q, 2)^{p2}`.  Each such `U1` has `p1 + 2 p2` elements, so a uniform
random subset of that size has the pattern with probability `packP q p p0 p1 p2`.
-/

namespace Targets

open Finset

lemma cover3 {p p0 p1 p2 : ℕ} (c : Fin p → ℕ)
    (h0 : (univ.filter fun i : Fin p => c i = 0).card = p0)
    (h1 : (univ.filter fun i : Fin p => c i = 1).card = p1)
    (h2 : (univ.filter fun i : Fin p => c i = 2).card = p2)
    (hp : p0 + p1 + p2 = p) (i : Fin p) : c i = 0 ∨ c i = 1 ∨ c i = 2 := by
  by_contra hne
  push Not at hne
  obtain ⟨n0, n1, n2⟩ := hne
  have hd01 : Disjoint (univ.filter fun i : Fin p => c i = 0)
      (univ.filter fun i : Fin p => c i = 1) := by
    rw [Finset.disjoint_filter]; intro x _ hx; omega
  have hd2 : Disjoint ((univ.filter fun i : Fin p => c i = 0) ∪ (univ.filter fun i : Fin p => c i = 1))
      (univ.filter fun i : Fin p => c i = 2) := by
    rw [Finset.disjoint_union_left, Finset.disjoint_filter, Finset.disjoint_filter]
    exact ⟨fun x _ hx => by omega, fun x _ hx => by omega⟩
  have hcard : ((univ.filter fun i : Fin p => c i = 0) ∪ (univ.filter fun i : Fin p => c i = 1) ∪
      (univ.filter fun i : Fin p => c i = 2)).card = p := by
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd01, h0, h1, h2, hp]
  have hsub : ((univ.filter fun i : Fin p => c i = 0) ∪ (univ.filter fun i : Fin p => c i = 1) ∪
      (univ.filter fun i : Fin p => c i = 2)) ⊆ univ.erase i := by
    intro x hx
    simp only [mem_union, mem_filter, mem_univ, true_and] at hx
    rw [mem_erase]
    refine ⟨?_, mem_univ _⟩
    rintro rfl
    omega
  have := card_le_card hsub
  rw [hcard, card_erase_of_mem (mem_univ _)] at this
  have hpos : 0 < p := i.pos
  simp at this
  omega

/-- Reduction from subsets of `V` to families of subsets of the blocks. -/
lemma card_subsets_eq_pi {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    (B : Fin p → Finset V) (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hcov : ∀ v, ∃ i, v ∈ B i) (P : (Fin p → Finset V) → Prop) [DecidablePred P] :
    ((univ : Finset (Finset V)).filter fun U => P (fun i => B i ∩ U)).card =
      ((Fintype.piFinset fun i => (B i).powerset).filter P).card := by
  apply Finset.card_bij (fun U _ => fun i => B i ∩ U)
  · intro U hU
    simp only [mem_filter, mem_univ, true_and] at hU
    simp only [mem_filter, Fintype.mem_piFinset, mem_powerset]
    exact ⟨fun i => inter_subset_left, hU⟩
  · intro U _ U' _ h
    ext v
    obtain ⟨i, hi⟩ := hcov v
    have := congrFun h i
    constructor
    · intro hv
      have : v ∈ B i ∩ U := mem_inter.2 ⟨hi, hv⟩
      rw [‹B i ∩ U = B i ∩ U'›] at this
      exact (mem_inter.1 this).2
    · intro hv
      have : v ∈ B i ∩ U' := mem_inter.2 ⟨hi, hv⟩
      rw [← ‹B i ∩ U = B i ∩ U'›] at this
      exact (mem_inter.1 this).2
  · intro g hg
    simp only [mem_filter, Fintype.mem_piFinset, mem_powerset] at hg
    refine ⟨univ.filter fun v => ∃ j, v ∈ g j, ?_, ?_⟩
    · have : (fun i => B i ∩ univ.filter fun v => ∃ j, v ∈ g j) = g := by
        funext i
        ext v
        simp only [mem_inter, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨hv, j, hj⟩
          by_cases hij : i = j
          · subst hij; exact hj
          · exact absurd (hg.1 j hj) (disjoint_left.1 (hdisj i j hij) hv)
        · intro hv
          exact ⟨hg.1 i hv, i, hv⟩
      simp only [mem_filter, mem_univ, true_and]
      rw [this]; exact hg.2
    · funext i
      ext v
      simp only [mem_inter, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hv, j, hj⟩
        by_cases hij : i = j
        · subst hij; exact hj
        · exact absurd (hg.1 j hj) (disjoint_left.1 (hdisj i j hij) hv)
      · intro hv
        exact ⟨hg.1 i hv, i, hv⟩

/-- Counting families of block subsets with a given size pattern. -/
lemma card_pi_pattern {V : Type*} [Fintype V] [DecidableEq V] (q p p0 p1 p2 : ℕ)
    (B : Fin p → Finset V) (hcard : ∀ i, (B i).card = q) (hp : p0 + p1 + p2 = p) :
    ((Fintype.piFinset fun i => (B i).powerset).filter fun g : Fin p → Finset V =>
        (univ.filter fun i : Fin p => (g i).card = 0).card = p0 ∧
        (univ.filter fun i : Fin p => (g i).card = 1).card = p1 ∧
        (univ.filter fun i : Fin p => (g i).card = 2).card = p2).card
      = p.choose p0 * (p - p0).choose p1 * q ^ p1 * (q.choose 2) ^ p2 := by
  classical
  set T : Finset (Σ _ : Finset (Fin p), Finset (Fin p)) :=
    (powersetCard p0 (univ : Finset (Fin p))).sigma fun S0 => powersetCard p1 S0ᶜ with hTdef
  have hT : T.card = p.choose p0 * (p - p0).choose p1 := by
    rw [hTdef, card_sigma]
    rw [Finset.sum_congr rfl (g := fun _ => (p - p0).choose p1)]
    · simp
    · intro S0 hS0
      rw [mem_powersetCard] at hS0
      rw [card_powersetCard, card_compl, Fintype.card_fin, hS0.2]
  have hmaps : ∀ g ∈ (Fintype.piFinset fun i => (B i).powerset).filter
      (fun g : Fin p → Finset V =>
        (univ.filter fun i : Fin p => (g i).card = 0).card = p0 ∧
        (univ.filter fun i : Fin p => (g i).card = 1).card = p1 ∧
        (univ.filter fun i : Fin p => (g i).card = 2).card = p2),
      (⟨univ.filter fun i => (g i).card = 0, univ.filter fun i => (g i).card = 1⟩ :
        Σ _ : Finset (Fin p), Finset (Fin p)) ∈ T := by
    intro g hg
    simp only [mem_filter] at hg
    obtain ⟨_, h0, h1, h2⟩ := hg
    rw [hTdef, mem_sigma, mem_powersetCard, mem_powersetCard]
    refine ⟨⟨subset_univ _, h0⟩, ?_, h1⟩
    intro x hx
    simp only [mem_filter, mem_univ, true_and, mem_compl] at hx ⊢
    omega
  rw [card_eq_sum_card_fiberwise hmaps]
  rw [Finset.sum_congr rfl (g := fun _ => q ^ p1 * (q.choose 2) ^ p2)]
  · rw [sum_const, hT, smul_eq_mul]; ring
  · rintro ⟨S0, S1⟩ hx
    rw [hTdef, mem_sigma, mem_powersetCard, mem_powersetCard] at hx
    obtain ⟨⟨_, hS0⟩, hS1sub, hS1⟩ := hx
    have hS01 : ∀ i, i ∈ S1 → i ∉ S0 := fun i hi => mem_compl.1 (hS1sub hi)
    have heq : ((Fintype.piFinset fun i => (B i).powerset).filter fun g : Fin p → Finset V =>
        (univ.filter fun i : Fin p => (g i).card = 0).card = p0 ∧
        (univ.filter fun i : Fin p => (g i).card = 1).card = p1 ∧
        (univ.filter fun i : Fin p => (g i).card = 2).card = p2).filter
        (fun g => (⟨univ.filter fun i => (g i).card = 0, univ.filter fun i => (g i).card = 1⟩ :
          Σ _ : Finset (Fin p), Finset (Fin p)) = ⟨S0, S1⟩) =
        Fintype.piFinset fun i => if i ∈ S0 then {∅} else if i ∈ S1 then powersetCard 1 (B i)
          else powersetCard 2 (B i) := by
      ext g
      simp only [mem_filter, Fintype.mem_piFinset, mem_powerset, Sigma.mk.injEq, heq_eq_eq]
      constructor
      · rintro ⟨⟨hg, h0, h1, h2⟩, hz, ho⟩ i
        have hc := cover3 (fun i => (g i).card) h0 h1 h2 hp i
        by_cases hi0 : i ∈ S0
        · rw [if_pos hi0]
          have : (g i).card = 0 := by
            have : i ∈ univ.filter fun i => (g i).card = 0 := by rw [hz]; exact hi0
            simpa using this
          simpa using this
        · rw [if_neg hi0]
          by_cases hi1 : i ∈ S1
          · rw [if_pos hi1]
            have : (g i).card = 1 := by
              have : i ∈ univ.filter fun i => (g i).card = 1 := by rw [ho]; exact hi1
              simpa using this
            exact mem_powersetCard.2 ⟨hg i, this⟩
          · rw [if_neg hi1]
            have n0 : (g i).card ≠ 0 := fun h => hi0 (by
              have : i ∈ univ.filter fun i => (g i).card = 0 := by simpa using h
              rwa [hz] at this)
            have n1 : (g i).card ≠ 1 := fun h => hi1 (by
              have : i ∈ univ.filter fun i => (g i).card = 1 := by simpa using h
              rwa [ho] at this)
            have : (g i).card = 2 := by omega
            exact mem_powersetCard.2 ⟨hg i, this⟩
      · intro hg
        have key : ∀ i, (i ∈ S0 → g i = ∅) ∧ (i ∉ S0 → i ∈ S1 → (g i).card = 1 ∧ g i ⊆ B i) ∧
            (i ∉ S0 → i ∉ S1 → (g i).card = 2 ∧ g i ⊆ B i) := by
          intro i
          have := hg i
          refine ⟨fun h => ?_, fun h h' => ?_, fun h h' => ?_⟩
          · rw [if_pos h] at this; simpa using this
          · rw [if_neg h, if_pos h'] at this
            exact ⟨(mem_powersetCard.1 this).2, (mem_powersetCard.1 this).1⟩
          · rw [if_neg h, if_neg h'] at this
            exact ⟨(mem_powersetCard.1 this).2, (mem_powersetCard.1 this).1⟩
        have hz : (univ.filter fun i => (g i).card = 0) = S0 := by
          ext i
          simp only [mem_filter, mem_univ, true_and]
          constructor
          · intro h
            by_contra hi0
            by_cases hi1 : i ∈ S1
            · have := ((key i).2.1 hi0 hi1).1; omega
            · have := ((key i).2.2 hi0 hi1).1; omega
          · intro h; rw [(key i).1 h]; simp
        have ho : (univ.filter fun i => (g i).card = 1) = S1 := by
          ext i
          simp only [mem_filter, mem_univ, true_and]
          constructor
          · intro h
            by_contra hi1
            by_cases hi0 : i ∈ S0
            · rw [(key i).1 hi0] at h; simp at h
            · have := ((key i).2.2 hi0 hi1).1; omega
          · intro h; exact ((key i).2.1 (hS01 i h) h).1
        have ht : (univ.filter fun i => (g i).card = 2) = (S0 ∪ S1)ᶜ := by
          ext i
          simp only [mem_filter, mem_univ, true_and, mem_compl, mem_union, not_or]
          constructor
          · intro h
            refine ⟨fun hi0 => ?_, fun hi1 => ?_⟩
            · rw [(key i).1 hi0] at h; simp at h
            · have := ((key i).2.1 (fun hi0 => by
                have := (key i).1 hi0; rw [this] at h; simp at h) hi1).1; omega
          · rintro ⟨hi0, hi1⟩; exact ((key i).2.2 hi0 hi1).1
        have hd : Disjoint S0 S1 := disjoint_left.2 fun i h0 h1 => hS01 i h1 h0
        refine ⟨⟨fun i => ?_, ?_, ?_, ?_⟩, hz, ho⟩
        · by_cases h0 : i ∈ S0
          · rw [(key i).1 h0]; exact empty_subset _
          · by_cases h1 : i ∈ S1
            · exact ((key i).2.1 h0 h1).2
            · exact ((key i).2.2 h0 h1).2
        · rw [hz, hS0]
        · rw [ho, hS1]
        · rw [ht, card_compl, card_union_of_disjoint hd, Fintype.card_fin, hS0, hS1]; omega
    rw [heq, Fintype.card_piFinset]
    have hprod : ∀ i : Fin p, (if i ∈ S0 then ({∅} : Finset (Finset V)) else if i ∈ S1 then
        powersetCard 1 (B i) else powersetCard 2 (B i)).card =
        if i ∈ S0 then 1 else if i ∈ S1 then q else q.choose 2 := by
      intro i
      by_cases h0 : i ∈ S0
      · simp [h0]
      · by_cases h1 : i ∈ S1
        · simp [h0, h1, card_powersetCard, hcard]
        · simp [h0, h1, card_powersetCard, hcard]
    rw [Finset.prod_congr rfl fun i _ => hprod i]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_ite, Finset.prod_const,
      Finset.prod_const]
    have e1 : (univ.filter fun i => i ∉ S0).filter (fun i => i ∈ S1) = S1 := by
      ext i; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨hS01 i h, h⟩⟩
    have e2 : ((univ.filter fun i => i ∉ S0).filter (fun i => ¬ i ∈ S1)).card = p2 := by
      have : ((univ.filter fun i => i ∉ S0).filter (fun i => ¬ i ∈ S1)) = (S0 ∪ S1)ᶜ := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_compl, mem_union, not_or]
      have hd : Disjoint S0 S1 := disjoint_left.2 fun i h0 h1 => hS01 i h1 h0
      rw [this, card_compl, card_union_of_disjoint hd, Fintype.card_fin, hS0, hS1]; omega
    rw [e1, e2, hS1]
  
theorem pack_pattern_count {V : Type*} [Fintype V] [DecidableEq V] (q p p0 p1 p2 : ℕ)
    (B : Fin p → Finset V) (hcard : ∀ i, (B i).card = q)
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (hcov : ∀ v, ∃ i, v ∈ B i)
    (hp : p0 + p1 + p2 = p) :
    ((univ : Finset (Finset V)).filter fun U1 =>
        (univ.filter fun i : Fin p => (B i ∩ U1).card = 0).card = p0 ∧
        (univ.filter fun i : Fin p => (B i ∩ U1).card = 1).card = p1 ∧
        (univ.filter fun i : Fin p => (B i ∩ U1).card = 2).card = p2).card
      = p.choose p0 * (p - p0).choose p1 * q ^ p1 * (q.choose 2) ^ p2 := by
  have h := card_subsets_eq_pi B hdisj hcov
    (fun g : Fin p → Finset V =>
        (univ.filter fun i : Fin p => (g i).card = 0).card = p0 ∧
        (univ.filter fun i : Fin p => (g i).card = 1).card = p1 ∧
        (univ.filter fun i : Fin p => (g i).card = 2).card = p2)
  exact h.trans (card_pi_pattern q p p0 p1 p2 B hcard hp)

/-- Every subset with the pattern has `p1 + 2 p2` elements. -/
lemma pattern_card {p q p0 p1 p2 : ℕ} (U : Finset (Fin p × Fin q)) (hp : p0 + p1 + p2 = p)
    (h0 : (univ.filter fun i : Fin p =>
      ((univ.filter fun v : Fin p × Fin q => v.1 = i) ∩ U).card = 0).card = p0)
    (h1 : (univ.filter fun i : Fin p =>
      ((univ.filter fun v : Fin p × Fin q => v.1 = i) ∩ U).card = 1).card = p1)
    (h2 : (univ.filter fun i : Fin p =>
      ((univ.filter fun v : Fin p × Fin q => v.1 = i) ∩ U).card = 2).card = p2) :
    U.card = p1 + 2 * p2 := by
  set c : Fin p → ℕ := fun i => ((univ.filter fun v : Fin p × Fin q => v.1 = i) ∩ U).card with hc
  have hU : U.card = ∑ i, c i := by
    rw [card_eq_sum_card_fiberwise (f := fun v => v.1) (t := univ) (fun _ _ => mem_univ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc]
    congr 1
    ext v
    simp only [mem_filter, mem_inter, mem_univ, true_and]
    tauto
  have hmem : ∀ i, c i = 0 ∨ c i = 1 ∨ c i = 2 := cover3 c h0 h1 h2 hp
  rw [hU, ← Finset.sum_fiberwise_of_maps_to (g := c) (t := ({0, 1, 2} : Finset ℕ))
    (fun i _ => by simpa using hmem i)]
  simp only [Finset.sum_insert, mem_insert, mem_singleton, Nat.zero_ne_one, OfNat.ofNat_ne_one,
    or_self, not_false_eq_true, Finset.sum_singleton, OfNat.zero_ne_ofNat, Nat.reduceEqDiff]
  have e : ∀ k : ℕ, (∑ i ∈ univ.filter (fun i => c i = k), c i) =
      k * (univ.filter fun i => c i = k).card := by
    intro k
    rw [Finset.sum_congr rfl (g := fun _ => k) (fun i hi => (mem_filter.1 hi).2)]
    simp [mul_comm]
  rw [e 0, e 1, e 2, h1, h2]
  ring

/-- The probability form: `packP q p p0 p1 p2` is the count over `C(q p, p1 + 2 p2)`, and it is
positive and at most `1` when `3 ≤ q`. -/
theorem packP_pos_le_one (q p p0 p1 p2 : ℕ) (hq : 3 ≤ q) (hp : p0 + p1 + p2 = p) :
    0 < packP q p p0 p1 p2 ∧ packP q p p0 p1 p2 ≤ 1 := by
  have hp0 : p0 ≤ p := by omega
  have hp1 : p1 ≤ p - p0 := by omega
  have hnum : 0 < p.choose p0 * (p - p0).choose p1 * q ^ p1 * (q.choose 2) ^ p2 := by
    have h2 : 0 < q.choose 2 := Nat.choose_pos (by omega)
    have := Nat.choose_pos hp0
    have := Nat.choose_pos hp1
    positivity
  have hle : p1 + 2 * p2 ≤ q * p := by
    have : 2 * p ≤ q * p := Nat.mul_le_mul_right p (by omega)
    omega
  have hden : 0 < (q * p).choose (p1 + 2 * p2) := Nat.choose_pos hle
  unfold packP
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by exact_mod_cast hden)]
  have hcount := pack_pattern_count q p p0 p1 p2 (V := Fin p × Fin q)
    (fun i => univ.filter fun v : Fin p × Fin q => v.1 = i)
    (fun i => by
      have : (univ.filter fun v : Fin p × Fin q => v.1 = i) = ({i} : Finset (Fin p)) ×ˢ univ := by
        ext ⟨a, b⟩; simp [eq_comm]
      rw [this]; simp)
    (fun i j hij => by
      rw [Finset.disjoint_filter]; intro v _ h1 h2; exact hij (h1.symm.trans h2))
    (fun v => ⟨v.1, by simp⟩) hp
  have hsub : ((univ : Finset (Finset (Fin p × Fin q))).filter fun U1 =>
        (univ.filter fun i : Fin p =>
          ((univ.filter fun v : Fin p × Fin q => v.1 = i) ∩ U1).card = 0).card = p0 ∧
        (univ.filter fun i : Fin p =>
          ((univ.filter fun v : Fin p × Fin q => v.1 = i) ∩ U1).card = 1).card = p1 ∧
        (univ.filter fun i : Fin p =>
          ((univ.filter fun v : Fin p × Fin q => v.1 = i) ∩ U1).card = 2).card = p2) ⊆
      powersetCard (p1 + 2 * p2) (univ : Finset (Fin p × Fin q)) := by
    intro U hU
    simp only [mem_filter, mem_univ, true_and] at hU
    rw [mem_powersetCard]
    exact ⟨subset_univ _, pattern_card U hp hU.1 hU.2.1 hU.2.2⟩
  have := card_le_card hsub
  rw [hcount, card_powersetCard, card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at this
  exact_mod_cast (by rwa [mul_comm p q] at this : _ ≤ (q * p).choose (p1 + 2 * p2))

/-- Non-vacuity: `q = 3`, `p = 2`, `p0 = 0`, `p1 = 1`, `p2 = 1`: the count is `2 * 3 * 3 = 18`
(blocks `Fin 2 × Fin 3`), and `packP 3 2 0 1 1 = 18 / C(6, 3) = 9 / 10`. -/
theorem pack_pattern_count_content :
    ((univ : Finset (Finset (Fin 2 × Fin 3))).filter fun U1 =>
        (univ.filter fun i : Fin 2 => ((univ.filter fun v : Fin 2 × Fin 3 => v.1 = i) ∩ U1).card
          = 0).card = 0 ∧
        (univ.filter fun i : Fin 2 => ((univ.filter fun v : Fin 2 × Fin 3 => v.1 = i) ∩ U1).card
          = 1).card = 1 ∧
        (univ.filter fun i : Fin 2 => ((univ.filter fun v : Fin 2 × Fin 3 => v.1 = i) ∩ U1).card
          = 2).card = 1).card = 18 ∧ packP 3 2 0 1 1 = 9 / 10 := by
  refine ⟨?_, ?_⟩
  · have := pack_pattern_count 3 2 0 1 1 (V := Fin 2 × Fin 3)
      (fun i => univ.filter fun v : Fin 2 × Fin 3 => v.1 = i)
      (fun i => by
        have : (univ.filter fun v : Fin 2 × Fin 3 => v.1 = i) =
            ({i} : Finset (Fin 2)) ×ˢ univ := by
          ext ⟨a, b⟩; simp [eq_comm]
        rw [this]; simp)
      (fun i j hij => by
        rw [Finset.disjoint_filter]; intro v _ h1 h2; exact hij (h1.symm.trans h2))
      (fun v => ⟨v.1, by simp⟩) (by norm_num)
    rw [this]; decide
  · unfold packP; norm_num [Nat.choose]

end Targets
