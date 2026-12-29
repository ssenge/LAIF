import Mathlib

/-!
# Edge connectivity of the circulant with the nearest offsets

The circulant on `ZMod t` with the offsets `±1, …, ±r`, `2r < t`, has edge connectivity `2r`.
-/

open Finset

namespace MinCutArray

variable {t : ℕ} [NeZero t]

/-- At least `r` pairs `(a, k)` with `1 ≤ k ≤ r` leave a nonempty proper set. -/
theorem shift_boundary (r : ℕ) (hr : 2 * r < t) (s : Finset (ZMod t)) (hs : s.Nonempty) (hs' : sᶜ.Nonempty) :
    r ≤ ∑ k ∈ Ioc 0 r, (s.filter fun a => a + (k : ZMod t) ∉ s).card := by
  classical
  by_cases h : ∀ k ∈ Ioc 0 r, 1 ≤ (s.filter fun a => a + (k : ZMod t) ∉ s).card
  · calc r = ∑ _k ∈ Ioc 0 r, 1 := by simp
      _ ≤ _ := sum_le_sum h
  push Not at h
  let Inv : ℕ → Prop := fun k => 0 < k ∧ ∀ a ∈ s, a + (k : ZMod t) ∈ s
  have hex : ∃ k, Inv k := by
    obtain ⟨k, hk, hc⟩ := h
    refine ⟨k, (mem_Ioc.1 hk).1, fun a ha => ?_⟩
    have hempty := card_eq_zero.1 (Nat.lt_one_iff.1 hc)
    by_contra hn
    have : a ∈ s.filter fun a => a + (k : ZMod t) ∉ s := mem_filter.2 ⟨ha, hn⟩
    simp [hempty] at this
  set p := Nat.find hex with hp
  have hpI : Inv p := Nat.find_spec hex
  have hpr : p ≤ r := by
    obtain ⟨k, hk, hc⟩ := h
    refine (Nat.find_min' hex ⟨(mem_Ioc.1 hk).1, fun a ha => ?_⟩).trans (mem_Ioc.1 hk).2
    have hempty := card_eq_zero.1 (Nat.lt_one_iff.1 hc)
    by_contra hn
    have : a ∈ s.filter fun a => a + (k : ZMod t) ∉ s := mem_filter.2 ⟨ha, hn⟩
    simp [hempty] at this
  have hmul : ∀ n : ℕ, ∀ a ∈ s, a + (n : ZMod t) * (p : ZMod t) ∈ s := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro a ha
      have := hpI.2 _ (ih a ha)
      convert this using 1
      push_cast
      ring
  have hp2 : 2 ≤ p := by
    by_contra hcon
    have hp1 : p = 1 := by have := hpI.1; omega
    obtain ⟨a, ha⟩ := hs
    obtain ⟨b, hb⟩ := hs'
    have := hmul (b - a).val a ha
    rw [hp1, ZMod.natCast_zmod_val] at this
    simp at this
    exact (mem_compl.1 hb) this
  have htwo : ∀ j ∈ Ioc 0 r, ¬ p ∣ j → 2 ≤ (s.filter fun a => a + (j : ZMod t) ∉ s).card := by
    intro j _ hj
    have hmod : 0 < j % p := Nat.pos_of_ne_zero fun h0 => hj (Nat.dvd_of_mod_eq_zero h0)
    have hnot : ¬ ∀ a ∈ s, a + (j : ZMod t) ∈ s := by
      intro hinv
      have himg : s.image (fun a => a + (p : ZMod t)) = s :=
        eq_of_subset_of_card_le (image_subset_iff.2 hpI.2)
          (card_image_of_injective _ (add_left_injective _)).ge
      have hback : ∀ b ∈ s, b - (p : ZMod t) ∈ s := by
        intro b hb
        rw [← himg] at hb
        obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
        simpa using ha
      have hbackn : ∀ n : ℕ, ∀ a ∈ s, a - (n : ZMod t) * (p : ZMod t) ∈ s := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          intro a ha
          have := hback _ (ih a ha)
          convert this using 1
          push_cast
          ring
      have hm : Inv (j % p) := by
        refine ⟨hmod, fun a ha => ?_⟩
        have := hbackn (j / p) _ (hinv a ha)
        have hj' : (j : ZMod t) = ((j % p : ℕ) : ZMod t) + ((j / p : ℕ) : ZMod t) * (p : ZMod t) := by
          rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mul_comm, Nat.mod_add_div]
        rw [hj'] at this
        convert this using 1
        ring
      exact Nat.find_min hex (Nat.mod_lt _ hpI.1) hm
    push Not at hnot
    obtain ⟨a, ha, hna⟩ := hnot
    have hne : a ≠ a + (p : ZMod t) := by
      intro h0
      have h1 : (p : ZMod t) = 0 := by simpa using h0.symm
      rw [ZMod.natCast_eq_zero_iff] at h1
      have := Nat.le_of_dvd hpI.1 h1
      omega
    refine one_lt_card.2 ⟨a, mem_filter.2 ⟨ha, hna⟩, a + p, mem_filter.2 ⟨hpI.2 a ha, ?_⟩, hne⟩
    intro hcon
    apply hna
    have himg : s.image (fun a => a + (p : ZMod t)) = s :=
      eq_of_subset_of_card_le (image_subset_iff.2 hpI.2)
        (card_image_of_injective _ (add_left_injective _)).ge
    rw [← himg] at hcon
    obtain ⟨b, hb, hbe⟩ := mem_image.1 hcon
    have : b = a + j := by
      have h2 : b + (p : ZMod t) = (a + j) + p := by rw [hbe]; ring
      exact add_right_cancel h2
    rwa [this] at hb
  have hcount : r ≤ 2 * ((Ioc 0 r).filter fun j => ¬ p ∣ j).card := by
    have h1 := card_filter_add_card_filter_not (s := Ioc 0 r) (fun j => p ∣ j)
    rw [Nat.Ioc_filter_dvd_card_eq_div, Nat.card_Ioc, Nat.sub_zero] at h1
    have h2 : r / p ≤ r / 2 := Nat.div_le_div_left hp2 (by norm_num)
    omega
  calc r ≤ 2 * ((Ioc 0 r).filter fun j => ¬ p ∣ j).card := hcount
    _ = ∑ _j ∈ (Ioc 0 r).filter (fun j => ¬ p ∣ j), 2 := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ j ∈ (Ioc 0 r).filter (fun j => ¬ p ∣ j), (s.filter fun a => a + (j : ZMod t) ∉ s).card :=
        sum_le_sum fun j hj => htwo j (mem_filter.1 hj).1 (mem_filter.1 hj).2
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

/-- The offsets `±1, …, ±r`. -/
def off {r : ℕ} (p : Fin r × Bool) : ZMod t :=
  if p.2 then ((p.1.val + 1 : ℕ) : ZMod t) else -((p.1.val + 1 : ℕ) : ZMod t)

theorem off_neg {r : ℕ} (k : Fin r) (b : Bool) : (off (k, !b) : ZMod t) = - off (k, b) := by
  cases b <;> simp [off]

theorem natCast_inj_lt {a b : ℕ} (ha : a < t) (hb : b < t) (h : (a : ZMod t) = b) : a = b := by
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this

theorem off_ne_zero {r : ℕ} (hr : 2 * r < t) (p : Fin r × Bool) : (off p : ZMod t) ≠ 0 := by
  have h : ((p.1.val + 1 : ℕ) : ZMod t) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd (Nat.succ_pos _) h0
    have := p.1.isLt
    omega
  unfold off
  split_ifs
  · exact h
  · exact neg_ne_zero.2 h

theorem off_injective {r : ℕ} (hr : 2 * r < t) : Function.Injective (off : Fin r × Bool → ZMod t) := by
  rintro ⟨k, b⟩ ⟨k', b'⟩ h
  have hk := k.isLt
  have hk' := k'.isLt
  have mixed : ((k.val + 1 : ℕ) : ZMod t) ≠ -((k'.val + 1 : ℕ) : ZMod t) := by
    intro h0
    have h1 : ((k.val + 1 + (k'.val + 1) : ℕ) : ZMod t) = 0 := by
      rw [Nat.cast_add, h0, neg_add_cancel]
    rw [ZMod.natCast_eq_zero_iff] at h1
    have := Nat.le_of_dvd (by omega) h1
    omega
  have same : ((k.val + 1 : ℕ) : ZMod t) = ((k'.val + 1 : ℕ) : ZMod t) → k = k' := by
    intro h0
    have := natCast_inj_lt (by omega) (by omega) h0
    exact Fin.ext (by omega)
  cases b <;> cases b' <;> simp only [off, Bool.false_eq_true, ↓reduceIte] at h
  · rw [same (neg_injective h)]
  · exact absurd h (fun e => mixed (by rw [← e, neg_neg]))
  · exact absurd h mixed
  · rw [same h]

/-- The weight of the circulant. -/
def circ (r τ : ℕ) (a b : ZMod t) : ℕ := if ∃ p : Fin r × Bool, b = a + off p then τ else 0

theorem circ_symm (r τ : ℕ) (a b : ZMod t) : circ r τ a b = circ r τ b a := by
  have key : ∀ a b : ZMod t, (∃ p : Fin r × Bool, b = a + off p) → ∃ p : Fin r × Bool, a = b + off p := by
    rintro a b ⟨⟨k, s⟩, h⟩
    exact ⟨(k, !s), by rw [off_neg, h]; ring⟩
  unfold circ
  exact if_congr ⟨key a b, key b a⟩ rfl rfl

theorem circ_self (r τ : ℕ) (hr : 2 * r < t) (a : ZMod t) : circ r τ a a = 0 := by
  refine if_neg ?_
  rintro ⟨p, hp⟩
  exact off_ne_zero hr p (by simpa using hp.symm)

theorem sum_circ (r τ : ℕ) (hr : 2 * r < t) (a : ZMod t) (u : Finset (ZMod t)) :
    ∑ b ∈ u, circ r τ a b = ∑ p : Fin r × Bool, if a + off p ∈ u then τ else 0 := by
  classical
  have h : ∀ b : ZMod t, circ r τ a b = ∑ p : Fin r × Bool, if b = a + off p then τ else 0 := by
    intro b
    unfold circ
    split_ifs with hb
    · obtain ⟨p, hp⟩ := hb
      rw [sum_eq_single p]
      · rw [if_pos hp]
      · intro p' _ hne
        exact if_neg fun h' => hne (off_injective hr (add_left_cancel (h'.symm.trans hp)))
      · simp
    · exact (sum_eq_zero fun p _ => if_neg fun h' => hb ⟨p, h'⟩).symm
  simp only [h]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_ite_eq']

/-- A cut of the circulant has weight at least `2 r τ`. -/
theorem circ_cut (r τ : ℕ) (hr : 2 * r < t) (s : Finset (ZMod t)) (hs : s.Nonempty) (hs' : sᶜ.Nonempty) :
    τ * (2 * r) ≤ ∑ a ∈ s, ∑ b ∈ sᶜ, circ r τ a b := by
  classical
  let n : Finset (ZMod t) := s.image Neg.neg
  have hn : n.Nonempty := hs.image _
  have hn' : nᶜ.Nonempty := by
    obtain ⟨b, hb⟩ := hs'
    refine ⟨-b, mem_compl.2 fun h => ?_⟩
    obtain ⟨a, ha, hab⟩ := mem_image.1 h
    exact (mem_compl.1 hb) (neg_injective hab ▸ ha)
  have hmem : ∀ z : ZMod t, z ∈ n ↔ -z ∈ s := by
    intro z
    constructor
    · intro h
      obtain ⟨a, ha, rfl⟩ := mem_image.1 h
      simpa using ha
    · intro h
      exact mem_image.2 ⟨-z, h, neg_neg z⟩
  have h1 := shift_boundary r hr s hs hs'
  have h2 := shift_boundary r hr n hn hn'
  have h3 : ∀ k : ℕ, (n.filter fun a => a + (k : ZMod t) ∉ n).card
      = (s.filter fun a => a + -(k : ZMod t) ∉ s).card := by
    intro k
    have : (n.filter fun a => a + (k : ZMod t) ∉ n)
        = (s.filter fun a => a + -(k : ZMod t) ∉ s).image Neg.neg := by
      ext z
      simp only [mem_filter, mem_image]
      constructor
      · rintro ⟨hz, hz'⟩
        refine ⟨-z, ⟨(hmem z).1 hz, fun h => hz' ((hmem _).2 ?_)⟩, neg_neg z⟩
        rwa [neg_add]
      · rintro ⟨a, ⟨ha, ha'⟩, rfl⟩
        refine ⟨(hmem _).2 (by simpa using ha), fun h => ha' ?_⟩
        have := (hmem _).1 h
        rwa [neg_add, neg_neg] at this
    rw [this, card_image_of_injective _ neg_injective]
  simp only [h3] at h2
  have hfin : ∀ f : ℕ → ℕ, ∑ k : Fin r, f (k.val + 1) = ∑ k ∈ Ioc 0 r, f k := by
    intro f
    rw [Fin.sum_univ_eq_sum_range (fun k => f (k + 1)), range_eq_Ico, sum_Ico_add' f 0 r 1]
    refine sum_congr ?_ fun _ _ => rfl
    ext k
    simp
    omega
  have key : ∑ a ∈ s, ∑ b ∈ sᶜ, circ r τ a b
      = τ * ∑ p : Fin r × Bool, (s.filter fun a => a + off p ∉ s).card := by
    simp only [sum_circ r τ hr]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    simp only [mem_compl]
  rw [key]
  refine Nat.mul_le_mul_left _ ?_
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, off, ↓reduceIte, Bool.false_eq_true]
  rw [sum_add_distrib, hfin fun k => (s.filter fun a => a + (k : ZMod t) ∉ s).card,
    hfin fun k => (s.filter fun a => a + -(k : ZMod t) ∉ s).card]
  omega

end MinCutArray
