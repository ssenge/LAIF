import KnownPattern.Wild

/-!
# Block combinatorics for a known pattern with wildcards (README Lemmas 1 and 2)

Patterns are maps `P : ℕ → Option α` (`none` is a wildcard) and texts are maps `ℕ → α`. The region of a block is the
interval `[lo, hi)` on which the text equals a word `W` of period `q`; the left break is `lo - 1` and the right
break is `hi`.
-/

namespace WildQuery

open KnownPattern

variable {α : Type}

open Classical in
/-- The number of wildcards of `P` in `[0, m)`. -/
noncomputable def wildCount (P : ℕ → Option α) (m : ℕ) : ℕ :=
  ((Finset.range m).filter (fun i => P i = none)).card

/-- `t` is consistent: every fixed letter of `P` that falls into `[lo, hi)` equals `W` there. -/
def Cons (W : ℕ → α) (P : ℕ → Option α) (m lo hi t : ℕ) : Prop :=
  ∀ i < m, ∀ c, P i = some c → lo ≤ t + i → t + i < hi → c = W (t + i)

/-- Admissible on the left: the letter of `P` on the left break is a wildcard or differs from `W (lo - 1)`. -/
def AdmL (W : ℕ → α) (P : ℕ → Option α) (lo t : ℕ) : Prop :=
  ∀ c, P (lo - 1 - t) = some c → c ≠ W (lo - 1)

/-- Admissible on the right: the letter of `P` on the right break is a wildcard or differs from `W hi`. -/
def AdmR (W : ℕ → α) (P : ℕ → Option α) (hi t : ℕ) : Prop :=
  ∀ c, P (hi - t) = some c → c ≠ W hi

/-- If the text equals `W` on `[lo, hi)`, `P` occurs at `t` iff `t` is consistent and the fixed letters outside
`[lo, hi)` match the text. -/
theorem occ_iff_outside' {x W : ℕ → α} {P : ℕ → Option α} {m lo hi t : ℕ}
    (hx : ∀ j, lo ≤ j → j < hi → x j = W j) :
    WOcc x P m t ↔ Cons W P m lo hi t ∧
      ∀ i < m, ∀ c, P i = some c → ¬ (lo ≤ t + i ∧ t + i < hi) → x (t + i) = c := by
  constructor
  · intro h
    refine ⟨fun i hm c hc h1 h2 => ?_, fun i hm c hc _ => h i hm c hc⟩
    rw [← hx _ h1 h2, h i hm c hc]
  · rintro ⟨hc, ho⟩ i hm c hP
    by_cases hr : lo ≤ t + i ∧ t + i < hi
    · rw [hx _ hr.1 hr.2, hc i hm c hP hr.1 hr.2]
    · exact ho i hm c hP hr

/-- Fixed letter on the left break: one per class. -/
theorem left_fixed_unique' {W : ℕ → α} {P : ℕ → Option α} {m lo hi t t' q : ℕ} {c : α}
    (hW : ∀ j, W (j + q) = W j) (htt : t < t') (hdvd : q ∣ t' - t) (hlo : lo ≤ t + m) (hlt : t < lo)
    (hhi : lo + (t' - t) ≤ hi) (hc' : Cons W P m lo hi t') (hP : P (lo - 1 - t) = some c) :
    c = W (lo - 1) := by
  have e := hc' (lo - 1 - t) (by omega) c hP (by omega) (by omega)
  obtain ⟨n, hn⟩ := hdvd
  have h1 : t' + (lo - 1 - t) = lo - 1 + q * n := by omega
  rw [e, h1, periodic_mul hW]

theorem left_card {W : ℕ → α} {P : ℕ → Option α} {m lo hi q : ℕ} (E : Finset ℕ)
    (hW : ∀ j, W (j + q) = W j)
    (hcons : ∀ t ∈ E, Cons W P m lo hi t) (hclass : ∀ t ∈ E, ∀ t' ∈ E, t < t' → q ∣ t' - t)
    (hreach : ∀ t ∈ E, t < lo ∧ lo ≤ t + m) (hhi : ∀ t ∈ E, ∀ t' ∈ E, t < t' → lo + (t' - t) ≤ hi)
    (hbreak : ∀ t ∈ E, AdmL W P lo t) : E.card ≤ wildCount P m + 1 := by
  classical
  set Ew := E.filter (fun t => P (lo - 1 - t) = none)
  set Ef := E.filter (fun t => P (lo - 1 - t) ≠ none)
  have hsplit : E.card = Ew.card + Ef.card := (Finset.card_filter_add_card_filter_not _).symm
  have hEf : Ef.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Ef, Finset.mem_filter] at ha hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hab | hab
    · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 ha.2
      have := left_fixed_unique' hW hab (hclass a ha.1 b hb.1 hab) (hreach a ha.1).2 (hreach a ha.1).1
        (hhi a ha.1 b hb.1 hab) (hcons b hb.1) hc
      exact hbreak a ha.1 c hc this
    · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hb.2
      have := left_fixed_unique' hW hab (hclass b hb.1 a ha.1 hab) (hreach b hb.1).2 (hreach b hb.1).1
        (hhi b hb.1 a ha.1 hab) (hcons a ha.1) hc
      exact hbreak b hb.1 c hc this
  have hEw : Ew.card ≤ wildCount P m := by
    unfold wildCount
    apply Finset.card_le_card_of_injOn (fun t => lo - 1 - t)
    · intro t ht
      simp only [Ew, Finset.coe_filter, Set.mem_setOf_eq] at ht
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
      have := hreach t ht.1
      exact ⟨by omega, ht.2⟩
    · intro a ha b hb hab
      simp only [Ew, Finset.coe_filter, Set.mem_setOf_eq] at ha hb
      have := hreach a ha.1
      have := hreach b hb.1
      simp only at hab
      omega
  omega

/-- Fixed letter on the right break: one per class. -/
theorem right_fixed_unique {W : ℕ → α} {P : ℕ → Option α} {m lo hi t t' q : ℕ} {c : α}
    (hW : ∀ j, W (j + q) = W j) (htt : t < t') (hdvd : q ∣ t' - t) (hr' : t' ≤ hi) (hm' : hi < t' + m)
    (hlo : lo + (t' - t) ≤ hi) (hc : Cons W P m lo hi t) (hP : P (hi - t') = some c) :
    c = W hi := by
  have e := hc (hi - t') (by omega) c hP (by omega) (by omega)
  obtain ⟨n, hn⟩ := hdvd
  have h1 : hi = (t + (hi - t')) + q * n := by omega
  rw [e]
  conv_rhs => rw [h1]
  rw [periodic_mul hW]

theorem right_card {W : ℕ → α} {P : ℕ → Option α} {m lo hi q : ℕ} (E : Finset ℕ)
    (hW : ∀ j, W (j + q) = W j)
    (hcons : ∀ t ∈ E, Cons W P m lo hi t) (hclass : ∀ t ∈ E, ∀ t' ∈ E, t < t' → q ∣ t' - t)
    (hreach : ∀ t ∈ E, t ≤ hi ∧ hi < t + m) (hlo : ∀ t ∈ E, ∀ t' ∈ E, t < t' → lo + (t' - t) ≤ hi)
    (hbreak : ∀ t ∈ E, AdmR W P hi t) : E.card ≤ wildCount P m + 1 := by
  classical
  set Ew := E.filter (fun t => P (hi - t) = none)
  set Ef := E.filter (fun t => P (hi - t) ≠ none)
  have hsplit : E.card = Ew.card + Ef.card := (Finset.card_filter_add_card_filter_not _).symm
  have hEf : Ef.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Ef, Finset.mem_filter] at ha hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hab | hab
    · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hb.2
      have := right_fixed_unique hW hab (hclass a ha.1 b hb.1 hab) (hreach b hb.1).1 (hreach b hb.1).2
        (hlo a ha.1 b hb.1 hab) (hcons a ha.1) hc
      exact hbreak b hb.1 c hc this
    · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 ha.2
      have := right_fixed_unique hW hab (hclass b hb.1 a ha.1 hab) (hreach a ha.1).1 (hreach a ha.1).2
        (hlo b hb.1 a ha.1 hab) (hcons b hb.1) hc
      exact hbreak a ha.1 c hc this
  have hEw : Ew.card ≤ wildCount P m := by
    unfold wildCount
    apply Finset.card_le_card_of_injOn (fun t => hi - t)
    · intro t ht
      simp only [Ew, Finset.coe_filter, Set.mem_setOf_eq] at ht
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
      have := hreach t ht.1
      exact ⟨by omega, ht.2⟩
    · intro a ha b hb hab
      simp only [Ew, Finset.coe_filter, Set.mem_setOf_eq] at ha hb
      have := hreach a ha.1
      have := hreach b hb.1
      simp only at hab
      omega
  omega

/-! ## The anchor run -/

/-- Word of period `q` that equals `M` on `[s, s + L)`. -/
def periodWord (M : ℕ → α) (q s : ℕ) : ℕ → α := fun j => M ((j + (q - 1) * s) % q)

theorem periodWord_period (M : ℕ → α) {q : ℕ} (hq : 0 < q) (s : ℕ) :
    ∀ j, periodWord M q s (j + q) = periodWord M q s j := by
  intro j
  unfold periodWord
  have : j + q + (q - 1) * s = (j + (q - 1) * s) + q := by ring
  rw [this, Nat.add_mod_right]

theorem period_mod {M : ℕ → α} {L q : ℕ} (hq : 0 < q) (hM : HasPeriod M 0 L q) :
    ∀ u, u < L → M (u % q) = M u := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro hu
    by_cases h : u < q
    · rw [Nat.mod_eq_of_lt h]
    · have e := hM (u - q) (by omega) (by omega)
      have h1 : u - q + q = u := by omega
      rw [h1] at e
      have h2 : u % q = (u - q) % q := by
        conv_lhs => rw [← h1]
        rw [Nat.add_mod_right]
      rw [h2, ih (u - q) (by omega) (by omega), e]

theorem periodWord_mid {M : ℕ → α} {L q : ℕ} (hq : 0 < q) (hM : HasPeriod M 0 L q) (s u : ℕ) (hu : u < L) :
    periodWord M q s (s + u) = M u := by
  unfold periodWord
  have : s + u + (q - 1) * s = u + q * s := by
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  rw [this, Nat.add_mul_mod_self_left]
  exact period_mod hq hM u hu

/-- The least period of `M` on `[0, L)`, for `1 ≤ L`. -/
noncomputable def leastPeriod (M : ℕ → α) (L : ℕ) : ℕ :=
  open Classical in
  if h : ∃ p, 0 < p ∧ HasPeriod M 0 L p then Nat.find h else 1

theorem leastPeriod_spec (M : ℕ → α) {L : ℕ} (hL : 1 ≤ L) :
    0 < leastPeriod M L ∧ HasPeriod M 0 L (leastPeriod M L) ∧
      ∀ p, 0 < p → p < leastPeriod M L → ¬ HasPeriod M 0 L p := by
  classical
  have h : ∃ p, 0 < p ∧ HasPeriod M 0 L p := ⟨L, by omega, fun k _ hk => by omega⟩
  unfold leastPeriod
  rw [dif_pos h]
  refine ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, fun p hp hlt hper => ?_⟩
  exact Nat.find_min h hlt ⟨hp, hper⟩

theorem leastPeriod_le (M : ℕ → α) {L : ℕ} (hL : 1 ≤ L) : leastPeriod M L ≤ L := by
  obtain ⟨h0, hq, hmin⟩ := leastPeriod_spec M hL
  by_contra h
  exact hmin L (by omega) (by omega) (fun k _ hk => by omega)

/-- Consistent starts of a block put the anchor window on the middle. -/
theorem cons_window {W : ℕ → α} {P : ℕ → Option α} {R M : ℕ → α} {m lo hi o ℓ w b s L t : ℕ}
    (hR : ∀ i, i < ℓ → P (o + i) = some (R i)) (hom : o + ℓ ≤ m)
    (hs : s = b + o + w - 1) (hL : L = ℓ - w + 1) (hw1 : 1 ≤ w) (hwℓ : w ≤ ℓ)
    (hlo : lo ≤ s) (hhi : s + L ≤ hi) (hWM : ∀ j, j < L → W (s + j) = M j)
    (htb : b ≤ t) (htw : t < b + w) (hc : Cons W P m lo hi t) :
    ∀ j, j < L → R (s - t - o + j) = M j := by
  intro j hj
  have e := hc (s - t + j) (by omega) (R (s - t - o + j)) (by
    have := hR (s - t - o + j) (by omega)
    rwa [show o + (s - t - o + j) = s - t + j by omega] at this) (by omega) (by omega)
  rw [← hWM j hj, show s + j = t + (s - t + j) by omega]
  exact e

/-- Lemma 1: consistent starts of one block are congruent modulo `q`. -/
theorem block_class {W : ℕ → α} {P : ℕ → Option α} {R M : ℕ → α} {m lo hi o ℓ w b s L t t' q : ℕ}
    (hR : ∀ i, i < ℓ → P (o + i) = some (R i)) (hom : o + ℓ ≤ m)
    (hs : s = b + o + w - 1) (hL : L = ℓ - w + 1) (hw1 : 1 ≤ w) (hℓ1 : 1 ≤ ℓ) (hw : w = 1 ∨ 4 * w ≤ ℓ)
    (hlo : lo ≤ s) (hhi : s + L ≤ hi) (hWM : ∀ j, j < L → W (s + j) = M j)
    (hq0 : 0 < q) (hq : HasPeriod M 0 L q) (hmin : ∀ p, 0 < p → p < q → ¬ HasPeriod M 0 L p)
    (htb : b ≤ t) (htw : t < b + w) (htb' : b ≤ t') (htw' : t' < b + w)
    (hc : Cons W P m lo hi t) (hc' : Cons W P m lo hi t') (htt : t < t') : q ∣ t' - t := by
  have hwℓ : w ≤ ℓ := by omega
  have h1 := cons_window hR hom hs hL hw1 hwℓ hlo hhi hWM htb htw hc
  have h2 := cons_window hR hom hs hL hw1 hwℓ hlo hhi hWM htb' htw' hc'
  have := same_class (y := R) (M := M) (δ := s - t' - o) (δ' := s - t - o) (L := L) (q := q)
    (by omega) h2 h1 hq hq0 hmin (by omega)
  have e : s - t - o - (s - t' - o) = t' - t := by omega
  rwa [e] at this

/-- Lemma 2, counting: at most `2 (k + 1)` consistent exposed starts of a block are admissible on each side where they
are exposed. -/
theorem adm_card {W : ℕ → α} {P : ℕ → Option α} {R M : ℕ → α} {m lo hi o ℓ w b s L q : ℕ}
    (hR : ∀ i, i < ℓ → P (o + i) = some (R i)) (hom : o + ℓ ≤ m)
    (hs : s = b + o + w - 1) (hL : L = ℓ - w + 1) (hw1 : 1 ≤ w) (hℓ1 : 1 ≤ ℓ) (hw : w = 1 ∨ 4 * w ≤ ℓ)
    (hlo : lo ≤ s) (hhi : s + L ≤ hi) (hWM : ∀ j, j < L → W (s + j) = M j)
    (hq0 : 0 < q) (hq : HasPeriod M 0 L q) (hmin : ∀ p, 0 < p → p < q → ¬ HasPeriod M 0 L p)
    (hWp : ∀ j, W (j + q) = W j) (S : Finset ℕ)
    (hS : ∀ t ∈ S, b ≤ t ∧ t < b + w ∧ Cons W P m lo hi t ∧ (t < lo ∨ hi < t + m) ∧
      (t < lo → AdmL W P lo t) ∧ (hi < t + m → AdmR W P hi t)) :
    S.card ≤ 2 * (wildCount P m + 1) := by
  classical
  set SL := S.filter (fun t => t < lo)
  set SR := S.filter (fun t => hi < t + m)
  have hsub : S ⊆ SL ∪ SR := by
    intro t ht
    have := (hS t ht).2.2.2.1
    simp only [SL, SR, Finset.mem_union, Finset.mem_filter]
    rcases this with h | h
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr ⟨ht, h⟩
  have hcl : ∀ t ∈ S, ∀ t' ∈ S, t < t' → q ∣ t' - t := by
    intro t ht t' ht' htt
    obtain ⟨a1, a2, a3, -⟩ := hS t ht
    obtain ⟨b1, b2, b3, -⟩ := hS t' ht'
    exact block_class hR hom hs hL hw1 hℓ1 hw hlo hhi hWM hq0 hq hmin a1 a2 b1 b2 a3 b3 htt
  have hL1 : SL.card ≤ wildCount P m + 1 := by
    apply left_card SL hWp
    · intro t ht; exact (hS t (Finset.mem_filter.1 ht).1).2.2.1
    · intro t ht t' ht' htt; exact hcl t (Finset.mem_filter.1 ht).1 t' (Finset.mem_filter.1 ht').1 htt
    · intro t ht
      have := (hS t (Finset.mem_filter.1 ht).1).1
      exact ⟨(Finset.mem_filter.1 ht).2, by omega⟩
    · intro t ht t' ht' htt
      have := (hS t (Finset.mem_filter.1 ht).1).1
      have := (hS t' (Finset.mem_filter.1 ht').1).2.1
      omega
    · intro t ht
      exact (hS t (Finset.mem_filter.1 ht).1).2.2.2.2.1 (Finset.mem_filter.1 ht).2
  have hR1 : SR.card ≤ wildCount P m + 1 := by
    apply right_card SR hWp
    · intro t ht; exact (hS t (Finset.mem_filter.1 ht).1).2.2.1
    · intro t ht t' ht' htt; exact hcl t (Finset.mem_filter.1 ht).1 t' (Finset.mem_filter.1 ht').1 htt
    · intro t ht
      have := (hS t (Finset.mem_filter.1 ht).1).2.1
      exact ⟨by omega, (Finset.mem_filter.1 ht).2⟩
    · intro t ht t' ht' htt
      have := (hS t (Finset.mem_filter.1 ht).1).1
      have := (hS t' (Finset.mem_filter.1 ht').1).2.1
      omega
    · intro t ht
      exact (hS t (Finset.mem_filter.1 ht).1).2.2.2.2.2 (Finset.mem_filter.1 ht).2
  calc S.card ≤ (SL ∪ SR).card := Finset.card_le_card hsub
    _ ≤ SL.card + SR.card := Finset.card_union_le _ _
    _ ≤ 2 * (wildCount P m + 1) := by omega

end WildQuery
