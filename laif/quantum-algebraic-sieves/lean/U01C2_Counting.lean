import Mathlib

/-!
Admissible subsets of a cyclic order.

For a cyclic sequence of `n` vertices and a subset `S` of positions, the arcs inside `S` are the
consecutive pairs both in `S`.  The number of subsets of size `n₁` with exactly `m` inside arcs is
at least `C(n₁-1, n₁-m-1) C(n₂-1, n₁-m-1)` where `n₂ = n - n₁`: a subset is described by the
lengths of its alternating blocks.
-/

namespace U01C2
open Finset


/-- arcs of the cycle 0 -> 1 -> ... -> n-1 -> 0 with both ends in S -/
def arcsInside {n : ℕ} [NeZero n] (S : Finset (Fin n)) : ℕ :=
  (univ.filter fun i : Fin n => i ∈ S ∧ finRotate n i ∈ S).card

/-! ### Alternating runs

The bit beyond the last position is one. For a word beginning with one this
convention reads the cyclic successor even at the last position.
-/

private def readBit : List Bool → ℕ → Bool
  | [], _ => true
  | b :: _, 0 => b
  | _ :: w, i + 1 => readBit w i

private def ones : List Bool → ℕ
  | [] => 0
  | b :: w => (if b = true then 1 else 0) + ones w

private def links : List Bool → ℕ
  | [] => 0
  | b :: w => (if b = true ∧ readBit w 0 = true then 1 else 0) + links w

private def block (b : Bool) : ℕ → List Bool → List Bool
  | 0, w => w
  | k + 1, w => b :: block b k w

private lemma block_length (b : Bool) (k : ℕ) (w : List Bool) :
    (block b k w).length = k + w.length := by
  induction k with
  | zero => simp [block]
  | succ k ih => simp only [block, List.length_cons, ih]; omega

/-- A run ending before the opposite bit determines its length and its suffix. -/
private lemma block_unique (b : Bool) (i j : ℕ) (v w : List Bool)
    (hv : readBit v 0 ≠ b) (hw : readBit w 0 ≠ b)
    (h : block b i v = block b j w) : i = j ∧ v = w := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact ⟨rfl, h⟩
    | succ j =>
      exfalso
      apply hv
      change v = b :: block b j w at h
      simp [h, readBit]
  | succ i ih =>
    cases j with
    | zero =>
      exfalso
      apply hw
      change b :: block b i v = w at h
      simp [← h, readBit]
    | succ j =>
      change b :: block b i v = b :: block b j w at h
      obtain ⟨he, he'⟩ := ih j (List.cons.inj h).2
      exact ⟨congrArg Nat.succ he, he'⟩

private def runPair (u v : ℕ) (w : List Bool) :=
  block true (u + 1) (block false (v + 1) w)

private lemma runPair_unique (u v x y : ℕ) (w z : List Bool)
    (hw : readBit w 0 = true) (hz : readBit z 0 = true)
    (h : runPair u v w = runPair x y z) : u = x ∧ v = y ∧ w = z := by
  obtain ⟨hu, h'⟩ := block_unique true (u + 1) (x + 1)
    (block false (v + 1) w) (block false (y + 1) z)
    (by simp [block, readBit]) (by simp [block, readBit]) h
  obtain ⟨hv, h''⟩ := block_unique false (v + 1) (y + 1) w z
    (by simp [hw]) (by simp [hz]) h'
  exact ⟨Nat.succ.inj hu, Nat.succ.inj hv, h''⟩

private lemma zero_block (v : ℕ) (w : List Bool) :
    ones (block false v w) = ones w ∧ links (block false v w) = links w := by
  induction v with
  | zero => exact ⟨rfl, rfl⟩
  | succ v ih => simp [block, ones, links, ih.1, ih.2]

/-- A new pair of runs contributes `u + 1` ones and `u` internal arcs. -/
private lemma runPair_stats (u v : ℕ) (w : List Bool) :
    ones (runPair u v w) = u + 1 + ones w ∧ links (runPair u v w) = u + links w := by
  induction u with
  | zero =>
    have h := zero_block (v + 1) w
    change ones (true :: block false (v + 1) w) = _ ∧
      links (true :: block false (v + 1) w) = _
    have hb : readBit (block false (v + 1) w) 0 = false := rfl
    simp [ones, links, hb, h.1, h.2]
  | succ u ih =>
    have hb : readBit (runPair u v w) 0 = true := rfl
    change ones (true :: runPair u v w) = _ ∧ links (true :: runPair u v w) = _
    simp [ones, links, hb, ih.1, ih.2] <;> omega

private lemma sum_cuts (a r : ℕ) :
    (∑ i ∈ range a, i.choose r) = a.choose (r + 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

private def runWord (a b r : ℕ) (w : List Bool) : Prop :=
  readBit w 0 = true ∧ w.length = a + b + 2 ∧ ones w = a + 1 ∧ links w + r = a

/-- There are independent choices of `r` cuts among the `a` gaps between
ones and among the `b` gaps between zeros. -/
private lemma run_family (r : ℕ) : ∀ a b : ℕ, ∃ s : Finset (List Bool),
    s.card = a.choose r * b.choose r ∧ ∀ w ∈ s, runWord a b r w := by
  induction r with
  | zero =>
    intro a b
    refine ⟨{runPair a b []}, by simp, ?_⟩
    intro w hw
    rw [mem_singleton] at hw
    subst w
    obtain ⟨ho, hl⟩ := runPair_stats a b []
    refine ⟨rfl, ?_, ?_, ?_⟩
    · simp only [runPair, block_length, List.length_nil]; omega
    · simp [ho, ones]
    · simp [hl, links]
  | succ r ih =>
    intro a b
    choose f hf hg using ih
    let s : Finset (Σ _ : ℕ × ℕ, List Bool) :=
      ((range a) ×ˢ (range b)).sigma (fun p => f p.1 p.2)
    let encode : (Σ _ : ℕ × ℕ, List Bool) → List Bool :=
      fun p => runPair (a - 1 - p.1.1) (b - 1 - p.1.2) p.2
    have hs (i j : ℕ) (w : List Bool) (hw : ⟨(i, j), w⟩ ∈ s) :
        i < a ∧ j < b ∧ runWord i j r w := by
      simp only [s, mem_sigma, mem_product, mem_range] at hw
      exact ⟨hw.1.1, hw.1.2, hg i j w hw.2⟩
    have hinj : Set.InjOn encode (↑s : Set (Σ _ : ℕ × ℕ, List Bool)) := by
      rintro ⟨⟨i, j⟩, w⟩ hw ⟨⟨k, l⟩, z⟩ hz he
      obtain ⟨hi, hj, hw'⟩ := hs i j w hw
      obtain ⟨hk, hl, hz'⟩ := hs k l z hz
      obtain ⟨hu, hv, heq⟩ := runPair_unique (a - 1 - i) (b - 1 - j)
        (a - 1 - k) (b - 1 - l) w z hw'.1 hz'.1 he
      have hik : i = k := by omega
      have hjl : j = l := by omega
      subst k l z
      rfl
    refine ⟨s.image encode, ?_, ?_⟩
    · rw [card_image_of_injOn hinj]
      dsimp only [s]
      rw [card_sigma, sum_product]
      simp only [hf, ← mul_sum, ← sum_mul, sum_cuts]
    · intro v hv
      obtain ⟨⟨⟨i, j⟩, w⟩, hw, rfl⟩ := mem_image.mp hv
      obtain ⟨hi, hj, _, hlen, ho, hl⟩ := hs i j w hw
      dsimp only [encode]
      obtain ⟨hp, hq⟩ := runPair_stats (a - 1 - i) (b - 1 - j) w
      refine ⟨rfl, ?_, ?_, ?_⟩
      · simp only [runPair, block_length]; omega
      · omega
      · omega

private def supportWord (n : ℕ) (w : List Bool) : Finset (Fin n) :=
  univ.filter fun i => readBit w i.val = true

private lemma mem_supportWord {n : ℕ} (i : Fin n) (w : List Bool) :
    i ∈ supportWord n w ↔ readBit w i.val = true := by
  simp [supportWord]

private lemma word_ext (w z : List Bool) (h : w.length = z.length)
    (hb : ∀ i < w.length, readBit w i = readBit z i) : w = z := by
  induction w generalizing z with
  | nil => cases z <;> simp_all
  | cons b w ih =>
    cases z with
    | nil => simp at h
    | cons c z =>
      have he : b = c := hb 0 (by simp)
      have ht : w = z := by
        refine ih z (by simpa using h) ?_
        intro i hi
        exact hb (i + 1) (Nat.succ_lt_succ hi)
      rw [he, ht]

private lemma supportWord_inj (n : ℕ) (w z : List Bool)
    (hw : w.length = n) (hz : z.length = n)
    (h : supportWord n w = supportWord n z) : w = z := by
  apply word_ext w z (hw.trans hz.symm)
  intro i hi
  let j : Fin n := ⟨i, by omega⟩
  have he : readBit w i = true ↔ readBit z i = true := by
    change readBit w j.val = true ↔ readBit z j.val = true
    rw [← mem_supportWord, ← mem_supportWord, h]
  cases hw' : readBit w i <;> cases hz' : readBit z i <;> simp_all

private lemma supportWord_card (w : List Bool) :
    (supportWord w.length w).card = ones w := by
  induction w with
  | nil => simp [supportWord, ones]
  | cons b w ih =>
    unfold supportWord at *
    rw [List.length_cons, Fin.card_filter_univ_succ']
    change (if b = true then 1 else 0) +
      (univ.filter fun i : Fin w.length => readBit w i.val = true).card = _
    rw [ih, ones]

private lemma links_card (w : List Bool) :
    (univ.filter fun i : Fin w.length =>
      readBit w i.val = true ∧ readBit w (i.val + 1) = true).card = links w := by
  induction w with
  | nil => simp [links]
  | cons b w ih =>
    rw [List.length_cons, Fin.card_filter_univ_succ']
    change (if b = true ∧ readBit w 0 = true then 1 else 0) +
      (univ.filter fun i : Fin w.length =>
        readBit w i.val = true ∧ readBit w (i.val + 1) = true).card = _
    rw [ih, links]

private lemma readBit_end (w : List Bool) : readBit w w.length = true := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

private lemma readBit_rotate (n : ℕ) (w : List Bool) (hw : w.length = n)
    (h0 : readBit w 0 = true) (i : Fin n) :
    readBit w (finRotate n i).val = readBit w (i.val + 1) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨k, hk⟩ := i
    by_cases h : k < n
    · rw [finRotate_of_lt h]
    · have he : k = n := by omega
      subst k
      rw [finRotate_last']
      change readBit w 0 = readBit w (n + 1)
      rw [h0, ← hw, readBit_end]

private lemma supportWord_arcs (n : ℕ) [NeZero n] (w : List Bool)
    (hw : w.length = n) (h0 : readBit w 0 = true) :
    arcsInside (supportWord n w) = links w := by
  unfold arcsInside
  calc
    _ = (univ.filter fun i : Fin n =>
        readBit w i.val = true ∧ readBit w (i.val + 1) = true).card := by
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro i _
      rw [mem_supportWord, mem_supportWord, readBit_rotate n w hw h0]
    _ = _ := by subst n; exact links_card w

/-- Counting admissible subsets: the number of subsets of positions of the `n`-cycle with `n₁`
elements and exactly `m` inside arcs is at least `C(n₁-1, n₁-m-1) C(n₂-1, n₁-m-1)`. -/
theorem tour_subset_count (n : ℕ) [NeZero n] (n₁ n₂ m : ℕ) (hn : n₁ + n₂ = n) (h1 : 1 ≤ n₁)
    (h2 : 1 ≤ n₂) (hm : m < n₁) :
    (n₁ - 1).choose (n₁ - m - 1) * (n₂ - 1).choose (n₁ - m - 1) ≤
      ((univ : Finset (Finset (Fin n))).filter fun S => S.card = n₁ ∧ arcsInside S = m).card := by
  let a := n₁ - 1
  let b := n₂ - 1
  let r := n₁ - m - 1
  have hlen : a + b + 2 = n := by dsimp [a, b]; omega
  have hones : a + 1 = n₁ := by dsimp [a]; omega
  have harcs : m + r = a := by dsimp [a, r]; omega
  obtain ⟨s, hs, hw⟩ := run_family r a b
  have : (n₁ - 1).choose (n₁ - m - 1) * (n₂ - 1).choose (n₁ - m - 1) = s.card := hs.symm
  rw [this]
  apply Finset.card_le_card_of_injOn (supportWord n)
  · intro w h
    obtain ⟨h0, hl, ho, ha⟩ := hw w h
    have hl' := hl.trans hlen
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · calc
        (supportWord n w).card = ones w := by rw [← hl']; exact supportWord_card w
        _ = n₁ := ho.trans hones
    · rw [supportWord_arcs n w hl' h0]
      omega
  · intro w h z h' he
    exact supportWord_inj n w z ((hw w h).2.1.trans hlen) ((hw z h').2.1.trans hlen) he

end U01C2
