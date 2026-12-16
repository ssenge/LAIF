import Mathlib
import QuantumSieve
/-! Balanced partitions of cycles, amplification costs and coefficient extraction. -/
namespace QuantumSieveAll
open Finset

/-- Lower bound on the probability of exactly `m` internal arcs in a balanced split. -/
noncomputable def hamP (n m : ℕ) : ℝ :=
  (((n / 2 - 1).choose (n / 2 - m - 1) : ℕ) : ℝ) ^ 2 / ((n.choose (n / 2) : ℕ) : ℝ)

/-- Passing from `6t` to an even `n < 6t + 6` adds at most two labels. -/
private lemma rounded_exponent (n t : ℕ) (h : 6 * t ≤ n) (hu : n ≤ 6 * t + 4) :
    (4 : ℝ) ^ (n / 2 + t) * 2 ^ n ≤
      (8 / 3 : ℝ) ^ n * (16 * ((27 : ℝ) / 4) ^ t) ^ 2 := by
  calc
    _ ≤ (4 : ℝ) ^ (4 * t + 2) * 2 ^ (6 * t + 4) := by
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
        (pow_le_pow_right₀ (by norm_num) hu) (by positivity) (by positivity)
    _ = (4 : ℝ) ^ (4 * t) * 2 ^ (6 * t) * 16 ^ 2 := by
      rw [pow_add, pow_add]
      ring
    _ = (8 / 3 : ℝ) ^ (6 * t) * (16 * ((27 : ℝ) / 4) ^ t) ^ 2 := by
      rw [QuantumSieve.exponent_identity]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) (by positivity)

/-- The two extra labels and the increase in the number of partitions cost a polynomial factor. -/
private lemma rounded_choose (n t : ℕ) (ht : 1 ≤ t) (h : 6 * t ≤ n) :
    16 * ((27 : ℝ) / 4) ^ t ≤
      ((n : ℝ) + 1) ^ 3 * ((n / 2 - 1).choose (n / 2 - t - 1) : ℝ) := by
  have hc : ((3 * t - 1).choose (2 * t - 1) : ℝ) ≤
      ((n / 2 - 1).choose (n / 2 - t - 1) : ℝ) := by
    rw [Nat.choose_symm_of_eq_add (show 3 * t - 1 = (2 * t - 1) + t by omega),
        Nat.choose_symm_of_eq_add (show n / 2 - 1 = (n / 2 - t - 1) + t by omega)]
    exact_mod_cast Nat.choose_le_choose t (show 3 * t - 1 ≤ n / 2 - 1 by omega)
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have h' : 6 * (t : ℝ) ≤ n := by exact_mod_cast h
  have h16 : (16 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    calc
      (16 : ℝ) = 4 ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have hp : (16 : ℝ) * (3 / 2 * (3 * (t : ℝ) + 1)) ≤ ((n : ℝ) + 1) ^ 3 := by
    rw [show ((n : ℝ) + 1) ^ 3 = ((n : ℝ) + 1) ^ 2 * (n + 1) by ring]
    exact mul_le_mul h16 (by linarith) (by positivity) (by positivity)
  calc
    _ ≤ 16 * (3 / 2 * (3 * (t : ℝ) + 1) * ((3 * t - 1).choose (2 * t - 1) : ℝ)) :=
      mul_le_mul_of_nonneg_left (QuantumSieve.prev_lower t ht) (by norm_num)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul hp hc (by positivity) (by positivity)

private lemma hamP_num_pos (n m : ℕ) :
    (0 : ℝ) < ((n / 2 - 1).choose (n / 2 - m - 1) : ℝ) := by
  exact_mod_cast Nat.choose_pos (show n / 2 - m - 1 ≤ n / 2 - 1 by omega)

/-- (A) One parameter m gives 4^L / P <= poly(n) (8/3)^n, L = n/2 + m, for every even n >= 6. -/
theorem hamiltonicity_cost_all (n : ℕ) (hn : 6 ≤ n) (he : Even n) :
    ∃ m : ℕ, m < n / 2 ∧ (4 : ℝ) ^ (n / 2 + m) / hamP n m ≤ ((n : ℝ) + 1) ^ 6 * (8 / 3 : ℝ) ^ n := by
  obtain ⟨k, hk⟩ := he
  let t := n / 6
  have ht : 1 ≤ t := by dsimp [t]; omega
  have h : 6 * t ≤ n := by dsimp [t]; omega
  have hu : n ≤ 6 * t + 4 := by dsimp [t]; omega
  refine ⟨t, by omega, ?_⟩
  have hc := hamP_num_pos n t
  have hd : (n.choose (n / 2) : ℝ) ≤ 2 ^ n := by
    exact_mod_cast Nat.choose_le_two_pow n (n / 2)
  rw [hamP, div_div_eq_mul_div, div_le_iff₀ (pow_pos hc 2)]
  calc
    _ ≤ (4 : ℝ) ^ (n / 2 + t) * 2 ^ n := mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ _ := rounded_exponent n t h hu
    _ ≤ (8 / 3 : ℝ) ^ n *
        (((n : ℝ) + 1) ^ 3 * ((n / 2 - 1).choose (n / 2 - t - 1) : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (rounded_choose n t ht h) 2) (by positivity)
    _ = _ := by ring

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

/-- (B) Counting behind P: the number of balanced subsets with exactly m inside arcs is at least C(n/2-1, n/2-m-1)^2
(exactly (n/s) C(n/2-1,s-1)^2 with s = n/2-m runs). -/
theorem ham_partition_count (n : ℕ) [NeZero n] (hn : Even n) (m : ℕ) (hm : m < n / 2) :
    ((n / 2 - 1).choose (n / 2 - m - 1)) ^ 2 ≤
      ((univ : Finset (Finset (Fin n))).filter fun S => S.card = n / 2 ∧ arcsInside S = m).card := by
  obtain ⟨k, hk⟩ := hn
  let a := n / 2 - 1
  let r := n / 2 - m - 1
  have hlen : a + a + 2 = n := by dsimp [a]; omega
  have hones : a + 1 = n / 2 := by dsimp [a]; omega
  have harcs : m + r = a := by dsimp [a, r]; omega
  obtain ⟨s, hs, hw⟩ := run_family r a a
  rw [sq, ← hs]
  apply Finset.card_le_card_of_injOn (supportWord n)
  · intro w h
    obtain ⟨h0, hl, ho, ha⟩ := hw w h
    have hl' := hl.trans hlen
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · calc
        (supportWord n w).card = ones w := by rw [← hl']; exact supportWord_card w
        _ = n / 2 := ho.trans hones
    · rw [supportWord_arcs n w hl' h0]
      omega
  · intro w h z h' he
    exact supportWord_inj n w z ((hw w h).2.1.trans hlen) ((hw z h').2.1.trans hlen) he

/-- The order of the multiplicative group represents one in characteristic two. -/
private lemma unit_count {F : Type*} [Field F] [Fintype F] (h2 : ringChar F = 2) :
    ((Fintype.card F - 1 : ℕ) : F) = 1 := by
  letI : CharP F 2 := ringChar.of_eq h2
  have hp : 1 ≤ Fintype.card F := Fintype.card_pos
  rw [Nat.cast_sub hp, FiniteField.cast_card_eq_zero F, Nat.cast_one, zero_sub, CharTwo.neg_eq]

/-- Summing a character over a complete period selects the trivial character. -/
private lemma period_sum {F : Type*} [Field F] [Fintype F] (h2 : ringChar F = 2)
    (g : Fˣ) (hg : orderOf g = Fintype.card F - 1)
    (i j : ℕ) (hi : i < Fintype.card F - 1) (hj : j < Fintype.card F - 1) :
    (∑ l ∈ range (Fintype.card F - 1), ((g : F) ^ i / (g : F) ^ j) ^ l) =
      if i = j then 1 else 0 := by
  have hn := pow_ne_zero j g.ne_zero
  by_cases he : i = j
  · subst i
    rw [div_self hn, if_pos rfl]
    simpa only [one_pow, sum_const, card_range, nsmul_one] using unit_count h2
  · have hne : (g : F) ^ i / (g : F) ^ j ≠ 1 := by
      intro h
      have hu : g ^ i = g ^ j := Units.ext ((div_eq_one_iff_eq hn).mp h)
      apply he
      refine pow_injOn_Iio_orderOf (x := g) ?_ ?_ hu
      · change i < orderOf g
        rwa [hg]
      · change j < orderOf g
        rwa [hg]
    have hp : (g : F) ^ (Fintype.card F - 1) = 1 := by
      rw [← hg]
      exact congrArg (fun x : Fˣ => (x : F)) (pow_orderOf_eq_one g)
    rw [if_neg he, geom_sum_eq hne, div_pow, pow_right_comm (g : F) i,
      pow_right_comm (g : F) j, hp]
    simp

private lemma coefficient_pair {F : Type*} [Field F] [Fintype F] (h2 : ringChar F = 2)
    (g : Fˣ) (hg : orderOf g = Fintype.card F - 1) (a γ : F)
    (i j : ℕ) (hi : i < Fintype.card F - 1) (hj : j < Fintype.card F - 1) :
    (∑ l ∈ range (Fintype.card F - 1),
      a * ((g : F) ^ l) ^ i * (γ * ((g : F) ^ l)⁻¹) ^ j) =
      if i = j then a * γ ^ j else 0 := by
  calc
    _ = a * γ ^ j * ∑ l ∈ range (Fintype.card F - 1), ((g : F) ^ i / (g : F) ^ j) ^ l := by
      rw [mul_sum]
      apply sum_congr rfl
      intro l _
      rw [mul_pow, inv_pow, pow_right_comm (g : F) l i, pow_right_comm (g : F) l j,
        div_pow, div_eq_mul_inv]
      ring
    _ = _ := by
      rw [period_sum h2 g hg i j hi hj]
      split <;> simp

/-- (C) TSP threshold test, characteristic 2: sum over l of T(g^l) * sum_{j<=W} (gamma g^-l)^j = sum_{j<=W} c_j gamma^j,
where T(y) = sum_{j<=D} c_j y^j and D, W < |F|-1. -/
theorem tsp_test_identity {F : Type*} [Field F] [Fintype F] [DecidableEq F] (h2 : ringChar F = 2)
    (g : Fˣ) (hg : orderOf g = Fintype.card F - 1) (c : ℕ → F) (D W : ℕ)
    (hD : D < Fintype.card F - 1) (hW : W < Fintype.card F - 1) (hc : ∀ j, D < j → c j = 0) (γ : F) :
    ∑ l ∈ range (Fintype.card F - 1),
        (∑ j ∈ range (D + 1), c j * ((g : F) ^ l) ^ j) * (∑ j ∈ range (W + 1), (γ * ((g : F) ^ l)⁻¹) ^ j)
      = ∑ j ∈ range (W + 1), c j * γ ^ j := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have hj' : j < Fintype.card F - 1 := by
    rw [mem_range] at hj
    omega
  simp_rw [sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ i ∈ range (D + 1), if i = j then c i * γ ^ j else 0 := by
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      exact coefficient_pair h2 g hg (c i) γ i j (by omega) hj'
    _ = _ := by
      rw [sum_ite_eq']
      by_cases h : j ∈ range (D + 1)
      · rw [if_pos h]
      · rw [if_neg h, hc j (by rw [mem_range] at h; omega), zero_mul]


end QuantumSieveAll

namespace QuantumSieveAll
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
/-- Non-vacuity of the counting theorem: for n = 6 the number of 3-subsets of the 6-cycle with exactly one inside arc is 12. -/
theorem ham_partition_count_content :
    ((Finset.univ : Finset (Finset (Fin 6))).filter fun S => S.card = 3 ∧ arcsInside S = 1).card = 12 := by
  decide +kernel

/-- Non-vacuity of the cost theorem: the run probability is positive and at most one in the range used. -/
theorem hamP_pos_le_one (n m : ℕ) (he : Even n) (hn : 2 ≤ n) (hm : m < n / 2) : 0 < hamP n m ∧ hamP n m ≤ 1 := by
  obtain ⟨k, hk⟩ := he
  have hnum := hamP_num_pos n m
  have hden : (0 : ℝ) < (n.choose (n / 2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show n / 2 ≤ n by omega)
  have hle : (n / 2 - 1).choose (n / 2 - m - 1) ^ 2 ≤ n.choose (n / 2) := by
    calc
      _ ≤ (n / 2).choose (n / 2 - m - 1) ^ 2 :=
        Nat.pow_le_pow_left (Nat.choose_le_choose _ (by omega)) _
      _ ≤ (2 * (n / 2)).choose (n / 2) :=
        QuantumSieve.choose_sq_le _ _ (by omega)
      _ = _ := by rw [show 2 * (n / 2) = n by omega]
  unfold hamP
  refine ⟨div_pos (pow_pos hnum 2) hden, ?_⟩
  rw [div_le_iff₀ hden, one_mul]
  exact_mod_cast hle

/-- Two balanced splits with strictly positive lower bounds below one. -/
theorem hamiltonicity_cost_all_content :
    hamP 6 1 = 1 / 5 ∧ hamP 12 2 = 25 / 231 := by
  have h₁ : Nat.choose 2 1 = 2 := by decide
  have h₂ : Nat.choose 6 3 = 20 := by decide
  have h₃ : Nat.choose 5 3 = 10 := by decide
  have h₄ : Nat.choose 12 6 = 924 := by decide
  norm_num [hamP, h₁, h₂, h₃, h₄]

/-- Instance of the threshold identity over the field with four elements (characteristic 2, `|F| - 1 = 3`),
with `D = W = 1` and `c j = 1` for `j ≤ 1`: for every generator `g` of the unit group and every `γ`,
the sum equals `1 + γ`. The degrees `D = W = 1` are positive, so they are not forced to zero. -/
theorem tsp_test_identity_content :
    ∃ (_ : Fact (Nat.Prime 2)) (_ : Fintype (GaloisField 2 2)) (_ : DecidableEq (GaloisField 2 2)),
    ringChar (GaloisField 2 2) = 2 ∧ Fintype.card (GaloisField 2 2) - 1 = 3 ∧
    ∃ g : (GaloisField 2 2)ˣ, orderOf g = Fintype.card (GaloisField 2 2) - 1 ∧
      ∀ γ : GaloisField 2 2,
        ∑ l ∈ Finset.range (Fintype.card (GaloisField 2 2) - 1),
          (∑ j ∈ Finset.range (1 + 1), (if j ≤ 1 then (1 : GaloisField 2 2) else 0) * ((g : GaloisField 2 2) ^ l) ^ j) *
          (∑ j ∈ Finset.range (1 + 1), (γ * ((g : GaloisField 2 2) ^ l)⁻¹) ^ j) = 1 + γ := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by norm_num)]; norm_num
  have h2 : ringChar (GaloisField 2 2) = 2 := ringChar.eq _ 2
  refine ⟨inferInstance, inferInstance, inferInstance, h2, by rw [hcard], ?_⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField 2 2)ˣ)
  have hord : orderOf g = Fintype.card (GaloisField 2 2) - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  refine ⟨g, hord, fun γ => ?_⟩
  have key := tsp_test_identity h2 g hord (fun j => if j ≤ 1 then 1 else 0) 1 1
    (by rw [hcard]; norm_num) (by rw [hcard]; norm_num) (fun j hj => by simp; omega) γ
  rw [key]
  simp [Finset.sum_range_succ]

end QuantumSieveAll

#print axioms QuantumSieveAll.hamiltonicity_cost_all
#print axioms QuantumSieveAll.ham_partition_count
#print axioms QuantumSieveAll.tsp_test_identity
#print axioms QuantumSieveAll.ham_partition_count_content
#print axioms QuantumSieveAll.hamP_pos_le_one
#print axioms QuantumSieveAll.hamiltonicity_cost_all_content
#print axioms QuantumSieveAll.tsp_test_identity_content
