import Mathlib

/-!
# Few indices hit a scale

The inputs are put in a random order `σ`, and the pattern with index `i` consists of the first `4 ^ i` inputs.
For nonnegative weights the expected number of indices `i` whose weight is below `2 D` while the weight of the
index `i + 1` is at least `D` is at most `8 / 3`.
-/

namespace PatternClustering

open Finset Equiv

variable {N : ℕ}

/-- Weight of the first `a` inputs in the order `σ`. -/
def wt (w : Fin N → ℝ) (σ : Perm (Fin N)) (a : ℕ) : ℝ := ∑ j : Fin N, if j.1 < a then w (σ j) else 0

theorem wt_nonneg {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) (σ : Perm (Fin N)) (a : ℕ) : 0 ≤ wt w σ a :=
  sum_nonneg fun j _ => by split_ifs; exacts [hw _, le_rfl]

theorem swap_lt {j j' x : Fin N} {a : ℕ} (hj : j.1 < a) (hj' : j'.1 < a) : (swap j j' x).1 < a ↔ x.1 < a := by
  by_cases h1 : x = j
  · subst h1; rw [swap_apply_left]; exact ⟨fun _ => hj, fun _ => hj'⟩
  · by_cases h2 : x = j'
    · subst h2; rw [swap_apply_right]; exact ⟨fun _ => hj', fun _ => hj⟩
    · rw [swap_apply_of_ne_of_ne h1 h2]

/-- Exchanging two of the first `a` inputs does not change their total weight. -/
theorem wt_swap (w : Fin N → ℝ) (σ : Perm (Fin N)) {a : ℕ} {j j' : Fin N} (hj : j.1 < a) (hj' : j'.1 < a) :
    wt w (σ * swap j j') a = wt w σ a := by
  unfold wt
  rw [← Equiv.sum_comp (swap j j') (fun x : Fin N => if x.1 < a then w (σ x) else 0)]
  refine sum_congr rfl fun x _ => ?_
  simp only [Perm.mul_apply, swap_lt hj hj']

theorem card_lt {a : ℕ} (ha : a ≤ N) : (univ.filter fun j : Fin N => j.1 < a).card = a := by
  have h : (univ.filter fun j : Fin N => j.1 < a).map Fin.valEmbedding = range a := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [← card_map Fin.valEmbedding, h, card_range]

/-- If `g` does not depend on the order of the first `b` inputs, then given `g` the first `a ≤ b` inputs carry on
average the fraction `a / b` of the weight of the first `b`. -/
theorem average (w : Fin N → ℝ) (g : Perm (Fin N) → ℝ) {a b : ℕ} (hab : a ≤ b) (hb0 : 0 < b) (hb : b ≤ N)
    (hg : ∀ σ (j j' : Fin N), j.1 < b → j'.1 < b → g (σ * swap j j') = g σ) :
    (b : ℝ) * ∑ σ, g σ * wt w σ a = a * ∑ σ, g σ * wt w σ b := by
  let j₀ : Fin N := ⟨0, by omega⟩
  have hs : ∀ j : Fin N, j.1 < b → ∑ σ, g σ * w (σ j) = ∑ σ, g σ * w (σ j₀) := by
    intro j hj
    rw [← Equiv.sum_comp (Equiv.mulRight (swap j j₀)) (fun σ => g σ * w (σ j₀))]
    refine sum_congr rfl fun σ _ => ?_
    simp only [Equiv.coe_mulRight, Perm.mul_apply, swap_apply_right]
    rw [hg σ j j₀ hj hb0]
  have key : ∀ c : ℕ, c ≤ b → ∑ σ, g σ * wt w σ c = c * ∑ σ, g σ * w (σ j₀) := by
    intro c hc
    have h1 : ∀ σ : Perm (Fin N), g σ * wt w σ c = ∑ j ∈ univ.filter (fun j : Fin N => j.1 < c), g σ * w (σ j) := by
      intro σ
      rw [wt, ← sum_filter, mul_sum]
    rw [sum_congr rfl fun σ _ => h1 σ, sum_comm,
      sum_congr rfl fun j hj => hs j (lt_of_lt_of_le (mem_filter.1 hj).2 hc), sum_const,
      card_lt (hc.trans hb), nsmul_eq_mul]
  rw [key a hab, key b le_rfl]
  ring

/-- `t` is the largest index up to `m` whose weight is below `2 D`. -/
def Top (w : Fin N → ℝ) (D : ℝ) (m : ℕ) (σ : Perm (Fin N)) (t : ℕ) : Prop :=
  wt w σ (4 ^ t) < 2 * D ∧ ∀ s, t < s → s ≤ m → 2 * D ≤ wt w σ (4 ^ s)

/-- The index `i` hits the scale `D`. -/
def Hit (w : Fin N → ℝ) (D : ℝ) (σ : Perm (Fin N)) (i : ℕ) : Prop :=
  wt w σ (4 ^ i) < 2 * D ∧ D ≤ wt w σ (4 ^ (i + 1))

open Classical in
/-- Number of indices below `m` that hit the scale `D`. -/
noncomputable def hits (w : Fin N → ℝ) (D : ℝ) (m : ℕ) (σ : Perm (Fin N)) : ℝ :=
  ∑ i ∈ range m, if Hit w D σ i then 1 else 0

open Classical in
/-- Indicator of `Top`. -/
noncomputable def top (w : Fin N → ℝ) (D : ℝ) (m t : ℕ) (σ : Perm (Fin N)) : ℝ := if Top w D m σ t then 1 else 0

theorem top_nonneg {w : Fin N → ℝ} {D : ℝ} {m t : ℕ} {σ : Perm (Fin N)} : 0 ≤ top w D m t σ := by
  unfold top; split_ifs <;> norm_num

theorem top_swap (w : Fin N → ℝ) (D : ℝ) (m t : ℕ) (σ : Perm (Fin N)) (j j' : Fin N) (hj : j.1 < 4 ^ t)
    (hj' : j'.1 < 4 ^ t) : top w D m t (σ * swap j j') = top w D m t σ := by
  have h : Top w D m (σ * swap j j') t ↔ Top w D m σ t := by
    unfold Top
    rw [wt_swap w σ hj hj']
    refine and_congr_right fun _ => forall_congr' fun s => forall_congr' fun hs => forall_congr' fun _ => ?_
    have h4 : 4 ^ t ≤ 4 ^ s := Nat.pow_le_pow_right (by norm_num) hs.le
    rw [wt_swap w σ (lt_of_lt_of_le hj h4) (lt_of_lt_of_le hj' h4)]
  by_cases h1 : Top w D m σ t
  · rw [show top w D m t σ = 1 from if_pos h1, show top w D m t (σ * swap j j') = 1 from if_pos (h.2 h1)]
  · rw [show top w D m t σ = 0 from if_neg h1,
      show top w D m t (σ * swap j j') = 0 from if_neg (fun h2 => h1 (h.1 h2))]

theorem sum_top_le (w : Fin N → ℝ) (D : ℝ) (m : ℕ) (σ : Perm (Fin N)) : ∑ t ∈ range (m + 1), top w D m t σ ≤ 1 := by
  classical
  by_cases h : ∃ t ∈ range (m + 1), Top w D m σ t
  · obtain ⟨t, ht, hT⟩ := h
    rw [sum_eq_single_of_mem t ht]
    · unfold top; split_ifs <;> norm_num
    · intro s hs hst
      unfold top
      rw [if_neg]
      intro hS
      rw [mem_range] at hs ht
      rcases lt_or_gt_of_ne hst with h1 | h1
      · exact absurd hT.1 (not_lt.2 (hS.2 t h1 (by omega)))
      · exact absurd hS.1 (not_lt.2 (hT.2 s h1 (by omega)))
  · push_neg at h
    rw [sum_eq_zero fun t ht => ?_]
    · norm_num
    · unfold top; rw [if_neg (h t ht)]

theorem exists_top {w : Fin N → ℝ} {D : ℝ} {m i : ℕ} {σ : Perm (Fin N)} (hi : i ≤ m) (h : wt w σ (4 ^ i) < 2 * D) :
    ∃ t, i ≤ t ∧ t ≤ m ∧ Top w D m σ t := by
  classical
  let P : ℕ → Prop := fun t => wt w σ (4 ^ t) < 2 * D
  refine ⟨Nat.findGreatest P m, Nat.le_findGreatest hi h, Nat.findGreatest_le m, ?_, fun s h1 h2 => ?_⟩
  · exact Nat.findGreatest_spec (P := P) hi h
  · exact not_lt.1 (Nat.findGreatest_is_greatest (P := P) h1 h2)

/-- Pointwise bound: two hits at the top, and Markov's inequality below. -/
theorem hits_le {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) {D : ℝ} (hD : 0 < D) (m : ℕ) (σ : Perm (Fin N)) :
    hits w D m σ ≤ ∑ t ∈ range (m + 1), top w D m t σ * (2 + ∑ s ∈ range t, wt w σ (4 ^ s) / D) := by
  classical
  have hq : ∀ s, 0 ≤ wt w σ (4 ^ s) / D := fun s => div_nonneg (wt_nonneg hw _ _) hD.le
  have hterm : ∀ t, 0 ≤ top w D m t σ * (2 + ∑ s ∈ range t, wt w σ (4 ^ s) / D) := fun t =>
    mul_nonneg top_nonneg (add_nonneg (by norm_num) (sum_nonneg fun s _ => hq s))
  by_cases h : ∃ i ∈ range m, Hit w D σ i
  swap
  · push_neg at h
    unfold hits
    rw [sum_eq_zero fun i hi => if_neg (h i hi)]
    exact sum_nonneg fun t _ => hterm t
  obtain ⟨i₀, hi₀, hH⟩ := h
  obtain ⟨t, -, htm, hT⟩ := exists_top (mem_range.1 hi₀).le hH.1
  let f : ℕ → ℝ := fun i => if D ≤ wt w σ (4 ^ (i + 1)) then 1 else 0
  have hf0 : ∀ i, 0 ≤ f i := fun i => by simp only [f]; split_ifs <;> norm_num
  have hf1 : ∀ i, f i ≤ 1 := fun i => by simp only [f]; split_ifs <;> norm_num
  have hfq : ∀ i, f i ≤ wt w σ (4 ^ (i + 1)) / D := fun i => by
    simp only [f]; split_ifs with h1
    · rwa [one_le_div hD]
    · exact hq _
  have h1 : hits w D m σ ≤ ∑ i ∈ range (t + 1), f i := by
    have h2 : ∀ i ∈ range m, (if Hit w D σ i then (1 : ℝ) else 0) ≤ if i ∈ range (t + 1) then f i else 0 := by
      intro i hi
      by_cases hh : Hit w D σ i
      · have hit : i ≤ t := by
          by_contra hlt
          exact absurd hh.1 (not_lt.2 (hT.2 i (by omega) (mem_range.1 hi).le))
        rw [if_pos hh, if_pos (mem_range.2 (by omega))]
        simp only [f]; rw [if_pos hh.2]
      · rw [if_neg hh]; split_ifs; exacts [hf0 i, le_rfl]
    calc hits w D m σ ≤ ∑ i ∈ range m, if i ∈ range (t + 1) then f i else 0 := sum_le_sum h2
      _ = ∑ i ∈ range m ∩ range (t + 1), f i := by rw [sum_ite_mem]
      _ ≤ ∑ i ∈ range (t + 1), f i := sum_le_sum_of_subset_of_nonneg inter_subset_right fun i _ _ => hf0 i
  have h3 : ∑ i ∈ range (t + 1), f i ≤ 2 + ∑ s ∈ range t, wt w σ (4 ^ s) / D := by
    rw [sum_range_succ]
    rcases t with _ | t
    · simp only [range_zero, sum_empty]; linarith [hf1 0]
    · rw [sum_range_succ, sum_range_succ' (fun s => wt w σ (4 ^ s) / D)]
      have h4 : ∑ i ∈ range t, f i ≤ ∑ i ∈ range t, wt w σ (4 ^ (i + 1)) / D := sum_le_sum fun i _ => hfq i
      linarith [hf1 t, hf1 (t + 1), hq 0]
  have h5 : top w D m t σ = 1 := by unfold top; rw [if_pos hT]
  calc hits w D m σ ≤ 2 + ∑ s ∈ range t, wt w σ (4 ^ s) / D := h1.trans h3
    _ = top w D m t σ * (2 + ∑ s ∈ range t, wt w σ (4 ^ s) / D) := by rw [h5, one_mul]
    _ ≤ _ := single_le_sum (f := fun t => top w D m t σ * (2 + ∑ s ∈ range t, wt w σ (4 ^ s) / D))
        (fun t _ => hterm t) (mem_range.2 (by omega))

theorem geom (t : ℕ) : 3 * ∑ s ∈ range t, (4 : ℝ) ^ s = 4 ^ t - 1 := by
  induction t with
  | zero => simp
  | succ t ih => rw [sum_range_succ, mul_add, ih, pow_succ]; ring

/-- On average over all orders of the inputs, at most `8 / 3` indices hit the scale `D`. -/
theorem sum_hits_le {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) {D : ℝ} (hD : 0 < D) {m : ℕ} (hm : 4 ^ m ≤ N) :
    ∑ σ : Perm (Fin N), hits w D m σ ≤ 8 / 3 * (N.factorial : ℝ) := by
  have h1 : ∀ t ∈ range (m + 1),
      ∑ σ : Perm (Fin N), top w D m t σ * (2 + ∑ s ∈ range t, wt w σ (4 ^ s) / D) ≤ 8 / 3 * ∑ σ, top w D m t σ := by
    intro t ht
    have ht' : t ≤ m := by rw [mem_range] at ht; omega
    set A : ℝ := ∑ σ : Perm (Fin N), top w D m t σ with hA
    have hA0 : 0 ≤ A := sum_nonneg fun σ _ => top_nonneg
    have p4 : (0 : ℝ) < 4 ^ t := by positivity
    have hB : ∑ σ : Perm (Fin N), top w D m t σ * wt w σ (4 ^ t) ≤ 2 * D * A := by
      rw [hA, mul_sum]
      refine sum_le_sum fun σ _ => ?_
      unfold top
      split_ifs with h
      · linarith [h.1]
      · simp
    have h2 : ∀ s ∈ range t, ∑ σ : Perm (Fin N), top w D m t σ * (wt w σ (4 ^ s) / D) ≤ 4 ^ s * (2 * A / 4 ^ t) := by
      intro s hs
      have h3 := average w (top w D m t) (a := 4 ^ s) (b := 4 ^ t)
        (Nat.pow_le_pow_right (by norm_num) (mem_range.1 hs).le) (by positivity)
        ((Nat.pow_le_pow_right (by norm_num) ht').trans hm) (fun σ j j' hj hj' => top_swap w D m t σ j j' hj hj')
      push_cast at h3
      have h4 : ∑ σ : Perm (Fin N), top w D m t σ * (wt w σ (4 ^ s) / D) =
          (∑ σ : Perm (Fin N), top w D m t σ * wt w σ (4 ^ s)) / D := by
        rw [sum_div]; exact sum_congr rfl fun σ _ => by ring
      have h5 : ∑ σ : Perm (Fin N), top w D m t σ * wt w σ (4 ^ s) =
          4 ^ s * (∑ σ : Perm (Fin N), top w D m t σ * wt w σ (4 ^ t)) / 4 ^ t := by
        rw [eq_div_iff p4.ne', ← h3]; ring
      rw [h4, h5, div_le_iff₀ hD]
      calc 4 ^ s * (∑ σ : Perm (Fin N), top w D m t σ * wt w σ (4 ^ t)) / 4 ^ t ≤ 4 ^ s * (2 * D * A) / 4 ^ t := by
            gcongr
        _ = 4 ^ s * (2 * A / 4 ^ t) * D := by ring
    have h6 : ∑ σ : Perm (Fin N), top w D m t σ * (2 + ∑ s ∈ range t, wt w σ (4 ^ s) / D) =
        2 * A + ∑ s ∈ range t, ∑ σ : Perm (Fin N), top w D m t σ * (wt w σ (4 ^ s) / D) := by
      rw [sum_comm, hA, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun σ _ => ?_
      rw [mul_add, mul_sum]; ring
    have h7 : ∑ s ∈ range t, (4 : ℝ) ^ s * (2 * A / 4 ^ t) ≤ 2 / 3 * A := by
      rw [← sum_mul]
      have h8 : ∑ s ∈ range t, (4 : ℝ) ^ s ≤ 4 ^ t / 3 := by linarith [geom t]
      calc (∑ s ∈ range t, (4 : ℝ) ^ s) * (2 * A / 4 ^ t) ≤ 4 ^ t / 3 * (2 * A / 4 ^ t) :=
            mul_le_mul_of_nonneg_right h8 (by positivity)
        _ = 2 / 3 * A := by field_simp
    rw [h6]
    linarith [sum_le_sum h2]
  calc ∑ σ : Perm (Fin N), hits w D m σ
      ≤ ∑ σ : Perm (Fin N), ∑ t ∈ range (m + 1), top w D m t σ * (2 + ∑ s ∈ range t, wt w σ (4 ^ s) / D) :=
        sum_le_sum fun σ _ => hits_le hw hD m σ
    _ = ∑ t ∈ range (m + 1), ∑ σ : Perm (Fin N), top w D m t σ * (2 + ∑ s ∈ range t, wt w σ (4 ^ s) / D) := sum_comm
    _ ≤ ∑ t ∈ range (m + 1), 8 / 3 * ∑ σ : Perm (Fin N), top w D m t σ := sum_le_sum h1
    _ = 8 / 3 * ∑ σ : Perm (Fin N), ∑ t ∈ range (m + 1), top w D m t σ := by rw [← mul_sum, sum_comm]
    _ ≤ 8 / 3 * ∑ _σ : Perm (Fin N), (1 : ℝ) := by
        gcongr with σ _
        exact sum_top_le w D m σ
    _ = 8 / 3 * (N.factorial : ℝ) := by
        rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- The notion has content: for four inputs of weight 1 every order has the hit `0` at the scale `1`. -/
theorem hit_example (σ : Perm (Fin 4)) : Hit (fun _ => 1) 1 σ 0 := by
  unfold Hit wt
  constructor <;> simp [Fin.sum_univ_four] <;> norm_num

end PatternClustering
