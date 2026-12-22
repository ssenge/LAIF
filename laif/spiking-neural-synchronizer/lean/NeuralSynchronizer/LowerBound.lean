import Mathlib

/-!
# Threshold networks with fixed edge latencies: `n` gates cannot wait longer than `n` rounds

A network has neurons `V`, weights `w u v` (from `u` to `v`) and thresholds `b v ≥ 0`. The neurons in `S` fire in round `0`.
In round `τ ≥ 1` a neuron `v` fires if and only if the weights of the edges `(u, v)` whose source fired in round
`τ - ℓ u v` add up to at least `b v`. Self-loops have latency `1`.

* `fires_early_or_never`: with `n` neurons outside `S`, either `y ∉ S` never fires for any latencies, or there are latencies in
  `{1, ..., n + 1}` for which `y` fires in one of the rounds `1, ..., n`.
* `timer_lower_bound`: if `y` fires for all latencies in `{1, ..., L}`, and never before round `t`, then `min t L ≤ n`.
* `not_lower_bound`: a network that computes NOT for all latencies in `{1, ..., L}` has at least `L` gates.
-/

noncomputable section

namespace NeuralSynchronizer

open Finset Classical

variable {V : Type*} [Fintype V]

/-- Latency of the edge `(u, v)`: self-loops have latency `1`. -/
def lat (l : V → V → ℕ) (u v : V) : ℕ := if u = v then 1 else l u v

/-- `Fires w b S l τ v`: neuron `v` fires in round `τ`. A spike of `u` in round `σ` reaches `v` in round `σ + lat l u v`. -/
def Fires (w : V → V → ℝ) (b : V → ℝ) (S : Finset V) (l : V → V → ℕ) : ℕ → V → Prop
  | 0, v => v ∈ S
  | τ + 1, v => b v ≤ ∑ u, if h : 1 ≤ lat l u v ∧ lat l u v ≤ τ + 1 then
      (if Fires w b S l (τ + 1 - lat l u v) u then w u v else 0) else 0
termination_by τ => τ
decreasing_by omega

/-- The potential of `v` in round `τ + 1`. -/
def pot (w : V → V → ℝ) (b : V → ℝ) (S : Finset V) (l : V → V → ℕ) (τ : ℕ) (v : V) : ℝ :=
  ∑ u, if 1 ≤ lat l u v ∧ lat l u v ≤ τ + 1 ∧ Fires w b S l (τ + 1 - lat l u v) u then w u v else 0

theorem fires_zero (w : V → V → ℝ) (b : V → ℝ) (S : Finset V) (l : V → V → ℕ) (v : V) :
    Fires w b S l 0 v ↔ v ∈ S := by
  rw [Fires]

theorem fires_succ (w : V → V → ℝ) (b : V → ℝ) (S : Finset V) (l : V → V → ℕ) (τ : ℕ) (v : V) :
    Fires w b S l (τ + 1) v ↔ b v ≤ pot w b S l τ v := by
  rw [Fires, pot]
  have : ∀ u, (if h : 1 ≤ lat l u v ∧ lat l u v ≤ τ + 1 then
      (if Fires w b S l (τ + 1 - lat l u v) u then w u v else 0) else 0) =
      if 1 ≤ lat l u v ∧ lat l u v ≤ τ + 1 ∧ Fires w b S l (τ + 1 - lat l u v) u then w u v else 0 := by
    intro u
    by_cases h : 1 ≤ lat l u v ∧ lat l u v ≤ τ + 1
    · by_cases h' : Fires w b S l (τ + 1 - lat l u v) u <;> simp [h, h']
    · rw [dif_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.1⟩)]
  rw [Finset.sum_congr rfl (fun u _ => this u)]

/-- Layers: `S`, then all neurons that the positive weights of the layer before can bring to their threshold. -/
def layer (w : V → V → ℝ) (b : V → ℝ) (S : Finset V) : ℕ → Finset V
  | 0 => S
  | k + 1 => layer w b S k ∪ univ.filter (fun v => b v ≤ ∑ u ∈ layer w b S k, max (w u v) 0)

variable {w : V → V → ℝ} {b : V → ℝ} {S : Finset V}

theorem layer_mono {i j : ℕ} (h : i ≤ j) : layer w b S i ⊆ layer w b S j := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (by rw [layer]; exact subset_union_left)

theorem layer_stable {k : ℕ} (h : layer w b S (k + 1) = layer w b S k) (j : ℕ) :
    layer w b S (k + j) = layer w b S k := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e : layer w b S (k + j + 1) = layer w b S (k + 1) := by
      rw [layer, ih, ← layer]
    rw [← add_assoc, e, h]

/-- With `n` neurons outside `S`, the layers stop growing after `n` steps. -/
theorem layer_subset {n : ℕ} (hn : Fintype.card V = S.card + n) (k : ℕ) :
    layer w b S k ⊆ layer w b S n := by
  have key : ∃ i ≤ n, layer w b S (i + 1) = layer w b S i := by
    by_contra hcon
    push_neg at hcon
    have grow : ∀ i ≤ n + 1, S.card + i ≤ (layer w b S i).card := by
      intro i
      induction i with
      | zero => intro _; simp [layer]
      | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 : layer w b S i ⊂ layer w b S (i + 1) :=
          (layer_mono (Nat.le_succ i)).ssubset_of_ne (fun e => hcon i (by omega) e.symm)
        have h3 := card_lt_card h2
        omega
    have h4 := grow (n + 1) le_rfl
    have h5 := card_le_univ (layer w b S (n + 1))
    omega
  obtain ⟨i, hi, he⟩ := key
  rcases le_total k n with h | h
  · exact layer_mono h
  · have h1 := layer_stable he (k - i)
    rw [show i + (k - i) = k by omega] at h1
    rw [h1]
    exact layer_mono hi

/-- A neuron outside all layers never fires, for any latencies. -/
theorem fires_mem_layer {n : ℕ} (hn : Fintype.card V = S.card + n) (l : V → V → ℕ) :
    ∀ τ v, Fires w b S l τ v → v ∈ layer w b S n := by
  intro τ
  induction τ using Nat.strong_induction_on with
  | _ τ ih =>
    intro v hv
    cases τ with
    | zero => exact layer_mono (Nat.zero_le n) ((fires_zero w b S l v).1 hv)
    | succ τ =>
      rw [fires_succ] at hv
      have h1 : pot w b S l τ v ≤ ∑ u ∈ layer w b S n, max (w u v) 0 := by
        rw [pot, ← Finset.sum_filter_add_sum_filter_not univ (fun u => u ∈ layer w b S n)]
        have hz : ∑ u ∈ univ.filter (fun u => ¬ u ∈ layer w b S n),
            (if 1 ≤ lat l u v ∧ lat l u v ≤ τ + 1 ∧ Fires w b S l (τ + 1 - lat l u v) u then w u v else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro u hu
          rw [if_neg]
          rintro ⟨h2, _, h3⟩
          exact (mem_filter.1 hu).2 (ih _ (by omega) u h3)
        rw [hz, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
        apply Finset.sum_le_sum
        intro u _
        split_ifs
        · exact le_max_left _ _
        · exact le_max_right _ _
      apply layer_subset hn (n + 1)
      rw [layer]
      exact mem_union_right _ (mem_filter.2 ⟨mem_univ v, hv.trans h1⟩)

/-- First layer that contains `v`; `n + 1` if no layer up to `n` does. -/
def rank (w : V → V → ℝ) (b : V → ℝ) (S : Finset V) (n : ℕ) (v : V) : ℕ :=
  if h : ∃ k, v ∈ layer w b S k then Nat.find h else n + 1

/-- The latencies of the lower bound. -/
def badLat (w : V → V → ℝ) (b : V → ℝ) (S : Finset V) (n : ℕ) (u v : V) : ℕ :=
  if rank w b S n u < rank w b S n v ∧ rank w b S n v ≤ n then
    (if 0 ≤ w u v then rank w b S n v - rank w b S n u else rank w b S n v - rank w b S n u + 1)
  else n + 1

theorem rank_le_iff {n : ℕ} (hn : Fintype.card V = S.card + n) {k : ℕ} (hk : k ≤ n) (v : V) :
    rank w b S n v ≤ k ↔ v ∈ layer w b S k := by
  unfold rank
  split_ifs with h
  · constructor
    · intro h1
      exact layer_mono h1 (Nat.find_spec h)
    · intro h1
      exact Nat.find_min' h h1
  · constructor
    · intro h1; omega
    · intro h1; exact absurd ⟨k, h1⟩ h

theorem rank_eq_or {n : ℕ} (hn : Fintype.card V = S.card + n) (v : V) :
    rank w b S n v ≤ n ∨ rank w b S n v = n + 1 := by
  by_cases h : ∃ k, v ∈ layer w b S k
  · obtain ⟨k, hk⟩ := h
    exact Or.inl ((rank_le_iff hn le_rfl v).2 (layer_subset hn k hk))
  · right
    unfold rank
    rw [dif_neg h]

theorem badLat_bounds {n : ℕ} (u v : V) :
    1 ≤ badLat w b S n u v ∧ badLat w b S n u v ≤ n + 1 := by
  unfold badLat
  split_ifs <;> omega

/-- Under `badLat` every neuron is silent before its rank and fires in the round of its rank. -/
theorem badLat_fires {n : ℕ} (hn : Fintype.card V = S.card + n) (hb : ∀ v, 0 ≤ b v) :
    ∀ τ ≤ n, ∀ v, (τ < rank w b S n v → ¬ Fires w b S (badLat w b S n) τ v) ∧
      (τ = rank w b S n v → Fires w b S (badLat w b S n) τ v) := by
  intro τ
  induction τ using Nat.strong_induction_on with
  | _ τ ih =>
    intro hτ v
    cases τ with
    | zero =>
      rw [fires_zero]
      have h0 := rank_le_iff (w := w) (b := b) hn (Nat.zero_le n) v
      rw [layer] at h0
      constructor
      · intro h1 h2
        have := h0.2 h2
        omega
      · intro h1
        exact h0.1 (by omega)
    | succ τ =>
      constructor
      · intro hlt
        rw [fires_succ, not_le]
        have hpot : pot w b S (badLat w b S n) τ v = 0 := by
          rw [pot]
          apply Finset.sum_eq_zero
          intro u _
          rw [if_neg]
          rintro ⟨h1, h2, h3⟩
          by_cases huv : u = v
          · subst huv
            have h4 : lat (badLat w b S n) u u = 1 := by simp [lat]
            rw [h4] at h3
            exact (ih τ (by omega) (by omega) u).1 (by omega) (by simpa using h3)
          · have h4 : lat (badLat w b S n) u v = badLat w b S n u v := by simp [lat, huv]
            rw [h4] at h1 h2 h3
            have h5 : τ + 1 - badLat w b S n u v < rank w b S n u := by
              unfold badLat at h2 ⊢
              split_ifs at h2 ⊢ <;> omega
            exact (ih _ (by omega) (by omega) u).1 h5 h3
        rw [hpot]
        rcases (hb v).lt_or_eq with h | h
        · exact h
        · exfalso
          have h6 : v ∈ layer w b S 1 := by
            rw [layer]
            apply mem_union_right
            rw [mem_filter, ← h]
            exact ⟨mem_univ v, Finset.sum_nonneg (fun u _ => le_max_right _ _)⟩
          have := (rank_le_iff (w := w) (b := b) hn (by omega : 1 ≤ n) v).2 h6
          omega
      · intro heq
        rw [fires_succ]
        have hnot : v ∉ layer w b S τ := fun h => by
          have := (rank_le_iff (w := w) (b := b) hn (by omega : τ ≤ n) v).2 h
          omega
        have hin : v ∈ layer w b S (τ + 1) :=
          (rank_le_iff (w := w) (b := b) hn hτ v).1 (by omega)
        rw [layer] at hin
        have hsum : b v ≤ ∑ u ∈ layer w b S τ, max (w u v) 0 := by
          rcases mem_union.1 hin with h | h
          · exact absurd h hnot
          · exact (mem_filter.1 h).2
        refine hsum.trans (le_of_eq ?_)
        rw [pot, ← Finset.sum_filter_add_sum_filter_not univ (fun u => u ∈ layer w b S τ),
          Finset.filter_mem_eq_inter, Finset.univ_inter]
        have hz : ∑ u ∈ univ.filter (fun u => ¬ u ∈ layer w b S τ),
            (if 1 ≤ lat (badLat w b S n) u v ∧ lat (badLat w b S n) u v ≤ τ + 1 ∧
              Fires w b S (badLat w b S n) (τ + 1 - lat (badLat w b S n) u v) u then w u v else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro u hu
          have hu' : ¬ rank w b S n u ≤ τ := fun h =>
            (mem_filter.1 hu).2 ((rank_le_iff hn (by omega) u).1 h)
          rw [if_neg]
          rintro ⟨h1, h2, h3⟩
          exact (ih _ (by omega) (by omega) u).1 (by omega) h3
        rw [hz, add_zero]
        apply Finset.sum_congr rfl
        intro u hu
        have hru : rank w b S n u ≤ τ := (rank_le_iff hn (by omega) u).2 hu
        have huv : u ≠ v := fun h => hnot (h ▸ hu)
        have h4 : lat (badLat w b S n) u v = badLat w b S n u v := by simp [lat, huv]
        rw [h4]
        by_cases hw : 0 ≤ w u v
        · have h5 : badLat w b S n u v = rank w b S n v - rank w b S n u := by
            unfold badLat
            rw [if_pos ⟨by omega, by omega⟩, if_pos hw]
          have h6 : τ + 1 - badLat w b S n u v = rank w b S n u := by omega
          rw [if_pos ⟨by omega, by omega, by
            rw [h6]; exact (ih _ (by omega) (by omega) u).2 rfl⟩, max_eq_left hw]
        · have h5 : badLat w b S n u v = rank w b S n v - rank w b S n u + 1 := by
            unfold badLat
            rw [if_pos ⟨by omega, by omega⟩, if_neg hw]
          rw [max_eq_right (le_of_not_ge hw), if_neg]
          rintro ⟨h1, h2, h3⟩
          exact (ih _ (by omega) (by omega) u).1 (by omega) h3

/-- **`n` gates cannot wait longer than `n` rounds.** Either `y` never fires, whatever the latencies are, or there are latencies in
`{1, ..., n + 1}` for which `y` fires in one of the rounds `1, ..., n`. -/
theorem fires_early_or_never (w : V → V → ℝ) (b : V → ℝ) (S : Finset V) (hb : ∀ v, 0 ≤ b v) {n : ℕ}
    (hn : Fintype.card V = S.card + n) {y : V} (hy : y ∉ S) :
    (∀ l : V → V → ℕ, ∀ τ, ¬ Fires w b S l τ y) ∨
      ∃ l : V → V → ℕ, (∀ u v, 1 ≤ l u v ∧ l u v ≤ n + 1) ∧
        ∃ τ, 1 ≤ τ ∧ τ ≤ n ∧ Fires w b S l τ y := by
  by_cases h : y ∈ layer w b S n
  · right
    have h1 : rank w b S n y ≤ n := (rank_le_iff hn le_rfl y).2 h
    have h2 : rank w b S n y ≠ 0 := fun h0 => hy (by
      have := (rank_le_iff (w := w) (b := b) hn (Nat.zero_le n) y).1 (by omega)
      simpa [layer] using this)
    exact ⟨badLat w b S n, fun u v => badLat_bounds u v, rank w b S n y, by omega, h1,
      (badLat_fires hn hb _ h1 y).2 rfl⟩
  · left
    intro l τ hf
    exact h (fires_mem_layer hn l τ y hf)

/-- A timer that never fires before round `t`, and that fires for all latencies in `{1, ..., L}`, has at least `min t L` gates. -/
theorem timer_lower_bound (w : V → V → ℝ) (b : V → ℝ) (S : Finset V) (hb : ∀ v, 0 ≤ b v) {n t L : ℕ}
    (hn : Fintype.card V = S.card + n) (hL : 1 ≤ L) {y : V} (hy : y ∉ S)
    (hfire : ∀ l : V → V → ℕ, (∀ u v, 1 ≤ l u v ∧ l u v ≤ L) → ∃ τ, Fires w b S l τ y)
    (hlate : ∀ l : V → V → ℕ, (∀ u v, 1 ≤ l u v ∧ l u v ≤ L) → ∀ τ < t, ¬ Fires w b S l τ y) :
    min t L ≤ n := by
  by_contra hcon
  rw [not_le, lt_min_iff] at hcon
  rcases fires_early_or_never w b S hb hn hy with h | ⟨l, hl, τ, _, h2, h3⟩
  · obtain ⟨τ, hτ⟩ := hfire (fun _ _ => 1) (fun _ _ => ⟨le_rfl, hL⟩)
    exact h _ τ hτ
  · exact hlate l (fun u v => ⟨(hl u v).1, by have := (hl u v).2; omega⟩) τ (by omega) h3

/-! ### NOT -/

/-- Rounds of a network with an additional input that is silent (`on = false`) or fires in every round (`on = true`).
The input reaches `v` with weight `c v` and latency `m v`. -/
def FiresIn (w : V → V → ℝ) (b : V → ℝ) (S : Finset V) (l : V → V → ℕ) (c : V → ℝ) (m : V → ℕ) (on : Bool) :
    ℕ → V → Prop
  | 0, v => v ∈ S
  | τ + 1, v => b v ≤ (∑ u, if h : 1 ≤ lat l u v ∧ lat l u v ≤ τ + 1 then
      (if FiresIn w b S l c m on (τ + 1 - lat l u v) u then w u v else 0) else 0) +
      (if on = true ∧ m v ≤ τ + 1 then c v else 0)
termination_by τ => τ
decreasing_by omega

theorem firesIn_iff (w : V → V → ℝ) (b : V → ℝ) (S : Finset V) (l : V → V → ℕ) (c : V → ℝ) (m : V → ℕ) (on : Bool)
    (T : ℕ) (h : on = true → ∀ v, T < m v) :
    ∀ τ ≤ T, ∀ v, FiresIn w b S l c m on τ v ↔ Fires w b S l τ v := by
  intro τ
  induction τ using Nat.strong_induction_on with
  | _ τ ih =>
    intro hτ v
    cases τ with
    | zero => rw [FiresIn, Fires]
    | succ τ =>
      rw [FiresIn, Fires]
      have h1 : ¬ (on = true ∧ m v ≤ τ + 1) := fun h2 => by
        have := h h2.1 v
        omega
      rw [if_neg h1, add_zero]
      have h2 : ∀ u, (if h : 1 ≤ lat l u v ∧ lat l u v ≤ τ + 1 then
          (if FiresIn w b S l c m on (τ + 1 - lat l u v) u then w u v else 0) else 0) =
          (if h : 1 ≤ lat l u v ∧ lat l u v ≤ τ + 1 then
          (if Fires w b S l (τ + 1 - lat l u v) u then w u v else 0) else 0) := by
        intro u
        by_cases h3 : 1 ≤ lat l u v ∧ lat l u v ≤ τ + 1
        · rw [dif_pos h3, dif_pos h3]
          simp only [ih (τ + 1 - lat l u v) (by omega) (by omega) u]
        · rw [dif_neg h3, dif_neg h3]
      rw [Finset.sum_congr rfl (fun u _ => h2 u)]

/-- **NOT needs `L` gates.** If for all latencies in `{1, ..., L}` the output `y` fires in some round `≥ 1` when the input is silent,
and in no round `≥ 1` when the input fires in every round, then the network has at least `L` neurons outside `S`. -/
theorem not_lower_bound (w : V → V → ℝ) (b : V → ℝ) (S : Finset V) (hb : ∀ v, 0 ≤ b v) (c : V → ℝ) {n L : ℕ}
    (hn : Fintype.card V = S.card + n) (hL : 1 ≤ L) {y : V} (hy : y ∉ S)
    (hoff : ∀ (l : V → V → ℕ) (m : V → ℕ), (∀ u v, 1 ≤ l u v ∧ l u v ≤ L) → (∀ v, 1 ≤ m v ∧ m v ≤ L) →
      ∃ τ, 1 ≤ τ ∧ FiresIn w b S l c m false τ y)
    (hon : ∀ (l : V → V → ℕ) (m : V → ℕ), (∀ u v, 1 ≤ l u v ∧ l u v ≤ L) → (∀ v, 1 ≤ m v ∧ m v ≤ L) →
      ∀ τ, 1 ≤ τ → ¬ FiresIn w b S l c m true τ y) :
    L ≤ n := by
  by_contra hcon
  rw [not_le] at hcon
  rcases fires_early_or_never w b S hb hn hy with h | ⟨l, hl, τ, h1, h2, h3⟩
  · obtain ⟨τ, _, hτ⟩ := hoff (fun _ _ => 1) (fun _ => 1) (fun _ _ => ⟨le_rfl, hL⟩) (fun _ => ⟨le_rfl, hL⟩)
    exact h _ τ ((firesIn_iff w b S _ c _ false τ (fun h => by simp at h) τ le_rfl y).1 hτ)
  · refine hon l (fun _ => n + 1) (fun u v => ⟨(hl u v).1, by have := (hl u v).2; omega⟩)
      (fun _ => ⟨by omega, by omega⟩) τ h1 ?_
    exact (firesIn_iff w b S l c _ true n (fun _ v => Nat.lt_succ_self n) τ h2 y).2 h3

end NeuralSynchronizer
