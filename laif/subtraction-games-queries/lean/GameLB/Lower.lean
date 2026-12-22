import GameLB.Model
import GameLB.Basic
import GameLB.Adversary
import GameLB.Bridge

/-!
# The quantum lower bound

The adversary bound [2] is the hypothesis `AdversaryBound`. It is applied to the games of Lemma 1, read directly as
inputs, so that related inputs differ in one move.
-/

namespace GameLB

open Finset

/-- The adversary bound [2] for a Boolean function on a finite set of inputs, with error `1/3`: if every `a ∈ X` is
related to at least `m` elements of `Y`, every `b ∈ Y` to at least `m'` elements of `X`, and for each index at most
`l` (resp. `l'`) related elements differ there, then `√(m m' / (l l')) / 36` queries are needed. -/
def AdversaryBound : Prop :=
  ∀ (I D : Type) [Fintype I] [DecidableEq I] [DecidableEq D]
    (x : D → I → Bool) (f : D → Bool) (X Y : Finset D) (R : D → D → Prop) [DecidableRel R] (m m' l l' : ℕ),
    X.Nonempty → Y.Nonempty →
    (∀ a ∈ X, ∀ b ∈ Y, R a b → f a ≠ f b) →
    (∀ a ∈ X, m ≤ (Y.filter (fun b => R a b)).card) →
    (∀ b ∈ Y, m' ≤ (X.filter (fun a => R a b)).card) →
    (∀ a ∈ X, ∀ i, (Y.filter (fun b => R a b ∧ x a i ≠ x b i)).card ≤ l) →
    (∀ b ∈ Y, ∀ i, (X.filter (fun a => R a b ∧ x a i ≠ x b i)).card ≤ l') →
    ∀ (A : Algo I Bool) (T : ℕ), A.Computes T x f →
      Real.sqrt ((m * m' : ℝ) / (l * l')) / 36 ≤ T

/-- The moves of a game with `n` stones: pairs `i < j ≤ n`. -/
abbrev Tri (n : ℕ) : Type := (j : Fin (n + 1)) × Fin j.val

/-- The game given by the bits of `Γ`. -/
def game {n : ℕ} (Γ : Tri n → Bool) (j i : ℕ) : Bool :=
  if h : j < n + 1 ∧ i < j then Γ ⟨⟨j, h.1⟩, ⟨i, h.2⟩⟩ else false

theorem win_congr {g h : ℕ → ℕ → Bool} {n : ℕ} (e : ∀ j ≤ n, ∀ i < j, g j i = h j i) :
    ∀ j ≤ n, win g j = win h j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    apply Bool.eq_iff_iff.2
    rw [win_iff, win_iff]
    refine exists_congr fun i => and_congr_right fun hi => ?_
    rw [e j hj i hi, ih i hi (by omega)]

/-! ## The inputs -/

variable {k s : ℕ}

/-- The bit `(t, i)` of an input with at most one one per row. -/
def hasBit (y : Fin k → Option (Fin s)) (t i : ℕ) : Prop := toMat y t i = true

/-- The move `j → i` of the game of Lemma 1 for the input `y`. -/
def move (y : Fin k → Option (Fin s)) (j i : ℕ) : Bool := emb s (toMat y) j i

theorem move_ne {y z : Fin k → Option (Fin s)} {j i : ℕ} (h : move y j i ≠ move z j i) :
    i < s ∧ j = s + 5 * ((j - s) / 5) + 1 ∧ toMat y ((j - s) / 5) i ≠ toMat z ((j - s) / 5) i := by
  unfold move emb at h
  split_ifs at h with h0 h1 h2 h3 h4 <;> try exact absurd rfl h
  have hi : i < s := by
    by_contra c
    simp [c] at h
  refine ⟨hi, by omega, ?_⟩
  simpa [hi] using h

theorem toMat_add {x : Fin k → Option (Fin s)} {t : Fin k} (ht : x t = none) (i : Fin s) {t' i' : ℕ}
    (h : toMat x t' i' ≠ toMat (add x t i) t' i') : t' = t.val ∧ i' = i.val := by
  by_contra c
  apply h
  unfold toMat
  rw [decide_eq_decide]
  refine exists_congr fun a => exists_congr fun b => ?_
  have := bit_add ht i ⟨t', a⟩ ⟨i', b⟩
  refine (this.2 fun hc => c ?_).symm
  exact ⟨congrArg Fin.val hc.1, congrArg Fin.val hc.2⟩

/-- A related input that differs at a given move is determined by that move. -/
theorem related_unique {x : Fin k → Option (Fin s)} {t t' : Fin k} {i i' : Fin s} (ht : x t = none)
    (ht' : x t' = none) {j c : ℕ} (h : move x j c ≠ move (add x t i) j c)
    (h' : move x j c ≠ move (add x t' i') j c) : add x t i = add x t' i' := by
  obtain ⟨-, -, a⟩ := move_ne h
  obtain ⟨-, -, a'⟩ := move_ne h'
  obtain ⟨e1, e2⟩ := toMat_add ht i a
  obtain ⟨e3, e4⟩ := toMat_add ht' i' a'
  rw [Fin.ext (e1.symm.trans e3), Fin.ext (e2.symm.trans e4)]

/-- The same for the other side. -/
theorem related_unique' {x x' : Fin k → Option (Fin s)} {t t' : Fin k} {i i' : Fin s} (ht : x t = none)
    (ht' : x' t' = none) (e : add x t i = add x' t' i') {j c : ℕ} (h : move x j c ≠ move (add x t i) j c)
    (h' : move x' j c ≠ move (add x' t' i') j c) : x = x' := by
  obtain ⟨-, -, a⟩ := move_ne h
  obtain ⟨-, -, a'⟩ := move_ne h'
  obtain ⟨e1, e2⟩ := toMat_add ht i a
  obtain ⟨e3, e4⟩ := toMat_add ht' i' a'
  have et : t = t' := Fin.ext (e1.symm.trans e3)
  have ei : i = i' := Fin.ext (e2.symm.trans e4)
  subst et ei
  funext r
  by_cases hr : r = t
  · rw [hr, ht, ht']
  · have := congrFun e r
    simpa [add, hr] using this

/-- **The counting argument.** Any input map that reads the moves of the games of Lemma 1, one move per index, and
any Boolean function that is the value of the top position up to a fixed negation, need `k √s / 72` queries. -/
theorem embedded_bound (adv : AdversaryBound) {I : Type} [Fintype I] [DecidableEq I] (hk : 1 ≤ k) (hs : 1 ≤ s)
    (pos : I → ℕ × ℕ) (flag : Bool) (A : Algo I Bool) (T : ℕ)
    (hA : A.Computes T (fun (y : Fin k → Option (Fin s)) p => move y (pos p).1 (pos p).2)
      (fun y => xor flag (decide (Odd (weight y))))) :
    (k : ℝ) * Real.sqrt s / 72 ≤ T := by
  set a := k / 2 with ha
  set X := (univ : Finset (Fin k → Option (Fin s))).filter (fun y => weight y = a) with hX
  set Y := (univ : Finset (Fin k → Option (Fin s))).filter (fun y => weight y = a + 1) with hY
  set R : (Fin k → Option (Fin s)) → (Fin k → Option (Fin s)) → Prop :=
    fun x y => ∃ t i, x t = none ∧ y = add x t i with hR
  have hne : ∀ w ≤ k, ((univ : Finset (Fin k → Option (Fin s))).filter (fun y => weight y = w)).Nonempty := by
    intro w hw
    refine ⟨fun t => if t.val < w then some ⟨0, hs⟩ else none, ?_⟩
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    have : univ.filter (fun t : Fin k => (if t.val < w then some (⟨0, hs⟩ : Fin s) else none) ≠ none) =
        univ.filter (fun t : Fin k => t.val < w) := by
      ext t; simp
    unfold weight
    rw [this, Fin.card_filter_val_lt]
    omega
  have key := adv I (Fin k → Option (Fin s)) (fun y p => move y (pos p).1 (pos p).2)
    (fun y => xor flag (decide (Odd (weight y)))) X Y R ((k - a) * s) (a + 1) 1 1
    (hne a (by omega)) (hne (a + 1) (by omega)) ?_ ?_ ?_ ?_ ?_ A T hA
  · refine le_trans ?_ key
    have h1 : (k : ℝ) / 2 ≤ (k - a : ℕ) := by
      have : k ≤ 2 * (k - a) := by omega
      have : (k : ℝ) ≤ 2 * ((k - a : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have h2 : (k : ℝ) / 2 ≤ (a : ℝ) + 1 := by
      have : k ≤ 2 * (a + 1) := by omega
      have : (k : ℝ) ≤ 2 * ((a : ℝ) + 1) := by exact_mod_cast this
      linarith
    have h3 : ((k : ℝ) / 2) ^ 2 * s ≤ (((k - a) * s : ℕ) : ℝ) * ((a + 1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) := by
      rw [Nat.cast_mul]
      push_cast
      rw [mul_one, div_one, sq]
      have := mul_le_mul h1 h2 (by positivity) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (α := ℝ) s)]
    have h4 := Real.sqrt_le_sqrt h3
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at h4
    linarith
  · -- the value differs on related inputs
    intro x hx y _ ⟨t, i, ht, e⟩
    have : weight y = weight x + 1 := by rw [e, weight_add ht]
    simp only [this, Nat.odd_add_one]
    cases flag <;> by_cases h : Odd (weight x) <;> simp [h]
  · intro x hx
    have hw : weight x = a := (mem_filter.1 hx).2
    rw [← hw, ← card_adds x]
    refine card_le_card fun y hy => ?_
    obtain ⟨⟨t, i⟩, hp, rfl⟩ := mem_image.1 hy
    have ht : x t = none := (mem_filter.1 (mem_product.1 hp).1).2
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, t, i, ht, rfl⟩
    rw [weight_add ht, hw]
  · intro y hy
    have hw : weight y = a + 1 := (mem_filter.1 hy).2
    rw [← hw, ← card_removes y]
    refine card_le_card fun x hx => ?_
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
    have ht' : y t ≠ none := (mem_filter.1 ht).2
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 ht'
    obtain ⟨h1, h2⟩ := add_remove hi
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, t, i, h1, h2.symm⟩
    have := weight_add h1 i
    rw [h2] at this
    omega
  · intro x _ p
    refine card_le_one.2 fun y hy z hz => ?_
    obtain ⟨-, ⟨t, i, ht, rfl⟩, h⟩ := mem_filter.1 hy
    obtain ⟨-, ⟨t', i', ht', rfl⟩, h'⟩ := mem_filter.1 hz
    exact related_unique ht ht' h h'
  · intro y _ p
    refine card_le_one.2 fun x hx z hz => ?_
    obtain ⟨-, ⟨t, i, ht, e⟩, h⟩ := mem_filter.1 hx
    obtain ⟨-, ⟨t', i', ht', e'⟩, h'⟩ := mem_filter.1 hz
    rw [e] at h
    rw [e'] at h'
    exact related_unique' ht ht' (e.symm.trans e') h h'

/-- One query is needed to distinguish two inputs with different values. -/
theorem one_le_of_two (adv : AdversaryBound) {I D : Type} [Fintype I] [DecidableEq I] [DecidableEq D]
    (x : D → I → Bool) (f : D → Bool) (a b : D) (h : f a ≠ f b) (A : Algo I Bool) (T : ℕ)
    (hA : A.Computes T x f) : 1 ≤ T := by
  classical
  have key := adv I D x f {a} {b} (fun _ _ => True) 1 1 1 1 (singleton_nonempty a) (singleton_nonempty b)
    (fun u hu v hv _ => by rw [mem_singleton.1 hu, mem_singleton.1 hv]; exact h)
    (fun _ _ => by simp) (fun _ _ => by simp)
    (fun _ _ _ => le_trans (card_filter_le _ _) (by simp))
    (fun _ _ _ => le_trans (card_filter_le _ _) (by simp)) A T hA
  norm_num at key
  have : (0 : ℝ) < T := lt_of_lt_of_le (by norm_num) key
  exact_mod_cast this

/-- The numerical step from `k` and `s` to `n`. -/
theorem size_bound {n T : ℕ} (hn : 1 ≤ n) (h1 : 1 ≤ T)
    (h : 20 ≤ n → ((n / 10 : ℕ) : ℝ) * Real.sqrt ((n - 5 * (n / 10) : ℕ) : ℝ) / 72 ≤ T) :
    (n : ℝ) * Real.sqrt n / 2100 ≤ T := by
  rcases le_or_gt 20 n with h20 | h20
  · refine le_trans ?_ (h h20)
    have hk : (n : ℝ) / 20 ≤ ((n / 10 : ℕ) : ℝ) := by
      have : n ≤ 20 * (n / 10) := by omega
      have : (n : ℝ) ≤ 20 * ((n / 10 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hs : (n : ℝ) / 2 ≤ ((n - 5 * (n / 10) : ℕ) : ℝ) := by
      have : n ≤ 2 * (n - 5 * (n / 10)) := by omega
      have : (n : ℝ) ≤ 2 * ((n - 5 * (n / 10) : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hr : Real.sqrt n * (7 / 10) ≤ Real.sqrt ((n - 5 * (n / 10) : ℕ) : ℝ) := by
      have : Real.sqrt ((n : ℝ) * (7 / 10) ^ 2) ≤ Real.sqrt ((n - 5 * (n / 10) : ℕ) : ℝ) := by
        refine Real.sqrt_le_sqrt (le_trans ?_ hs)
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      rwa [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (by norm_num)] at this
    have := mul_le_mul hk hr (by positivity) (by positivity)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Real.sqrt_nonneg n)]
  · have h2 : (n : ℝ) ≤ 20 := by exact_mod_cast h20.le
    have h3 : Real.sqrt n ≤ 5 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    have h4 : (1 : ℝ) ≤ T := by exact_mod_cast h1
    have := mul_le_mul h2 h3 (Real.sqrt_nonneg _) (by norm_num)
    linarith

/-- **Theorem 1.** Every quantum algorithm that computes `Win(Γ)` for all subtraction games with `n` stones with
error at most `1/3` makes at least `n^{3/2} / 2100` queries, given the adversary bound [2]. -/
theorem theorem1 (adv : AdversaryBound) (n : ℕ) (A : Algo (Tri n) Bool) (T : ℕ)
    (hA : A.Computes T (fun Γ : Tri n → Bool => Γ) (fun Γ => win (game Γ) n)) :
    (n : ℝ) * Real.sqrt n / 2100 ≤ T := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h1 : 1 ≤ T := by
    refine one_le_of_two adv (fun Γ : Tri n → Bool => Γ) (fun Γ => win (game Γ) n)
      (fun _ => false) (fun _ => true) ?_ A T hA
    have a : win (game (n := n) fun _ => false) n = false :=
      win_of_none fun i => by simp [game]
    have b : win (game (n := n) fun _ => true) n = true := by
      rw [win_iff]
      refine ⟨0, hn, ?_, win_of_none fun i => by simp [game]⟩
      simp [game, hn]
    simp [a, b]
  refine size_bound hn h1 fun h20 => ?_
  obtain ⟨k, hk⟩ : ∃ k, k = n / 10 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = n - 5 * k := ⟨_, rfl⟩
  rw [← hk, ← hs]
  have hn' : s + 5 * k = n := by omega
  refine embedded_bound (k := k) (s := s) adv (by omega) (by omega)
    (fun p : Tri n => (p.1.val, p.2.val)) false A T fun y => ?_
  have e : win (game (n := n) fun p => move y p.1.val p.2.val) n = decide (Odd (weight y)) := by
    rw [win_congr (h := move y) (n := n) ?_ n le_rfl, ← win_weight y, hn']
    · rfl
    · intro j hj i hi
      simp [game, hi, show j < n + 1 by omega]
  have := hA (fun p => move y p.1.val p.2.val)
  simp only [e] at this
  simpa using this

/-- Adjacency matrices of graphs on the vertices `0, …, n`. -/
def IsGraph {n : ℕ} (G : Fin (n + 1) × Fin (n + 1) → Bool) : Prop :=
  (∀ a b, G (a, b) = G (b, a)) ∧ ∀ a, G (a, a) = false

/-- The graph as a relation on numbers. -/
def graph {n : ℕ} (G : Fin (n + 1) × Fin (n + 1) → Bool) (j i : ℕ) : Bool :=
  if h : j < n + 1 ∧ i < n + 1 then G (⟨j, h.1⟩, ⟨i, h.2⟩) else false

/-- The graph of the game of Lemma 1. -/
def adj {k s n : ℕ} (y : Fin k → Option (Fin s)) (p : Fin (n + 1) × Fin (n + 1)) : Bool :=
  move y (max p.1.val p.2.val) (min p.1.val p.2.val)

theorem adj_isGraph {k s n : ℕ} (y : Fin k → Option (Fin s)) : IsGraph (adj (n := n) y) := by
  refine ⟨fun a b => by simp [adj, max_comm, min_comm], fun a => ?_⟩
  show emb s (toMat y) (max a.val a.val) (min a.val a.val) = false
  rw [max_self, min_self]
  cases h : emb s (toMat y) a.val a.val
  · rfl
  · exact absurd (emb_lt h) (lt_irrefl _)

/-- **Corollary 2, lower bound.** Deciding whether the last vertex is in the lexicographically first maximal
independent set of a graph on `n + 1` vertices needs `n^{3/2} / 2100` queries to the adjacency matrix, given the
adversary bound [2]. -/
theorem corollary2_lower (adv : AdversaryBound) (n : ℕ) (A : Algo (Fin (n + 1) × Fin (n + 1)) Bool) (T : ℕ)
    (hA : A.Computes T (fun G : {G : Fin (n + 1) × Fin (n + 1) → Bool // IsGraph G} => G.1)
      (fun G => inL (graph G.1) n)) :
    (n : ℝ) * Real.sqrt n / 2100 ≤ T := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h1 : 1 ≤ T := by
    have g0 : IsGraph (n := n) (fun _ => false) := ⟨fun _ _ => rfl, fun _ => rfl⟩
    have g1 : IsGraph (n := n) (fun p => decide (p.1 ≠ p.2)) :=
      ⟨fun a b => by simp [eq_comm], fun a => by simp⟩
    refine one_le_of_two adv _ (fun G : {G : Fin (n + 1) × Fin (n + 1) → Bool // IsGraph G} => inL (graph G.1) n)
      ⟨_, g0⟩ ⟨_, g1⟩ ?_ A T hA
    have a : win (graph (n := n) fun _ => false) n = false :=
      win_of_none fun i => by simp [graph]
    have b : win (graph (n := n) fun p => !decide (p.1 = p.2)) n = true := by
      rw [win_iff]
      refine ⟨0, hn, ?_, ?_⟩
      · simp [graph, Fin.ext_iff, hn.ne']
      · cases h : win (graph (n := n) fun p => !decide (p.1 = p.2)) 0
        · rfl
        · obtain ⟨i, hi, -⟩ := (win_iff _ _).1 h
          exact absurd hi (Nat.not_lt_zero i)
    simp only [inL_eq, a, ne_eq]
    have b' : win (graph (n := n) fun p => decide (p.1 ≠ p.2)) n = true := by simpa using b
    rw [b']
    decide
  refine size_bound hn h1 fun h20 => ?_
  obtain ⟨k, hk⟩ : ∃ k, k = n / 10 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = n - 5 * k := ⟨_, rfl⟩
  rw [← hk, ← hs]
  have hn' : s + 5 * k = n := by omega
  refine embedded_bound (k := k) (s := s) adv (by omega) (by omega)
    (fun p : Fin (n + 1) × Fin (n + 1) => (max p.1.val p.2.val, min p.1.val p.2.val)) true A T fun y => ?_
  have e : inL (graph (adj (n := n) y)) n = !decide (Odd (weight y)) := by
    rw [inL_eq, win_congr (h := move y) (n := n) ?_ n le_rfl, ← win_weight y, hn']
    · rfl
    · intro j hj i hi
      simp [graph, adj, show j < n + 1 by omega, show i < n + 1 by omega, max_eq_left hi.le,
        min_eq_right hi.le]
  have := hA ⟨adj y, adj_isGraph y⟩
  simp only [e] at this
  show 2 / 3 ≤ A.prob (adj y) T (true ^^ decide (Odd (weight y)))
  rw [Bool.true_xor]
  exact this

end GameLB
