import Mathlib

/-!
# Levels of the recursive splitting of an interval product

A node records the degree `d` of the current polynomial `h` and a half-open interval `[a, b)` of pair indices.
A node with `b - a ≥ 2` has two children: the interval is cut at its midpoint, the left child gets the degree
of the part of `h` dividing the product over the left half (any number at most `d`, given by an arbitrary rule
`s`), the right child gets the remaining degree. A node with `b - a ≤ 1` is a leaf.

* `degSum_level_le`: the degrees at each level sum to at most the degree of the root.
* `level_pairwise`: the intervals at each level are pairwise disjoint.
* `level_eq_nil`: the levels beyond `⌈log₂ k⌉` are empty, so the depth is at most `⌈log₂ k⌉ + 1`.
-/

namespace U05W

/-- A node of the recursion tree. -/
structure Node where
  d : ℕ
  a : ℕ
  b : ℕ

/-- The children of a node; `s x` is the degree handed to the left child (capped at `x.d`). -/
def kids (s : Node → ℕ) (x : Node) : List Node :=
  if x.a + 2 ≤ x.b then
    [⟨min (s x) x.d, x.a, (x.a + x.b) / 2⟩, ⟨x.d - min (s x) x.d, (x.a + x.b) / 2, x.b⟩]
  else []

/-- Total degree of a list of nodes. -/
def degSum (l : List Node) : ℕ := (l.map Node.d).sum

/-- The nodes at depth `i` of the tree with root degree `d0` and interval `[0, k)`;
the splitting rule may depend on the depth. -/
def level (s : ℕ → Node → ℕ) (d0 k : ℕ) : ℕ → List Node
  | 0 => [⟨d0, 0, k⟩]
  | i + 1 => (level s d0 k i).flatMap (kids (s i))

theorem degSum_kids (s : Node → ℕ) (x : Node) : degSum (kids s x) ≤ x.d := by
  unfold kids degSum
  split_ifs <;> simp <;> omega

theorem degSum_flatMap (s : Node → ℕ) (l : List Node) :
    degSum (l.flatMap (kids s)) ≤ degSum l := by
  induction l with
  | nil => simp [degSum]
  | cons x l ih =>
    have h1 := degSum_kids s x
    have h2 : degSum (kids s x ++ l.flatMap (kids s)) = degSum (kids s x) + degSum (l.flatMap (kids s)) := by
      simp [degSum]
    rw [List.flatMap_cons, h2]
    have : degSum (x :: l) = x.d + degSum l := by simp [degSum]
    omega

/-- At every level the degrees sum to at most the root degree. -/
theorem degSum_level_le (s : ℕ → Node → ℕ) (d0 k i : ℕ) : degSum (level s d0 k i) ≤ d0 := by
  induction i with
  | zero => simp [level, degSum]
  | succ i ih => exact (degSum_flatMap _ _).trans ih

/-- Disjoint half-open intervals. -/
def Disj (x y : Node) : Prop := x.b ≤ y.a ∨ y.b ≤ x.a

theorem kids_sub {s : Node → ℕ} {y x : Node} (h : x ∈ kids s y) :
    y.a ≤ x.a ∧ x.b ≤ y.b ∧ y.a + 2 ≤ y.b ∧ x.b - x.a ≤ (y.b - y.a + 1) / 2 := by
  unfold kids at h
  split_ifs at h with hc
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp <;> omega
  · simp at h

theorem kids_pairwise (s : Node → ℕ) (y : Node) : (kids s y).Pairwise Disj := by
  unfold kids
  split_ifs
  · simp [Disj]
  · simp

/-- The intervals at each level are pairwise disjoint. -/
theorem level_pairwise (s : ℕ → Node → ℕ) (d0 k i : ℕ) : (level s d0 k i).Pairwise Disj := by
  induction i with
  | zero => simp [level]
  | succ i ih =>
    simp only [level]
    rw [List.pairwise_flatMap]
    refine ⟨fun x _ => kids_pairwise _ x, ?_⟩
    refine List.Pairwise.imp_of_mem ?_ ih
    intro u v hu hv huv x hx y hy
    obtain ⟨h1, h2, -, -⟩ := kids_sub hx
    obtain ⟨h3, h4, -, -⟩ := kids_sub hy
    rcases huv with h | h
    · left; omega
    · right; omega

/-- If `k ≤ 2 ^ c` then every interval at depth `i ≤ c` has width at most `2 ^ (c - i)`. -/
theorem level_width (s : ℕ → Node → ℕ) (d0 k c : ℕ) (hk : k ≤ 2 ^ c) :
    ∀ i, i ≤ c → ∀ x ∈ level s d0 k i, x.b - x.a ≤ 2 ^ (c - i) := by
  intro i
  induction i with
  | zero => intro _ x hx; simp [level] at hx; subst hx; simpa using hk
  | succ i ih =>
    intro hi x hx
    simp only [level, List.mem_flatMap] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    obtain ⟨-, -, -, h4⟩ := kids_sub hxy
    have := ih (by omega) y hy
    have hc : c - i = (c - (i + 1)) + 1 := by omega
    rw [hc, pow_succ] at this
    omega

/-- Beyond depth `⌈log₂ k⌉` the tree has no nodes: the depth is at most `⌈log₂ k⌉ + 1`. -/
theorem level_eq_nil (s : ℕ → Node → ℕ) (d0 k : ℕ) :
    ∀ i, Nat.clog 2 k + 1 ≤ i → level s d0 k i = [] := by
  have hk : k ≤ 2 ^ Nat.clog 2 k := Nat.le_pow_clog (by norm_num) k
  have key : level s d0 k (Nat.clog 2 k + 1) = [] := by
    simp only [level]
    rw [List.flatMap_eq_nil_iff]
    intro x hx
    have := level_width s d0 k _ hk _ le_rfl x hx
    simp only [Nat.sub_self, pow_zero] at this
    unfold kids
    rw [if_neg (by omega)]
  intro i hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  induction j with
  | zero => exact key
  | succ j ih => simp [level, ih (by omega)]

end U05W
