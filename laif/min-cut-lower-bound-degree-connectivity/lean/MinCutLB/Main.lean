import MinCutLB.Cuts
import MinCutArray.Main

/-!
# Query lower bounds for edge connectivity in terms of the minimum degree and the connectivity

The only hypothesis is the classical degree bound for distinguishing the Hamming weights `p - 1` and `p + 1`,
in the form `MinCutArray.CountDegreeWith c`: a bounded sum of juntas of degree `D` that separates the two weights on
`N ≥ 2 p + 1` bits has `D ≥ c √(N p)`. The query model is `MinCutArray.QAlg`: any finite basis, arbitrary input
independent unitaries, and one phase oracle call per query of the adjacency array.
-/

open Finset

namespace MinCutLB

open MinCutArray

variable {t d p : ℕ} [NeZero t] {T : ℕ} {S : Type} [Fintype S] [DecidableEq S]

/-- The promise on the input: the Hamming weight is `p - 1` or `p + 1`. -/
def Promise (p : ℕ) (x : Cell t d → Bool) : Prop := weight x + 1 = p ∨ weight x = p + 1

/-- The algorithm computes the edge connectivity with probability at least `2/3` on the graphs of the family, given
by their adjacency arrays in the order `e`. -/
def ComputesLambda (h : Params t d p) (e : Order t d p) (q : QAlg (Vx t) T S) : Prop :=
  ∀ x : Cell t d → Bool, Promise p x → ∀ m, (graph p h.lt x).IsMinCut m → 2 / 3 ≤ q.prob (arr e x) (· = m)

/-- The algorithm computes the `s`-`t` edge connectivity of `Z_{t-1}` and `B_0` with probability at least `2/3`. -/
def ComputesST (h : Params t d p) (e : Order t d p) (q : QAlg (Vx t) T S) : Prop :=
  ∀ x : Cell t d → Bool, Promise p x → ∀ m, IsMinSTCut (graph p h.lt x) (src t) (tgt t) m →
    2 / 3 ≤ q.prob (arr e x) (· = m)

/-- The algorithm decides whether the edge connectivity is less than `Λ = 2p`, answering `1` for yes and `0` for no,
with probability at least `2/3`. -/
def DecidesLT (h : Params t d p) (e : Order t d p) (q : QAlg (Vx t) T S) : Prop :=
  ∀ x : Cell t d → Bool, Promise p x → ∀ m, (graph p h.lt x).IsMinCut m →
    2 / 3 ≤ q.prob (arr e x) (· = if m < 2 * p then 1 else 0)

/-- An algorithm whose output separates the two Hamming weights makes `(c/2) √(t d p)` queries. -/
theorem separation_bound {c : ℝ} (hc : CountDegreeWith c) (h : Params t d p) (e : Order t d p)
    (q : QAlg (Vx t) T S) (P : ℕ → Prop) [DecidablePred P]
    (hyes : ∀ x : Cell t d → Bool, weight x = p + 1 → 2 / 3 ≤ q.prob (arr e x) P)
    (hno : ∀ x : Cell t d → Bool, weight x + 1 = p → q.prob (arr e x) P ≤ 1 / 3) :
    c / 2 * Real.sqrt ((t * d * p : ℕ) : ℝ) ≤ T := by
  have hN := h.cells
  have hp := h.pos
  have hcard : Fintype.card (Cell t d) = t * d := by simp [ZMod.card]
  have hbound := hc (Cell t d) p (2 * T) (fun x => q.prob (arr e x) P) h.pos (by rw [hcard]; omega)
    (q.isJuntaSum_prob (fun x => arr e x) (loc e) (fun r x y hr => loc_spec e r x y hr) P)
    (fun x => ⟨q.prob_nonneg _ _, q.prob_le_one _ _⟩)
    (fun x hx => hyes x hx) (fun x hx => hno x hx)
  rw [hcard, ← Nat.cast_mul] at hbound
  push_cast at hbound ⊢
  linarith

/-- **Theorem 1**, edge connectivity, with an explicit constant. -/
theorem lambda_queries {c : ℝ} (hc : CountDegreeWith c) (h : Params t d p) (e : Order t d p)
    (q : QAlg (Vx t) T S) (hq : ComputesLambda h e q) : c / 2 * Real.sqrt ((t * d * p : ℕ) : ℝ) ≤ T := by
  have hp := h.pos
  refine separation_bound hc h e q (· = 2 * p) (fun x hx => ?_) (fun x hx => ?_)
  · have := hq x (Or.inr hx) _ (isMinCut h x hx.le)
    rwa [show min (2 * p) (2 * weight x) = 2 * p by omega] at this
  · have h1 := hq x (Or.inl hx) _ (isMinCut h x (by omega))
    have h2 := q.prob_add_le (arr e x) (· = 2 * p) (· = min (2 * p) (2 * weight x))
      (fun m hm hm' => by omega)
    linarith

/-- **Theorem 1**, `s`-`t` edge connectivity, with an explicit constant. -/
theorem st_queries {c : ℝ} (hc : CountDegreeWith c) (h : Params t d p) (e : Order t d p)
    (q : QAlg (Vx t) T S) (hq : ComputesST h e q) : c / 2 * Real.sqrt ((t * d * p : ℕ) : ℝ) ≤ T := by
  have hp := h.pos
  refine separation_bound hc h e q (· = 2 * p) (fun x hx => ?_) (fun x hx => ?_)
  · have := hq x (Or.inr hx) _ (isMinSTCut h x hx.le)
    rwa [show min (2 * p) (2 * weight x) = 2 * p by omega] at this
  · have h1 := hq x (Or.inl hx) _ (isMinSTCut h x (by omega))
    have h2 := q.prob_add_le (arr e x) (· = 2 * p) (· = min (2 * p) (2 * weight x))
      (fun m hm hm' => by omega)
    linarith

/-- **Theorem 1**, deciding `λ < Λ`, with an explicit constant. -/
theorem decide_queries {c : ℝ} (hc : CountDegreeWith c) (h : Params t d p) (e : Order t d p)
    (q : QAlg (Vx t) T S) (hq : DecidesLT h e q) : c / 2 * Real.sqrt ((t * d * p : ℕ) : ℝ) ≤ T := by
  have hp := h.pos
  refine separation_bound hc h e q (· = 0) (fun x hx => ?_) (fun x hx => ?_)
  · have := hq x (Or.inr hx) _ (isMinCut h x hx.le)
    rwa [if_neg (by omega)] at this
  · have h1 := hq x (Or.inl hx) _ (isMinCut h x (by omega))
    rw [if_pos (by omega)] at h1
    have h2 := q.prob_add_le (arr e x) (· = 0) (· = 1) (fun m hm hm' => by omega)
    linarith

/-- `√(n δ Λ) = √10 √(t d p)` for `n = 5t`, `δ = d`, `Λ = 2p`. -/
theorem sqrt_ndL (t d p : ℕ) :
    Real.sqrt (((5 * t) * d * (2 * p) : ℕ) : ℝ) = Real.sqrt 10 * Real.sqrt ((t * d * p : ℕ) : ℝ) := by
  rw [← Real.sqrt_mul (by norm_num)]
  congr 1
  push_cast
  ring

theorem to_ndL {c : ℝ} {t d p T : ℕ} (h : c / 2 * Real.sqrt ((t * d * p : ℕ) : ℝ) ≤ T) :
    c / (2 * Real.sqrt 10) * Real.sqrt (((5 * t) * d * (2 * p) : ℕ) : ℝ) ≤ T := by
  have h10 : Real.sqrt 10 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  rw [sqrt_ndL]
  calc _ = c / 2 * Real.sqrt ((t * d * p : ℕ) : ℝ) := by field_simp
    _ ≤ T := h

/-- **Theorem 1.** Assuming the degree bound for distinguishing Hamming weights, there is a constant `c > 0` such that
every bounded-error quantum algorithm that computes `λ`, computes `λ_st`, or decides `λ < Λ` on the graphs of the
family, on `n = 5t` vertices with minimum degree `δ = d` and `Λ = 2p`, `p ≤ d/4`, uses at least `c √(n δ Λ)`
adjacency array queries, for every input independent order of the neighbour lists. -/
theorem theorem_one (hc : CountDegree) :
    ∃ c : ℝ, 0 < c ∧ ∀ (t d p : ℕ) [NeZero t] (h : Params t d p) (e : Order t d p) (T : ℕ) (S : Type)
      [Fintype S] [DecidableEq S] (q : QAlg (Vx t) T S),
      ComputesLambda h e q ∨ ComputesST h e q ∨ DecidesLT h e q →
      c * Real.sqrt (((5 * t) * d * (2 * p) : ℕ) : ℝ) ≤ T := by
  obtain ⟨c, hc0, hc1⟩ := hc
  refine ⟨c / (2 * Real.sqrt 10), div_pos hc0 (by positivity), ?_⟩
  intro t d p _ h e T S _ _ q hq
  refine to_ndL ?_
  rcases hq with hq | hq | hq
  · exact lambda_queries hc1 h e q hq
  · exact st_queries hc1 h e q hq
  · exact decide_queries hc1 h e q hq

/-! ## Worst case over a class of graphs -/

/-- The number of edges is half of the sum of the degrees. -/
def edges {V : Type} [Fintype V] (G : WGraph V) : ℕ := (∑ v, deg G v) / 2

/-- Simple graphs with minimum degree exactly `δ`, edge connectivity at most `Λ`, and between `n δ / 2` and `n δ`
edges, where `n` is the number of vertices. -/
structure InClass {V : Type} [Fintype V] [DecidableEq V] (δ Λ : ℕ) (G : WGraph V) : Prop where
  simple : G.RatioAtMost 1
  le_deg : ∀ v, δ ≤ deg G v
  attained : ∃ v, deg G v = δ
  conn : ∀ m, G.IsMinCut m → m ≤ Λ
  edges_ge : Fintype.card V * δ ≤ 2 * edges G
  edges_le : edges G ≤ Fintype.card V * δ

/-- The algorithm computes the edge connectivity with probability at least `2/3` on every graph of the class, with
every adjacency array of it. -/
def ComputesOnClass {V : Type} [Fintype V] [DecidableEq V] (δ Λ : ℕ) (q : QAlg V T S) : Prop :=
  ∀ (G : WGraph V) (a : AdjArray V) (m : ℕ), InClass δ Λ G → G.Represents a → G.IsMinCut m →
    2 / 3 ≤ q.prob a (· = m)

/-- The number of edges of a graph of the family is `(9/2) t d + 2p`. -/
theorem two_mul_edges (h : Params t d p) (x : Cell t d → Bool) :
    2 * edges (graph p h.lt x) = 9 * t * d + 4 * p := by
  have hs : ∑ v, deg (graph p h.lt x) v = 9 * t * d + 4 * p := by
    rw [sum_congr rfl fun v _ => deg_graph h.lt x v]
    exact sum_degree h
  obtain ⟨k, hk⟩ := h.even
  have he : 9 * t * d + 4 * p = 2 * (9 * t * k + 2 * p) := by rw [hk]; ring
  unfold edges
  rw [hs, he, Nat.mul_div_cancel_left _ two_pos]

/-- The graphs of the family with `|x| ≤ p + 1` belong to the class. -/
theorem family_inClass (h : Params t d p) (x : Cell t d → Bool) (hw : weight x ≤ p + 1) :
    InClass d (2 * p) (graph p h.lt x) where
  simple := graph_ratio h.lt x
  le_deg v := by rw [deg_graph]; exact le_degree h v
  attained := ⟨src t, by rw [deg_graph]; exact degree_src h⟩
  conn m hm := by
    obtain ⟨⟨X, hX, hX', hc⟩, _⟩ := isMinCut h x hw
    have h1 := hm.2 X hX hX'
    rw [hc] at h1
    exact h1.trans (min_le_left _ _)
  edges_ge := by
    have := two_mul_edges h x
    have hN := h.cells
    rw [card_vertices]
    nlinarith
  edges_le := by
    have := two_mul_edges h x
    have hN := h.cells
    rw [card_vertices]
    nlinarith

/-- **Corollary 2.** Assuming the degree bound for distinguishing Hamming weights, there is a constant `c > 0` such that
for every `n = 5t`, even `δ` with `4 ≤ δ ≤ t - 1` and even `Λ` with `2 ≤ Λ ≤ δ/2`, computing `λ` on simple graphs
with `n` vertices, minimum degree `δ`, `Θ(n δ)` edges and `λ ≤ Λ` needs `c √(n δ Λ)` queries, and at least
`c √(m Λ)` for the number `m` of edges of any graph of the class. -/
theorem corollary_two (hc : CountDegree) :
    ∃ c : ℝ, 0 < c ∧ ∀ (t δ Λ : ℕ) [NeZero t], Even δ → 4 ≤ δ → δ + 1 ≤ t → Even Λ → 2 ≤ Λ → 2 * Λ ≤ δ →
      ∀ (T : ℕ) (S : Type) [Fintype S] [DecidableEq S] (q : QAlg (Vx t) T S), ComputesOnClass δ Λ q →
        c * Real.sqrt (((5 * t) * δ * Λ : ℕ) : ℝ) ≤ T ∧
          ∀ G : WGraph (Vx t), InClass δ Λ G → c * Real.sqrt ((edges G * Λ : ℕ) : ℝ) ≤ T := by
  obtain ⟨c, hc0, hc1⟩ := hc
  refine ⟨c / (2 * Real.sqrt 10), div_pos hc0 (by positivity), ?_⟩
  intro t δ Λ _ he h4 ht hΛ h2 hΛδ T S _ _ q hq
  obtain ⟨p, rfl⟩ := hΛ
  rw [← two_mul] at h2 hΛδ hq ⊢
  have h : Params t δ p := ⟨he, h4, ht, by omega, by omega⟩
  have main : c / (2 * Real.sqrt 10) * Real.sqrt (((5 * t) * δ * (2 * p) : ℕ) : ℝ) ≤ T := by
    refine to_ndL (lambda_queries hc1 h (stdOrder t δ p) q fun x hx m hm => ?_)
    have hw : weight x ≤ p + 1 := by
      rcases hx with hx | hx <;> omega
    exact hq _ _ m (family_inClass h x hw) (arr_represents h.lt _ x) hm
  refine ⟨main, fun G hG => le_trans ?_ main⟩
  have hle := hG.edges_le
  rw [card_vertices] at hle
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast Nat.mul_le_mul_right _ hle))
    (div_pos hc0 (by positivity)).le

end MinCutLB
