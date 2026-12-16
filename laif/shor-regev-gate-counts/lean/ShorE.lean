import Mathlib
import ShorD
/-! Corollary 4, graph part (ball sizes, averaging shift, flow bound, assembly)

Statements:
* `ballN_card_succ_le`, `ballN_card_add_one_le_pow` : in a finite graph of maximum degree `≤ D`
  (`D ≥ 2`) the number of vertices joined to `v` by a walk of length `< r` is `+ 1 ≤ D ^ r`.
* `exists_far_shift` / `exists_far_shift_sqrt` : if every ball of radius `d` has at most `n/2`
  (resp. `√n`) vertices, then some shift `l` has at least `n/2` pairs `(x j, y (pair l j))`
  at distance `≥ d`.
* `flow_edge_bound` : a fractional multicommodity flow of rate `r` (weighted walks, unit capacity)
  with at least `n/2` pairs at distance `≥ d` forces `r * (n/2) * d ≤ #edges`.
* `circuit_edges_le` : `#edges ≤ c * size` for a circuit with fan-in and fan-out `≤ c`;
  `circuit_degree_le` : degree `≤ 2c`.
* `flowRate_le` : the flow rate of the shift network is `≤ 4 c size / (n log_{2c} n)`.
* `cor4_reduction` : `ShorD.CodingGapReduction c F` for the family built from the circuits,
  under the hypothesis `CircuitIsNetworkCode` only.
* Content lemmas: `flow_bound_attained`, `flow_bound_fails_without_distance`,
  `exists_far_shift_content`, `circuitFamily_content`.
-/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ShorE

open Finset Classical

section Graph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Vertices joined to `v` by a walk of length `< r` (natural radius). -/
noncomputable def ballN (v : V) (r : ℕ) : Finset V :=
  univ.filter fun w => ∃ p : G.Walk v w, p.length < r

/-- Vertices joined to `v` by a walk of length `< d` (real radius). -/
noncomputable def ballR (v : V) (d : ℝ) : Finset V :=
  univ.filter fun w => ∃ p : G.Walk v w, (p.length : ℝ) < d

/-- `v` and `w` are at graph distance `≥ d`: every walk between them has length `≥ d`. -/
def FarApart (d : ℝ) (v w : V) : Prop := ∀ p : G.Walk v w, d ≤ (p.length : ℝ)

lemma ballR_eq_ballN (v : V) (d : ℝ) : ballR G v d = ballN G v ⌈d⌉₊ := by
  ext w
  simp only [ballR, ballN, mem_filter, mem_univ, true_and, Nat.lt_ceil]

lemma ballN_zero (v : V) : ballN G v 0 = ∅ := by
  ext w; simp [ballN]

lemma ballN_one_subset (v : V) : ballN G v 1 ⊆ {v} := by
  intro w hw
  simp only [ballN, mem_filter, mem_univ, true_and] at hw
  obtain ⟨p, hp⟩ := hw
  have : p.length = 0 := by omega
  have := SimpleGraph.Walk.eq_of_length_eq_zero this
  simp [this]

lemma ballN_succ_subset (v : V) (r : ℕ) :
    ballN G v (r + 1) ⊆ insert v ((ballN G v r).biUnion fun u => G.neighborFinset u) := by
  intro w hw
  simp only [ballN, mem_filter, mem_univ, true_and] at hw
  obtain ⟨p, hp⟩ := hw
  by_cases hvw : v = w
  · subst hvw; simp
  · have hlen : p.reverse.length = p.length := SimpleGraph.Walk.length_reverse p
    revert hp hlen
    generalize p.reverse = q
    intro hp hlen
    cases q with
    | nil => exact absurd rfl hvw
    | @cons _ u _ h q' =>
      refine mem_insert_of_mem (mem_biUnion.2 ⟨u, ?_, ?_⟩)
      · simp only [ballN, mem_filter, mem_univ, true_and]
        refine ⟨q'.reverse, ?_⟩
        simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at hlen ⊢
        omega
      · simpa using h.symm

lemma ballN_card_succ_le (D : ℕ) (hD : G.maxDegree ≤ D) (v : V) (r : ℕ) :
    (ballN G v (r + 1)).card ≤ 1 + D * (ballN G v r).card := by
  refine (card_le_card (ballN_succ_subset G v r)).trans ?_
  refine (card_insert_le _ _).trans ?_
  have : ((ballN G v r).biUnion fun u => G.neighborFinset u).card ≤
      (ballN G v r).card * D := by
    refine card_biUnion_le_card_mul _ _ _ fun u _ => ?_
    simpa using (G.degree_le_maxDegree u).trans hD
  nlinarith

/-- Ball bound: `|ball_r| + 1 ≤ D^r` when the maximum degree is at most `D` and `D ≥ 2`. -/
theorem ballN_card_add_one_le_pow (D : ℕ) (hD2 : 2 ≤ D) (hD : G.maxDegree ≤ D) (v : V) (r : ℕ) :
    (ballN G v r).card + 1 ≤ D ^ r := by
  induction r with
  | zero => simp [ballN_zero]
  | succ r ih =>
    have h := ballN_card_succ_le G D hD v r
    rw [pow_succ]
    nlinarith

theorem ballN_card_le_pow (D : ℕ) (hD2 : 2 ≤ D) (hD : G.maxDegree ≤ D) (v : V) (r : ℕ) :
    (ballN G v r).card ≤ D ^ r := by
  have := ballN_card_add_one_le_pow G D hD2 hD v r; omega

end Graph

section Flow
variable {V J : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  [Fintype J] [DecidableEq J]

/-- A fractional multicommodity flow of rate `r` between the pairs `(s j, t j)` in the undirected
graph `G` with unit edge capacities: a finite family of weighted walks (weights `≥ 0`), each walk
joining the pair of its commodity, with total weight `r` for each commodity, and total weight
(with multiplicity) at most `1` through every edge. -/
def IsFlowOfRate (s t : J → V) (r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (comm : ι → J) (p : ∀ i, G.Walk (s (comm i)) (t (comm i)))
    (w : ι → ℝ), (∀ i, 0 ≤ w i) ∧
    (∀ j, ∑ i ∈ univ.filter (fun i => comm i = j), w i = r) ∧
    ∀ e : Sym2 V, ∑ i, w i * (((p i).edges.count e : ℕ) : ℝ) ≤ 1

lemma sum_count_edges {a b : V} (p : G.Walk a b) :
    ∑ e ∈ G.edgeFinset, (p.edges.count e : ℝ) = p.length := by
  have h : ∑ e ∈ G.edgeFinset, (p.edges : Multiset (Sym2 V)).count e = Multiset.card (p.edges : Multiset (Sym2 V)) := by
    apply Multiset.sum_count_eq_card
    intro a ha
    have := p.edges_subset_edgeSet (by simpa using ha)
    simpa using this
  have h2 : ∑ e ∈ G.edgeFinset, p.edges.count e = p.length := by
    have := h
    simp only [Multiset.coe_count, Multiset.coe_card, SimpleGraph.Walk.length_edges] at this
    exact this
  exact_mod_cast h2

/-- Flow bound: if at least `n/2` of the pairs are at distance `≥ d`, a flow of rate `r` forces
`r (n/2) d ≤ #edges`. -/
theorem flow_edge_bound (s t : J → V) (d r : ℝ) (hd : 0 ≤ d) (hflow : IsFlowOfRate G s t r)
    (hfar : (Fintype.card J : ℝ) / 2 ≤ ((univ.filter fun j => FarApart G d (s j) (t j)).card : ℝ)) :
    r * ((Fintype.card J : ℝ) / 2) * d ≤ G.edgeFinset.card := by
  obtain ⟨ι, _, comm, p, w, hw0, htot, hcap⟩ := hflow
  -- edges bound the weighted length
  have hE : ∑ i, w i * (((p i).length : ℕ) : ℝ) ≤ G.edgeFinset.card := by
    calc ∑ i, w i * (((p i).length : ℕ) : ℝ)
        = ∑ i, ∑ e ∈ G.edgeFinset, w i * ((p i).edges.count e : ℝ) := by
          refine sum_congr rfl fun i _ => ?_
          rw [← sum_count_edges G (p i), mul_sum]
      _ = ∑ e ∈ G.edgeFinset, ∑ i, w i * ((p i).edges.count e : ℝ) := sum_comm
      _ ≤ ∑ e ∈ G.edgeFinset, (1 : ℝ) := sum_le_sum fun e _ => hcap e
      _ = G.edgeFinset.card := by simp
  -- the far commodities carry weight at least d times their total weight
  set P : J → Prop := fun j => FarApart G d (s j) (t j) with hP
  have h1 : ∑ i, (if P (comm i) then w i * d else 0) ≤ ∑ i, w i * (((p i).length : ℕ) : ℝ) := by
    refine sum_le_sum fun i _ => ?_
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left (h (p i)) (hw0 i)
    · exact mul_nonneg (hw0 i) (Nat.cast_nonneg _)
  have h2 : ∑ i, (if P (comm i) then w i * d else 0) = r * d * (univ.filter P).card := by
    have : ∑ i, (if P (comm i) then w i * d else 0)
        = ∑ j, ∑ i ∈ univ.filter (fun i => comm i = j), (if P (comm i) then w i * d else 0) :=
      (sum_fiberwise univ comm _).symm
    rw [this]
    have : ∀ j, ∑ i ∈ univ.filter (fun i => comm i = j), (if P (comm i) then w i * d else 0)
        = if P j then r * d else 0 := by
      intro j
      rw [sum_congr rfl (g := fun i => if P j then w i * d else 0) (fun i hi => by
        have := (mem_filter.1 hi).2; rw [this])]
      by_cases hj : P j
      · simp only [hj, ite_true]; rw [← sum_mul, htot j]
      · simp [hj]
    rw [sum_congr rfl fun j _ => this j, ← sum_filter]
    simp [mul_comm]
  have hr : 0 ≤ r ∨ Fintype.card J = 0 := by
    by_cases h : IsEmpty J
    · right; exact Fintype.card_eq_zero_iff.2 h
    · left; rw [not_isEmpty_iff] at h; obtain ⟨j⟩ := h
      rw [← htot j]; exact sum_nonneg fun i _ => hw0 i
  rcases hr with hr | hr
  · calc r * ((Fintype.card J : ℝ) / 2) * d = r * d * ((Fintype.card J : ℝ) / 2) := by ring
      _ ≤ r * d * (univ.filter P).card := mul_le_mul_of_nonneg_left hfar (mul_nonneg hr hd)
      _ ≤ _ := h2 ▸ h1.trans hE
  · rw [hr]; simp
end Flow

section Averaging
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Averaging: if `x j` are input vertices, `y` is injective on output vertices, `l ↦ pair l j`
is injective for each `j`, and every ball of radius `d` has at most `n/2` vertices, then some
shift `l` has at least `n/2` pairs `(x j, y (pair l j))` at distance `≥ d`. -/
theorem exists_far_shift (n : ℕ) (hn : 0 < n) (x y : Fin n → V) (hy : Function.Injective y)
    (pair : Fin n → Fin n → Fin n) (hp : ∀ j, Function.Injective fun l => pair l j) (d : ℝ)
    (hball : ∀ v, 2 * (ballR G v d).card ≤ n) :
    ∃ l : Fin n, (n : ℝ) / 2 ≤
      ((univ.filter fun j : Fin n => FarApart G d (x j) (y (pair l j))).card : ℝ) := by
  -- close pairs
  have hnot : ∀ l j, ¬ FarApart G d (x j) (y (pair l j)) ↔ y (pair l j) ∈ ballR G (x j) d := by
    intro l j
    simp only [mem_filter, mem_univ, true_and, FarApart, not_forall, not_le, ballR]
  let C : Fin n → Finset (Fin n) := fun l =>
    univ.filter fun j => y (pair l j) ∈ ballR G (x j) d
  -- total count of close pairs
  have htot : ∑ l, (C l).card ≤ n * (n / 2) := by
    have : ∑ l, (C l).card = ∑ j : Fin n, (univ.filter fun l => y (pair l j) ∈ ballR G (x j) d).card := by
      simp only [C, card_filter]
      exact sum_comm
    rw [this]
    have hj : ∀ j : Fin n, (univ.filter fun l => y (pair l j) ∈ ballR G (x j) d).card ≤ n / 2 := by
      intro j
      have hinj : Function.Injective fun l => y (pair l j) := hy.comp (hp j)
      have : (univ.filter fun l => y (pair l j) ∈ ballR G (x j) d).card ≤ (ballR G (x j) d).card := by
        refine card_le_card_of_injOn (fun l => y (pair l j)) (fun l hl => ?_) (hinj.injOn)
        exact (mem_filter.1 hl).2
      have := hball (x j)
      omega
    calc ∑ j : Fin n, _ ≤ ∑ j : Fin n, n / 2 := sum_le_sum fun j _ => hj j
      _ = n * (n / 2) := by simp
  -- pigeonhole
  have hex : ∃ l, (C l).card ≤ n / 2 := by
    by_contra hcon
    push Not at hcon
    have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
    have := Finset.sum_lt_sum_of_nonempty hne (fun l _ => hcon l) (f := fun _ => n / 2)
    simp at this
    omega
  obtain ⟨l, hl⟩ := hex
  refine ⟨l, ?_⟩
  have hsplit : (univ.filter fun j : Fin n => FarApart G d (x j) (y (pair l j))).card + (C l).card = n := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun j : Fin n => FarApart G d (x j) (y (pair l j)))
    simpa [C, hnot] using this
  have : (n : ℝ) ≤ 2 * ((univ.filter fun j : Fin n => FarApart G d (x j) (y (pair l j))).card : ℝ) := by
    have h2 : n ≤ 2 * (univ.filter fun j : Fin n => FarApart G d (x j) (y (pair l j))).card := by omega
    exact_mod_cast h2
  linarith

/-- Averaging with the ball bound `√n`, for `n ≥ 2`. -/
theorem exists_far_shift_sqrt (n : ℕ) (hn : 2 ≤ n) (x y : Fin n → V) (hy : Function.Injective y)
    (pair : Fin n → Fin n → Fin n) (hp : ∀ j, Function.Injective fun l => pair l j) (d : ℝ)
    (hball : ∀ v, ((ballR G v d).card : ℝ) ≤ Real.sqrt n) :
    ∃ l : Fin n, (n : ℝ) / 2 ≤
      ((univ.filter fun j : Fin n => FarApart G d (x j) (y (pair l j))).card : ℝ) := by
  refine exists_far_shift G n (by omega) x y hy pair hp d fun v => ?_
  have h := hball v
  set k := (ballR G v d).card
  have hk2 : (k : ℝ) ^ 2 ≤ (n : ℝ) := by
    calc (k : ℝ) ^ 2 ≤ Real.sqrt n ^ 2 := by gcongr
      _ = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hk : k * k ≤ n := by exact_mod_cast (by nlinarith : (k : ℝ) * k ≤ n)
  rcases Nat.lt_or_ge k 2 with h1 | h1
  · omega
  · nlinarith

/-- The cyclic shift pairing `j ↦ (j + l) mod n` (`l` is read modulo `n`). -/
def shiftPair (n : ℕ) (l : ℕ) (j : Fin n) : Fin n :=
  ⟨(j.val + l) % n, Nat.mod_lt _ j.pos⟩

lemma shiftPair_injective (n : ℕ) (j : Fin n) :
    Function.Injective fun l : Fin n => shiftPair n l.val j := by
  intro l l' h
  simp only [shiftPair, Fin.mk.injEq] at h
  have h2 : (l.val + j.val) % n = (l'.val + j.val) % n := by
    rw [add_comm l.val, add_comm l'.val]; exact h
  have := Nat.ModEq.add_right_cancel' j.val h2
  apply Fin.ext
  rwa [Nat.ModEq, Nat.mod_eq_of_lt l.isLt, Nat.mod_eq_of_lt l'.isLt] at this

end Averaging

section BallHalf
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma pow_lt_of_lt_half_logb (c : ℕ) (hc : 2 ≤ c) (n : ℕ) (hn : 2 ≤ n) (k : ℕ)
    (hk : (k : ℝ) < (1 / 2) * Real.logb (2 * c) n) : (2 * c) ^ (2 * k) < n := by
  have hb : (1 : ℝ) < 2 * c := by
    have : (2 : ℝ) ≤ c := by exact_mod_cast hc
    linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : ((2 * k : ℕ) : ℝ) < Real.logb (2 * c) n := by push_cast; linarith
  have h2 := (Real.lt_logb_iff_rpow_lt hb hn0).1 h1
  rw [Real.rpow_natCast] at h2
  exact_mod_cast h2

/-- A ball of radius `(1/2) log_{2c} n` in a graph of maximum degree `≤ 2c` (`c ≥ 2`) has at most
`n/2` vertices (`n ≥ 2`). -/
theorem ball_half (c : ℕ) (hc : 2 ≤ c) (n : ℕ) (hn : 2 ≤ n) (hdeg : G.maxDegree ≤ 2 * c) (v : V) :
    2 * (ballR G v ((1 / 2) * Real.logb (2 * c) n)).card ≤ n := by
  set d : ℝ := (1 / 2) * Real.logb (2 * c) n with hd
  have hd0 : 0 ≤ d := by
    have : 0 ≤ Real.logb (2 * c) n := Real.logb_nonneg (by
      have : (2 : ℝ) ≤ c := by exact_mod_cast hc
      linarith) (by exact_mod_cast (by omega : 1 ≤ n))
    rw [hd]; linarith
  rw [ballR_eq_ballN]
  have hceil := Nat.ceil_lt_add_one hd0
  have hlt : ∀ m : ℕ, ⌈d⌉₊ = m + 1 → m < d := by
    intro m hm; rw [hm] at hceil; push_cast at hceil; linarith
  have hD2 : 2 ≤ 2 * c := by omega
  have hb1 : (ballN G v 1).card ≤ 1 := by
    simpa using card_le_card (ballN_one_subset G v)
  rcases hm : ⌈d⌉₊ with _ | _ | _ | k
  · simp [ballN_zero]
  · have : (ballN G v (0 + 1)).card ≤ 1 := hb1
    omega
  · have h2 := ballN_card_succ_le G (2 * c) hdeg v 1
    have h3 := pow_lt_of_lt_half_logb c hc n hn 1
      (by have := hlt 1 hm; push_cast at this ⊢; linarith)
    have h4 : (2 * c) ^ (2 * 1) = 4 * c * c := by ring
    rw [h4] at h3
    have : 2 * c * (ballN G v 1).card ≤ 2 * c := by nlinarith
    nlinarith
  · have h2 := ballN_card_le_pow G (2 * c) hD2 hdeg v (k + 3)
    have h3 := pow_lt_of_lt_half_logb c hc n hn (k + 2) (by have := hlt (k + 2) hm; push_cast at this ⊢; linarith)
    have h4 : (2 * c) ^ (2 * (k + 2)) = (2 * c) ^ (k + 3) * (2 * c) ^ (k + 1) := by
      rw [← pow_add]; ring_nf
    have h5 : 2 ≤ (2 * c) ^ (k + 1) :=
      le_trans hD2 (by simpa using Nat.pow_le_pow_right (by omega : 0 < 2 * c) (by omega : 1 ≤ k + 1))
    have h6 : 0 < (2 * c) ^ (k + 3) := by positivity
    rw [h4] at h3
    nlinarith
end BallHalf

section Circuits

/-- A circuit with fan-in and fan-out at most `c`, as a directed acyclicity-free wiring pattern:
`fanin v` is the set of vertices feeding vertex `v`. Vertices with empty fan-in are inputs. -/
structure Circuit (c : ℕ) (V : Type) [Fintype V] [DecidableEq V] where
  fanin : V → Finset V
  fanin_le : ∀ v, (fanin v).card ≤ c
  fanout_le : ∀ u, (univ.filter fun v => u ∈ fanin v).card ≤ c

variable {c : ℕ} {V : Type} [Fintype V] [DecidableEq V]

/-- The underlying undirected graph of a circuit. -/
def Circuit.graph (C : Circuit c V) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => u ∈ C.fanin v

noncomputable instance (C : Circuit c V) : DecidableRel C.graph.Adj := Classical.decRel _

/-- The gates: vertices with at least one incoming wire. -/
def Circuit.gates (C : Circuit c V) : Finset V := univ.filter fun v => (C.fanin v).Nonempty

/-- The number of gates. -/
def Circuit.size (C : Circuit c V) : ℕ := C.gates.card

theorem circuit_edges_le (C : Circuit c V) : C.graph.edgeFinset.card ≤ c * C.size := by
  have hsub : C.graph.edgeFinset ⊆ C.gates.biUnion fun g => (C.fanin g).image fun u => s(u, g) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      obtain ⟨_, h | h⟩ := he
      · refine mem_biUnion.2 ⟨b, ?_, mem_image.2 ⟨a, h, rfl⟩⟩
        simp only [Circuit.gates, mem_filter, mem_univ, true_and]; exact ⟨a, h⟩
      · refine mem_biUnion.2 ⟨a, ?_, mem_image.2 ⟨b, h, Sym2.eq_swap⟩⟩
        simp only [Circuit.gates, mem_filter, mem_univ, true_and]; exact ⟨b, h⟩
  refine (card_le_card hsub).trans ((card_biUnion_le).trans ?_)
  calc ∑ g ∈ C.gates, (((C.fanin g).image fun u => s(u, g))).card
      ≤ ∑ g ∈ C.gates, c := sum_le_sum fun g _ => card_image_le.trans (C.fanin_le g)
    _ = c * C.size := by simp [Circuit.size, mul_comm]

theorem circuit_degree_le (C : Circuit c V) : C.graph.maxDegree ≤ 2 * c := by
  refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : C.graph.neighborFinset v ⊆ C.fanin v ∪ (univ.filter fun g => v ∈ C.fanin g) := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    obtain ⟨_, h | h⟩ := hw
    · exact mem_union_right _ (by simpa using h)
    · exact mem_union_left _ h
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have := C.fanin_le v
  have := C.fanout_le v
  omega

/-- The maximum of the in- and out-degrees of the circuit. -/
def Circuit.maxDeg (C : Circuit c V) : ℕ :=
  univ.sup fun v => max (C.fanin v).card (univ.filter fun g => v ∈ C.fanin g).card

theorem circuit_maxDeg_le (C : Circuit c V) : C.maxDeg ≤ c :=
  Finset.sup_le fun v _ => max_le (C.fanin_le v) (C.fanout_le v)

end Circuits

section Family

lemma isFlowOfRate_zero {V J : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype J] [DecidableEq J] (s t : J → V) : IsFlowOfRate G s t 0 := by
  refine ⟨PEmpty, inferInstance, fun i => PEmpty.elim i, fun i => PEmpty.elim i,
    fun i => PEmpty.elim i, fun i => PEmpty.elim i, fun j => ?_, fun e => ?_⟩
  · simp
  · simp

/-- A family of circuits (one for each `n`) with fan-in and fan-out at most `c`, with `n` input
vertices `x n j`, `n` distinct output vertices `y n i`, and the coding rate of the network built
from the circuit with the chosen shift hard-wired. -/
structure CircuitFamily (c : ℕ) where
  V : ℕ → Type
  [fin : ∀ n, Fintype (V n)]
  [dec : ∀ n, DecidableEq (V n)]
  circ : ∀ n, Circuit c (V n)
  x : ∀ n, Fin n → V n
  y : ∀ n, Fin n → V n
  y_inj : ∀ n, Function.Injective (y n)
  codingRate : ℕ → ℝ

attribute [instance] CircuitFamily.fin CircuitFamily.dec

/-- Hypothesis (from [7, Section 4] with network coding as in [9, 10]): with the chosen shift
hard-wired, the circuit with unit capacities is a network code of rate `1` for the `n` pairs. -/
def CircuitIsNetworkCode {c : ℕ} (cf : CircuitFamily c) : Prop :=
  ∀ n : ℕ, 2 ≤ n → cf.codingRate n = 1

namespace CircuitFamily
variable {c : ℕ} (cf : CircuitFamily c)

/-- The distance threshold `(1/2) log_{2c} n`. -/
noncomputable def dist (c n : ℕ) : ℝ := (1 / 2) * Real.logb (2 * c) n

/-- The pairs `j` for which `(x j, y (j + l))` are at distance `≥ dist n`. -/
noncomputable def farSet (n : ℕ) (l : ℕ) : Finset (Fin n) :=
  univ.filter fun j => FarApart (cf.circ n).graph (dist c n) (cf.x n j)
    (cf.y n (shiftPair n l j))

/-- The shift `ℓ₀`: one with at least `n/2` far pairs when it exists. -/
noncomputable def chosenShift (n : ℕ) : ℕ :=
  if h : ∃ l : Fin n, (n : ℝ) / 2 ≤ (cf.farSet n l.val).card then (Classical.choose h).val else 0

/-- Sinks of the pairs for the chosen shift. -/
noncomputable def sink (n : ℕ) (j : Fin n) : cf.V n := cf.y n (shiftPair n (cf.chosenShift n) j)

/-- The rate of the best fractional multicommodity flow for the chosen pairs. -/
noncomputable def flowRate (n : ℕ) : ℝ :=
  sSup {r : ℝ | IsFlowOfRate (cf.circ n).graph (cf.x n) (cf.sink n) r}

/-- The network family of the circuits. `maxDeg` is the maximum fan-in/fan-out. -/
noncomputable def netFamily : ShorD.NetFamily where
  maxDeg n := (cf.circ n).maxDeg
  codingRate := cf.codingRate
  flowRate := cf.flowRate
  size n := (((cf.circ n).size : ℕ) : ℝ)

theorem chosen_far (hc : 2 ≤ c) (n : ℕ) (hn : 2 ≤ n) :
    (n : ℝ) / 2 ≤ (cf.farSet n (cf.chosenShift n)).card := by
  have hex : ∃ l : Fin n, (n : ℝ) / 2 ≤ (cf.farSet n l.val).card := by
    obtain ⟨l, hl⟩ := exists_far_shift (cf.circ n).graph n (by omega) (cf.x n) (cf.y n)
      (cf.y_inj n) (fun l j => shiftPair n l.val j) (shiftPair_injective n) (dist c n)
      (fun v => ball_half _ c hc n hn (circuit_degree_le _) v)
    exact ⟨l, hl⟩
  unfold chosenShift
  rw [dif_pos hex]
  exact Classical.choose_spec hex

theorem flowRate_le (hc : 2 ≤ c) (n : ℕ) (hn : 2 ≤ n) :
    cf.flowRate n ≤ 4 * c * (((cf.circ n).size : ℕ) : ℝ) / (n * Real.logb (2 * c) n) := by
  have hc2 : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hL : 0 < Real.logb (2 * c) n :=
    Real.logb_pos (by linarith) (by exact_mod_cast (by omega : 1 < n))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hden : 0 < (n : ℝ) * Real.logb (2 * c) n := by positivity
  refine csSup_le ⟨0, isFlowOfRate_zero _ _ _⟩ fun r hr => ?_
  have hfar := cf.chosen_far hc n hn
  have hb := flow_edge_bound (cf.circ n).graph (cf.x n) (cf.sink n) (dist c n) r
    (by unfold dist; linarith) hr (by unfold farSet at hfar; rw [Fintype.card_fin]; convert hfar using 3; rfl)
  have hE : ((cf.circ n).graph.edgeFinset.card : ℝ) ≤ c * (((cf.circ n).size : ℕ) : ℝ) := by
    exact_mod_cast circuit_edges_le (cf.circ n)
  rw [Fintype.card_fin] at hb
  rw [le_div_iff₀ hden]
  unfold dist at hb
  nlinarith

end CircuitFamily

/-- Corollary 4, graph part: assuming only that the hard-wired circuits are network codes of
rate `1`, the family of networks built from circuits with fan-in and fan-out `≤ c` satisfies
`ShorD.CodingGapReduction`. -/
theorem cor4_reduction {c : ℕ} (hc : 2 ≤ c) (cf : CircuitFamily c)
    (hnc : CircuitIsNetworkCode cf) : ShorD.CodingGapReduction c cf.netFamily :=
  fun n hn => ⟨circuit_maxDeg_le _, hnc n hn, cf.flowRate_le hc n hn⟩

end Family

section Content

/-- The edge `0 -- 1` carries one commodity at rate `1`, the endpoints are at distance `≥ 1`, and
the flow bound `r * 1 * d ≤ #edges` is an equality (`1 * 1 * 1 = 1`). -/
theorem flow_bound_attained :
    IsFlowOfRate (⊤ : SimpleGraph (Fin 2)) (fun _ : Fin 1 => (0 : Fin 2)) (fun _ => 1) 1 ∧
    FarApart (⊤ : SimpleGraph (Fin 2)) 1 0 1 ∧
    (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 ∧
    (1 : ℝ) * ((Fintype.card (Fin 1) : ℝ) / 2 * 2) * 1 = (⊤ : SimpleGraph (Fin 2)).edgeFinset.card := by
  have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨Unit, inferInstance, fun _ => 0, fun _ => SimpleGraph.Walk.cons hadj .nil,
      fun _ => 1, fun _ => zero_le_one, fun j => ?_, fun e => ?_⟩
    · fin_cases j; simp
    · simp only [univ_unique, sum_singleton, one_mul, SimpleGraph.Walk.edges_cons,
        SimpleGraph.Walk.edges_nil]
      have := List.count_le_length (a := e) (l := [s(0, 1)])
      simp only [List.length_singleton] at this
      exact_mod_cast this
  · intro p
    have : p.length ≠ 0 := fun h => by
      have := SimpleGraph.Walk.eq_of_length_eq_zero h
      exact absurd this (by decide)
    have : 1 ≤ p.length := Nat.pos_of_ne_zero this
    exact_mod_cast this
  · decide +kernel
  · have : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide +kernel
    rw [this]; simp

/-- Without the distance hypothesis the flow bound fails: a pair with equal endpoints in a graph
without edges carries any rate. -/
theorem flow_bound_fails_without_distance :
    IsFlowOfRate (⊥ : SimpleGraph (Fin 1)) (fun _ : Fin 1 => (0 : Fin 1)) (fun _ => 0) 5 ∧
    ¬ ((5 : ℝ) * ((Fintype.card (Fin 1) : ℝ) / 2) * 1 ≤
      (⊥ : SimpleGraph (Fin 1)).edgeFinset.card) := by
  refine ⟨⟨Unit, inferInstance, fun _ => 0, fun _ => .nil, fun _ => 5, fun _ => by norm_num,
    fun j => ?_, fun e => ?_⟩, ?_⟩
  · fin_cases j; simp
  · simp
  · have : (⊥ : SimpleGraph (Fin 1)).edgeFinset.card = 0 := by simp
    rw [this]; norm_num

/-- Averaging is non-vacuous: in the edgeless graph on `Fin 4` with `x = y = id` and the cyclic
shift pairing, all balls of radius `1` have one vertex, and some shift has `≥ n/2` far pairs. -/
theorem exists_far_shift_content :
    (∀ v : Fin 4, 2 * (ballR (⊥ : SimpleGraph (Fin 4)) v 1).card ≤ 4) ∧
    ∃ l : Fin 4, (4 : ℝ) / 2 ≤ ((univ.filter fun j : Fin 4 =>
      FarApart (⊥ : SimpleGraph (Fin 4)) 1 (id j) (id (shiftPair 4 l.val j))).card : ℝ) := by
  have hball : ∀ v : Fin 4, 2 * (ballR (⊥ : SimpleGraph (Fin 4)) v 1).card ≤ 4 := by
    intro v
    have h1 : ballR (⊥ : SimpleGraph (Fin 4)) v 1 ⊆ {v} := by
      have := ballN_one_subset (⊥ : SimpleGraph (Fin 4)) v
      simpa [ballR_eq_ballN] using this
    have := card_le_card h1
    simp at this; omega
  refine ⟨hball, ?_⟩
  exact exists_far_shift (⊥ : SimpleGraph (Fin 4)) 4 (by norm_num) id id Function.injective_id
    (fun l j => shiftPair 4 l.val j) (shiftPair_injective 4) 1 hball

/-- Without the ball hypothesis the conclusion of averaging fails: in the complete graph on
`Fin 4` all distances are `≤ 1`, so no shift has a far pair for `d = 2`. -/
theorem exists_far_shift_fails_without_ball :
    ¬ ∃ l : Fin 4, (4 : ℝ) / 2 ≤ ((univ.filter fun j : Fin 4 =>
      FarApart (⊤ : SimpleGraph (Fin 4)) 2 (id j) (id (shiftPair 4 l.val j))).card : ℝ) := by
  rintro ⟨l, hl⟩
  have : (univ.filter fun j : Fin 4 =>
      FarApart (⊤ : SimpleGraph (Fin 4)) 2 (id j) (id (shiftPair 4 l.val j))) = ∅ := by
    ext j
    simp only [mem_filter, mem_univ, true_and, id, notMem_empty, iff_false]
    intro h
    by_cases hj : j = shiftPair 4 l.val j
    · have := h ((SimpleGraph.Walk.nil : (⊤ : SimpleGraph (Fin 4)).Walk j j).copy rfl hj)
      simp at this; norm_num at this
    · have := h (SimpleGraph.Walk.cons (by simpa using hj) .nil)
      norm_num at this
  rw [this] at hl
  norm_num at hl

/-- The circuits with no gates form a `CircuitFamily` with `CircuitIsNetworkCode`; hence the
hypotheses of `cor4_reduction` are jointly satisfiable. -/
noncomputable def emptyFamily : CircuitFamily 2 where
  V n := Fin n ⊕ Fin n
  circ n := ⟨fun _ => ∅, fun v => by simp, fun u => by simp⟩
  x n := Sum.inl
  y n := Sum.inr
  y_inj n := Sum.inr_injective
  codingRate _ := 1

theorem circuitFamily_content :
    CircuitIsNetworkCode emptyFamily ∧
    ShorD.CodingGapReduction 2 emptyFamily.netFamily :=
  ⟨fun _ _ => rfl, cor4_reduction (le_refl 2) emptyFamily fun _ _ => rfl⟩

end Content

#print axioms ballN_card_add_one_le_pow
#print axioms exists_far_shift
#print axioms exists_far_shift_sqrt
#print axioms flow_edge_bound
#print axioms circuit_edges_le
#print axioms circuit_degree_le
#print axioms ball_half
#print axioms CircuitFamily.flowRate_le
#print axioms cor4_reduction
#print axioms flow_bound_attained
#print axioms flow_bound_fails_without_distance
#print axioms exists_far_shift_content
#print axioms exists_far_shift_fails_without_ball
#print axioms circuitFamily_content

