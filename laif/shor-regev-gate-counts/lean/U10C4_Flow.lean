import Mathlib
import ShorE

/-!
# Fractional multicommodity flows and the edge-counting bound

An undirected graph `G` with unit edge capacities and `k` commodities with sources `s j` and
sinks `t j`.  A flow of commodity `j` is a function `f j : V → V → ℝ` with values in `[0, 1]`,
supported on the edges, with conservation at every vertex other than `s j` and `t j`, net
outflow `1` at `s j` and net inflow `1` at `t j`.  It has rate `r` when
`r * ∑_j (f j u v + f j v u) ≤ 1` for every edge `{u, v}`.

If at least half of the pairs are at distance at least `d`, every flow of rate `r` satisfies
`r * (k / 2) * d ≤ |E|`.
-/

set_option linter.unusedSectionVars false

namespace U10C4
namespace Flow

open Finset
open ShorE (FarApart)

variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A fractional multicommodity flow of rate `r` in the undirected graph `G` with unit capacities. -/
structure IsFlow (s t : J → V) (r : ℝ) (f : J → V → V → ℝ) : Prop where
  nonneg : ∀ j u v, 0 ≤ f j u v
  le_one : ∀ j u v, f j u v ≤ 1
  supp : ∀ j u v, f j u v ≠ 0 → G.Adj u v
  cons : ∀ j u, u ≠ s j → u ≠ t j → ∑ w, f j u w = ∑ w, f j w u
  src : ∀ j, ∑ w, f j (s j) w - ∑ w, f j w (s j) = 1
  snk : ∀ j, ∑ w, f j w (t j) - ∑ w, f j (t j) w = 1
  cap : ∀ u v, G.Adj u v → r * ∑ j, (f j u v + f j v u) ≤ 1

/-- A positive rate `r` is feasible if a flow of rate `r` exists. -/
def Feasible (s t : J → V) (r : ℝ) : Prop := 0 < r ∧ ∃ f, IsFlow G s t r f

/-- The flow rate: the supremum of the feasible rates, and `0` if there is none. -/
noncomputable def flowRate (s t : J → V) : ℝ := sSup {r : ℝ | r = 0 ∨ Feasible G s t r}

/-- A potential equal to the distance from `s`, truncated at `d`. -/
noncomputable def pot (d : ℝ) (s v : V) : ℝ :=
  if G.Reachable s v then min d (G.dist s v : ℝ) else d

lemma pot_self {d : ℝ} (hd : 0 ≤ d) (s : V) : pot G d s s = 0 := by
  simp [pot, hd]

lemma pot_far {d : ℝ} {s t : V} (h : FarApart G d s t) : pot G d s t = d := by
  unfold pot
  split_ifs with hr
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    have := h p
    rw [hp] at this
    exact min_eq_left this
  · rfl

lemma pot_step {d : ℝ} (s : V) {u v : V} (huv : G.Adj u v) : pot G d s v ≤ pot G d s u + 1 := by
  unfold pot
  by_cases hu : G.Reachable s u
  · have hv : G.Reachable s v := hu.trans huv.reachable
    simp only [hu, hv, if_true]
    obtain ⟨p, hp⟩ := hu.exists_walk_length_eq_dist
    have h1 : G.dist s v ≤ G.dist s u + 1 := by
      have := SimpleGraph.dist_le (p.concat huv)
      simpa [hp] using this
    have h2 : (G.dist s v : ℝ) ≤ (G.dist s u : ℝ) + 1 := by exact_mod_cast h1
    rcases le_total d (G.dist s u : ℝ) with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (by linarith [min_le_left d (G.dist s v : ℝ)])
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans h2
  · have hv : ¬ G.Reachable s v := fun hv => hu (hv.trans huv.symm.reachable)
    simp [hu, hv]

/-- A single flow of one commodity between two vertices at distance at least `d` has total
value at least `d`. -/
theorem flow_cost_ge {d : ℝ} (f : V → V → ℝ) (s t : V) (hnn : ∀ u v, 0 ≤ f u v)
    (hsupp : ∀ u v, f u v ≠ 0 → G.Adj u v)
    (hcons : ∀ u, u ≠ s → u ≠ t → ∑ w, f u w = ∑ w, f w u)
    (hsrc : ∑ w, f s w - ∑ w, f w s = 1) (hsnk : ∑ w, f w t - ∑ w, f t w = 1)
    (hfar : FarApart G d s t) : d ≤ ∑ u, ∑ v, f u v := by
  have hsum_nn : 0 ≤ ∑ u, ∑ v, f u v := sum_nonneg fun u _ => sum_nonneg fun v _ => hnn u v
  rcases le_or_gt d 0 with hd | hd
  · exact hd.trans hsum_nn
  have hst : s ≠ t := by
    rintro rfl
    have := hfar SimpleGraph.Walk.nil
    simp at this
    linarith
  set φ := pot G d s with hφ
  have hs0 : φ s = 0 := pot_self G hd.le s
  have ht0 : φ t = d := pot_far G hfar
  -- inflow minus outflow
  have hflow : ∀ v, ∑ u, f u v - ∑ w, f v w =
      (if v = t then 1 else 0) - (if v = s then 1 else 0) := by
    intro v
    by_cases hvs : v = s
    · subst hvs
      simp [hst]
      linarith
    · by_cases hvt : v = t
      · subst hvt
        simp [hvs]
        linarith
      · simp [hvs, hvt]
        rw [hcons v hvs hvt]; simp
  have key : ∑ u, ∑ v, f u v * (φ v - φ u) = d := by
    have e1 : ∑ u, ∑ v, f u v * (φ v - φ u) =
        ∑ u, ∑ v, f u v * φ v - ∑ u, ∑ v, f u v * φ u := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun v _ => by ring
    have e2 : ∑ u, ∑ v, f u v * φ v = ∑ v, φ v * ∑ u, f u v := by
      rw [sum_comm]
      exact sum_congr rfl fun v _ => by rw [mul_sum]; exact sum_congr rfl fun u _ => by ring
    have e3 : ∑ u, ∑ v, f u v * φ u = ∑ u, φ u * ∑ v, f u v := by
      exact sum_congr rfl fun u _ => by rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
    rw [e1, e2, e3, ← sum_sub_distrib]
    have : ∀ v, φ v * ∑ u, f u v - φ v * ∑ w, f v w =
        φ v * ((if v = t then 1 else 0) - (if v = s then 1 else 0)) := by
      intro v; rw [← mul_sub, hflow v]
    simp only [this, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, sum_ite_eq',
      mem_univ, if_true]
    rw [ht0, hs0]; ring
  rw [← key]
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  by_cases h0 : f u v = 0
  · simp [h0]
  · have hadj := hsupp u v h0
    have := pot_step G (d := d) s hadj
    nlinarith [hnn u v]

open scoped Classical in
/-- If `d ≥ 0`, the pair `(s j, t j)` is at distance at least `d` for `j` in `Jf`, and `Jf` has at
least half of the pairs, a flow of rate `r` satisfies `r (k/2) d ≤ |E|`. -/
theorem flow_edge_bound (s t : J → V) (d r : ℝ) (hd : 0 ≤ d) (hr : 0 < r) (f : J → V → V → ℝ)
    (hf : IsFlow G s t r f)
    (hfar : (Fintype.card J : ℝ) / 2 ≤
      ((univ.filter fun j => FarApart G d (s j) (t j)).card : ℝ)) :
    r * ((Fintype.card J : ℝ) / 2) * d ≤ G.edgeFinset.card := by
  set F : J → ℝ := fun j => ∑ u, ∑ v, f j u v with hF
  have hFnn : ∀ j, 0 ≤ F j := fun j => sum_nonneg fun u _ => sum_nonneg fun v _ => hf.nonneg j u v
  have hFge : ∀ j, FarApart G d (s j) (t j) → d ≤ F j := fun j hj =>
    flow_cost_ge G (f j) (s j) (t j) (hf.nonneg j) (hf.supp j) (hf.cons j) (hf.src j) (hf.snk j) hj
  -- the total cost
  have h1 : ((univ.filter fun j => FarApart G d (s j) (t j)).card : ℝ) * d ≤ ∑ j, F j := by
    calc ((univ.filter fun j => FarApart G d (s j) (t j)).card : ℝ) * d
        = ∑ j ∈ univ.filter (fun j => FarApart G d (s j) (t j)), d := by simp
      _ ≤ ∑ j ∈ univ.filter (fun j => FarApart G d (s j) (t j)), F j :=
          sum_le_sum fun j hj => hFge j (mem_filter.1 hj).2
      _ ≤ ∑ j, F j := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ => hFnn j
  -- capacity
  set g : V → V → ℝ := fun u v => ∑ j, f j u v with hg
  have hgnn : ∀ u v, 0 ≤ g u v := fun u v => sum_nonneg fun j _ => hf.nonneg j u v
  have hgsupp : ∀ u v, ¬ G.Adj u v → g u v = 0 := by
    intro u v h
    refine sum_eq_zero fun j _ => ?_
    by_contra hne
    exact h (hf.supp j u v hne)
  have hsumF : ∑ j, F j = ∑ u, ∑ v, g u v := by
    simp only [hF, hg]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
  have hadj : ∑ u, ∑ v, g u v = ∑ u, ∑ v, if G.Adj u v then g u v else 0 := by
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    by_cases h : G.Adj u v
    · simp [h]
    · simp [h, hgsupp u v h]
  have hsym : ∑ u, ∑ v, (if G.Adj u v then g u v else 0) =
      ∑ u, ∑ v, (if G.Adj u v then g v u else 0) := by
    rw [sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    by_cases h : G.Adj u v
    · have h2 : G.Adj v u := h.symm
      rw [if_pos h, if_pos h2]
    · have h2 : ¬ G.Adj v u := fun h' => h h'.symm
      rw [if_neg h, if_neg h2]
  have hcap : ∀ u v, G.Adj u v → r * (g u v + g v u) ≤ 1 := by
    intro u v h
    have := hf.cap u v h
    have e : ∑ j, (f j u v + f j v u) = g u v + g v u := by simp [hg, sum_add_distrib]
    rwa [e] at this
  have hdeg : ∑ u, ∑ v, (if G.Adj u v then (1 : ℝ) else 0) = 2 * G.edgeFinset.card := by
    have : ∀ u, ∑ v, (if G.Adj u v then (1 : ℝ) else 0) = G.degree u := by
      intro u
      rw [Finset.sum_boole]
      norm_cast
      rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    simp only [this]
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have h2 : 2 * (r * ∑ u, ∑ v, g u v) ≤ 2 * G.edgeFinset.card := by
    rw [← hdeg]
    have : 2 * (r * ∑ u, ∑ v, g u v) =
        ∑ u, ∑ v, ((if G.Adj u v then r * g u v else 0) + (if G.Adj u v then r * g v u else 0)) := by
      have h3 : ∑ u, ∑ v, (if G.Adj u v then r * g u v else 0) = r * ∑ u, ∑ v, g u v := by
        rw [hadj, mul_sum]
        refine sum_congr rfl fun u _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun v _ => ?_
        split_ifs <;> simp
      have h4 : ∑ u, ∑ v, (if G.Adj u v then r * g v u else 0) = r * ∑ u, ∑ v, g u v := by
        rw [← h3]
        have := hsym
        rw [show ∑ u, ∑ v, (if G.Adj u v then r * g v u else 0) =
          r * ∑ u, ∑ v, (if G.Adj u v then g v u else 0) by
            rw [mul_sum]; refine sum_congr rfl fun u _ => ?_
            rw [mul_sum]; refine sum_congr rfl fun v _ => ?_
            split_ifs <;> simp]
        rw [← this, mul_sum]
        refine sum_congr rfl fun u _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun v _ => ?_
        split_ifs <;> simp
      simp only [sum_add_distrib, h3, h4]; ring
    rw [this]
    refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
    by_cases h : G.Adj u v
    · simp only [h, if_true]
      nlinarith [hcap u v h]
    · simp [h]
  have h5 : r * ∑ u, ∑ v, g u v ≤ G.edgeFinset.card := by linarith
  calc r * ((Fintype.card J : ℝ) / 2) * d
      ≤ r * (((univ.filter fun j => FarApart G d (s j) (t j)).card : ℝ) * d) := by
        have := mul_le_mul_of_nonneg_right hfar hd
        nlinarith
    _ ≤ r * ∑ j, F j := by nlinarith
    _ = r * ∑ u, ∑ v, g u v := by rw [hsumF]
    _ ≤ G.edgeFinset.card := h5

end Flow
end U10C4
