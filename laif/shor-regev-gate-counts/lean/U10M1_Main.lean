import Mathlib
import U10M1_Cut

/-!
# The logarithmic gap for networks with a one-bit code

`FlowCutGap` is the classical statement that in an undirected graph with unit capacities and
unit demands, if every vertex set `S` is crossed by at least as many edges as it separates pairs,
then the rate `1 / (C log₂ k)` is feasible for the maximum concurrent flow with `k` commodities.
Together with the cut bound for one-bit codes this gives a flow of rate at least `1 / (C log₂ k)`
in every network that has a one-bit code.
-/

set_option linter.unusedSectionVars false

namespace U10M1

open Finset

/-- The gap between the maximum concurrent flow and the sparsest cut in undirected graphs with
unit capacities and unit demands is `O(log k)` for `k` commodities: if every vertex set is crossed
by at least as many edges as the number of pairs it separates, the rate `1 / (C log₂ k)` is
feasible.  Commodity `j` is routed from `s j` to `t j`. -/
def FlowCutGap : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (V J : Type) [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s t : J → V), (∀ j, s j ≠ t j) → 2 ≤ Fintype.card J →
    (∀ S : Finset V, sepPairs G s t S ≤ edgeCut G S) →
    U10C4.Flow.Feasible G s t (1 / (C * Real.logb 2 (Fintype.card J)))

section
variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Feasible rates are at most the number of vertices. -/
lemma feasible_le_card (s t : J → V) (j0 : J) {r : ℝ} (h : U10C4.Flow.Feasible G s t r) :
    r ≤ Fintype.card V := by
  obtain ⟨hr, f, hf⟩ := h
  have hV : 0 < (Fintype.card V : ℝ) := by
    have : Nonempty V := ⟨s j0⟩
    exact_mod_cast Fintype.card_pos
  have hsum : 1 ≤ ∑ w, f j0 (s j0) w := by
    have := hf.src j0
    have h0 : 0 ≤ ∑ w, f j0 w (s j0) := sum_nonneg fun w _ => hf.nonneg j0 w _
    linarith
  have hex : ∃ w ∈ (univ : Finset V), (1 / (Fintype.card V : ℝ)) ≤ f j0 (s j0) w := by
    refine Finset.exists_le_of_sum_le ⟨s j0, mem_univ _⟩ ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    calc (Fintype.card V : ℝ) * (1 / (Fintype.card V : ℝ)) = 1 := by field_simp
      _ ≤ _ := hsum
  obtain ⟨w, -, hw⟩ := hex
  have hpos : 0 < f j0 (s j0) w := lt_of_lt_of_le (by positivity) hw
  have hadj := hf.supp j0 _ _ hpos.ne'
  have hcap := hf.cap _ _ hadj
  have hle : f j0 (s j0) w ≤ ∑ j, (f j (s j0) w + f j w (s j0)) := by
    have := single_le_sum (f := fun j => f j (s j0) w + f j w (s j0))
      (fun j _ => add_nonneg (hf.nonneg j _ _) (hf.nonneg j _ _)) (mem_univ j0)
    have := hf.nonneg j0 w (s j0)
    linarith
  have h1 : r * (1 / (Fintype.card V : ℝ)) ≤ 1 := by
    calc r * (1 / (Fintype.card V : ℝ)) ≤ r * f j0 (s j0) w := by gcongr
      _ ≤ r * ∑ j, (f j (s j0) w + f j w (s j0)) := by gcongr
      _ ≤ 1 := hcap
  rw [mul_one_div, div_le_one hV] at h1
  exact h1

/-- A feasible rate is at most the flow rate. -/
lemma feasible_le_flowRate (s t : J → V) (j0 : J) {r : ℝ} (h : U10C4.Flow.Feasible G s t r) :
    r ≤ U10C4.Flow.flowRate G s t := by
  refine le_csSup ⟨Fintype.card V, ?_⟩ (Or.inr h)
  rintro x (rfl | hx)
  · exact Nat.cast_nonneg _
  · exact feasible_le_card G s t j0 hx

end

/-- A network with a one-bit code, distinct sources and `s j ≠ t j` for every commodity has flow rate at least `1 / (C log₂ k)`
for a constant `C` independent of the network, provided the gap statement holds. -/
theorem gap_log (hgap : FlowCutGap) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V J : Type) [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
      (G : SimpleGraph V) [DecidableRel G.Adj] (s t : J → V) (c : U10C4.BitCode G s t),
      (∀ j, s j ≠ t j) → Function.Injective s → 2 ≤ Fintype.card J →
      1 / (C * Real.logb 2 (Fintype.card J)) ≤ U10C4.Flow.flowRate G s t := by
  obtain ⟨C, hC, h⟩ := hgap
  refine ⟨C, hC, fun V J _ _ _ _ G _ s t c hst hs hk => ?_⟩
  have hfe := h V J G s t hst hk (fun S => bitCode_cut c hs S)
  have : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨j0⟩ := this
  exact feasible_le_flowRate G s t j0 hfe

end U10M1
