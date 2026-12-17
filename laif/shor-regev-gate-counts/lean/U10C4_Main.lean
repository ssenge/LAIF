import Mathlib
import U10C4_Net

/-!
# Corollary 4: the coding gap in undirected multiple-unicast networks

The only result taken from another source is `H1`, the circuit statement of Theorem 1 (under
the assumption that the construction of [1, Sections 2 to 6] is correct): the product of two
`n`-bit integers has circuits of size `n (log n)^{1/2+ε}` for every `ε > 0` and large `n`, in
which every node, input nodes included, has fan-in at most two and fan-out at most two.

From `H1` we build, for large `n`, a network with `n` source-sink pairs, unit capacities and
maximum degree at most four, a one-bit network code of rate one, and prove that every
fractional multicommodity flow has rate at most `160 (log n)^{-1/2+δ(n)}`, where `δ(n) → 0`.
-/

set_option linter.unusedSectionVars false

namespace U10C4

open Filter Topology

/-- Hypothesis from Theorem 1 of the README, which assumes that the construction of [1, Sections
2 to 6] is correct: for every `ε > 0` there is `N` such that for `n ≥ N` there is a circuit for the
product of two `n`-bit integers with at most `n (log₂ n)^{1/2+ε}` gates in which every node,
input nodes included, has fan-in and fan-out at most two. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ (GM : Type) (_ : Fintype GM) (_ : DecidableEq GM) (M : Circuit (Fin n ⊕ Fin n) GM)
      (z : Fin (2 * n) → (Fin n ⊕ Fin n) ⊕ GM),
      ComputesMul M z ∧ M.FanLE 2 2 ∧ (M.size : ℝ) ≤ n * (Real.logb 2 n) ^ (1 / 2 + ε)

/-- The `ε`-form of `H1` gives a single error function `δ` with `δ n → 0`. -/
theorem H1_delta (h : H1) : ∃ δ : ℕ → ℝ, (∀ n, 0 ≤ δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
    ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      ∃ (GM : Type) (_ : Fintype GM) (_ : DecidableEq GM) (M : Circuit (Fin n ⊕ Fin n) GM)
        (z : Fin (2 * n) → (Fin n ⊕ Fin n) ⊕ GM),
        ComputesMul M z ∧ M.FanLE 2 2 ∧ (M.size : ℝ) ≤ n * (Real.logb 2 n) ^ (1 / 2 + δ n) := by
  choose N hN using fun k : ℕ => h (1 / ((k : ℝ) + 1)) (by positivity)
  let P : ℕ → ℕ → Prop := fun n k => N k + k ≤ n
  let kk : ℕ → ℕ := fun n => Nat.findGreatest (P n) n
  refine ⟨fun n => 1 / ((kk n : ℝ) + 1), fun n => by positivity, ?_, N 0 + 0, ?_⟩
  · -- the index tends to infinity
    have hk : Tendsto kk atTop atTop := by
      rw [tendsto_atTop]
      intro K
      rw [eventually_atTop]
      refine ⟨max K (N K + K), fun n hn => ?_⟩
      exact Nat.le_findGreatest (le_trans (le_max_left _ _) hn) (le_trans (le_max_right _ _) hn)
    have h1 : Tendsto (fun n : ℕ => 1 / (((kk n : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk
      exact this
    exact h1
  · intro n hn
    have hP : P n (kk n) := Nat.findGreatest_spec (P := P n) (m := 0) (Nat.zero_le n) (by simpa [P] using hn)
    have : N (kk n) ≤ n := le_trans (Nat.le_add_right _ _) hP
    exact hN (kk n) n this

/-- A bound on the flow rate follows from a bound on every feasible rate. -/
theorem flowRate_le {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s t : J → V) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ r, Flow.Feasible G s t r → r ≤ B) : Flow.flowRate G s t ≤ B := by
  unfold Flow.flowRate
  refine Real.sSup_le (fun r hr => ?_) hB
  rcases hr with rfl | hr
  · exact hB
  · exact h r hr

/-- Theorem A: from `H1` there are, for all large `n`, networks with `n` source-sink pairs,
unit capacities, maximum degree at most four, `2n` distinct terminals, a one-bit network code of
rate one, in which every fractional multicommodity flow has rate at most
`160 (log₂ n)^{-1/2+δ(n)}`, with `δ(n) → 0`. -/
theorem theoremA (h : H1) : ∃ δ : ℕ → ℝ, (∀ n, 0 ≤ δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
    ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
        (_ : DecidableRel G.Adj) (s t : Fin n → V),
        G.maxDegree ≤ 4 ∧ Function.Injective (Sum.elim s t) ∧ (∃ c : BitCode G s t, c.Rate1) ∧
        (∀ r, Flow.Feasible G s t r → r ≤ 160 * (Real.logb 2 n) ^ (-1 / 2 + δ n)) ∧
        Flow.flowRate G s t ≤ 160 * (Real.logb 2 n) ^ (-1 / 2 + δ n) := by
  obtain ⟨δ, hδ0, hδ, n0, hn0⟩ := H1_delta h
  refine ⟨δ, hδ0, hδ, max 8 n0, fun n hn => ?_⟩
  have h8 : 8 ≤ n := le_trans (le_max_left _ _) hn
  obtain ⟨GM, _, _, M, z, hM, hfan, hsz⟩ := hn0 n (le_trans (le_max_right _ _) hn)
  obtain ⟨V, _, _, G, _, s, t, size, hsize, hdeg, hinj, hE, hcode, hflow⟩ :=
    Net.network_of_multiplier (by omega) M z hM hfan
  have hL : (1 : ℝ) < Real.logb 2 n := by
    have : Real.logb 2 (8 : ℝ) ≤ Real.logb 2 n :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast h8)
    have h3 : Real.logb 2 (8 : ℝ) = 3 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.logb_pow]; simp
    linarith
  have hLpos : 0 < Real.logb 2 n := by linarith
  have he0 : 0 ≤ 1 / 2 + δ n := by have := hδ0 n; linarith
  have hLe1 : 1 ≤ Real.logb 2 n ^ (1 / 2 + δ n) := Real.one_le_rpow hL.le he0
  have hn0' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsize' : (size : ℝ) ≤ 9 * n * Real.logb 2 n ^ (1 / 2 + δ n) := by
    have h1 : (size : ℝ) ≤ M.size + 8 * n := by exact_mod_cast hsize
    nlinarith
  have key : ∀ r, Flow.Feasible G s t r → r ≤ 160 * Real.logb 2 n ^ (-1 / 2 + δ n) := by
    intro r hr
    have h1 := hflow r hr
    have hB : Real.logb 2 n ^ (-1 / 2 + δ n) = Real.logb 2 n ^ (1 / 2 + δ n) / Real.logb 2 n := by
      rw [← Real.rpow_sub_one hLpos.ne']; congr 1; ring
    rw [hB]
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have : 160 * (Real.logb 2 n ^ (1 / 2 + δ n) / Real.logb 2 n) * (n * Real.logb 2 n) =
        160 * n * Real.logb 2 n ^ (1 / 2 + δ n) := by field_simp
    rw [this]
    nlinarith
  refine ⟨V, inferInstance, inferInstance, G, inferInstance, s, t, hdeg, hinj, hcode, key, ?_⟩
  exact flowRate_le G s t _ (by positivity) key

lemma tendsto_log_const_div :
    Tendsto (fun n : ℕ => Real.log 160 / Real.log (Real.logb 2 n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ)) atTop atTop := by
    have := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
      (Real.log_pos (by norm_num : (1 : ℝ) < 2))
    simpa [Function.comp, Real.logb] using this
  have h2 : Tendsto (fun n : ℕ => Real.log (Real.logb 2 (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp h1
  exact Tendsto.div_atTop tendsto_const_nhds h2

/-- Corollary 4 in the form of the README: from `H1` there are undirected multiple-unicast
networks with `n` source-sink pairs, unit capacities and maximum degree at most four, with a
network code of rate one, in which every fractional multicommodity flow has rate at most
`(log₂ n)^{-1/2+δ'(n)}` with `δ'(n) → 0`. -/
theorem corollary4 (h : H1) : ∃ δ' : ℕ → ℝ, Tendsto δ' atTop (𝓝 0) ∧
    ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
        (_ : DecidableRel G.Adj) (s t : Fin n → V),
        G.maxDegree ≤ 4 ∧ Function.Injective (Sum.elim s t) ∧ (∃ c : BitCode G s t, c.Rate1) ∧
        (∀ r, Flow.Feasible G s t r → r ≤ Real.logb 2 n ^ (-1 / 2 + δ' n)) ∧
        Flow.flowRate G s t ≤ Real.logb 2 n ^ (-1 / 2 + δ' n) := by
  obtain ⟨δ, hδ0, hδ, n0, hn0⟩ := theoremA h
  refine ⟨fun n => δ n + Real.log 160 / Real.log (Real.logb 2 n), ?_, max 8 n0, fun n hn => ?_⟩
  · simpa using hδ.add tendsto_log_const_div
  · have h8 : 8 ≤ n := le_trans (le_max_left _ _) hn
    obtain ⟨V, _, _, G, _, s, t, hdeg, hinj, hcode, hflow, hrate⟩ := hn0 n (le_trans (le_max_right _ _) hn)
    have hL : (1 : ℝ) < Real.logb 2 n := by
      have : Real.logb 2 (8 : ℝ) ≤ Real.logb 2 n :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast h8)
      have h3 : Real.logb 2 (8 : ℝ) = 3 := by
        rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.logb_pow]; simp
      linarith
    have hLpos : 0 < Real.logb 2 n := by linarith
    have hlogL : 0 < Real.log (Real.logb 2 n) := Real.log_pos hL
    have e160 : Real.logb 2 n ^ (Real.log 160 / Real.log (Real.logb 2 n)) = 160 := by
      rw [Real.rpow_def_of_pos hLpos]
      rw [show Real.log (Real.logb 2 n) * (Real.log 160 / Real.log (Real.logb 2 n)) = Real.log 160 by
        field_simp]
      exact Real.exp_log (by norm_num)
    have eq : Real.logb 2 n ^ (-1 / 2 + (δ n + Real.log 160 / Real.log (Real.logb 2 n))) =
        160 * Real.logb 2 n ^ (-1 / 2 + δ n) := by
      rw [← add_assoc, Real.rpow_add hLpos, e160, mul_comm]
    refine ⟨V, inferInstance, inferInstance, G, inferInstance, s, t, hdeg, hinj, hcode, ?_, ?_⟩
    · intro r hr; rw [eq]; exact hflow r hr
    · rw [eq]; exact hrate

end U10C4
