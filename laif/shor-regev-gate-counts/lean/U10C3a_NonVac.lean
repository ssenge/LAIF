import U10C3a_Main
import ShorC

/-!
# Non-vacuity: a concrete instance of the circuit statement

For `N = 3`, `a = 2`, `n = 2`, `m = 4` (`9 ≤ 16 < 18`) the controlled multiplications are explicit
circuits (a controlled swap of the two qubits of `y`, and identities), the hypotheses of the exactness
theorem hold, and the circuit prepares the state of the algorithm.
-/

open Complex Finset

namespace U10C3a

open Classical

/-- Controlled swap of the qubits `4` and `5`, controlled by qubit `0`. -/
def fredkin : List Gate := [Gate.cnot 5 4, Gate.toff 0 4 5, Gate.cnot 5 4]

lemma num_two (w : ℕ → Bool) : num w 4 2 = (if w 4 then 1 else 0) + 2 * (if w 5 then 1 else 0) := by
  simp [num, Finset.sum_range_succ]

lemma fredkin_spec : MultSpec 3 2 2 4 0 0 fredkin := by
  intro w _ hw
  rw [num_two] at hw
  have hnot : ¬ (w 4 = true ∧ w 5 = true) := by
    rintro ⟨h1, h2⟩; simp [h1, h2] at hw
  funext k
  simp only [fredkin, fwd, List.foldl_cons, List.foldl_nil, Gate.cls, num_two]
  by_cases h4 : k = 4
  · subst h4
    cases hc : w 0 <;> cases ha : w 4 <;> cases hb : w 5 <;> simp_all [setNum, Function.update_apply] <;> decide
  · by_cases h5 : k = 5
    · subst h5
      cases hc : w 0 <;> cases ha : w 4 <;> cases hb : w 5 <;> simp_all [setNum, Function.update_apply] <;> decide
    · rw [setNum_of_not_mem _ (by omega)]
      simp [Function.update_apply, h4, h5]


lemma idMult_spec (b i : ℕ) (hb : b % 3 = 1) : MultSpec 3 b 2 4 i 0 [] := by
  intro w _ hw
  have h1 : (b ^ (if w i then 1 else 0) * num w 4 2) % 3 = num w 4 2 := by
    rw [Nat.mul_mod, Nat.pow_mod, hb]
    simp only [one_pow, Nat.one_mod, one_mul, Nat.mod_mod]
    exact Nat.mod_eq_of_lt hw
  rw [h1, setNum_num]; rfl

/-- The controlled multiplications for `N = 3`, `a = 2`: by `2` for `i = 0`, by `1` otherwise. -/
def lsEx : ℕ → List Gate := fun i => if i = 0 then fredkin else []

/-- A concrete instance of the exactness theorem: all hypotheses hold, and the circuit prepares the
state of the algorithm. -/
theorem order_state_instance :
    run (orderCircuit lsEx 4) (delta (fun _ => false)) = idealState 3 2 2 4 := by
  refine order_state 3 2 2 4 (fun _ => 0) (by norm_num) (by norm_num) (by norm_num) lsEx ?_ ?_
  · intro i _ g hg
    unfold lsEx at hg
    split_ifs at hg
    · simp [fredkin] at hg; rcases hg with rfl | rfl | rfl <;> trivial
    · simp at hg
  · intro i hi
    unfold lsEx
    interval_cases i
    · simpa using fredkin_spec
    all_goals exact idMult_spec _ _ (by norm_num)

/-- Without a bound on the cost of the multiplication blocks the gate count fails: if every block
had `n^3` gates, the count would exceed `C n^2 (log n)^(1/2+ε)` for infinitely many `n`. -/
lemma mult_cost_needed (ε : ℝ) (hε : 0 < ε) (C N₀ : ℝ) :
    ∃ n : ℕ, N₀ ≤ n ∧ 3 ≤ n ∧ C * (n : ℝ) ^ 2 * Real.log n ^ ((1 : ℝ) / 2 + ε) < (n : ℝ) ^ 3 := by
  obtain ⟨N, hN⟩ := ShorC.polylog_le ((1 : ℝ) / 2 + ε) (1 / 2) (by norm_num)
  set M : ℝ := max (max N N₀) (max 3 (C ^ 2 + 1)) with hM
  refine ⟨⌈M⌉₊, ?_, ?_, ?_⟩
  · exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (Nat.le_ceil M)
  · have : (3 : ℝ) ≤ ⌈M⌉₊ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (Nat.le_ceil M)
    exact_mod_cast this
  · set n : ℕ := ⌈M⌉₊ with hn
    have hnM : M ≤ n := Nat.le_ceil M
    have hn3 : (3 : ℝ) ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnM
    have hnN : N ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnM
    have hnC : C ^ 2 + 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hnM
    have hL := hN n hnN
    have hlog := one_le_log_nat (n := n) (by exact_mod_cast hn3)
    have hL0 : 0 ≤ Real.log n ^ ((1 : ℝ) / 2 + ε) := Real.rpow_nonneg (by linarith) _
    have hn0 : (0 : ℝ) < n := by linarith
    have hs : (n : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt n := (Real.sqrt_eq_rpow _).symm
    rw [hs] at hL
    have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
    have hCs : |C| < Real.sqrt n := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg C) (by linarith)
    have hsp : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
    calc C * (n : ℝ) ^ 2 * Real.log n ^ ((1 : ℝ) / 2 + ε)
        ≤ |C| * (n : ℝ) ^ 2 * Real.log n ^ ((1 : ℝ) / 2 + ε) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)) hL0
      _ ≤ |C| * (n : ℝ) ^ 2 * Real.sqrt n :=
          mul_le_mul_of_nonneg_left hL (by positivity)
      _ < Real.sqrt n * (n : ℝ) ^ 2 * Real.sqrt n :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hCs (by positivity)) hsp
      _ = (n : ℝ) ^ 3 := by nlinarith [hsq]

lemma multList_length_ge (ls : ℕ → List Gate) (m : ℕ) (hm : 1 ≤ m) :
    (ls 0).length ≤ (multList ls m).length := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp [multList, List.range_succ_eq_map]

/-- The gate count of the circuit needs the bound on the multiplication blocks: with blocks of
`n^3` gates, the circuit has more than `C n^2 (log n)^(1/2+ε)` gates for suitable `n ≥ N₀`. -/
theorem count_fails_without_bound (ε : ℝ) (hε : 0 < ε) (C N₀ : ℝ) (ls : ℕ → ℕ → List Gate)
    (h : ∀ n i, n ^ 3 ≤ (ls n i).length) :
    ∃ n : ℕ, N₀ ≤ n ∧ 3 ≤ n ∧ ∀ m : ℕ, 1 ≤ m →
      C * (n : ℝ) ^ 2 * Real.log n ^ ((1 : ℝ) / 2 + ε) < ((orderCircuit (ls n) m).length : ℝ) := by
  obtain ⟨n, h1, h2, h3⟩ := mult_cost_needed ε hε C N₀
  refine ⟨n, h1, h2, fun m hm => lt_of_lt_of_le h3 ?_⟩
  have := multList_length_ge (ls n) m hm
  have h0 := h n 0
  rw [length_orderCircuit]
  have : n ^ 3 ≤ 1 + m + (multList (ls n) m).length + (wList m).length + 3 * (m / 2) := by omega
  exact_mod_cast this

end U10C3a
