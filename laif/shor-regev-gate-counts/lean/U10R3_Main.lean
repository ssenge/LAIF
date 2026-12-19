import Mathlib
import U10R0_Iface
import U10R3_Content

/-!
# Circuits for multiplication from the oblivious multiplier

From the oblivious machine multiplier `Mult567` and the unrolling statement `I_Unroll` we obtain, for
every `ε > 0`, circuits of fan-in and fan-out at most 2 for `n`-bit multiplication of size at most
`K n (log n)^(1/2+ε)` for all large `n`.  The hypothesis `Mult567` is not instantiated here.
-/

namespace U10R3
open U10T1 U10R

/-- For `n ≥ 3`: `(1 + log₂ n)^a ≤ 3^a (log n)^a`. -/
lemma pow_bound {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : 3 ≤ n) :
    (1 + Real.logb 2 n) ^ a ≤ 3 ^ a * Real.log n ^ a := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hl1 : 1 ≤ Real.log n := by
    have := Real.exp_one_lt_d9
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith
  have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlb : Real.logb 2 n ≤ 2 * Real.log n := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    nlinarith [Real.log_nonneg (show (1:ℝ) ≤ n by linarith)]
  rw [← Real.mul_rpow (by norm_num) (by linarith)]
  exact Real.rpow_le_rpow (by
    have := Real.logb_nonneg (show (1:ℝ) < 2 by norm_num) (show (1:ℝ) ≤ n by linarith)
    linarith) (by linarith) ha

/-- Theorem 1 as circuits from the oblivious multiplier. -/
theorem t1circ_of_mult567 (hU : I_Unroll) (h : Mult567) : T1Circ := by
  intro ε hε
  obtain ⟨d, Q, Γ, _, _, _, _, T, C, N, -, hT⟩ := h ε hε
  set a : ℝ := 1 / 2 + ε with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  set U : ℝ := (unrollConst (Fintype.card Q) (Fintype.card Γ) d : ℝ) with hUdef
  have hU0 : 0 ≤ U := by positivity
  refine ⟨U * (max C 0 * 3 ^ a + 2), max N 3, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨τ, hτ, hob, hcomp⟩ := hT n hnN
  obtain ⟨Cn, hwf, hfo, hlen, hsz, hev⟩ := hU T n τ hob
  refine ⟨Cn, hwf, hfo, ⟨hlen, ?_⟩, ?_⟩
  · intro x
    rw [hev x]
    exact List.map_congr_left (fun k hk => hcomp x k (by simpa using hk))
  · have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hl1 : 1 ≤ Real.log n := by
      have := Real.exp_one_lt_d9
      rw [Real.le_log_iff_exp_le (by linarith)]; linarith
    have hLa : 1 ≤ Real.log n ^ a := Real.one_le_rpow hl1 ha0.le
    have hLa0 : 0 ≤ Real.log n ^ a := by linarith
    have hpb := pow_bound ha0.le hn3
    have hτ' : (τ : ℝ) ≤ max C 0 * 3 ^ a * (n * Real.log n ^ a) := by
      calc (τ : ℝ) ≤ C * (n * (1 + Real.logb 2 n) ^ a) := hτ
        _ ≤ max C 0 * (n * (1 + Real.logb 2 n) ^ a) := by
          apply mul_le_mul_of_nonneg_right (le_max_left _ _)
          have := Real.logb_nonneg (show (1:ℝ) < 2 by norm_num) (show (1:ℝ) ≤ n by linarith)
          positivity
        _ ≤ max C 0 * (n * (3 ^ a * Real.log n ^ a)) := by
          apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
          exact mul_le_mul_of_nonneg_left hpb (by linarith)
        _ = _ := by ring
    have hsz' : (Cn.size : ℝ) ≤ U * ((τ : ℝ) + n + 1) := by
      have := (Nat.cast_le (α := ℝ)).2 hsz
      push_cast at this ⊢
      exact this
    have hn1 : (n : ℝ) + 1 ≤ 2 * (n * Real.log n ^ a) := by
      have : (n : ℝ) ≤ n * Real.log n ^ a := by nlinarith
      linarith
    calc (Cn.size : ℝ) ≤ U * ((τ : ℝ) + n + 1) := hsz'
      _ ≤ U * (max C 0 * 3 ^ a * (n * Real.log n ^ a) + 2 * (n * Real.log n ^ a)) := by
        apply mul_le_mul_of_nonneg_left _ hU0
        linarith
      _ = U * (max C 0 * 3 ^ a + 2) * n * Real.log n ^ (1 / 2 + ε) := by rw [← ha]; ring

end U10R3
