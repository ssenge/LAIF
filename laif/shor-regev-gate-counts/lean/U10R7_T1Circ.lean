import U10R0_Iface

/-!
# Multiplication circuits of size `K n (log n)^(1/2 + ε)` from unrolling and `Mult567`

Applying the unrolling theorem `I_Unroll` to the oblivious multitape multiplier of `Mult567`
gives Boolean multiplication circuits of fan-in and fan-out at most 2 and size
`K n (log n)^(1/2 + ε)` for every `ε > 0` and all sufficiently large `n`.
-/

namespace U10R7

open U10T1 U10R

/-- Theorem 1 in the gate-list circuit model from unrolling and `Mult567`. -/
theorem t1circ_of_mult567 (hU : I_Unroll) (hM : Mult567) : T1Circ := by
  intro ε hε
  obtain ⟨d, Q, Γ, _, _, _, _, T, C, N, _, hRun⟩ := hM ε hε
  let U : ℝ := (unrollConst (Fintype.card Q) (Fintype.card Γ) d : ℝ)
  let C' : ℝ := max C 0
  refine ⟨U * (C' * (3 : ℝ) ^ (1 / 2 + ε) + 2), max N 3, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨τ, hτ, hObl, hComp⟩ := hRun n hnN
  obtain ⟨Circ, hWF, hFO, hOut, hSz, hEv⟩ := hU T n τ hObl
  refine ⟨Circ, hWF, hFO, ⟨hOut, fun x => ?_⟩, ?_⟩
  · rw [hEv x]
    apply List.map_congr_left
    intro k hk
    exact hComp x k (List.mem_range.mp hk)
  · have hn3r : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hn0 : (0 : ℝ) ≤ n := by linarith
    have hlog1 : 1 ≤ Real.log n := ShorC.one_le_log_of_three hn3r
    have hlog0 : 0 ≤ Real.log n := by linarith
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog2pos : 0 < Real.log 2 := by linarith
    have hlogb_nonneg : 0 ≤ Real.logb 2 n := div_nonneg hlog0 hlog2pos.le
    have hlogb_le : Real.logb 2 n ≤ 2 * Real.log n := by
      rw [Real.logb, div_le_iff₀ hlog2pos]
      nlinarith
    have h1logb : 1 + Real.logb 2 n ≤ 3 * Real.log n := by linarith
    have hexp_pos : (0 : ℝ) ≤ 1 / 2 + ε := by linarith
    have hrpow_le : (1 + Real.logb 2 n) ^ (1 / 2 + ε) ≤
        (3 : ℝ) ^ (1 / 2 + ε) * Real.log n ^ (1 / 2 + ε) := by
      rw [← Real.mul_rpow (by norm_num) hlog0]
      exact Real.rpow_le_rpow (by linarith) h1logb hexp_pos
    have h1rpow : 1 ≤ Real.log n ^ (1 / 2 + ε) := Real.one_le_rpow hlog1 hexp_pos
    have hC'0 : 0 ≤ C' := le_max_right _ _
    have hCC' : C ≤ C' := le_max_left _ _
    have hbase_nonneg : 0 ≤ (n : ℝ) * (1 + Real.logb 2 n) ^ (1 / 2 + ε) :=
      mul_nonneg hn0 (Real.rpow_nonneg (by linarith) _)
    have hτ' : (τ : ℝ) ≤ C' * ((n : ℝ) * ((3 : ℝ) ^ (1 / 2 + ε) * Real.log n ^ (1 / 2 + ε))) := by
      calc (τ : ℝ) ≤ C * ((n : ℝ) * (1 + Real.logb 2 n) ^ (1 / 2 + ε)) := hτ
        _ ≤ C' * ((n : ℝ) * (1 + Real.logb 2 n) ^ (1 / 2 + ε)) :=
            mul_le_mul_of_nonneg_right hCC' hbase_nonneg
        _ ≤ C' * ((n : ℝ) * ((3 : ℝ) ^ (1 / 2 + ε) * Real.log n ^ (1 / 2 + ε))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_le hn0) hC'0
    have hn1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) * Real.log n ^ (1 / 2 + ε) := by
      have : (n : ℝ) + 1 ≤ 2 * n := by linarith
      nlinarith
    have hSzR : (Circ.size : ℝ) ≤ U * ((τ : ℝ) + n + 1) := by
      have : (Circ.size : ℝ) ≤ ((unrollConst (Fintype.card Q) (Fintype.card Γ) d * (τ + n + 1) : ℕ) : ℝ) := by
        exact_mod_cast hSz
      simpa [U, Nat.cast_mul, Nat.cast_add, Nat.cast_one, add_assoc] using this
    have hU0 : 0 ≤ U := Nat.cast_nonneg _
    have hsum : (τ : ℝ) + n + 1 ≤ (C' * (3 : ℝ) ^ (1 / 2 + ε) + 2) * n * Real.log n ^ (1 / 2 + ε) := by
      have hτ'' : (τ : ℝ) ≤ C' * (3 : ℝ) ^ (1 / 2 + ε) * n * Real.log n ^ (1 / 2 + ε) := by
        calc (τ : ℝ) ≤ C' * ((n : ℝ) * ((3 : ℝ) ^ (1 / 2 + ε) * Real.log n ^ (1 / 2 + ε))) := hτ'
          _ = C' * (3 : ℝ) ^ (1 / 2 + ε) * n * Real.log n ^ (1 / 2 + ε) := by ring
      have heq : (C' * (3 : ℝ) ^ (1 / 2 + ε) + 2) * n * Real.log n ^ (1 / 2 + ε) =
          C' * (3 : ℝ) ^ (1 / 2 + ε) * n * Real.log n ^ (1 / 2 + ε) +
          2 * n * Real.log n ^ (1 / 2 + ε) := by ring
      linarith
    calc (Circ.size : ℝ) ≤ U * ((τ : ℝ) + n + 1) := hSzR
      _ ≤ U * ((C' * (3 : ℝ) ^ (1 / 2 + ε) + 2) * n * Real.log n ^ (1 / 2 + ε)) :=
          mul_le_mul_of_nonneg_left hsum hU0
      _ = U * (C' * (3 : ℝ) ^ (1 / 2 + ε) + 2) * n * Real.log n ^ (1 / 2 + ε) := by ring

end U10R7
