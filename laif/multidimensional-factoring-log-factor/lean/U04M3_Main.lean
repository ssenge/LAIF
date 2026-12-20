import Mathlib
import U04T1_Cost
import U04M3_Product

/-!
# Gate and qubit counts with the squared-logarithm product circuit

The product circuit has size `O(n (log n)^3)` at the parameters of the construction, so the
sampling circuit has `O(n^{3/2} (log n)^3)` gates and `O(n (log n)^3)` qubits.
-/

namespace U04M3

open U04T1 U04T1.Circ

/-- With `L = log₂ n`: the product circuit size bound is `O(n L^3)`. -/
theorem Params.size_arith_PF {n k d D0 l : ℕ} (h : Params n k d D0 l) (c : ℝ) (hc : 0 ≤ c) :
    c * (31 * d * 2 ^ l : ℕ) * (l + 1) * (Real.logb 2 (31 * d * 2 ^ l : ℕ)) ^ 2 ≤
      122 * c * n * (Real.logb 2 n) ^ 3 := by
  obtain ⟨b1, b2, b3, b4⟩ := h.x_bounds
  have hn : (115600 : ℝ) ≤ n := by exact_mod_cast h.hn
  push_cast
  set L := Real.logb 2 (n : ℝ)
  set x : ℝ := 31 * d * 2 ^ l
  have hx0 : 0 < x := by linarith
  have hlog : Real.logb 2 x ≤ 1.4 * L := by
    have : Real.logb 2 x ≤ Real.logb 2 (62 * n) :=
      Real.logb_le_logb_of_le (by norm_num) hx0 b2.le
    rw [Real.logb_mul (by norm_num : (62 : ℝ) ≠ 0) (ne_of_gt (by linarith : (0 : ℝ) < n))] at this
    have h62 : Real.logb 2 (62 : ℝ) ≤ 6 := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]; norm_num
    linarith
  have hlpos : 0 ≤ (l : ℝ) + 1 := by positivity
  have hLpos : 0 ≤ L := by linarith
  have hlx : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) (by linarith)
  have hsq : Real.logb 2 x ^ 2 ≤ (1.4 * L) ^ 2 := pow_le_pow_left₀ hlx hlog 2
  have e1 : x * ((l : ℝ) + 1) * Real.logb 2 x ^ 2 ≤ (62 * n) * L * (1.4 * L) ^ 2 := by
    calc x * ((l : ℝ) + 1) * Real.logb 2 x ^ 2 ≤ (62 * n) * L * Real.logb 2 x ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          exact mul_le_mul b2.le b3 hlpos (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)
  have := mul_le_mul_of_nonneg_left e1 hc
  nlinarith [mul_nonneg hc (mul_nonneg (by linarith : (0:ℝ) ≤ n) (pow_nonneg hLpos 3))]

/-- Gate and qubit counts of the sampling circuit for the parameters of the construction, with the
product circuit of size `O(n (log n)^3)`. -/
theorem sampler_cost_PF (hMul : MulCircuitPF) (hMod : ModCircuitPF)
    (Sampler : (n k : ℕ) → {i o : ℕ} → Circ i o → ℕ → ℕ → Prop)
    (hS : SamplerCostCited Sampler) :
    ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ ∀ (n k d D0 l : ℕ), Params n k d D0 l →
      ∀ (N : ℕ) (a : ℕ → ℕ), 0 < N → N ≤ 2 ^ n → (∀ j, a j < 2 ^ (31 * d)) →
      ∃ P : Circ (2 ^ l) (31 * d * 2 ^ l),
        (∀ t : Fin (2 ^ l) → Bool,
          bitsToNat (P.eval t) = (∏ j : Fin (2 ^ l), (if t j then a j else 1)) % N) ∧
        ∃ g q : ℕ, Sampler n k P g q ∧
          (g : ℝ) ≤ c₁ * (n * Real.sqrt n) * (Real.logb 2 n) ^ 3 ∧
          (q : ℝ) ≤ c₂ * n * (Real.logb 2 n) ^ 3 := by
  obtain ⟨cP, hcP, hP⟩ := product_circuit_PF hMul hMod
  obtain ⟨A, hA, hSA⟩ := hS
  set K : ℝ := 122 * cP + 64 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨A * (2 + K), 2 * A + 2 * K, by positivity, by positivity,
    fun n k d D0 l hp N a hN0 hN2 ha => ?_⟩
  obtain ⟨b1, b2, b3, b4⟩ := hp.x_bounds
  obtain ⟨hs1, hs2⟩ := hp.sqrt_bounds
  have hn : (115600 : ℝ) ≤ n := by exact_mod_cast hp.hn
  have hd31 : 2 ≤ 31 * d := by
    have : (2 : ℝ) ≤ d := by
      have : (340 : ℝ) ≤ Real.sqrt n := by
        rw [show (340 : ℝ) = Real.sqrt (340 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by nlinarith)
      linarith
    have : 2 ≤ d := by exact_mod_cast this
    omega
  have hNx : N < 2 ^ (31 * d * 2 ^ l) := by
    have hnx : n < 31 * d * 2 ^ l := by exact_mod_cast b1
    calc N ≤ 2 ^ n := hN2
      _ < 2 ^ (31 * d * 2 ^ l) := Nat.pow_lt_pow_right (by norm_num) hnx
  obtain ⟨P, hPs, hPv⟩ := hP (31 * d) l N a hd31 ha hN0 hNx
  have hsz := Params.size_arith_PF hp cP hcP
  have hn4 : 4 ≤ n := by have := hp.hn; omega
  obtain ⟨g, q, hg, hgb, hqb⟩ := hSA n k P hn4 hp.hk.2
  set L := Real.logb 2 (n : ℝ) with hL
  have hL1 : 1 ≤ L := by linarith
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
  have hL3 : 1 ≤ L ^ 3 := one_le_pow₀ hL1
  have hLL : L ≤ L ^ 3 := by nlinarith
  have hWle : (P.size : ℝ) + 2 ^ l + 31 * d * 2 ^ l ≤ K * n * L ^ 3 := by
    have hdl : ((2 : ℝ) ^ l) < 2 * Real.sqrt n := by
      have := hp.hl.2
      have : (2 : ℝ) ^ l < 2 * d := by exact_mod_cast this
      linarith
    have hP' : (P.size : ℝ) ≤ 122 * cP * n * L ^ 3 := by
      refine le_trans hPs (le_trans (le_of_eq ?_) hsz)
      push_cast; ring_nf
    have hsq : Real.sqrt n ≤ n := by
      have h2 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by linarith)
      nlinarith [Real.sqrt_nonneg n]
    have : (2 : ℝ) ^ l + 31 * d * 2 ^ l ≤ 64 * n := by nlinarith
    have h64 : (n : ℝ) ≤ n * L ^ 3 := by
      have := mul_le_mul_of_nonneg_left hL3 (by linarith : (0:ℝ) ≤ n)
      linarith
    have hKe : K * n * L ^ 3 = 122 * cP * n * L ^ 3 + 64 * (n * L ^ 3) := by rw [hK]; ring
    rw [hKe]
    linarith
  push_cast at hgb hqb
  refine ⟨P, hPv, g, q, hg, ?_, ?_⟩
  · have hs0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
    have hnn : 0 ≤ (n : ℝ) * Real.sqrt n := by positivity
    have h0 : (g : ℝ) ≤ A * (n * Real.sqrt n + Real.sqrt n * (n * L + K * n * L ^ 3)) := by
      refine hgb.trans (mul_le_mul_of_nonneg_left ?_ hA)
      have := mul_le_mul_of_nonneg_left hWle hs0
      nlinarith
    have : n * Real.sqrt n + Real.sqrt n * (n * L + K * n * L ^ 3) =
        (n * Real.sqrt n) * (1 + L + K * L ^ 3) := by ring
    rw [this] at h0
    have h3 : 1 + L + K * L ^ 3 ≤ (2 + K) * L ^ 3 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 hnn
    have h5 := mul_le_mul_of_nonneg_left h4 hA
    calc (g : ℝ) ≤ _ := h0
      _ ≤ _ := by nlinarith
  · have hn0 : (0 : ℝ) ≤ n := by linarith
    push_cast at hqb
    have h0 : (q : ℝ) ≤ A * (n * L + n) + 2 * (K * n * L ^ 3) := by
      have := mul_le_mul_of_nonneg_left hWle (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    have h1 : n * L + n ≤ 2 * (n * L ^ 3) := by
      have a1 := mul_le_mul_of_nonneg_left hLL hn0
      have a2 := mul_le_mul_of_nonneg_left hL3 hn0
      rw [mul_one] at a2
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hA
    calc (q : ℝ) ≤ A * (2 * (n * L ^ 3)) + 2 * (K * n * L ^ 3) := by linarith
      _ = _ := by ring

/-- An explicit circuit on two input bits for the constants `a = (2, 3)`, `w = 2`: the output
bits are `¬t₀ ∧ ¬t₁` and `t₀ ∧ ¬t₁` in the two low positions, and `0` above. It computes
`(if t₀ then 2 else 1) (if t₁ then 3 else 1) mod 3`. -/
def smallCirc : Circ (2 ^ 1) (2 * 2 ^ 1) :=
  (((Circ.wire (fun j : Fin ((2 + 2) + (2 + 2)) => (⟨(j : ℕ) % 2, by omega⟩ : Fin 2))).comp
    (Circ.par
      (Circ.par (Circ.gate2 (fun x y => !x && !y)) (Circ.gate2 (fun x y => x && !y)))
      (Circ.par (Circ.gate2 (fun _ _ => false)) (Circ.gate2 (fun _ _ => false))))).cast
    (by norm_num) (by norm_num))

/-- The constants of the small instance. -/
def smallA : ℕ → ℕ := fun j => if j = 0 then 2 else 3

/-- Non-vacuity: the small circuit computes the product modulo `3`; the side conditions of the
main theorem hold for these parameters. -/
theorem product_circuit_PF_content :
    (∀ j, smallA j < 2 ^ 2) ∧ 0 < 3 ∧ 3 < 2 ^ (2 * 2 ^ 1) ∧
    ∀ t : Fin (2 ^ 1) → Bool,
      bitsToNat (smallCirc.eval t) = (∏ j : Fin (2 ^ 1), (if t j then smallA j else 1)) % 3 := by
  refine ⟨?_, by norm_num, by norm_num, ?_⟩
  · intro j; unfold smallA; split_ifs <;> norm_num
  · decide

/-- Failing case: the same circuit does not compute the product modulo `5`. -/
theorem product_circuit_PF_fails_wrong_modulus :
    ¬ ∀ t : Fin (2 ^ 1) → Bool,
      bitsToNat (smallCirc.eval t) = (∏ j : Fin (2 ^ 1), (if t j then smallA j else 1)) % 5 := by
  decide

end U04M3
