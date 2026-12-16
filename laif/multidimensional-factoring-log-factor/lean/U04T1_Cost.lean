import Mathlib
import U04T1_Params

/-!
# Gates and qubits of the quantum sampling circuit

The quantum circuit consists of the sampling circuit with an inner classical product circuit
`P`. The relation `Sampler n k P g q` says that a quantum circuit for sampling with `k` extra
group elements, for an `n`-bit modulus, built with the classical product circuit `P` inside the
modular exponentiation, has `g` gates and `q` qubits. The cost of such a circuit in terms of the
size of `P` is a cited result.
-/

namespace U04T1

open Circ

/-- Cost of the sampling circuit in terms of the inner classical circuit `P` with `i` inputs and
`o` outputs: the circuit of the modular exponentiation oracle (Eq. (iii), (iv) and Lemmas 5.1 to
5.5, Algorithm 5.2, Corollary 1.2 of the oracle construction of the cited multidimensional
period-finding paper), extended by `k ≤ 2` multiplications by classical constants and followed by
the approximate Fourier transforms, with the conversion of the classical circuit `P` into a
reversible one using at most `W` gates and `2 W` qubits for `W = size P + i + o` wires
(Bennett-type conversion). Both counts are bounded by
`gates ≤ A (n^{3/2} + √n (n log n + W))` and `qubits ≤ A (n log n + n) + 2 W`.
The predicate `Sampler` is the (abstract) statement that a quantum circuit of that kind with
these counts exists. -/
def SamplerCostCited
    (Sampler : (n k : ℕ) → {i o : ℕ} → Circ i o → ℕ → ℕ → Prop) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ (n k : ℕ) {i o : ℕ} (P : Circ i o), 4 ≤ n → k ≤ 2 →
    ∃ g q : ℕ, Sampler n k P g q ∧
      (g : ℝ) ≤ A * (n * Real.sqrt n + Real.sqrt n *
        (n * Real.logb 2 n + ((P.size + i + o : ℕ) : ℝ))) ∧
      (q : ℝ) ≤ A * (n * Real.logb 2 n + n) + 2 * ((P.size + i + o : ℕ) : ℝ)

/-- Gate and qubit counts of the sampling circuit for the parameters of the construction. -/
theorem sampler_cost (hMul : MulCircuitCited) (hMod : ModCircuitCited)
    (Sampler : (n k : ℕ) → {i o : ℕ} → Circ i o → ℕ → ℕ → Prop)
    (hS : SamplerCostCited Sampler) :
    ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ ∀ (n k d D0 l : ℕ), Params n k d D0 l →
      ∀ (N : ℕ) (a : ℕ → ℕ), 0 < N → N ≤ 2 ^ n → (∀ j, a j < 2 ^ (31 * d)) →
      ∃ P : Circ (2 ^ l) (31 * d * 2 ^ l),
        (∀ t : Fin (2 ^ l) → Bool,
          bitsToNat (P.eval t) = (∏ j : Fin (2 ^ l), (if t j then a j else 1)) % N) ∧
        ∃ g q : ℕ, Sampler n k P g q ∧
          (g : ℝ) ≤ c₁ * (n * Real.sqrt n) * (Real.logb 2 n) ^ 2 ∧
          (q : ℝ) ≤ c₂ * n * (Real.logb 2 n) ^ 2 := by
  obtain ⟨cP, hcP, hP⟩ := product_circuit hMul hMod
  obtain ⟨A, hA, hSA⟩ := hS
  set K : ℝ := 87 * cP + 64 with hK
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
  have hsz := hp.size_arith cP hcP
  have hn4 : 4 ≤ n := by have := hp.hn; omega
  obtain ⟨g, q, hg, hgb, hqb⟩ := hSA n k P hn4 hp.hk.2
  set L := Real.logb 2 (n : ℝ) with hL
  have hL1 : 1 ≤ L := by linarith
  have hWle : (P.size : ℝ) + 2 ^ l + 31 * d * 2 ^ l ≤ K * n * L ^ 2 := by
    have hdl : ((2 : ℝ) ^ l) < 2 * Real.sqrt n := by
      have := hp.hl.2
      have : (2 : ℝ) ^ l < 2 * d := by exact_mod_cast this
      linarith
    have hP' : (P.size : ℝ) ≤ 87 * cP * n * L ^ 2 := by
      refine le_trans hPs (le_trans (le_of_eq ?_) hsz)
      push_cast; ring_nf
    have hL2 : 1 ≤ L ^ 2 := by nlinarith
    have hsq : Real.sqrt n ≤ n := by
      have h2 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by linarith)
      nlinarith [Real.sqrt_nonneg n]
    have : (2 : ℝ) ^ l + 31 * d * 2 ^ l ≤ 64 * n := by nlinarith
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ n) (sub_nonneg.2 hL2)]
  push_cast at hgb hqb
  refine ⟨P, hPv, g, q, hg, ?_, ?_⟩
  · have hs0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
    have hnn : 0 ≤ (n : ℝ) * Real.sqrt n := by positivity
    have h0 : (g : ℝ) ≤ A * (n * Real.sqrt n + Real.sqrt n * (n * L + K * n * L ^ 2)) := by
      refine hgb.trans (mul_le_mul_of_nonneg_left ?_ hA)
      have := mul_le_mul_of_nonneg_left hWle hs0
      nlinarith
    have : n * Real.sqrt n + Real.sqrt n * (n * L + K * n * L ^ 2) =
        (n * Real.sqrt n) * (1 + L + K * L ^ 2) := by ring
    rw [this] at h0
    have h3 : 1 + L + K * L ^ 2 ≤ (2 + K) * L ^ 2 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 hnn
    have h5 := mul_le_mul_of_nonneg_left h4 hA
    calc (g : ℝ) ≤ _ := h0
      _ ≤ _ := by nlinarith
  · have hn0 : (0 : ℝ) ≤ n := by linarith
    push_cast at hqb
    have h0 : (q : ℝ) ≤ A * (n * L + n) + 2 * (K * n * L ^ 2) := by
      have := mul_le_mul_of_nonneg_left hWle (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    have hL3 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL1
    have hL2 : L ≤ L ^ 2 := by
      calc L = L * 1 := (mul_one L).symm
        _ ≤ L * L := mul_le_mul_of_nonneg_left hL1 (by linarith)
        _ = L ^ 2 := (sq L).symm
    have h1 : n * L + n ≤ 2 * (n * L ^ 2) := by
      have a1 := mul_le_mul_of_nonneg_left hL2 hn0
      have a2 := mul_le_mul_of_nonneg_left hL3 hn0
      rw [mul_one] at a2
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hA
    calc (q : ℝ) ≤ A * (2 * (n * L ^ 2)) + 2 * (K * n * L ^ 2) := by linarith
      _ = _ := by ring

end U04T1
