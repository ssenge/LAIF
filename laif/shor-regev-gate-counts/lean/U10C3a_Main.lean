import U10C3a_Shor

/-!
# Corollary 3(a): the gate count of the order-finding circuit

Assuming the uniform form of Corollary 2 (a reversible circuit of NOT, CNOT and Toffoli gates for
the controlled modular multiplication by a fixed constant with `K n (log n)^(1/2+ε)` gates), the
circuit of the order-finding algorithm (Hadamard gates on the register `x`, controlled multiplications by
`a^(2^i) mod N`, the exact Fourier transform on `x`) has at most `(2K+5) n² (log n)^(1/2+ε)` gates,
for all `n ≥ max(N_ε, 3)`, and it prepares exactly the state of the algorithm before the measurement.
-/

open Complex Finset

namespace U10C3a

open Classical

/-- Corollary 2 in the uniform form used here: for every `ε > 0` there are constants
`K ≥ 0` and `N₀` such that for every `n ≥ N₀`, every `n`-bit modulus `N`, every `b` coprime to `N`,
every register position `m` and control qubit `p < m`, there is a reversible circuit of NOT, CNOT and
Toffoli gates with at most `K n (log n)^(1/2+ε)` gates which maps `|c⟩|y⟩|0^s⟩` to
`|c⟩|b^c y mod N⟩|0^s⟩` for all `c ∈ {0,1}` and `0 ≤ y < N`, with the register `y` on the qubits
`m, …, m+n-1`, the ancilla block of `s` qubits directly behind it, and all other qubits unchanged.
This is Corollary 2 under the cited assumption on [1]; it is taken as a hypothesis of the
main theorem and is not proved here. -/
def Cor2Uniform : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K N₀ : ℝ, 0 ≤ K ∧ ∀ n N b m p : ℕ, N₀ ≤ n → 2 ^ (n - 1) ≤ N → N < 2 ^ n →
    Nat.Coprime b N → p < m →
      ∃ (s : ℕ) (l : List Gate), (∀ g ∈ l, g.IsClassical) ∧
        (l.length : ℝ) ≤ K * n * Real.log n ^ ((1 : ℝ) / 2 + ε) ∧ MultSpec N b n m p s l

lemma one_le_log_nat {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

lemma length_multList (ls : ℕ → List Gate) (B : ℝ) (m : ℕ)
    (h : ∀ i < m, ((ls i).length : ℝ) ≤ B) (r : ℕ) (hr : r ≤ m) :
    ((multList ls r).length : ℝ) ≤ r * B := by
  induction r with
  | zero => simp [multList]
  | succ r ih =>
    have := ih (by omega)
    have h2 := h r (by omega)
    rw [multList, List.range_succ, List.flatMap_append] at *
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append] at *
    push_cast at *
    linarith

lemma length_swapList (m : ℕ) : (swapList m).length = 3 * (m / 2) := by
  have : ∀ r, ((List.range r).flatMap fun j => swapGates j (m - 1 - j)).length = 3 * r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih]
      simp [swapGates]; ring
  exact this _

lemma length_hadList (m : ℕ) : (hadList m).length = m := by simp [hadList]

lemma length_orderCircuit (ls : ℕ → List Gate) (m : ℕ) :
    (orderCircuit ls m).length = 1 + m + (multList ls m).length + (wList m).length + 3 * (m / 2) := by
  simp [orderCircuit, length_hadList, length_swapList]; ring

lemma m_le_two_n {n N m : ℕ} (h1 : 2 ^ (n - 1) ≤ N) (h2 : N < 2 ^ n) (hn : 1 ≤ n)
    (h3 : 2 ^ m < 2 * N ^ 2) : m ≤ 2 * n := by
  by_contra hm
  push Not at hm
  have : 2 ^ (2 * n + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : N ^ 2 < (2 ^ n) ^ 2 := Nat.pow_lt_pow_left h2 (by norm_num)
  have h5 : (2 : ℕ) ^ (2 * n + 1) = 2 * (2 ^ n) ^ 2 := by rw [← pow_mul, pow_succ]; ring_nf
  omega

/-- **Corollary 3(a).** -/
theorem cor3a (H : Cor2Uniform) : ∀ ε : ℝ, 0 < ε → ∃ C N₀ : ℝ, 0 ≤ C ∧
    ∀ n N a m : ℕ, N₀ ≤ n → 3 ≤ n → 2 ^ (n - 1) ≤ N → N < 2 ^ n → Nat.Coprime a N →
      N ^ 2 ≤ 2 ^ m → 2 ^ m < 2 * N ^ 2 →
      ∃ circ : List Gate,
        (circ.length : ℝ) ≤ C * (n : ℝ) ^ 2 * Real.log n ^ ((1 : ℝ) / 2 + ε) ∧
        run circ (delta (fun _ => false)) = idealState N a n m := by
  intro ε hε
  obtain ⟨K, N₀, hK, hH⟩ := H ε hε
  refine ⟨2 * K + 5, N₀, by positivity, ?_⟩
  intro n N a m hn0 hn3 hN1 hN2 hcop hm1 hm2
  have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hNpos : 4 ≤ N := by
    have : 2 ^ 2 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hmn : m ≤ 2 * n := m_le_two_n hN1 hN2 (by omega) hm2
  have hex : ∀ i : ℕ, ∃ (s : ℕ) (l : List Gate), i < m →
      ((∀ g ∈ l, g.IsClassical) ∧ (l.length : ℝ) ≤ K * n * Real.log n ^ ((1 : ℝ) / 2 + ε) ∧
        MultSpec N (a ^ 2 ^ i) n m i s l) := by
    intro i
    by_cases hi : i < m
    · obtain ⟨s, l, h1, h2, h3⟩ := hH n N (a ^ 2 ^ i) m i hn0 hN1 hN2
        (Nat.Coprime.pow_left _ hcop) hi
      exact ⟨s, l, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, [], fun h => absurd h hi⟩
  choose s ls hls using hex
  refine ⟨orderCircuit ls m, ?_, ?_⟩
  · set L := Real.log n ^ ((1 : ℝ) / 2 + ε) with hL
    have hlog := one_le_log_nat hn3
    have hL1 : 1 ≤ L := Real.one_le_rpow hlog (by positivity)
    have hB := length_multList ls (K * n * L) m (fun i hi => (hls i hi).2.1) m le_rfl
    have hW := length_wList m
    have hmR : (m : ℝ) ≤ 2 * n := by exact_mod_cast hmn
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hS : ((3 * (m / 2) : ℕ) : ℝ) ≤ 3 * m / 2 := by
      have : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
      have : ((2 * (m / 2) : ℕ) : ℝ) ≤ m := by exact_mod_cast this
      push_cast at *; linarith
    have hWR : (2 : ℝ) * (wList m).length = m * (m + 1) := by exact_mod_cast hW
    rw [length_orderCircuit]
    push_cast
    have hKnL : 0 ≤ K * n * L := by positivity
    have hn0' : (0 : ℝ) ≤ n := by linarith
    have e1 : (m : ℝ) * (K * n * L) ≤ 2 * n * (K * n * L) :=
      mul_le_mul_of_nonneg_right hmR hKnL
    have e2 : (wList m).length ≤ (2 * (n : ℝ) ^ 2 + n) := by
      have : (m : ℝ) * (m + 1) ≤ 2 * n * (2 * n + 1) := by
        apply mul_le_mul hmR (by linarith) (by linarith) (by linarith)
      nlinarith
    have e3 : (n : ℝ) ^ 2 ≤ n ^ 2 * L := by nlinarith [sq_nonneg (n : ℝ)]
    have e4 : (6 : ℝ) * n + 1 ≤ 3 * n ^ 2 := by nlinarith
    have e5 : 2 * (n : ℝ) * (K * n * L) = 2 * K * n ^ 2 * L := by ring
    have e6 : ((multList ls m).length : ℝ) + 1 + m + (wList m).length + 3 * (m / 2 : ℕ) ≤
        (2 * K + 5) * n ^ 2 * L := by
      have hS' : (3 * ((m / 2 : ℕ) : ℝ)) ≤ 3 * m / 2 := by
        have : ((2 * (m / 2) : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.mul_div_le m 2
        push_cast at this; linarith
      nlinarith
    linarith
  · exact order_state N a n m s (by omega) hN2 (by omega) ls (fun i hi => (hls i hi).1)
      (fun i hi => (hls i hi).2.2)

end U10C3a
