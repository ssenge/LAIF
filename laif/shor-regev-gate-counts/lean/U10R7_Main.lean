import U10R0_Iface
import U10CM_Runs
import U10CM_Main
import U10R7_StepSim
import U10R7_Unroll
import U10R7_T1Circ
import U10R7_BridgeC2
import U10R7_BridgeC4
import U10R7_BridgeC3a

/-!
# Main assembly: Theorem 1 and Corollaries 2 to 4 from `Mult567`

This module composes the unrolling of oblivious multitape machines (`unroll`) with the named
hypothesis `Mult567` (the oblivious multitape multiplier of [1, Sections 2 to 6, Theorem 5.1,
Section 6.3]) to obtain:

* `theorem1`: Boolean multiplication circuits of size `n (log n)^(1/2+ε)` in the gate-list model
  (`T1Circ`), the stack instruction model (`U10C2.T1Stmt`), and the graph-circuit model
  (`U10C4.H1`);
* `corollary2`: reversible multiplication and controlled modular multiplication circuits;
* `corollary3a`: gate-level order-finding circuits of size `n^2 (log n)^(1/2+ε)`;
* `corollary3b`: per-run gate count `n^(3/2) (log n)^(1/2+ε)` in the cost model using the least
  multiplier circuit size `mulCircuitSize` and the named sampling hypothesis `U10CM.SamplingCost`
  ([3, Theorem 1.1, equation (6)]);
* `corollary4`: undirected multiple-unicast networks of maximum degree at most 4 with rate-1 code
  and flow rate at most `(log₂ n)^(-1/2 + δ'(n))`.
-/

namespace U10R7

open U10T1 U10R

/-! ### Unrolling and Theorem 1 -/

/-- Unrolling of oblivious multitape machines into circuits of fan-in and fan-out at most 2 with
size `O(τ + n)` (constant depending only on the numbers of states, symbols and tapes). -/
theorem unroll : I_Unroll := unroll_of_stepsim stepsim

/-- Theorem 1: assuming `Mult567`, `n`-bit multiplication has Boolean circuits of fan-in and
fan-out at most 2 and size `n (log n)^(1/2+ε)` in all three circuit models (`T1Circ`,
`U10C2.T1Stmt`, and `U10C4.H1`). -/
theorem theorem1 (h : Mult567) : T1Circ ∧ U10C2.T1Stmt ∧ U10C4.H1 := by
  have hCirc : T1Circ := t1circ_of_mult567 unroll h
  exact ⟨hCirc, t1stmt_of_t1circ hCirc, h1_of_t1circ hCirc⟩

/-! ### Corollaries 2, 3(a), and 4 -/

/-- Corollary 2: assuming `Mult567`, reversible circuits over `not`, `cnot`, `tof` for
multiplication and controlled modular multiplication with `O(n (log n)^(1/2+ε))` gates and
ancillas. -/
theorem corollary2 (h : Mult567) (ε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ n0 : ℕ, 6 ≤ n0 ∧ ∀ n ≥ n0,
      (∃ (C : List U10C2.RG) (w : ℕ), (∀ g ∈ C, g.Wf (4 * n + w)) ∧
        (C.length : ℝ) ≤ (8 * K + 2) * U10C2.Lb n ε ∧ (w : ℝ) ≤ K * U10C2.Lb n ε ∧
        ∀ x y z : ℕ, x < 2 ^ n → y < 2 ^ n → z < 2 ^ (2 * n) →
          U10C2.runR C (U10C2.regsA n x y z) = U10C2.regsA n x y (z ^^^ (x * y))) ∧
      (∀ N a : ℕ, 2 ^ (n - 1) ≤ N → N < 2 ^ n → Nat.Coprime a N →
        ∃ (C : List U10C2.RG) (m : ℕ), (∀ g ∈ C, g.Wf m) ∧ 2 * n + 1 ≤ m ∧
          ((n + (m - (2 * n + 1)) : ℕ) : ℝ) ≤ (6 * K + 21) * U10C2.Lb n ε ∧
          (C.length : ℝ) ≤ (144 * K + 487) * U10C2.Lb n ε ∧
          ∀ (c : Bool) (y : ℕ), y < N →
            U10C2.runR C (U10C2.regsB n c y 0) =
              U10C2.regsB n c (bif c then a * y % N else y) 0) :=
  U10C2.corollary2 (theorem1 h).2.1 ε hε hε2

/-- Corollary 3(a): assuming `Mult567`, the exact order-finding circuit on `n`-bit moduli uses at
most `C n^2 (log n)^(1/2+ε)` gates and prepares `U10C3a.idealState N a n m`. -/
theorem corollary3a (h : Mult567) : ∀ ε : ℝ, 0 < ε → ∃ C N₀ : ℝ, 0 ≤ C ∧
    ∀ n N a m : ℕ, N₀ ≤ n → 3 ≤ n → 2 ^ (n - 1) ≤ N → N < 2 ^ n → Nat.Coprime a N →
      N ^ 2 ≤ 2 ^ m → 2 ^ m < 2 * N ^ 2 →
      ∃ circ : List U10C3a.Gate,
        (circ.length : ℝ) ≤ C * (n : ℝ) ^ 2 * Real.log n ^ ((1 : ℝ) / 2 + ε) ∧
        U10C3a.run circ (U10C3a.delta (fun _ => false)) = U10C3a.idealState N a n m :=
  U10C3a.cor3a (cor2uniform_of_t1 (theorem1 h).2.1)

/-- Corollary 4: assuming `Mult567`, there are undirected multiple-unicast networks with `n`
source-sink pairs, unit capacities, maximum degree at most 4, a rate-1 bit code, and every
fractional multicommodity flow bounded by `(log₂ n)^(-1/2 + δ'(n))` with `δ'(n) → 0`. -/
theorem corollary4 (h : Mult567) : ∃ δ' : ℕ → ℝ, Filter.Tendsto δ' Filter.atTop (nhds 0) ∧
    ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
        (_ : DecidableRel G.Adj) (s t : Fin n → V),
        G.maxDegree ≤ 4 ∧ Function.Injective (Sum.elim s t) ∧
        (∃ c : U10C4.BitCode G s t, c.Rate1) ∧
        (∀ r, U10C4.Flow.Feasible G s t r → r ≤ Real.logb 2 n ^ (-1 / 2 + δ' n)) ∧
        U10C4.Flow.flowRate G s t ≤ Real.logb 2 n ^ (-1 / 2 + δ' n) :=
  U10C4.corollary4 (theorem1 h).2.2

/-! ### Corollary 3(b): multiplication complexity and per-run cost -/

/-- Least size of a valid `ShorB.Ins` circuit multiplying two `n`-bit integers. -/
noncomputable def mulCircuitSize (n : ℕ) : ℕ :=
  sInf {s | ∃ c : List ShorB.Ins, ShorB.ValidC c (2 * n) ∧ ShorB.ComputesMul n c ∧
    ShorB.sizeC c = s}

/-- Real-valued extension of `mulCircuitSize` via `Nat.floor`. -/
noncomputable def Mreal (x : ℝ) : ℝ := (mulCircuitSize ⌊x⌋₊ : ℝ)

lemma mulCircuitSize_le {n : ℕ} {c : List ShorB.Ins} (hv : ShorB.ValidC c (2 * n))
    (hm : ShorB.ComputesMul n c) : mulCircuitSize n ≤ ShorB.sizeC c :=
  Nat.sInf_le ⟨c, hv, hm, rfl⟩

/-- `U10C2.T1Stmt` implies the asymptotic cost bound `ShorC.Thm1Cost (1 / 2) Mreal`. -/
theorem thm1Cost_of_t1stmt : U10C2.T1Stmt → ShorC.Thm1Cost (1 / 2) Mreal := by
  intro hT ε hε
  obtain ⟨K, N, hN⟩ := hT ε hε
  refine ⟨|K|, (max N 3 : ℕ), fun x hx => ?_⟩
  have hx' : ((max N 3 : ℕ) : ℝ) ≤ x := hx
  have h3x : (3 : ℝ) ≤ x := by
    have h3 : (3 : ℝ) ≤ ((max N 3 : ℕ) : ℝ) := by exact_mod_cast le_max_right N 3
    exact h3.trans hx'
  have hn : max N 3 ≤ ⌊x⌋₊ := Nat.le_floor hx'
  have hnN : N ≤ ⌊x⌋₊ := le_trans (le_max_left _ _) hn
  have hn3 : 3 ≤ ⌊x⌋₊ := le_trans (le_max_right _ _) hn
  obtain ⟨c, hv, hm, hs⟩ := hN ⌊x⌋₊ hnN
  set n := ⌊x⌋₊ with hn_def
  have hn3r : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hnx : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  have hlogle : Real.log n ≤ Real.log x := Real.log_le_log (by linarith) hnx
  have hp : (0 : ℝ) ≤ 1 / 2 + ε := by linarith
  have hrpow : Real.log n ^ (1 / 2 + ε) ≤ Real.log x ^ (1 / 2 + ε) :=
    Real.rpow_le_rpow hlogn.le hlogle hp
  have hms : (mulCircuitSize n : ℝ) ≤ ShorB.sizeC c := by
    exact_mod_cast mulCircuitSize_le hv hm
  rw [Real.rpow_one]
  show (mulCircuitSize n : ℝ) ≤ |K| * x * Real.log x ^ (1 / 2 + ε)
  have hlog0 : 0 ≤ Real.log n ^ (1 / 2 + ε) := Real.rpow_nonneg hlogn.le _
  have hlogx0 : 0 ≤ Real.log x ^ (1 / 2 + ε) := Real.rpow_nonneg (by linarith) _
  have hx0 : 0 ≤ x := by linarith
  calc (mulCircuitSize n : ℝ) ≤ K * n * Real.log n ^ (1 / 2 + ε) := hms.trans hs
    _ ≤ |K| * n * Real.log n ^ (1 / 2 + ε) := by
        have := le_abs_self K; gcongr
    _ ≤ |K| * x * Real.log x ^ (1 / 2 + ε) := by gcongr

lemma testBit_two_pow_sub_one (n : ℕ) : ∀ k < n, (2 ^ n - 1).testBit k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have heq : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by rw [pow_succ']; omega
    rw [heq]
    cases k with
    | zero =>
      rw [Nat.testBit_zero]
      have hmod : (2 * (2 ^ n - 1) + 1) % 2 = 1 := by omega
      simp [hmod]
    | succ k =>
      rw [Nat.testBit_succ]
      have hdiv : (2 * (2 ^ n - 1) + 1) / 2 = 2 ^ n - 1 := by omega
      rw [hdiv]
      exact ih k (by omega)

/-- Every multiplier circuit for `n ≥ 1` has at least one gate: a size-0 circuit only rewires
inputs and maps all-true inputs to all-true outputs, whereas `(2^n - 1)^2` has bit 1 equal to
`false`. -/
theorem mulCircuitSize_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ mulCircuitSize n := by
  let S : Set ℕ := {s | ∃ c : List ShorB.Ins, ShorB.ValidC c (2 * n) ∧ ShorB.ComputesMul n c ∧
    ShorB.sizeC c = s}
  have hne : S.Nonempty := by
    obtain ⟨c, hv, hm⟩ := exists_mul_circuit n
    exact ⟨ShorB.sizeC c, c, hv, hm, rfl⟩
  obtain ⟨c, hv, hm, hs⟩ := Nat.sInf_mem hne
  by_contra hlt
  have hzero : ShorB.sizeC c = 0 := by
    have : mulCircuitSize n = 0 := by omega
    exact hs.trans this
  have hz : ∀ i ∈ c, ∃ ix, i = ShorB.Ins.wire ix := by
    intro i hi
    have h0 : (c.map ShorB.Ins.cost).sum = 0 := hzero
    have hci : ShorB.Ins.cost i = 0 := (List.sum_eq_zero_iff.1 h0) _ (List.mem_map_of_mem hi)
    cases i with
    | wire ix => exact ⟨ix, rfl⟩
    | g2 _ => simp [ShorB.Ins.cost] at hci
    | g1 _ => simp [ShorB.Ins.cost] at hci
    | cp => simp [ShorB.Ins.cost] at hci
    | cst _ => simp [ShorB.Ins.cost] at hci
  let m := 2 ^ n - 1
  have hpow : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hm_lt : m < 2 ^ n := by omega
  let inp := ShorB.bits n m ++ ShorB.bits n m
  have hinp_len : inp.length = 2 * n := by simp [inp, ShorB.bits]; omega
  have hinp_true : ∀ b ∈ inp, b = true := by
    intro b hb
    simp only [inp, ShorB.bits, List.mem_append, List.mem_map, List.mem_range] at hb
    rcases hb with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · exact testBit_two_pow_sub_one n k hk
    · exact testBit_two_pow_sub_one n k hk
  obtain ⟨hall, hlen⟩ := ShorB.wire_only_true c hz inp (by rwa [hinp_len]) hinp_true
  have hmul := hm m m hm_lt hm_lt
  have htake : (ShorB.runC c inp).take (2 * n) = ShorB.runC c inp :=
    List.take_of_length_le (by omega)
  rw [htake] at hmul
  have h1lt : 1 < (ShorB.runC c inp).length := by omega
  have htrue : (ShorB.runC c inp).getD 1 false = true := by
    rw [List.getD_eq_getElem _ _ h1lt]
    exact hall _ (List.getElem_mem h1lt)
  have hbit1 : (ShorB.bits (2 * n) (m * m)).getD 1 false = (m * m).testBit 1 := by
    rw [List.getD_eq_getElem _ _ (by simp [ShorB.bits]; omega)]
    simp [ShorB.bits]
  have hmod2 : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
  obtain ⟨q, hq⟩ := hmod2
  have hm_odd : m = 2 * (q - 1) + 1 := by omega
  have hsq : m * m = 4 * ((q - 1) * (q - 1) + (q - 1)) + 1 := by rw [hm_odd]; ring
  have hfalse : (m * m).testBit 1 = false := by
    rw [Nat.testBit_succ, Nat.testBit_zero]
    have hdiv : (m * m) / 2 = 2 * ((q - 1) * (q - 1) + (q - 1)) := by rw [hsq]; omega
    rw [hdiv]
    have hmod : (2 * ((q - 1) * (q - 1) + (q - 1))) % 2 = 0 := by omega
    simp [hmod]
  have heq : (ShorB.runC c inp).getD 1 false = (ShorB.bits (2 * n) (m * m)).getD 1 false :=
    congrArg (fun l => l.getD 1 false) hmul
  rw [htrue, hbit1, hfalse] at heq
  cases heq

/-- Corollary 3(b): assuming `Mult567` and `U10CM.SamplingCost S C` ([3, Theorem 1.1, equation (6)]),
one sampling run uses `n^(3/2) (log n)^(1/2+o(1))` gates with multiplication cost `Mreal`, and for
`n = d^2` the number of runs is `d + 4`. -/
theorem corollary3b (h : Mult567) {S : U10CM.Sampling} {C : ℝ}
    (hs : U10CM.SamplingCost S C) :
    ShorC.Bnd (3 / 2) (1 / 2) (U10CM.sampleGates Mreal S C) ∧
    (∀ d : ℕ, U10CM.runs (d ^ 2) = d + 4) ∧
    (∀ n : ℕ, (∑ _i : Fin (U10CM.runs n), U10CM.sampleGates Mreal S C n) =
      (U10CM.runs n : ℝ) * U10CM.sampleGates Mreal S C n) :=
  U10CM.corollary3b (thm1Cost_of_t1stmt (theorem1 h).2.1) hs

/-! ### Non-vacuity and failing cases -/

/-- Explicit composition chain: every intermediate bridge takes its input as an explicit hypothesis
so no step relies on an unproved statement. -/
example (hU : I_Unroll) (hM : Mult567) {S : U10CM.Sampling} {C : ℝ}
    (hs : U10CM.SamplingCost S C) :
    T1Circ ∧ U10C2.T1Stmt ∧ U10C4.H1 ∧ U10C3a.Cor2Uniform ∧ ShorC.Thm1Cost (1 / 2) Mreal ∧
      ShorC.Bnd (3 / 2) (1 / 2) (U10CM.sampleGates Mreal S C) := by
  have h1 : T1Circ := t1circ_of_mult567 hU hM
  have h2 : U10C2.T1Stmt := t1stmt_of_t1circ h1
  have h3 : U10C4.H1 := h1_of_t1circ h1
  have h4 : U10C3a.Cor2Uniform := cor2uniform_of_t1 h2
  have h5 : ShorC.Thm1Cost (1 / 2) Mreal := thm1Cost_of_t1stmt h2
  have h6 := (U10CM.corollary3b h5 hs).1
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Non-vacuity of `U10CM.SamplingCost`: the concrete instance `U10CM.exampleSample` satisfies
`U10CM.SamplingCost` with constant `2` (reusing `U10CM.sample_cost`). -/
theorem samplingCost_nonvac : U10CM.SamplingCost U10CM.exampleSample 2 := U10CM.sample_cost

/-- Failing case: `U10CM.SamplingCost S 0` is false for every `S` because `1 ≤ C` is required. -/
theorem not_samplingCost_zero (S : U10CM.Sampling) : ¬ U10CM.SamplingCost S 0 := by
  intro h
  linarith [h.1]

/-- Boundary case: `mulCircuitSize 0 = 0` because the empty circuit computes the 0-bit product,
showing why `1 ≤ n` is needed in `mulCircuitSize_pos`. -/
theorem mulCircuitSize_zero : mulCircuitSize 0 = 0 := by
  have hle : mulCircuitSize 0 ≤ 0 := by
    have hv : ShorB.ValidC [] (2 * 0) := trivial
    have hm : ShorB.ComputesMul 0 [] := by
      intro x y _ _
      simp [ShorB.runC, ShorB.bits]
    simpa [ShorB.sizeC] using mulCircuitSize_le hv hm
  omega

end U10R7
