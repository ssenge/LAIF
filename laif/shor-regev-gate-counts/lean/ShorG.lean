import Mathlib
import ShorB
import ShorC
import ShorD
/-! The size bound of Theorem 1 as a consequence of the oblivious record multiplier

Scope.  `msize n` is the least size of a circuit of the model of `ShorB` (fan-in and fan-out at most 2)
that computes the product of two `n`-bit integers, and `Msize x = msize ⌊x⌋`.  The hypothesis
`ShorC.Thm1Cost e` on a size function is proved for `Msize`:

* `thm1Cost_of_family`: a family of valid multiplying circuits of size `K n (log n)^(e+ε)` for every
  `ε > 0` gives `Thm1Cost e Msize`.
* `thm1Cost_of_assumption1`: `ShorB.Assumption1` gives `Thm1Cost (1/2) Msize`.
* `thm1Cost_of_oblivious`: an oblivious record multiplier of exponent `θ ≥ 0` gives `Thm1Cost θ Msize`
  (`θ = 1` is the multiplier of [2]).
* `cor2_from_assumption1`, `cor3_shor_from_assumption1`, `cor3_regev_from_assumption1`: Corollaries 2
  and 3 for the circuit size function `Msize`, from `Assumption1` and the cited hypotheses
  `BennettRev`, `ModMulStep`, `ShorCircuitCost`, `RegevCircuitCost` alone.
* `cor4_from_assumption1`: Corollary 4 for a family of networks whose circuit sizes are bounded by a
  constant multiple of `msize n + n` (the shift circuit is a multiplication by a power of two, with the
  power produced by a linear size circuit), from `Assumption1` and `CodingGapReduction`.

The cited results (`BennettRev` [6], `ModMulStep`, `ShorCircuitCost` [5], `RegevCircuitCost` [3],
`CodingGapReduction` [7, 9, 10]) remain hypotheses; the bound on the size of the shift circuit in
terms of `msize` is the hypothesis `ShiftFromMul`. -/
namespace ShorG
open ShorB ShorC

/-- Sizes of valid circuits multiplying two `n`-bit integers. -/
def sizes (n : ℕ) : Set ℕ := {s | ∃ c : List Ins, ValidC c (2 * n) ∧ ComputesMul n c ∧ sizeC c = s}

/-- Least size of a circuit multiplying two `n`-bit integers. -/
noncomputable def msize (n : ℕ) : ℕ := sInf (sizes n)

/-- The circuit size function on the reals. -/
noncomputable def Msize (x : ℝ) : ℝ := (msize ⌊x⌋₊ : ℝ)

lemma msize_le {n : ℕ} {c : List Ins} (hv : ValidC c (2 * n)) (hm : ComputesMul n c) :
    msize n ≤ sizeC c := Nat.sInf_le ⟨c, hv, hm, rfl⟩

/-- The size function of the circuits is bounded as soon as there are circuits of that size. -/
theorem thm1Cost_of_family {e : ℝ} (he : 0 ≤ e)
    (H : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∃ c : List Ins, ValidC c (2 * n) ∧
      ComputesMul n c ∧ (sizeC c : ℝ) ≤ K * n * (Real.log n) ^ (e + ε)) :
    Thm1Cost e Msize := by
  intro ε hε
  obtain ⟨K, N, hN⟩ := H ε hε
  refine ⟨|K|, (max N 3 : ℕ), fun x hx => ?_⟩
  have hx' : ((max N 3 : ℕ) : ℝ) ≤ x := hx
  have hn : max N 3 ≤ ⌊x⌋₊ := Nat.le_floor hx'
  have hn3 : 3 ≤ ⌊x⌋₊ := le_trans (le_max_right _ _) hn
  have hnN : N ≤ ⌊x⌋₊ := le_trans (le_max_left _ _) hn
  obtain ⟨c, hv, hm, hs⟩ := hN _ hnN
  set n := ⌊x⌋₊ with hn_def
  have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hnx : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlog1 : 0 < Real.log n := Real.log_pos (by linarith)
  have hlogle : Real.log n ≤ Real.log x := Real.log_le_log (by linarith) hnx
  have hp : 0 ≤ e + ε := by linarith
  have h1 : Real.log n ^ (e + ε) ≤ Real.log x ^ (e + ε) := Real.rpow_le_rpow hlog1.le hlogle hp
  have h0 : 0 ≤ Real.log n ^ (e + ε) := Real.rpow_nonneg hlog1.le _
  have h2 : 0 ≤ Real.log x ^ (e + ε) := Real.rpow_nonneg (by linarith) _
  have hms : (msize n : ℝ) ≤ sizeC c := by exact_mod_cast msize_le hv hm
  rw [Real.rpow_one]
  show (msize n : ℝ) ≤ |K| * x * Real.log x ^ (e + ε)
  calc (msize n : ℝ) ≤ K * n * Real.log n ^ (e + ε) := hms.trans hs
    _ ≤ |K| * n * Real.log n ^ (e + ε) := by
        have := le_abs_self K; gcongr
    _ ≤ |K| * x * Real.log x ^ (e + ε) := by
        have : 0 ≤ x := by linarith
        gcongr

/-- Theorem 1 as the size bound of the circuit size function: from the oblivious record multiplier of
exponent `θ ≥ 0`. -/
theorem thm1Cost_of_oblivious {θ : ℝ} (hθ : 0 ≤ θ) (h : ObliviousMultiplier θ) :
    Thm1Cost θ Msize :=
  thm1Cost_of_family hθ (fun _ hε => circuit_of_oblivious h hε)

/-- The size bound of Theorem 1 from `Assumption1`. -/
theorem thm1Cost_of_assumption1 (h : Assumption1) : Thm1Cost (1 / 2) Msize :=
  thm1Cost_of_family (by norm_num) (fun _ hε => theorem1 h hε)

/-- Corollary 2 (size count) from `Assumption1`, `BennettRev` and `ModMulStep`. -/
theorem cor2_from_assumption1 (h : Assumption1) {R A Rc Ac : ℝ → ℝ}
    (h2 : BennettRev Msize R A) (h3 : ModMulStep R A Rc Ac) :
    Bnd 1 (1 / 2) R ∧ Bnd 1 (1 / 2) A ∧ Bnd 1 (1 / 2) Rc ∧ Bnd 1 (1 / 2) Ac :=
  cor2_arith (by norm_num) (thm1Cost_of_assumption1 h) h2 h3

/-- Corollary 3 for the circuit of [5]: `n^2 (log n)^(1/2+o(1))` gates. -/
theorem cor3_shor_from_assumption1 (h : Assumption1) {R A Rc Ac G : ℝ → ℝ}
    (h2 : BennettRev Msize R A) (h3 : ModMulStep R A Rc Ac) (h4 : ShorCircuitCost Rc G) :
    Bnd 2 (1 / 2) G :=
  cor3_arith_shor (by norm_num) (cor2_from_assumption1 h h2 h3).2.2.1 h4

/-- Corollary 3 for the circuit of [3]: `n^(3/2) (log n)^(1/2+o(1))` gates per run. -/
theorem cor3_regev_from_assumption1 (h : Assumption1) {G : ℝ → ℝ}
    (h4 : RegevCircuitCost Msize G) : Bnd (3 / 2) (1 / 2) G :=
  cor3_arith_regev (by norm_num) (thm1Cost_of_assumption1 h) h4

/-- Hypothesis (README, proof of Corollary 4, after [7, Section 4]): the circuit for the shift of an
`n`-bit string is a multiplication by a power of two, the power being produced from the shift amount by
a circuit of linear size; so the circuit of the network `N_n` has size at most `A (msize n + n)`. -/
def ShiftFromMul (A : ℝ) (size : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → size n ≤ A * ((msize n : ℝ) + n)

lemma sizeBound_of_shift (h : Assumption1) {A : ℝ} {size : ℕ → ℝ} (hs : ShiftFromMul A size) :
    ShorD.SizeBound size := by
  intro ε hε
  have hB := (thm1Cost_of_assumption1 h) (ε / 2) (by linarith)
  obtain ⟨C, N, hC⟩ := hB
  have hev := ShorD.eventually_log_rpow_ge (|A| * (|C| + 1)) (ε / 2) (by linarith)
  filter_upwards [hev, Filter.eventually_ge_atTop (max ⌈N⌉₊ 3)] with n hK hn
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : N ≤ (n : ℝ) := le_trans (Nat.le_ceil N) (by exact_mod_cast le_trans (le_max_left _ _) hn)
  have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hL : 0 < Real.log n := Real.log_pos (by linarith)
  have hL1 : 1 ≤ Real.log n := one_le_log_of_three hn3'
  have hM := hC n hnN
  have hMs : Msize (n : ℝ) = (msize n : ℝ) := by simp [Msize]
  rw [hMs, Real.rpow_one] at hM
  have hsz := hs n (by omega)
  set L := Real.log n with hLdef
  have hp : 0 ≤ L ^ (1 / 2 + ε / 2) := Real.rpow_nonneg hL.le _
  have hsplit : L ^ (1 / 2 + ε) = L ^ (1 / 2 + ε / 2) * L ^ (ε / 2) := by
    rw [← Real.rpow_add hL]; congr 1; ring
  have hq : 0 ≤ L ^ (ε / 2) := Real.rpow_nonneg hL.le _
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have h1 : 1 ≤ L ^ (1 / 2 + ε / 2) := Real.one_le_rpow hL1 (by linarith)
  have hX : (msize n : ℝ) + n ≤ (|C| + 1) * n * L ^ (1 / 2 + ε / 2) := by
    have : C * n * L ^ (1 / 2 + ε / 2) ≤ |C| * n * L ^ (1 / 2 + ε / 2) := by
      have := le_abs_self C; gcongr
    nlinarith [mul_nonneg hn0 hp, mul_le_mul_of_nonneg_left h1 hn0]
  have hX0 : 0 ≤ (msize n : ℝ) + n := by positivity
  calc size n ≤ A * ((msize n : ℝ) + n) := hsz
    _ ≤ |A| * ((msize n : ℝ) + n) := by have := le_abs_self A; gcongr
    _ ≤ |A| * ((|C| + 1) * n * L ^ (1 / 2 + ε / 2)) := by gcongr
    _ = (|A| * (|C| + 1)) * (n * L ^ (1 / 2 + ε / 2)) := by ring
    _ ≤ L ^ (ε / 2) * (n * L ^ (1 / 2 + ε / 2)) := by gcongr
    _ = n * L ^ (1 / 2 + ε) := by rw [hsplit]; ring

/-- Corollary 4 from `Assumption1`: for a family of networks with shift circuits of size bounded by
`ShiftFromMul` and the reduction `CodingGapReduction`, the coding rate is `1`, the flow rate is at most
`(log n)^(-1/2+o(1))` and the gap is at least `(log n)^(1/2-ε)` for large `n`. -/
theorem cor4_from_assumption1 (h : Assumption1) (c : ℕ) (hc : 2 ≤ c) (F : ShorD.NetFamily) {A : ℝ}
    (hs : ShiftFromMul A F.size) (hred : ShorD.CodingGapReduction c F) :
    (∀ n : ℕ, 2 ≤ n → F.maxDeg n ≤ c ∧ F.codingRate n = 1) ∧
    ShorD.FlowGapBound F.flowRate ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      0 < F.flowRate n → (Real.log n) ^ (1 / 2 - ε) ≤ F.codingRate n / F.flowRate n) :=
  ShorD.cor4_network_gap c hc F (sizeBound_of_shift h hs) hred

/-! ### Non-vacuity -/

/-- The one-bit multiplier of `ShorB` has size 2, so `msize 1 ≤ 2`. -/
lemma msize_one_le : msize 1 ≤ 2 := by
  have hv : ValidC mul1.circ (2 * 1) := admissible_content.2.1
  have hm : ComputesMul 1 mul1.circ := admissible_content.2.2.1
  have := msize_le hv hm
  have e : sizeC mul1.circ = 2 := by simp [mul1, RProg.circ, RStep.circ, sizeC, Ins.cost]
  omega

/-- The size function is not trivial: no circuit of size 0 multiplies one-bit integers, so
`1 ≤ msize 1`; with `msize_one_le` the value is pinned between 1 and 2. -/
lemma one_le_msize_one : 1 ≤ msize 1 := by
  have hne : (sizes 1).Nonempty :=
    ⟨_, mul1.circ, admissible_content.2.1, admissible_content.2.2.1, rfl⟩
  obtain ⟨c, hv, hm, hs⟩ := Nat.sInf_mem hne
  by_contra hlt
  have h0 : sizeC c ≤ 0 := by unfold msize at hlt; omega
  exact theorem1_content ⟨c, hv, h0, hm⟩

/-- `ShiftFromMul` holds for the size function `A (msize n + n)`, and fails for a constant size
`1` with `A = 0`. -/
lemma shiftFromMul_content :
    (∃ A : ℝ, ∃ size : ℕ → ℝ, ShiftFromMul A size) ∧
    (∃ size : ℕ → ℝ, ¬ ShiftFromMul 0 size) := by
  refine ⟨⟨1, fun n => (msize n : ℝ) + n, fun n _ => by simp⟩, ⟨fun _ => 1, fun h => ?_⟩⟩
  have := h 2 le_rfl
  simp at this
  linarith

/-- The conclusion of `thm1Cost_of_family` is not automatic: the function `x^2` is not
`x (log x)^(e+o(1))`, so the size function would have to be small for the family hypothesis to hold. -/
lemma thm1Cost_not_trivial (e : ℝ) : ¬ Thm1Cost e (fun x => x ^ (2 : ℝ)) :=
  not_bnd_rpow (a := 1) (a' := 2) (e := e) (by norm_num)

end ShorG
