import U04CM_Product

/-!
The oracle loop uses two updates, one conjugated operation with its inverse,
two products with their inverses, and a swap. The product workspace is clean
between applications. Each extra element has two lists of powers.
-/

namespace U04CM

noncomputable section

/-- Natural number counters for Boolean gates, reversible gates, qubits,
precision in bits and the length of the oracle loop. -/
structure Costs where
  mul : ℕ → ℕ
  div : ℕ → ℕ
  revG : ℕ → ℕ
  revQ : ℕ → ℕ
  modG : ℕ → ℕ
  modQ : ℕ → ℕ
  setup : ℕ → ℕ
  rounds : ℕ → ℕ
  op51 : ℕ → ℕ
  op52 : ℕ → ℕ
  swap : ℕ → ℕ
  registers : ℕ → ℕ
  precision : ℕ → ℕ
  transforms : ℕ → ℕ

/-- Reversible evaluation with clean ancillas, [1, Lemma 4.2] and
[3, Lemma A.1]. W includes inputs and outputs. -/
def ConversionCost (p : Costs) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ W : ℕ, (p.revG W : ℝ) ≤ c * W ∧ p.revQ W ≤ 2 * W

/-- Modular multiplication gates and ancillary qubits, [3, Corollary 1.2]. -/
def ModularCost (p : Costs) (c : ℝ) : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    (p.modG n : ℝ) ≤ c * (n * Real.log n) ∧
    (p.modQ n : ℝ) ≤ c * (n * Real.log n)

/-- Initial oracle gates before the loop, [3, Lemma 5.4]. -/
def SetupCost (p : Costs) (c : ℝ) : Prop :=
  ∀ n : ℕ, 4 ≤ n → (p.setup n : ℝ) ≤ c * (Real.sqrt n * n)

/-- Loop length at precision t, update gates, swap and fixed registers,
[3, Lemmas 4.1, 5.1 and 5.2, Algorithm 5.2]. -/
def RegevStepCost (p : Costs) (c : ℝ) : Prop :=
  (∀ t : ℕ, (p.rounds t : ℝ) ≤ c * t) ∧
  ∀ n : ℕ, 4 ≤ n →
    (p.op51 n : ℝ) ≤ c * ((p.modG n : ℝ) + n) ∧
    (p.op52 n : ℝ) ≤ c * ((p.modG n : ℝ) + n) ∧
    (p.swap n : ℝ) ≤ c * n ∧
    (p.registers n : ℝ) ≤ c * n

/-- Precision log₂ D for fixed accuracy parameter 50 and the gates of
preparation and Fourier transforms, [4, Lemma 3] and [2, Section 3]. -/
def SamplingCost (p : Costs) (c : ℝ) : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    (p.precision n : ℝ) ≤ c * Real.sqrt n ∧
    (p.transforms n : ℝ) ≤ c * (n * Real.log n)

/-- One iteration with W wires for the classical product. -/
def iteration (p : Costs) (n W : ℕ) : ℕ :=
  2 * p.op52 n + 2 * p.op51 n + 4 * p.revG W + p.swap n

/-- The extra k elements use a positive and a negative power per bit. -/
def gates (p : Costs) (n k d : ℕ) : ℕ :=
  p.setup n +
    (∑ _j ∈ Finset.range (p.rounds (p.precision n)),
      iteration p n (productWires p.mul p.div n d)) +
    2 * k * p.precision n * p.modG n + p.transforms n

/-- The modular multiplier, fixed registers, extra registers and
one dedicated reversible product workspace. -/
def qubits (p : Costs) (n k d : ℕ) : ℕ :=
  p.modQ n + p.registers n + (k + 2) * n + p.revQ (productWires p.mul p.div n d)

/-- One independent sample per dimension and four extra samples. -/
def calls (d k : ℕ) : ℕ := d + k + 4

def iterationFactor (a b c : ℝ) : ℝ :=
  4 * c * (c + 1) + 4 * c * wireFactor a b + c

def gateFactor (a b c : ℝ) : ℝ :=
  c + c * c * iterationFactor a b c + 4 * c * c + c

def qubitFactor (a b c : ℝ) : ℝ :=
  c + c + 4 + 2 * wireFactor a b

theorem scales {n : ℕ} (hn : 4 ≤ n) :
    1 ≤ Real.sqrt n ∧ (n : ℝ) ≤ n * Real.log n ^ 2 ∧
    (n : ℝ) * Real.log n ≤ n * Real.log n ^ 2 := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hs : 1 ≤ Real.sqrt n := by
    nlinarith [Real.sqrt_nonneg n, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hn0 : (0 : ℝ) ≤ n := by positivity
  refine ⟨hs, ?_, mul_le_mul_of_nonneg_left (by nlinarith) hn0⟩
  simpa using mul_le_mul_of_nonneg_left (show 1 ≤ Real.log n ^ 2 by nlinarith) hn0

theorem iteration_bound {p : Costs} {a b c : ℝ}
    (hR : ConversionCost p c) (hG : ModularCost p c) (hS : RegevStepCost p c)
    {n W : ℕ} (hn : 4 ≤ n) (hW : (W : ℝ) ≤ wireFactor a b * (n * Real.log n ^ 2)) :
    (iteration p n W : ℝ) ≤ iterationFactor a b c * (n * Real.log n ^ 2) := by
  obtain ⟨_, hnL, hL⟩ := scales hn
  have hc := hR.1
  have hg := (hG n hn).1.trans (mul_le_mul_of_nonneg_left hL hc)
  have hr := (hR.2 W).1.trans (mul_le_mul_of_nonneg_left hW hc)
  obtain ⟨h51, h52, hsw, _⟩ := hS.2 n hn
  have hOp := mul_le_mul_of_nonneg_left (add_le_add hg hnL) hc
  have hswap := hsw.trans (mul_le_mul_of_nonneg_left hnL hc)
  unfold iteration iterationFactor
  push_cast
  linarith only [h51.trans hOp, h52.trans hOp, hr, hswap]

set_option maxHeartbeats 800000 in
theorem sampler_bound {p : Costs} {a b c : ℝ}
    (hM : MultiplicationCost p.mul a) (hD : DivisionCost p.div b)
    (hR : ConversionCost p c) (hG : ModularCost p c) (hI : SetupCost p c)
    (hS : RegevStepCost p c) (hF : SamplingCost p c)
    {n k d : ℕ} (hn : 4 ≤ n) (hk : k ≤ 2) (hd : 1 ≤ d) (hdr : d ≤ ⌈Real.sqrt n⌉₊) :
    (gates p n k d : ℝ) ≤ gateFactor a b c * (Real.sqrt n * n) * Real.log n ^ 2 ∧
    (qubits p n k d : ℝ) ≤ qubitFactor a b c * n * Real.log n ^ 2 := by
  have hc := hR.1
  have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast hk
  obtain ⟨hs, hnL, hL⟩ := scales hn
  obtain ⟨ht, hf⟩ := hF n hn
  have hW := product_bound hM hD hn hd hdr
  have hi := iteration_bound hR hG hS hn hW
  constructor
  · have hround := (hS.1 (p.precision n)).trans (mul_le_mul_of_nonneg_left ht hc)
    have hloop := mul_le_mul hround hi (by positivity) (by positivity)
    have hg := (hG n hn).1.trans (mul_le_mul_of_nonneg_left hL hc)
    have he := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hk'
      (by norm_num : (0 : ℝ) ≤ 2)) ht (by positivity) (by norm_num)) hg
      (by positivity) (by positivity)
    have hinit := (hI n hn).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hnL (Real.sqrt_nonneg _)) hc)
    have hf' := hf.trans (mul_le_mul_of_nonneg_left hL hc)
    have hf'' := mul_le_mul_of_nonneg_right hs
      (show 0 ≤ c * (n * Real.log n ^ 2) by positivity)
    unfold gates gateFactor
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id]
    push_cast
    linarith only [hloop, he, hinit, hf', hf'']
  · have hq := (hG n hn).2.trans (mul_le_mul_of_nonneg_left hL hc)
    have hreg := (hS.2 n hn).2.2.2.trans (mul_le_mul_of_nonneg_left hnL hc)
    have hextra := mul_le_mul (show (k : ℝ) + 2 ≤ 4 by linarith) hnL
      (by positivity) (by norm_num)
    have hrev : (p.revQ (productWires p.mul p.div n d) : ℝ) ≤
        2 * (productWires p.mul p.div n d : ℝ) := by
      exact_mod_cast (hR.2 (productWires p.mul p.div n d)).2
    unfold qubits qubitFactor
    push_cast
    linarith only [hq, hreg, hextra, hrev, hW]

end
end U04CM
