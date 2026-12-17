import U10T1_Reg
import U10T1_Diag
import U10T1_FanOut

/-!
# Templates, the record-phase property RP_j, and the statements used about them

* `Template`: a multitape machine with boundary states, symbol coding and input/output layout.
* `RP`: the record-phase property of a template for a function `g` (phases, windows of blocks,
  budgets, widths, correctness).  Satisfied by an oblivious machine; it is the named assumption.
* `PhaseCircuitStatement`: the content of the written Lemma 5 (circuits for the phase maps of size
  `c₁ τ log (c₇ τ)`).
* `mulFn`: the product of two `n`-bit numbers, `ComputesFn`: a circuit computes a function.
-/

namespace U10T1

/-- A machine together with boundary states, symbol coding of bits and the layout of inputs and
outputs for each input length `n`. -/
structure Template (d : ℕ) (Q Γ : Type) where
  M : TM d Q Γ
  Qb : Q → Bool
  blank : Γ
  enc : Bool → Γ
  dec : Γ → Bool
  enc_inj : Function.Injective enc
  inLoc : ℕ → ℕ → Fin d × ℤ
  outLoc : ℕ → ℕ → Fin d × ℤ
  h0 : ℕ → Fin d → ℤ
  inLoc_inj : ∀ n k k', k < 2 * n → k' < 2 * n → inLoc n k = inLoc n k' → k = k'

variable {d : ℕ} {Q Γ : Type}

/-- Initial configuration on the input bits `x 0, ..., x (2n-1)`: input cell `k` holds the symbol of
`x k`, every other cell is blank, the heads are at their start positions. -/
noncomputable def Template.init (T : Template d Q Γ) (n : ℕ) (x : ℕ → Bool) : Cfg d Q Γ :=
  ⟨T.M.q0, fun i u => if h : ∃ k, k < 2 * n ∧ T.inLoc n k = (i, u)
      then T.enc (x (Classical.choose h)) else T.blank, T.h0 n⟩

/-- The configurations at the phase boundaries, with phase budgets `τ`. -/
noncomputable def Template.bnd (T : Template d Q Γ) (n : ℕ) (τ : ℕ → ℕ) (x : ℕ → Bool) :
    ℕ → Cfg d Q Γ
  | 0 => T.init n x
  | p + 1 => pcfg T.M T.Qb (T.bnd n τ x p) (τ p)

/-- The window consisting of `r₀` blocks of width `w` starting at block `b`. -/
def winOf (w r₀ : ℕ) (b : ℤ) : Finset ℤ := Finset.Ico ((w : ℤ) * b) ((w : ℤ) * (b + r₀))

lemma winOf_card (w r₀ : ℕ) (b : ℤ) : (winOf w r₀ b).card = w * r₀ := by
  simp [winOf]
  have : (w : ℤ) * (b + r₀) - w * b = (w * r₀ : ℕ) := by push_cast; ring
  rw [this]; omega

/-- Record-phase property RP_j of a template, for a function `g` of the `2n` input bits to the `2n`
output bits.  For all large `n` there are a block width `w`, a number `P` of phases, block positions of
the windows and budgets `τ_p` (all independent of the input) such that on every input: each phase
reaches its boundary state within `τ_p` steps with all heads inside the window of `r₀` blocks
(including start and end); `w ≤ τ_p ≤ c_τ w²`; the budgets sum to at most `C n (1 + log n)^{θ_j}`;
`1 ≤ w ≤ c_w log n`; after the last phase the output cells hold the symbols of `g`. -/
def RP (T : Template d Q Γ) (g : ℕ → (ℕ → Bool) → ℕ → Bool) (j : ℕ) : Prop :=
  ∃ (N r₀ cτ cw : ℕ) (C : ℝ), ∀ n ≥ N, ∃ (w P : ℕ) (b : ℕ → Fin d → ℤ) (τ : ℕ → ℕ),
    1 ≤ w ∧ (w : ℝ) ≤ cw * lg n ∧
    (∀ p < P, w ≤ τ p ∧ τ p ≤ cτ * w ^ 2) ∧
    (((∑ p ∈ Finset.range P, τ p : ℕ) : ℝ) ≤ C * n * (1 + lg n) ^ theta j) ∧
    (∀ x : ℕ → Bool, ∀ p < P,
       pdone T.M T.Qb (T.bnd n τ x p) (τ p) = true ∧
       ∀ s ≤ τ p, ∀ i, (pcfg T.M T.Qb (T.bnd n τ x p) s).head i ∈ winOf w r₀ (b p i)) ∧
    (∀ x : ℕ → Bool, ∀ k < 2 * n,
       T.dec ((T.bnd n τ x P).tape (T.outLoc n k).1 (T.outLoc n k).2) = g n x k)

variable [DecidableEq Q] [DecidableEq Γ] [Fintype Q] [Fintype Γ]

/-- Content of the written Lemma 5.  For every number `r₀` of blocks there are constants `c₁, c₇` such
that for every window with at most `r₀ τ` cells per tape the phase map of the machine, on
the encodings of configurations whose phase of at most `τ` steps stays in the window and reaches the
boundary, has a circuit of size at most `c₁ τ log (c₇ τ)`.  (Proof in the written version: an
auxiliary machine reading the head marks and an oblivious two-tape simulation of it, unrolled
cell by cell.) -/
def PhaseCircuitStatement (M : TM d Q Γ) (Qb : Q → Bool) : Prop :=
  ∀ r₀ : ℕ, ∃ c₁ c₇ : ℕ, 2 ≤ c₇ ∧ ∀ (W : Fin d → Finset ℤ) (τ : ℕ), 1 ≤ τ →
    (∀ i, (W i).card ≤ r₀ * τ) →
    ∃ C : Circuit (winRegs (Q := Q) (Γ := Γ) W).length, C.WF ∧
      C.outs.length = (winRegs (Q := Q) (Γ := Γ) W).length ∧
      (C.size : ℝ) ≤ c₁ * τ * Real.logb 2 (c₇ * τ) ∧
      ∀ (c : Cfg d Q Γ) (x : ℕ → Bool), (∀ s ≤ τ, ∀ i, (pcfg M Qb c s).head i ∈ W i) →
        pdone M Qb c τ = true →
        C.eval ((winRegs (Q := Q) (Γ := Γ) W).map (encCfg c x)) =
          (winRegs (Q := Q) (Γ := Γ) W).map (encCfg (pcfg M Qb c τ) x)

/-- The integer with bits `x a, ..., x (a+len-1)`, least significant first. -/
def natOf (x : ℕ → Bool) (a len : ℕ) : ℕ :=
  ∑ k ∈ Finset.range len, if x (a + k) then 2 ^ k else 0

/-- Product of the numbers `x_0..x_{n-1}` and `x_n..x_{2n-1}`, bit `k` of the `2n`-bit product. -/
def mulFn (n : ℕ) (x : ℕ → Bool) (k : ℕ) : Bool := (natOf x 0 n * natOf x n n).testBit k

/-- A circuit with `2n` inputs computes the function `g n`: it has `2n` outputs, equal to the bits
`g n x 0, ..., g n x (2n-1)` on the input bits `x 0, ..., x (2n-1)`. -/
def ComputesFn (n : ℕ) (g : ℕ → (ℕ → Bool) → ℕ → Bool) (C : Circuit (2 * n)) : Prop :=
  C.outs.length = 2 * n ∧
    ∀ x : ℕ → Bool, C.eval ((List.range (2 * n)).map x) = (List.range (2 * n)).map (g n x)

end U10T1
