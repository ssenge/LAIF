import Mathlib
import Histogram.Model
import Histogram.Upper

/-!
# Lower bound: any approximation factor, two distinct heights

A quantum query algorithm on `n` bits is an explicit unitary circuit: a register with basis `Fin n × Bool × Fin d`
(index, answer bit, workspace), unitaries `U₀, U₁, …`, a starting basis state and an output map on basis states.
The query is the permutation `|i, b, w⟩ ↦ |i, b ⊕ xᵢ, w⟩`; after `T` queries the output is read in the basis.
The heights of the histogram are the input bits themselves, so the same oracle returns one height.

The cited lower bound `ORLowerBound` (the OR of `n` bits needs `Ω(√n)` queries) is the only hypothesis.
-/

namespace Histogram

open Finset Matrix
open scoped Classical

/-- Basis of the register: index, answer bit, workspace. -/
abbrev Reg (n d : ℕ) := Fin n × Bool × Fin d

/-- The query `|i, b, w⟩ ↦ |i, b ⊕ xᵢ, w⟩` applied to a state vector (a permutation of the basis). -/
def oracleVec {n d : ℕ} (x : Fin n → Bool) (v : Reg n d → ℂ) : Reg n d → ℂ :=
  fun s => v (s.1, xor s.2.1 (x s.1), s.2.2)

/-- A quantum query algorithm with output in `α`: unitaries, a starting basis state, an output on basis states. -/
structure QAlg (n d : ℕ) (α : Type) where
  U : ℕ → Matrix.unitaryGroup (Reg n d) ℂ
  init : Reg n d
  out : Reg n d → α

/-- The state after `k` queries on the input bits `x`: `ψ₀ = U₀ |init⟩`, `ψ_{k+1} = U_{k+1} O_x ψ_k`. -/
noncomputable def QAlg.run {n d : ℕ} {α : Type} (A : QAlg n d α) (x : Fin n → Bool) : ℕ → (Reg n d → ℂ)
  | 0 => (A.U 0 : Matrix (Reg n d) (Reg n d) ℂ) *ᵥ Pi.single A.init 1
  | k + 1 => (A.U (k + 1) : Matrix (Reg n d) (Reg n d) ℂ) *ᵥ oracleVec x (A.run x k)

/-- Probability that the output after `T` queries satisfies `P`. -/
noncomputable def QAlg.prob {n d : ℕ} {α : Type} (A : QAlg n d α) (x : Fin n → Bool) (T : ℕ) (P : α → Prop) : ℝ :=
  ∑ s, if P (A.out s) then ‖A.run x T s‖ ^ 2 else 0

/-- Post-processing of the output. -/
def QAlg.mapOut {n d : ℕ} {α β : Type} (A : QAlg n d α) (f : α → β) : QAlg n d β :=
  { U := A.U, init := A.init, out := fun s => f (A.out s) }

theorem QAlg.run_mapOut {n d : ℕ} {α β : Type} (A : QAlg n d α) (f : α → β) (x : Fin n → Bool) (k : ℕ) :
    (A.mapOut f).run x k = A.run x k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [QAlg.run, ih]; rfl

/-- The OR of the bits. -/
def orBits {n : ℕ} (x : Fin n → Bool) : Bool := decide (∃ i, x i = true)

/-- **Cited lower bound** (the OR of `n` bits needs `Ω(√n)` quantum queries, bounded error `1/3`):
every `T`-query algorithm that outputs `OR x` with probability at least `2/3` on every `x` has `c₀ √n ≤ T`. -/
def ORLowerBound (c₀ : ℝ) : Prop :=
  ∀ (n d T : ℕ) (A : QAlg n d Bool), (∀ x : Fin n → Bool, 2 / 3 ≤ A.prob x T (fun b => b = orBits x)) →
    c₀ * Real.sqrt n ≤ T

/-- The histogram whose heights are the bits `x` (heights in `{0, 1}`). -/
noncomputable def hist {n : ℕ} (x : Fin n → Bool) : ℤ → ℝ :=
  fun i => if hi : 0 ≤ i ∧ i < n then (if x ⟨i.toNat, by omega⟩ = true then 1 else 0) else 0

theorem hist_nonneg {n : ℕ} (x : Fin n → Bool) (i : ℤ) : 0 ≤ hist x i := by
  unfold hist; split_ifs <;> norm_num

theorem hist_fin {n : ℕ} (x : Fin n → Bool) (i : Fin n) : hist x (i : ℤ) = if x i = true then 1 else 0 := by
  unfold hist
  rw [dif_pos ⟨by omega, by exact_mod_cast i.2⟩]
  simp

/-- With heights in `{0, 1}`: `OPT > 0` exactly when some bit is `1`. -/
theorem OPT_pos_iff {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) : 0 < OPT (hist x) n ↔ orBits x = true := by
  unfold orBits
  rw [decide_eq_true_iff]
  constructor
  · intro hpos
    by_contra hc
    push_neg at hc
    have := OPT_eq_zero (h := hist x) hn (fun i _ _ => hist_nonneg x i) (fun i hi0 hi1 => by
      have := hist_fin x ⟨i.toNat, by omega⟩
      simp only [Fin.val_mk, Int.toNat_of_nonneg hi0] at this
      rw [this]
      have := hc ⟨i.toNat, by omega⟩
      simp [Bool.not_eq_true] at this
      simp [this])
    linarith
  · rintro ⟨i, hi⟩
    have := OPT_ge_max (h := hist x) (n := n) (i := (i : ℤ)) (by omega) (by exact_mod_cast i.2)
    rw [hist_fin, if_pos hi] at this
    linarith

theorem QAlg.prob_mono {n d : ℕ} {α : Type} (A : QAlg n d α) (x : Fin n → Bool) (T : ℕ) {P Q : α → Prop}
    (h : ∀ a, P a → Q a) : A.prob x T P ≤ A.prob x T Q := by
  unfold QAlg.prob
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases hp : P (A.out s)
  · rw [if_pos hp, if_pos (h _ hp)]
  · rw [if_neg hp]; split_ifs <;> positivity

/-- **Lower bound** (README, `H = 2`). If a `T`-query algorithm on `n ≥ 1` bit histograms outputs, with
probability at least `2/3` on every input, a value in `[OPT / α, OPT]` for some factor `α ≥ 1`, then
`c₀ √n ≤ T`, given the cited bound for the OR. -/
theorem lower_bound {c₀ : ℝ} (hOR : ORLowerBound c₀) {α : ℝ} (hα : 1 ≤ α) {n d T : ℕ} (hn : 1 ≤ n)
    (A : QAlg n d ℝ)
    (hA : ∀ x : Fin n → Bool, 2 / 3 ≤ A.prob x T (fun v => OPT (hist x) n / α ≤ v ∧ v ≤ OPT (hist x) n)) :
    c₀ * Real.sqrt n ≤ T := by
  refine hOR n d T (A.mapOut fun v => decide (0 < v)) fun x => ?_
  refine (hA x).trans ?_
  have hα0 : 0 < α := by linarith
  have hOPT0 : 0 ≤ OPT (hist x) n := OPT_nonneg hn fun i _ _ => hist_nonneg x i
  refine le_trans (QAlg.prob_mono A x T (Q := fun v => decide (0 < v) = orBits x) ?_) (le_of_eq (by
    unfold QAlg.prob; simp only [QAlg.run_mapOut]
    exact Finset.sum_congr rfl fun s _ => by simp only [QAlg.mapOut]; congr))
  rintro v ⟨h1, h2⟩
  show decide (0 < v) = orBits x
  by_cases ho : orBits x = true
  · have hp := (OPT_pos_iff hn x).2 ho
    rw [ho]
    have : 0 < v := lt_of_lt_of_le (div_pos hp hα0) h1
    simp [this]
  · have hp : ¬ 0 < OPT (hist x) n := fun h => ho ((OPT_pos_iff hn x).1 h)
    have : ¬ 0 < v := fun h => hp (lt_of_lt_of_le h h2)
    simp only [Bool.not_eq_true] at ho
    rw [ho]; simp [this]

end Histogram
