import WildQuery.Comb

/-!
# The lower bound of Corollary 2

An explicit unitary query model for bit texts: the state space has basis `(j, a, z)` (index, answer bit, workspace),
the oracle of the text `x` maps `(j, a, z)` to `(j, a xor x_j, z)`, an algorithm with `T` queries applies the
unitaries `U₀, O, U₁, O, …, O, U_T` to a fixed basis state, and accepts with the probability that a measurement lands
in a fixed set. `OrLB D` is the cited lower bound for the search of a one among `n'` bits ([1, Proposition 2] with
pattern of length one): every algorithm that decides with error `1/3` whether `x` has a one among its first `n'`
positions makes at least `√n' / D` queries. The reduction from the pattern `c ?^k` and the equivalence of the
occurrence conditions are proved here.
-/

namespace WildQuery

open KnownPattern Matrix

section Model

variable (N : ℕ) (Z : Type) [Fintype Z] [DecidableEq Z]

/-- Basis states of the query algorithm with index capacity `N` and workspace `Z`. -/
abbrev QSt : Type := Fin N × Bool × Z

/-- A quantum query algorithm with `T` queries: unitaries, a start state and an accepting set. -/
structure QAlg where
  T : ℕ
  U : ℕ → Matrix.unitaryGroup (QSt N Z) ℂ
  init : QSt N Z
  acc : Finset (QSt N Z)

variable {N Z}

/-- The query oracle of the bit text `x` (positions are read at the index register). -/
def qOracle (x : ℕ → Bool) (v : QSt N Z → ℂ) : QSt N Z → ℂ :=
  fun s => v (s.1, xor s.2.1 (x s.1.val), s.2.2)

/-- The state after the `t`-th unitary: `U₀ e`, then alternately the oracle and a unitary. -/
noncomputable def qState (A : QAlg N Z) (x : ℕ → Bool) : ℕ → (QSt N Z → ℂ)
  | 0 => (A.U 0 : Matrix (QSt N Z) (QSt N Z) ℂ) *ᵥ Pi.single A.init 1
  | t + 1 => (A.U (t + 1) : Matrix (QSt N Z) (QSt N Z) ℂ) *ᵥ qOracle x (qState A x t)

/-- The acceptance probability. -/
noncomputable def qAcc (A : QAlg N Z) (x : ℕ → Bool) : ℝ :=
  ∑ s ∈ A.acc, ‖qState A x A.T s‖ ^ 2

end Model

/-- The cited lower bound for the search of a one among the first `n'` bits, with constant `D`. -/
def OrLB (D : ℝ) : Prop :=
  0 < D ∧ ∀ (n' N : ℕ) (Z : Type) [Fintype Z] [DecidableEq Z] (A : QAlg N Z), 1 ≤ n' → n' ≤ N →
    (∀ x : ℕ → Bool, (∀ j, n' ≤ j → x j = false) →
      ((∃ j, j < n' ∧ x j = true) → 2 / 3 ≤ qAcc A x) ∧
      ((¬ ∃ j, j < n' ∧ x j = true) → qAcc A x ≤ 1 / 3)) →
    Real.sqrt n' ≤ D * A.T

/-- The algorithm decides, with error at most `1/3`, whether the pattern `P` of length `m` occurs in a text of
length `n`. -/
def DecidesPattern {N : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] (A : QAlg N Z) (P : ℕ → Option Bool)
    (m n : ℕ) : Prop :=
  ∀ x : ℕ → Bool, ((∃ t, t + m ≤ n ∧ WOcc x P m t) → 2 / 3 ≤ qAcc A x) ∧
    ((¬ ∃ t, t + m ≤ n ∧ WOcc x P m t) → qAcc A x ≤ 1 / 3)

/-- The pattern `c ?^k` with `c = true`. -/
def starPat (k : ℕ) : ℕ → Option Bool := fun i => if i = 0 then some true else none

theorem starPat_wild (k : ℕ) : wildCount (starPat k) (k + 1) = k := by
  classical
  unfold wildCount
  have : (Finset.range (k + 1)).filter (fun i => starPat k i = none) = Finset.Ico 1 (k + 1) := by
    ext i
    by_cases h : i = 0 <;> simp [starPat, h] <;> omega
  rw [this]; simp

theorem starPat_occ (k : ℕ) (x : ℕ → Bool) (t : ℕ) : WOcc x (starPat k) (k + 1) t ↔ x t = true := by
  constructor
  · intro h
    have := h 0 (by omega) true (by simp [starPat])
    simpa using this
  · intro h i hi c hc
    by_cases hi0 : i = 0
    · subst hi0; simp [starPat] at hc; simpa [← hc] using h
    · simp [starPat, hi0] at hc

/-- **Corollary 2, lower bound.** An algorithm in the explicit unitary model that decides with error `1/3` whether
`c ?^k` occurs in a text of length `n` makes at least `√(n - k) / D` queries, given the cited bound `OrLB D`. -/
theorem cor2_lower {D : ℝ} (hD : OrLB D) {k n N : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]
    (A : QAlg N Z) (hn : k + 1 ≤ n) (hN : n ≤ N) (hA : DecidesPattern A (starPat k) (k + 1) n) :
    Real.sqrt ((n - k : ℕ) : ℝ) ≤ D * A.T := by
  refine hD.2 (n - k) N Z A (by omega) (by omega) (fun x _ => ?_)
  have e : (∃ t, t + (k + 1) ≤ n ∧ WOcc x (starPat k) (k + 1) t) ↔ ∃ j, j < n - k ∧ x j = true := by
    constructor
    · rintro ⟨t, ht, h⟩; exact ⟨t, by omega, (starPat_occ k x t).1 h⟩
    · rintro ⟨j, hj, h⟩; exact ⟨j, by omega, (starPat_occ k x j).2 h⟩
  constructor
  · intro h; exact (hA x).1 (e.2 h)
  · intro h; exact (hA x).2 (fun h' => h (e.1 h'))

end WildQuery
