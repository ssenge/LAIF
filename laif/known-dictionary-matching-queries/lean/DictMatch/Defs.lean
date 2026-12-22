import KnownPattern.Dict

/-!
# Definitions for dictionary matching with a known dictionary (README sections 1 to 3)

Strings are maps `ℕ → α`; a pattern of length `m` is read on `[0, m)`. A block is the set of starts
`[b, b + w) ∩ [0, n - m]`, with `s = b + w - 1` and `L = m - w + 1`, so that `L + w = m + 1` and every start of the
block covers the common part `x[s, s + L)`.

* `OccAt x y m t`: the pattern `y` occurs in `x` at `t`.
* `IsLam`, `IsRho`: the break `λ` and the break `ρ` of the README (`none` stands for `-∞` and `∞`).
* `IsMaxRun`: `[ℓ, r)` is a maximal interval of `[0, m]` on which `y` has period `q` and which contains `[lo, hi)`.
-/

namespace DictMatch

open KnownPattern

variable {α : Type*}

/-- The pattern `y` of length `m` occurs in `x` at `t`. -/
def OccAt (x y : ℕ → α) (m t : ℕ) : Prop := ∀ k < m, x (t + k) = y k

/-- `j` is a break of `x` for the period `q`. -/
def Break (x : ℕ → α) (q j : ℕ) : Prop := x j ≠ x (j + q)

/-- Block width `w = max 1 ⌊m/4⌋`. -/
def blockW (m : ℕ) : ℕ := max 1 (m / 4)

/-- `lam` is the largest break of `x` in `[s - m, s)` (`none`: there is none, that is `λ = -∞`). -/
def IsLam (x : ℕ → α) (q s m : ℕ) : Option ℕ → Prop
  | some l => Break x q l ∧ s ≤ l + m ∧ l < s ∧ ∀ j, l < j → j < s → ¬ Break x q j
  | none => ∀ j, s ≤ j + m → j < s → ¬ Break x q j

/-- `rho` is the least `j ∈ [s + L, min n (s + L + m))` with `x j ≠ x (j - q)` (`none`: there is none). -/
def IsRho (x : ℕ → α) (q s L m n : ℕ) : Option ℕ → Prop
  | some r => s + L ≤ r ∧ r < n ∧ r < s + L + m ∧ x r ≠ x (r - q) ∧ ∀ j, s + L ≤ j → j < r → x j = x (j - q)
  | none => ∀ j, s + L ≤ j → j < n → j < s + L + m → x j = x (j - q)

/-- `[ℓ, r) ⊆ [0, m]` is a maximal interval on which `y` has period `q`, and it contains `[lo, hi)`, where
`q ≤ hi - lo`. -/
def IsMaxRun (y : ℕ → α) (q m lo hi ℓ r : ℕ) : Prop :=
  ℓ ≤ lo ∧ hi ≤ r ∧ r ≤ m ∧ HasPeriod y ℓ r q ∧ (0 < ℓ → y (ℓ - 1) ≠ y (ℓ - 1 + q)) ∧
    (r < m → y (r - q) ≠ y r)

/-- The left condition of Lemma 1. -/
def LeftOK (x y : ℕ → α) (lam : Option ℕ) (t ℓ : ℕ) : Prop :=
  (0 < ℓ ∧ lam = some (t + ℓ - 1) ∧ ∀ k < ℓ, x (t + k) = y k) ∨
    (ℓ = 0 ∧ (lam = none ∨ ∃ l, lam = some l ∧ l < t))

/-- The right condition of Lemma 1. -/
def RightOK (x y : ℕ → α) (rho : Option ℕ) (t r m : ℕ) : Prop :=
  (r < m ∧ rho = some (t + r) ∧ ∀ k, r ≤ k → k < m → x (t + k) = y k) ∨
    (r = m ∧ (rho = none ∨ ∃ p, rho = some p ∧ t + m ≤ p))

end DictMatch
