import QueryModel
import FourierDim.Basic

/-!
# Fourier dimensionality testing: model, tester and query answers

`f : F₂ⁿ → {−1, 1}`, `f̂(s) = 2⁻ⁿ Σ_y f(y) (−1)^{s·y}`, `μ(s) = f̂(s)²`. The tester is a program that sees
`f` only through the answers of two subroutines of [2] on the state `Σ_s f̂(s)|s⟩` with the strings outside
`W = span S` marked: amplitude estimation and capped exponential search with amplitude amplification.
-/

namespace FourierDim

open scoped ENNReal
open QueryModel QueryModel.Prog

/-- The group `F₂ⁿ`. -/
abbrev V (n : ℕ) := Fin n → ZMod 2

variable {n : ℕ}

/-- The sign `(−1)^a` for `a ∈ F₂`. -/
def sgn (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

/-- The character `(−1)^{s·y}`. -/
def chi (s y : V n) : ℝ := sgn (∑ i, s i * y i)

/-- Fourier coefficient. -/
noncomputable def fhat (f : V n → ℝ) (s : V n) : ℝ := (∑ y, f y * chi s y) / 2 ^ n

/-- Boolean functions with values `±1`. -/
def IsSign (f : V n → ℝ) : Prop := ∀ y, f y = 1 ∨ f y = -1

/-- Relative Hamming distance. -/
noncomputable def dist (f g : V n → ℝ) : ℝ := ((Finset.univ.filter fun y => f y ≠ g y).card : ℝ) / 2 ^ n

/-- Span of the Fourier support. -/
def fspan (g : V n → ℝ) : Submodule (ZMod 2) (V n) := Submodule.span (ZMod 2) {s | fhat g s ≠ 0}

/-- Fourier dimension at most `k`. -/
def FDimLE (g : V n → ℝ) (k : ℕ) : Prop := Module.finrank (ZMod 2) (fspan g) ≤ k

/-- Yes instances: within distance `αε` of a function of Fourier dimension at most `k`. -/
def YesInst (f : V n → ℝ) (k : ℕ) (α ε : ℝ) : Prop := ∃ g, IsSign g ∧ FDimLE g k ∧ dist f g ≤ α * ε

/-- No instances: at distance at least `ε` from every function of Fourier dimension at most `k`. -/
def NoInst (f : V n → ℝ) (k : ℕ) (ε : ℝ) : Prop := ∀ g, IsSign g → FDimLE g k → ε ≤ dist f g

open Classical in
/-- `μ(W̄)`, the Fourier mass outside `W`. -/
noncomputable def mass (f : V n → ℝ) (W : Submodule (ZMod 2) (V n)) : ℝ :=
  ∑ s, if s ∈ W then 0 else fhat f s ^ 2

open Classical in
/-- `μ` conditioned on the complement of `W`. -/
noncomputable def cond (f : V n → ℝ) (W : Submodule (ZMod 2) (V n)) (s : V n) : ℝ :=
  (if s ∈ W then 0 else fhat f s ^ 2) / mass f W

/-- The span of a list of samples. -/
abbrev lspan (S : List (V n)) : Submodule (ZMod 2) (V n) := Submodule.span (ZMod 2) {s | s ∈ S}

/-- The two subroutines: amplitude estimation with `M` iterations, and one capped run of the exponential
search for a string outside `span S`, built for marked mass at least `p`. -/
inductive Qry (n : ℕ) where
  | est (S : List (V n)) (M : ℕ)
  | samp (S : List (V n)) (p : ℝ)

/-- Answer types of the subroutines. -/
abbrev Ans (n : ℕ) : Qry n → Type
  | .est _ _ => ℝ
  | .samp _ _ => Option (V n)

/-- Query costs: `2M + 1` for amplitude estimation, `⌈c/√p⌉` for one capped search run. -/
noncomputable def qcost (c : ℝ) : Qry n → ℕ
  | .est _ M => 2 * M + 1
  | .samp _ p => ⌈c / Real.sqrt p⌉₊

/-- Amplitude estimation [2, Theorem 12] with `k = 1`: for `M ≥ 1` iterations the estimate `ã` of the
marked mass `a` satisfies `|ã − a| ≤ 2π √(a(1−a))/M + π²/M²` with probability at least `8/π²`. -/
def AESpec (f : V n → ℝ) (ans : (q : Qry n) → PMF (Ans n q)) : Prop :=
  ∀ (S : List (V n)) (M : ℕ), 1 ≤ M →
    (ans (.est S M)).toOuterMeasure {v : ℝ | ¬ |v - mass f (lspan S)| ≤
      2 * Real.pi * Real.sqrt (mass f (lspan S) * (1 - mass f (lspan S))) / M + Real.pi ^ 2 / M ^ 2}
      ≤ ENNReal.ofReal (1 - 8 / Real.pi ^ 2)

/-- Exponential search with amplitude amplification [2, Theorem 3], capped at twice its expected cost: if the
marked mass is at least `p > 0`, one run succeeds with probability `r ≥ 1/2`, and a successful run returns an
exact sample of `μ` conditioned on the marked strings. -/
def SearchSpec (f : V n → ℝ) (ans : (q : Qry n) → PMF (Ans n q)) : Prop :=
  ∀ (S : List (V n)) (p : ℝ), 0 < p → p ≤ mass f (lspan S) →
    ∃ r : ℝ, 1 / 2 ≤ r ∧ r ≤ 1 ∧
      (∀ s : V n, ans (.samp S p) (some s) = ENNReal.ofReal (r * cond f (lspan S) s)) ∧
      ans (.samp S p) none = ENNReal.ofReal (1 - r)

/-! ## The tester -/

/-- `N` independent runs of the same query. -/
def reps (q : Qry n) : ℕ → Prog (Qry n) (Ans n) (List (Ans n q))
  | 0 => .pure []
  | N + 1 => .query q fun r => (reps q N).bind fun l => .pure (r :: l)

/-- Search runs until `m` samples are found, using at most `N` runs. -/
def collect (S : List (V n)) (p : ℝ) : ℕ → ℕ → Prog (Qry n) (Ans n) (Option (List (V n)))
  | _, 0 => .pure (some [])
  | 0, _ + 1 => .pure none
  | N + 1, m + 1 => .query (.samp S p) fun r : Option (V n) =>
      match r with
      | some s => (collect S p N m).bind fun o => .pure (o.map (s :: ·))
      | none => collect S p N (m + 1)

/-- The median of a list of reals. -/
noncomputable def med (l : List ℝ) : ℝ :=
  if h : (l.toFinset.filter fun v => l.length < 2 * l.countP fun u => decide (u ≤ v)).Nonempty then
    (l.toFinset.filter fun v => l.length < 2 * l.countP fun u => decide (u ≤ v)).min' h
  else 0

/-- `Λ = max(4, 80αk)`. -/
noncomputable def Lam (α : ℝ) (k : ℕ) : ℝ := max 4 (80 * α * k)

/-- Iterations of one estimation run in phase A. -/
noncomputable def MA (L : ℝ) : ℕ := ⌈60 / Real.sqrt L⌉₊

/-- Number of estimation runs per round of phase A. -/
noncomputable def tD (k : ℕ) : ℕ := ⌈5 * Real.log (200 * (k + 1))⌉₊

/-- Number of search runs per round of phase A. -/
noncomputable def tS (k : ℕ) : ℕ := ⌈4 * Real.log (400 * (k + 1))⌉₊

/-- Phase A with threshold `L = Λε`; `none` means reject. -/
noncomputable def phaseA (k : ℕ) (L : ℝ) : ℕ → List (V n) → Prog (Qry n) (Ans n) (Option (List (V n)))
  | 0, _ => .pure none
  | fuel + 1, S => (reps (.est S (MA L)) (tD k)).bind fun l : List ℝ =>
      if tD k ≤ 2 * l.countP (fun v => decide (3 * L / 4 ≤ v)) then
        (collect S (L / 2) (tS k) 1).bind fun o =>
          match o with
          | some [s] =>
              if Module.finrank (ZMod 2) (lspan (s :: S)) ≤ k then phaseA k L fuel (s :: S) else .pure none
          | _ => .pure none
      else .pure (some S)

/-- Number of conditioned samples in phase B: `m = ⌈128 Λ k x⁻² ln(eΛ/x)⌉`. -/
noncomputable def mB (k : ℕ) (α : ℝ) : ℕ :=
  ⌈128 * Lam α k * k / (1 - 2 * α) ^ 2 * Real.log (Real.exp 1 * Lam α k / (1 - 2 * α))⌉₊

/-- Iterations of one estimation run in phase B. -/
noncomputable def MB (α ε : ℝ) : ℕ := ⌈60 / ((1 - 2 * α) * Real.sqrt ε)⌉₊

/-- Some `V` with `dim(W + V) ≤ k` has at most `τ` samples outside `W + V`. -/
def Fits (k : ℕ) (S l : List (V n)) (τ : ℝ) : Prop :=
  ∃ U : Submodule (ZMod 2) (V n), Module.finrank (ZMod 2) ↥(lspan S ⊔ U) ≤ k ∧
    ∃ _ : DecidablePred (· ∈ lspan S ⊔ U), (l.countP (fun s => decide (s ∉ lspan S ⊔ U)) : ℝ) ≤ τ

open Classical in
/-- The tester. `true` means accept. It depends on `k`, `α`, `ε` only; `f` enters through the answers. -/
noncomputable def tester (n k : ℕ) (α ε : ℝ) : Prog (Qry n) (Ans n) Bool :=
  (phaseA k (Lam α k * ε) (k + 1) []).bind fun r =>
    match r with
    | none => .pure false
    | some S => (reps (.est S (MB α ε)) 25).bind fun l : List ℝ =>
        if med l ≤ (1 + 2 * α) * ε then .pure true
        else (collect S (7 * ε / 8) (4 * mB k α) (mB k α)).bind fun o =>
          match o with
          | none => .pure false
          | some l' => .pure (decide (Fits k S l' ((1 + 2 * α) * (ε / med l) * mB k α)))

end FourierDim
