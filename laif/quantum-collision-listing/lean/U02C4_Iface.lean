import CollListG

/-!
# Interface for the expected cost of one search

Defines the query price parameters `Prm`, the deterministic query cost `gcost` on `GQ`,
the upstream level interface `I_Level`, the level threshold `searchThreshold`, and the
search expected-cost interface `I_Search`.
-/

namespace U02C4

open QueryModel QueryModel.Prog CollList CollListMain CollListG
open scoped ENNReal

/-- Cost parameters in the priced query model: level step price `κ`, Grover search price `B`,
radix-tree setup price `C₁`, and classical sampling price `T₁`. -/
structure Prm where
  κ : ℕ
  B : ℕ
  C₁ : ℕ
  T₁ : ℕ

/-- Deterministic query cost function on `GQ α β` for parameters `P`, classical test sample
count `mT`, certification repetition count `mC`, and stage subset-size schedule `rr`.
Adapted to explicit `{α β : Type} [DecidableEq α] [DecidableEq β]` binders and explicit
parenthesization of the sum in the Grover branch. -/
noncomputable def gcost {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (P : Prm) (mT mC : ℕ) (rr : ℕ → ℕ) : GQ α β → ℕ
  | .lvl q      => levelCost P.κ q
  | .test _ i   => mT * (P.T₁ * rr i)
  | .setup _ i  => P.C₁ * rr i
  | .grover D U => P.B * ((∑ u ∈ U, Nat.sqrt (D.card * (cls D f u).card)) + Nat.sqrt D.card + 1)
  | .cert D s i => mC * levelCost P.κ ⟨D, s, i⟩
  | .read D     => D.card

/-- Combined level specification for the phase-estimation search iterate [3]:
the level success bound `PhaseSearchSpec` and extraction soundness `LevelSound`. -/
def I_Level {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (aL : LQ α → PMF (Option (Finset α))) : Prop :=
  PhaseSearchSpec f aL ∧ LevelSound f aL

open Classical in
/-- The least level index `i` at which `2^{-i} < arcsin(√ε) / 4` for `ε = markedFrac f D s`,
or `0` when `ε ≤ 0`. -/
noncomputable def searchThreshold {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (D : Finset α) (s : ℕ) : ℕ :=
  if h : 0 < markedFrac f D s then
    Nat.find (exists_pow_lt_of_lt_one
      (show (0 : ℝ) < Real.arcsin (Real.sqrt (markedFrac f D s)) / 4 by
        have hpos : 0 < Real.arcsin (Real.sqrt (markedFrac f D s)) :=
          Real.arcsin_pos.2 (Real.sqrt_pos.2 h)
        linarith)
      (by norm_num : (1 / 2 : ℝ) < 1))
  else 0

/-- Expected cost bound for one search `searchP D s I` under `ansG` and `gcost`.
For any domain `D`, subset size `s` with `2 ≤ s ≤ D.card`, and top level `I`, whenever
`0 < ε ≤ 1/2` for `ε = markedFrac f D s`, the expected cost is at most the phase-estimation
level bound plus the certification branch weighted by `(2/3)^(2 (I + 1 - i₁))`, where
`i₁ = searchThreshold f D s` and `I + 1 - i₁` is the number of levels in `{1, ..., I}` at or
above `i₁`. Adapted from the untyped sketch to explicit `{α β : Type} [DecidableEq α] [DecidableEq β]`
binders, direct `(D, s, I)` hypotheses, and the exact certification exponent `2 * (I + 1 - i₁)`. -/
def I_Search {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β)
    (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (P : Prm) (rr : ℕ → ℕ) (mT mC : ℕ) : Prop :=
  ∀ (D : Finset α) (s I : ℕ),
    2 ≤ s → s ≤ D.card →
    0 < markedFrac f D s → markedFrac f D s ≤ 1 / 2 →
    expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr) (searchP D s I) ≤
      ENNReal.ofReal
        (136 * (P.κ : ℝ) * (Real.sqrt s + 1) / Real.sqrt (markedFrac f D s) +
          (2 / 3 : ℝ) ^ (2 * (I + 1 - searchThreshold f D s)) *
            (mC : ℝ) * (P.κ : ℝ) * (2 : ℝ) ^ I * (Real.sqrt s + 1))

end U02C4
