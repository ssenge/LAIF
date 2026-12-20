import Mathlib
import U01C2_Cancel
import U01C2_Extract
import U01C2_Exponent

/-!
Labelled cycle sum with real coefficients: definitions.

Vertices are `Fin n`, `S` is the first part of a partition, `V1 = {u // u ∈ S}` and
`V2 = {u // u ∉ S}`.  The labels are the vertices of `V2` together with `mLab n` extra labels.
Arc weights are polynomials in an indeterminate `Y` with coefficients in a polynomial ring over
`ZMod 2` whose variables are indexed by arcs (and arcs with an extra label).  The weight of an
arc carrying the label set `inl X` is the sum over simple paths through exactly `X`; the weight of
an arc carrying a single extra label is the weight of one edge.  Walk weights replace simple
paths by walks of every length whose set of interior vertices is exactly `X`.
-/

open Finset
open scoped Classical

namespace U01LA

variable {n : ℕ}

/-- Index set of the edge variables: plain arcs and arcs carrying one of the extra labels. -/
abbrev Idx (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n × Fin n × Fin (U01C2.mLab n))

/-- The coefficient ring: polynomials in `Y` over polynomials in the edge variables. -/
abbrev Rg (n : ℕ) := Polynomial (MvPolynomial (Idx n) (ZMod 2))

/-- Variable index of an arc: the arc itself at the special vertex, the unordered pair elsewhere. -/
def ar (s u v : Fin n) : Fin n × Fin n :=
  if u = s ∨ v = s then (u, v) else (min u v, max u v)

/-- Edge variable of an arc. -/
noncomputable def xv (s u v : Fin n) : Rg n :=
  Polynomial.C (MvPolynomial.X (Sum.inl (ar s u v)))

/-- Edge variable of an arc carrying the extra label `d`. -/
noncomputable def xd (s u v : Fin n) (d : Fin (U01C2.mLab n)) : Rg n :=
  Polynomial.C (MvPolynomial.X (Sum.inr ((ar s u v).1, (ar s u v).2, d)))

/-- Weight of one edge: `Y` to the length times the edge variable. -/
noncomputable def ew (ℓ : Fin n → Fin n → ℕ) (s u v : Fin n) : Rg n :=
  Polynomial.X ^ ℓ u v * xv s u v

/-- Weight of one edge carrying an extra label. -/
noncomputable def ewd (ℓ : Fin n → Fin n → ℕ) (s u v : Fin n) (d : Fin (U01C2.mLab n)) : Rg n :=
  Polynomial.X ^ ℓ u v * xd s u v d

/-- Interior vertices of a vertex sequence `p 0, …, p (k+1)`. -/
def inner {k : ℕ} (p : Fin (k + 2) → Fin n) : Finset (Fin n) :=
  univ.image fun j : Fin k => p j.succ.castSucc

/-- `p` is a walk from `u` to `v` of `k + 1` edges in `G`. -/
def IsWalk (G : SimpleGraph (Fin n)) {k : ℕ} (p : Fin (k + 2) → Fin n) (u v : Fin n) : Prop :=
  p 0 = u ∧ p (Fin.last _) = v ∧ ∀ i : Fin (k + 1), G.Adj (p i.castSucc) (p i.succ)

/-- Product of the edge weights along a vertex sequence. -/
noncomputable def walkProd (ℓ : Fin n → Fin n → ℕ) (s : Fin n) {k : ℕ} (p : Fin (k + 2) → Fin n) :
    Rg n :=
  ∏ i : Fin (k + 1), ew ℓ s (p i.castSucc) (p i.succ)

/-- Sum over walks of `k + 1` edges from `u` to `v` whose interior vertex set is exactly `X`. -/
noncomputable def walkSum (G : SimpleGraph (Fin n)) (ℓ : Fin n → Fin n → ℕ) (s : Fin n) (k : ℕ)
    (X : Finset (Fin n)) (u v : Fin n) : Rg n :=
  ∑ p : Fin (k + 2) → Fin n, if IsWalk G p u v ∧ inner p = X then walkProd ℓ s p else 0

/-- Sum over simple paths from `u` to `v` of `k + 1` edges whose interior vertex set is exactly `X`. -/
noncomputable def pathSum (G : SimpleGraph (Fin n)) (ℓ : Fin n → Fin n → ℕ) (s : Fin n) (k : ℕ)
    (X : Finset (Fin n)) (u v : Fin n) : Rg n :=
  ∑ p : Fin (k + 2) → Fin n,
    if Function.Injective p ∧ IsWalk G p u v ∧ inner p = X then walkProd ℓ s p else 0

/-- The special vertex of a vertex set: its least element. -/
noncomputable def sOf [NeZero n] (S : Finset (Fin n)) : Fin n :=
  if h : S.Nonempty then S.min' h else 0

/-- The labels: the vertices outside `S` and `mLab n` extra labels. -/
abbrev Lb (n : ℕ) (S : Finset (Fin n)) := {u : Fin n // u ∉ S} ⊕ Fin (U01C2.mLab n)

/-- The label set is a set of plain labels, nonempty. -/
def IsL {S : Finset (Fin n)} (Z : Finset (Lb n S)) : Prop := Z.toRight = ∅ ∧ Z.toLeft.Nonempty

/-- The vertices of `Z.toLeft` as a set of vertices of `Fin n`. -/
def leftSet {S : Finset (Fin n)} (Z : Finset (Lb n S)) : Finset (Fin n) :=
  Z.toLeft.map (Function.Embedding.subtype _)

variable [NeZero n]

/-- Arc weight: the sum over simple paths through exactly the vertices of `Z` for a set of plain
labels, one edge weight for a single extra label, zero otherwise. -/
noncomputable def fy (G : SimpleGraph (Fin n)) (ℓ : Fin n → Fin n → ℕ) (S : Finset (Fin n))
    (u v : {x // x ∈ S}) (Z : Finset (Lb n S)) : Rg n :=
  (if IsL Z then pathSum G ℓ (sOf S) Z.toLeft.card (leftSet Z) u v else 0) +
  ∑ d : Fin (U01C2.mLab n),
    if Z = {Sum.inr d} then (if G.Adj u v then ewd ℓ (sOf S) u v d else 0) else 0

/-- Walk weight: a polynomial in the indeterminate `r` over the coefficient ring.  The diagonal
`u = v` carries no arc and has weight zero. -/
noncomputable def gy (G : SimpleGraph (Fin n)) (ℓ : Fin n → Fin n → ℕ) (S : Finset (Fin n))
    (u v : {x // x ∈ S}) (Z : Finset (Lb n S)) : Polynomial (Rg n) :=
  if u = v then 0 else
  (if IsL Z then
    ∑ k ∈ Finset.Icc Z.toLeft.card n,
      Polynomial.C (walkSum G ℓ (sOf S) k (leftSet Z) u v) * Polynomial.X ^ k
   else 0) +
  ∑ d : Fin (U01C2.mLab n),
    if Z = {Sum.inr d} then
      (if G.Adj u v then Polynomial.C (ewd ℓ (sOf S) u v d) * Polynomial.X else 0)
    else 0

end U01LA
