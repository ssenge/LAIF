import Mathlib
import U01C3_Rev

/-!
# Walks, terms and the polynomial of a run

Positions are `Fin k`. A walk starts at `s`, follows edges and avoids the pattern
`w i = w (i+2) ∈ V2`, `w (i+1) ∈ V1`. A term is a walk with injective labellings `f` of its
`V1`-positions by `0..k1-1` and `g` of its `V2V2`-steps by `0..l2-1` (labels are stored as
natural numbers, equal to `k1` resp. `l2` off the labelled positions). The polynomial of a run is
the sum of the monomials of all terms.
-/

open Finset

namespace U01C3

open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Variables: `x_e` for edges, `y_{v,j}` for `v ∈ V1`, `z_{e,j}` for edges inside `V2`. -/
abbrev Var (V : Type*) := Sym2 V ⊕ (V × ℕ) ⊕ (Sym2 V × ℕ)

/-- The next position (itself at the last position). -/
def nx {k : ℕ} (i : Fin k) : Fin k := if h : i.val + 1 < k then ⟨i.val + 1, h⟩ else i

/-- Positions that start a step. -/
def Steps (k : ℕ) : Finset (Fin k) := univ.filter (fun i => i.val + 1 < k)

/-- The edge of step `i`. -/
def edge {k : ℕ} (w : Fin k → V) (i : Fin k) : Sym2 V := s(w i, w (nx i))

/-- Positions in `V1`. -/
def Aset {k : ℕ} (V1 : Finset V) (w : Fin k → V) : Finset (Fin k) := univ.filter (fun i => w i ∈ V1)

/-- Steps with both ends in `V2`. -/
def Bset {k : ℕ} (V1 : Finset V) (w : Fin k → V) : Finset (Fin k) :=
  (Steps k).filter (fun i => ∀ v ∈ edge w i, v ∉ V1)

/-- A walk of length `k` from `s`. -/
def IsWalk (G : SimpleGraph V) (s : V) {k : ℕ} (w : Fin k → V) : Prop :=
  (∀ i : Fin k, i.val = 0 → w i = s) ∧ ∀ i ∈ Steps k, G.Adj (w i) (w (nx i))

/-- No pattern `w i = w (i+2) ∈ V2` with `w (i+1) ∈ V1`. -/
def FFree (V1 : Finset V) {k : ℕ} (w : Fin k → V) : Prop :=
  ∀ i ∈ Steps k, nx i ∈ Steps k → ¬ (w i = w (nx (nx i)) ∧ w i ∉ V1 ∧ w (nx i) ∈ V1)

/-- Labelling: values below `m` on `S`, equal to `m` off `S`, injective on `S`. -/
def NormInj {k : ℕ} (S : Finset (Fin k)) (m : ℕ) (f : Fin k → ℕ) : Prop :=
  (∀ i ∈ S, f i < m) ∧ (∀ i ∉ S, f i = m) ∧ Set.InjOn f S

/-- The exponent vector of a term. -/
noncomputable def mu {k : ℕ} (V1 : Finset V) (w : Fin k → V) (f g : Fin k → ℕ) : Var V →₀ ℕ :=
  (∑ i ∈ Steps k, Finsupp.single (Sum.inl (edge w i)) 1)
  + (∑ i ∈ Aset V1 w, Finsupp.single (Sum.inr (Sum.inl (w i, f i))) 1)
  + (∑ i ∈ Bset V1 w, Finsupp.single (Sum.inr (Sum.inr (edge w i, g i))) 1)

/-- Validity of a term `(w, f, g)`. -/
def Valid (G : SimpleGraph V) (s : V) (V1 : Finset V) (k k1 l2 : ℕ)
    (t : (Fin k → V) × (Fin k → ℕ) × (Fin k → ℕ)) : Prop :=
  IsWalk G s t.1 ∧ FFree V1 t.1 ∧ (Aset V1 t.1).card = k1 ∧ (Bset V1 t.1).card = l2 ∧
    NormInj (Aset V1 t.1) k1 t.2.1 ∧ NormInj (Bset V1 t.1) l2 t.2.2

/-- The finite set of terms. -/
noncomputable def terms (G : SimpleGraph V) (s : V) (V1 : Finset V) (k k1 l2 : ℕ) :
    Finset ((Fin k → V) × (Fin k → ℕ) × (Fin k → ℕ)) :=
  (univ ×ˢ (Fintype.piFinset fun _ : Fin k => range (k1 + 1)) ×ˢ
    (Fintype.piFinset fun _ : Fin k => range (l2 + 1))).filter (Valid G s V1 k k1 l2)

/-- The polynomial `R` of a run over a field `F`. -/
noncomputable def Rpoly (F : Type*) [Field F] (G : SimpleGraph V) (s : V) (V1 : Finset V)
    (k k1 l2 : ℕ) : MvPolynomial (Var V) F :=
  ∑ t ∈ terms G s V1 k k1 l2, MvPolynomial.monomial (mu V1 t.1 t.2.1 t.2.2) (1 : F)

end U01C3
