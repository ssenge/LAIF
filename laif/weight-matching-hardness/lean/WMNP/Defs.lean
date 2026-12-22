import WeightMatching.Reduction
import PEqualNP.Defs.Base
import PEqualNP.MetaComplexity.Helpers.Machines.Glue

/-!
# Weight matching with 0/1 weights and the balanced biclique problem as languages

Instances are written as bit strings: the numbers in unary, each closed by a `false`, then the matrices row by row.
`NP`, `NPHard`, `NPComplete` and `PolyTimeReducible` are those of `PEqualNP.Defs.Base`, over Mathlib's Turing machines.
-/

namespace WeightMatching

open PEqualNP.Library

/-- A number in unary, closed by `false`. -/
def unary (n : ℕ) : List Bool := List.replicate n true ++ [false]

/-- The entries of a Boolean matrix, row by row. -/
def rows {m l : ℕ} (M : Fin m → Fin l → Bool) : List Bool :=
  (List.finRange m).flatMap fun a => (List.finRange l).map (M a)

/-- Two networks with two hidden layers of width `n` and 0/1 weights, and a threshold. -/
structure WM01 where
  n : ℕ
  d : ℕ
  o : ℕ
  t : ℕ
  W1 : Fin n → Fin d → Bool
  W1' : Fin n → Fin d → Bool
  W2 : Fin n → Fin n → Bool
  W2' : Fin n → Fin n → Bool
  W3 : Fin o → Fin n → Bool
  W3' : Fin o → Fin n → Bool

/-- The same instance with natural-number weights. -/
def WM01.toInst (I : WM01) : WMInstance where
  n := I.n
  d := I.d
  o := I.o
  W1 := fun a c => (I.W1 a c).toNat
  W1' := fun a c => (I.W1' a c).toNat
  W2 := fun a b => (I.W2 a b).toNat
  W2' := fun a b => (I.W2' a b).toNat
  W3 := fun r a => (I.W3 r a).toNat
  W3' := fun r a => (I.W3' r a).toNat
  t := I.t

/-- The code of an instance. -/
def WM01.enc (I : WM01) : List Bool :=
  unary I.n ++ unary I.d ++ unary I.o ++ unary I.t ++
    rows I.W1 ++ rows I.W1' ++ rows I.W2 ++ rows I.W2' ++ rows I.W3 ++ rows I.W3'

/-- Weight matching with two hidden layers and 0/1 weights: some permutations of the hidden units reach the threshold. -/
def WMLang : Language Bool := {x | ∃ I : WM01, I.enc = x ∧ I.toInst.Holds}

/-- A bipartite graph with sides of sizes `m` and `l`, given by its biadjacency matrix, and a size `k`. -/
structure Bip where
  m : ℕ
  l : ℕ
  k : ℕ
  A : Fin m → Fin l → Bool

/-- `k` vertices on each side that are completely joined. -/
def Bip.Holds (J : Bip) : Prop :=
  ∃ (S : Finset (Fin J.m)) (T : Finset (Fin J.l)), S.card = J.k ∧ T.card = J.k ∧ ∀ a ∈ S, ∀ b ∈ T, J.A a b = true

def Bip.enc (J : Bip) : List Bool := unary J.m ++ unary J.l ++ unary J.k ++ rows J.A

/-- Balanced complete bipartite subgraph (Garey and Johnson 1979, problem GT24). -/
def BicliqueLang : Language Bool := {x | ∃ J : Bip, J.enc = x ∧ J.Holds}

/-! ### String functions computable in polynomial time -/

/-- `f` is computable in polynomial time. -/
def PT (f : List Bool → List Bool) : Prop :=
  ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f

/-- The number `e c` is computable in unary in polynomial time. -/
def UT (e : List Bool → ℕ) : Prop := PT fun c => List.replicate (e c) true

/-- The bit `p c` is computable in polynomial time. -/
def BT (p : List Bool → Bool) : Prop := PT fun c => [p c]

/-- Two strings in one. -/
def pack (c w : List Bool) : List Bool := PEqualNP.MetaComplexity.Helpers.Machines.packRaw (encodePair (c, w))

/-- The first string of a packed pair. -/
def env (s : List Bool) : List Bool := (PEqualNP.MetaComplexity.Helpers.Machines.unpack s).1

/-- The second string of a packed pair. -/
def arg (s : List Bool) : List Bool := (PEqualNP.MetaComplexity.Helpers.Machines.unpack s).2

/-- The number of leading ones. -/
def blk (x : List Bool) : ℕ := (x.takeWhile id).length

/-- The string after the first zero. -/
def rest (x : List Bool) : List Bool := (x.dropWhile id).drop 1

end WeightMatching
