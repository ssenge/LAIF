import CollListG.Link
import CollListG.Prog
import CollListG.Test

/-!
# The listing algorithm as a program over queries

The algorithm of Theorem 1 is a program over the following queries: a level of the phase estimation search
(`lvl`), the classical sampling test (`test`), the set-up of the walk (`setup`), the Grover searches for the
remaining preimages of the values of an extraction (`grover`), the certification that no class is left
(`cert`, repeated trials of the highest level), and a classical scan of the remaining domain (`read`).
A stage with guess `g = 2^i` first runs the test; if it passes, the walk is set up on a subset of size
`r = rg N g` and up to `2 g` finds are made, each find followed by the Grover searches and the removal of the
found classes from the domain; the walk is set up again when its subset has shrunk below half.
-/

namespace CollListG

open QueryModel QueryModel.Prog CollList CollListMain
open scoped ENNReal

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- The queries of the algorithm. -/
inductive GQ (α β : Type) where
  | lvl (q : LQ α)
  | test (D : Finset α) (i : ℕ)
  | setup (D : Finset α) (i : ℕ)
  | grover (D : Finset α) (U : Finset β)
  | cert (D : Finset α) (s i : ℕ)
  | read (D : Finset α)

/-- The type of the answers. -/
def GR (α β : Type) : GQ α β → Type
  | .lvl _ => Option (Finset α)
  | .test _ _ => Bool
  | .setup _ _ => Unit
  | .grover _ _ => Finset (β × Finset α)
  | .cert _ _ _ => Option (Finset α)
  | .read _ => Finset (β × Finset α)

/-- Programs over the queries of the algorithm. -/
abbrev GProg (α β γ : Type) := Prog (GQ α β) (GR α β) γ

/-- The classes of `D` with all their preimages in `D`. -/
noncomputable def table (D : Finset α) (f : α → β) : Finset (β × Finset α) :=
  (classes D f).image fun u => (u, cls D f u)

/-- The answer of the Grover searches for the values in `U`: all preimages of each value. -/
noncomputable def groverAns (D : Finset α) (f : α → β) (U : Finset β) : Finset (β × Finset α) :=
  U.image fun u => (u, cls D f u)

/-- The law of `n` trials of one level, stopped at the first success. -/
noncomputable def certLaw (a : PMF (Option (Finset α))) : ℕ → PMF (Option (Finset α))
  | 0 => PMF.pure none
  | n + 1 => a.bind fun o => match o with
    | some X => PMF.pure (some X)
    | none => certLaw a n

/-- The answer laws: `aL` is the law of a level of the search, `aG` the law of the Grover searches,
`rr i` the subset size of stage `i`, `mT` the number of samples of a test, `mC` the number of trials of the
certification. -/
noncomputable def ansG (f : α → β) (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α))) (rr : ℕ → ℕ) (mT mC : ℕ) :
    (q : GQ α β) → PMF (GR α β q)
  | .lvl q => aL q
  | .test D i => testLaw (markedFrac f D (rr i)) mT
  | .setup _ _ => PMF.pure ()
  | .grover D U => aG D U
  | .cert D s i => certLaw (aL ⟨D, s, i⟩) mC
  | .read D => PMF.pure (table D f)

/-- Embedding of the level programs of the search. -/
def embed : Prog (LQ α) (LR α) γ → GProg α β γ
  | Prog.pure a => Prog.pure a
  | Prog.query q k => Prog.query (GQ.lvl q) fun r => embed (k r)

/-- One search: the levels `1, …, I` (each twice), then the certification trials at the level `I`. -/
def searchP (D : Finset α) (s I : ℕ) : GProg α β (Option (Finset α)) :=
  (embed (searchLoop D s 1 I)).bind fun o => match o with
    | some X => Prog.pure (some X)
    | none => Prog.query (GQ.cert D s I) fun r => Prog.pure r

/-- State of the run: the remaining domain, the classes listed so far, and whether the run has ended. -/
structure St (α β : Type) where
  D : Finset α
  out : Finset (β × Finset α)
  fin : Bool

/-- A classical scan of the remaining domain finishes the run. -/
def scanP (y : St α β) : GProg α β (St α β) :=
  Prog.query (GQ.read y.D) fun T => Prog.pure ⟨∅, y.out ∪ T, true⟩

/-- The finds of a stage: `N` is the size of the initial domain, `i` the stage, `r` the size of the walk's
subsets, `I` the level of the certification; the state has the subset size `s`. -/
def findLoop (f : α → β) (N i r I : ℕ) : ℕ → St α β → ℕ → GProg α β (St α β)
  | 0, y, _ => Prog.pure y
  | fuel + 1, y, s =>
    (searchP y.D s I).bind fun o => match o with
    | none => Prog.pure { y with fin := true }
    | some X =>
      Prog.query (GQ.grover y.D (X.image f)) fun T =>
        if 2 * (y.D \ T.biUnion Prod.snd).card < N then
          scanP ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩
        else if s - X.card < 2 ∨ 2 * (s - X.card) < r then
          Prog.query (GQ.setup (y.D \ T.biUnion Prod.snd) i) fun _ =>
            findLoop f N i r I fuel ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ r
        else findLoop f N i r I fuel ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ (s - X.card)

/-- The size `r_g` of the subsets of stage `i`. -/
noncomputable def rN (N i : ℕ) : ℕ := ⌊rg N (2 ^ i)⌋₊

/-- The level of the certification for subsets of size `r`. -/
def Ist (N r : ℕ) : ℕ := Nat.clog 2 (16 * N / r + 1) + 1

/-- Stage `i`: after the end of the run nothing happens; if the guess is too large the domain is scanned;
otherwise the test decides whether the walk is set up and the finds are made. -/
noncomputable def stage (f : α → β) (N : ℕ) (i : ℕ) (y : St α β) : GProg α β (St α β) :=
  if y.fin then Prog.pure y
  else if N < 12 ∨ ¬ ((2 ^ i) ^ 3 < N ^ 2) then scanP y
  else Prog.query (GQ.test y.D i) fun (ok : Bool) =>
    if ok = true then Prog.query (GQ.setup y.D i) fun _ =>
      findLoop f N i (rN N i) (Ist N (rN N i)) (2 * 2 ^ i) y (rN N i)
    else Prog.pure y

/-- The initial state. -/
def St.init (D₀ : Finset α) : St α β := ⟨D₀, ∅, false⟩

/-- The whole run: the stages `0, …, ⌈log₂ N⌉`, the last of which scans if the run has not ended. -/
noncomputable def listProg (f : α → β) (D₀ : Finset α) : GProg α β (St α β) :=
  chain (fun i y => stage f D₀.card i y) (St.init D₀) (Nat.clog 2 D₀.card + 1)

end CollListG
