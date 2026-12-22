import Arborescence.Step2
import QueryModel

/-!
# The query program (README sections 2 and 3, Theorem 1)

`solveM root vs` is an explicit program in `QueryModel.Prog`. It is built from the root, the vertex list and the
published cost function alone: it does not mention the graph. The input reaches it only through the answers of the
TopK subroutine (Theorem 6 of quant-ph/0401091, README section 1). A query `⟨verts, C, y, K⟩` asks for the `K` cheapest entries, by
reduced cost `w(u, v) - y(v)` with `u ∉ C`, of one entering edge per source among the edges entering `verts`. The
answer is a list of edges with their weights.

The program is the algorithm of `Arborescence/Algorithm.lean` with the oracle calls made into queries. The weights
it has seen are kept in a list `wl`, newest first, and the weight of an edge is its first entry.
`truncate cost B` cuts a program off when the total charge of its queries would exceed `B`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Finset QueryModel

namespace Arborescence

/-! ## Generic tools for programs -/

section Tools

variable {Q : Type} {R : Q → Type} {α β : Type}

/-- A run of `p` along the answer path `L`, all of whose answers satisfy `good`, ending with `a`. -/
inductive GoodRet (good : (q : Q) → R q → Prop) : Prog Q R α → α → List (Σ q, R q) → Prop
  | pure (a : α) : GoodRet good (Prog.pure a) a []
  | query {q : Q} {k : R q → Prog Q R α} {r : R q} {a : α} {L : List (Σ q, R q)} :
      good q r → GoodRet good (k r) a L → GoodRet good (Prog.query q k) a (⟨q, r⟩ :: L)

variable {good : (q : Q) → R q → Prop}

theorem GoodRet.bind_iff {p : Prog Q R α} {f : α → Prog Q R β} {b : β} {L : List (Σ q, R q)} :
    GoodRet good (p.bind f) b L ↔
      ∃ a L₁ L₂, GoodRet good p a L₁ ∧ GoodRet good (f a) b L₂ ∧ L = L₁ ++ L₂ := by
  constructor
  · intro h
    induction p generalizing L with
    | pure a => exact ⟨a, [], L, GoodRet.pure a, h, rfl⟩
    | query q k ih =>
      simp only [Prog.bind] at h
      cases h with
      | query hg h' =>
        obtain ⟨a, L₁, L₂, h1, h2, rfl⟩ := ih _ h'
        exact ⟨a, _, L₂, GoodRet.query hg h1, h2, rfl⟩
  · rintro ⟨a, L₁, L₂, h1, h2, rfl⟩
    induction h1 with
    | pure a => exact h2
    | query hg h' ih => exact GoodRet.query hg (ih h2)

theorem GoodRet.pure_iff {a b : α} {L : List (Σ q, R q)} :
    GoodRet good (Prog.pure a : Prog Q R α) b L ↔ b = a ∧ L = [] := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact GoodRet.pure _

/-- If every query has a good answer, every program has a good run. -/
theorem exists_goodRet (hex : ∀ q, ∃ r, good q r) (p : Prog Q R α) : ∃ a L, GoodRet good p a L := by
  induction p with
  | pure a => exact ⟨a, [], GoodRet.pure a⟩
  | query q k ih =>
    obtain ⟨r, hr⟩ := hex q
    obtain ⟨a, L, h⟩ := ih r
    exact ⟨a, _, GoodRet.query hr h⟩

/-- A program is safe within `m` queries if every good run has at most `m` queries and ends in `P`. -/
theorem safeWithin_of_goodRet (hex : ∀ q, ∃ r, good q r) {P : α → Prop} {p : Prog Q R α} {m : ℕ}
    (h : ∀ a L, GoodRet good p a L → P a ∧ L.length ≤ m) : Prog.SafeWithin good P p m := by
  induction p generalizing m with
  | pure a => exact Prog.SafeWithin.pure a (h a [] (GoodRet.pure a)).1 m
  | query q k ih =>
    obtain ⟨r0, hr0⟩ := hex q
    obtain ⟨a0, L0, h0⟩ := exists_goodRet hex (k r0)
    have h1 := (h a0 _ (GoodRet.query hr0 h0)).2
    cases m with
    | zero => simp at h1
    | succ m =>
      refine Prog.SafeWithin.query q k m fun r hr => ih r fun a L hL => ?_
      have := h a _ (GoodRet.query hr hL)
      simp only [List.length_cons] at this
      exact ⟨this.1, by omega⟩

/-- The program `p` cut off when the charges of its queries exceed `b`: it then returns `none`. -/
def truncate (cost : Q → ℕ) : ℕ → Prog Q R α → Prog Q R (Option α)
  | _, .pure a => .pure (some a)
  | b, .query q k => if cost q ≤ b then .query q fun r => truncate cost (b - cost q) (k r) else .pure none

/-- Every run of a truncated program costs at most the budget. -/
theorem truncate_costLE (cost : Q → ℕ) (p : Prog Q R α) : ∀ b, Prog.CostLE cost (truncate cost b p) b := by
  induction p with
  | pure a => intro b; exact Prog.CostLE.pure _ _
  | query q k ih =>
    intro b
    simp only [truncate]
    split_ifs with h
    · exact Prog.CostLE.query q _ b h fun r => ih r _
    · exact Prog.CostLE.pure _ _

/-- A good run of the truncated program that ends in `some a` is a run of `p` within the budget. -/
theorem truncate_some {cost : Q → ℕ} {p : Prog Q R α} {a : α} :
    ∀ {b : ℕ} {L : List (Σ q, R q)}, GoodRet good (truncate cost b p) (some a) L →
      GoodRet good p a L ∧ (L.map fun x => cost x.1).sum ≤ b := by
  induction p with
  | pure a' =>
    intro b L h
    simp only [truncate] at h
    obtain ⟨h1, rfl⟩ := GoodRet.pure_iff.mp h
    simp only [Option.some.injEq] at h1
    subst h1
    exact ⟨GoodRet.pure _, by simp⟩
  | query q k ih =>
    intro b L h
    simp only [truncate] at h
    split_ifs at h with hb
    · cases h with
      | query hg h' =>
        obtain ⟨h1, h2⟩ := ih _ h'
        refine ⟨GoodRet.query hg h1, ?_⟩
        simp only [List.map_cons, List.sum_cons]
        omega
    · obtain ⟨h1, -⟩ := GoodRet.pure_iff.mp h
      simp at h1

/-- A good run of the truncated program that ends in `none` has a continuation to a run of `p` of cost above `b`. -/
theorem truncate_none (hex : ∀ q, ∃ r, good q r) {cost : Q → ℕ} {p : Prog Q R α} :
    ∀ {b : ℕ} {L : List (Σ q, R q)}, GoodRet good (truncate cost b p) none L →
      ∃ a L', GoodRet good p a L' ∧ b < (L'.map fun x => cost x.1).sum := by
  induction p with
  | pure a' =>
    intro b L h
    simp only [truncate] at h
    obtain ⟨h1, -⟩ := GoodRet.pure_iff.mp h
    simp at h1
  | query q k ih =>
    intro b L h
    simp only [truncate] at h
    split_ifs at h with hb
    · cases h with
      | query hg h' =>
        obtain ⟨a, L', h1, h2⟩ := ih _ h'
        refine ⟨a, _, GoodRet.query hg h1, ?_⟩
        simp only [List.map_cons, List.sum_cons]
        omega
    · obtain ⟨r, hr⟩ := hex q
      obtain ⟨a, L', h1⟩ := exists_goodRet hex (k r)
      refine ⟨a, _, GoodRet.query hr h1, ?_⟩
      simp only [List.map_cons, List.sum_cons]
      omega

end Tools

/-! ## The query interface -/

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A TopK query: the group `verts`, the container `C`, the offsets `y`, the budget `K`. -/
structure TopKQ (V : Type) where
  verts : Finset V
  C : Finset V
  y : V → ℤ
  K : ℕ

/-- The answer to a TopK query: entries (edges) with their weights. -/
abbrev TopKR (V : Type) (_ : TopKQ V) := List ((V × V) × ℤ)

/-- The program monad: programs over TopK queries. -/
abbrev PV (V : Type) := Prog (TopKQ V) (TopKR V)

/-- The weights seen so far, newest first. -/
abbrev WL (V : Type) := List ((V × V) × ℤ)

/-- The weight of an edge: the first entry of the list. -/
def lookupW (l : WL V) (e : V × V) : ℤ := ((l.find? fun p => decide (p.1 = e)).map Prod.snd).getD 0

/-- The reduced cost of an edge, from the weights seen. -/
def redCostW (l : WL V) (y : V → ℤ) (e : V × V) : ℤ := lookupW l e - y e.2

/-- The group built from an answer. It is `build` with the answer in place of the oracle call, and the weights
seen in place of the graph. -/
def buildW (l : WL V) (I : List (V × V)) (C : Finset V) (y : V → ℤ) (verts : Finset V) (K : ℕ) : Group V :=
  { verts := verts
    K := K
    entries := (I.filter fun e => decide (e.1 ∉ C)).insertionSort fun a b => redCostW l y a ≤ redCostW l y b
    complete := decide (I.toFinset.card < K) || I.any fun e => decide (e.1 ∈ C)
    builtIn := C
    y0 := y }

/-- **Build**: one TopK query. -/
def askBuild (wl : WL V) (C : Finset V) (y : V → ℤ) (verts : Finset V) (K : ℕ) : PV V (Group V × WL V) :=
  Prog.query ⟨verts, C, y, K⟩ fun ans =>
    Prog.pure (buildW (ans ++ wl) (ans.map Prod.fst) C y verts K, ans ++ wl)

/-- The rebuild of `Cheapest` for one group. -/
def refreshM (wl : WL V) (C : Finset V) (y : V → ℤ) (G : Group V) :
    PV V ((Group V × List (Finset V × ℕ)) × WL V) :=
  match headOut C G.entries with
  | some _ => Prog.pure ((G, []), wl)
  | none =>
    if G.complete = true then Prog.pure ((G, []), wl)
    else (askBuild wl C y G.verts (2 * G.K)).bind fun r => Prog.pure ((r.1, [(G.verts, 2 * G.K)]), r.2)

/-- The rebuilds of `Cheapest`, over all groups. -/
def refreshAllM (C : Finset V) (y : V → ℤ) :
    WL V → List (Group V) → PV V ((List (Group V) × List (Finset V × ℕ)) × WL V)
  | wl, [] => Prog.pure (([], []), wl)
  | wl, G :: gs =>
    (refreshM wl C y G).bind fun r =>
      (refreshAllM C y r.2 gs).bind fun rs => Prog.pure ((r.1.1 :: rs.1.1, rs.1.2 ++ r.1.2), rs.2)

/-- **Contract**, with the build of `H`. -/
def contractNodeM (wl : WL V) (y : V → ℤ) (a : Node V) (rest : List (Node V)) : PV V (Node V × WL V) :=
  let r := pick a rest
  let M := unionV r.2
  let A := absorb M r.1.groups
  let X := r.1.verts ∪ M
  (askBuild wl X y A.1 A.1.card).bind fun p =>
    Prog.pure ({ verts := X
                 groups := p.1 :: A.2
                 exp := contractExp (a :: rest)
                 total := ((a :: rest).map Node.total).sum
                 inE := a.inE }, p.2)

/-- What to do with the selected node `a`: attach, contract, or push. -/
def routeM (wl : WL V) (st : St V) (a : Node V) : PV V (St V × WL V) :=
  let u := a.inE.1
  if u ∈ st.A.verts then
    Prog.pure ({ st with A := (a :: st.path).foldl Att.add st.A, path := [], cur := none }, wl)
  else
    match split (fun T => decide (u ∈ T.verts)) st.path with
    | some (seg, b, pre) =>
      (contractNodeM wl st.y a (seg ++ [b])).bind fun r =>
        Prog.pure ({ st with
          path := pre
          cur := some r.1
          builds := (contractH a (seg ++ [b]), (contractH a (seg ++ [b])).card) :: st.builds }, r.2)
    | none =>
      match split (fun T => decide (u ∈ T.verts)) st.free with
      | some (f1, b, f2) => Prog.pure ({ st with free := f1 ++ f2, path := a :: st.path, cur := some b }, wl)
      | none => Prog.pure ({ st with path := [], cur := none }, wl)

/-- One step of the outer and inner loop. -/
def stepM (wl : WL V) (st : St V) : PV V (Out V × WL V) :=
  match st.cur with
  | none =>
    match st.free with
    | [] => Prog.pure (.done st, wl)
    | a :: rest => Prog.pure (.running { st with free := rest, cur := some a }, wl)
  | some a =>
    (refreshAllM a.verts st.y wl a.groups).bind fun r =>
      let gs := r.1.1
      let st0 : St V := { st with builds := r.1.2 ++ st.builds, cur := some { a with groups := gs } }
      match minBy (redCostW r.2 st.y) (heads a.verts gs) with
      | none => Prog.pure (.noArb st0, r.2)
      | some e =>
        let s := selected st0 { a with groups := gs } e (redCostW r.2 st.y e)
        (routeM r.2 s.1 s.2).bind fun t => Prog.pure (.running t.1, t.2)

/-- The loop, with fuel. -/
def runM : ℕ → WL V → St V → PV V (Out V × WL V)
  | 0, wl, st => Prog.pure (.outOfFuel st, wl)
  | k + 1, wl, st =>
    (stepM wl st).bind fun r =>
      match r.1 with
      | .running st' => runM k r.2 st'
      | o => Prog.pure (o, r.2)

/-- The initial node of a vertex, with `Build({v}, 1)`. -/
def singletonM (wl : WL V) (v : V) : PV V (Node V × WL V) :=
  (askBuild wl {v} (fun _ => 0) {v} 1).bind fun r =>
    Prog.pure ({ verts := {v}, groups := [r.1], exp := fun _ x => x, total := 0, inE := (v, v) }, r.2)

/-- The initial nodes. -/
def initM : WL V → List V → PV V (List (Node V) × WL V)
  | wl, [] => Prog.pure ([], wl)
  | wl, v :: vs =>
    (singletonM wl v).bind fun r => (initM r.2 vs).bind fun rs => Prog.pure (r.1 :: rs.1, rs.2)

/-- The initial state, for a root and a list of the other vertices. -/
def initStM (root : V) (us : List V) : PV V (St V × WL V) :=
  (initM [] us).bind fun r =>
    Prog.pure ({ y := fun _ => 0
                 duals := []
                 A := ⟨{root}, id, 0, []⟩
                 free := r.1
                 path := []
                 cur := none
                 builds := us.map fun v => (({v} : Finset V), 1) }, r.2)

/-- **The program.** `vs` lists all vertices. The output is a parent function, or `none` for a report that no
arborescence exists. -/
def solveM (root : V) (vs : List V) : PV V (Option (V → V)) :=
  let us := vs.filter fun v => decide (v ≠ root)
  (initStM root us).bind fun r =>
    (runM (2 * us.length + 1) r.2 r.1).bind fun o =>
      Prog.pure (match o.1 with
        | .done st => some st.A.par
        | _ => none)

end Arborescence
