import Arborescence.AlgoCorrect

/-!
# A step with two oracles

`step o g st` uses one oracle for the rebuilds of `Cheapest` and for the build of `Contract`. The program of
`Arborescence/Program.lean` answers each TopK call separately, and two calls of one step may have the same pure
arguments but different answers. `step2 o₁ o₂ g st` is `step` with `o₁` for the rebuilds and `o₂` for the
contraction; `step2 o o = step o`. Its invariants are those of `step`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Finset

namespace Arborescence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One step, with `o₁` for the rebuilds and `o₂` for the contraction. -/
def step2 (o₁ o₂ : Oracle V) (g : Graph V) (st : St V) : Out V :=
  match st.cur with
  | none =>
    match st.free with
    | [] => .done st
    | a :: rest => .running { st with free := rest, cur := some a }
  | some a =>
    let st0 := refreshed o₁ g st a
    let gs := (refreshAll o₁ g a.verts st.y a.groups).1
    match minBy (redCost g st.y) (heads a.verts gs) with
    | none => .noArb st0
    | some e =>
      let r := selected st0 { a with groups := gs } e (redCost g st.y e)
      .running (route o₂ g r.1 r.2)

theorem step2_same (o : Oracle V) (g : Graph V) (st : St V) : step2 o o g st = step o g st := rfl

theorem step2_running {o₁ o₂ : Oracle V} {g : Graph V} {st st' : St V} (h : step2 o₁ o₂ g st = .running st') :
    (st.cur = none ∧ ∃ a rest, st.free = a :: rest ∧ st' = { st with free := rest, cur := some a }) ∨
    ∃ a e, st.cur = some a ∧
      minBy (redCost g st.y) (heads a.verts (refreshAll o₁ g a.verts st.y a.groups).1) = some e ∧
      st' = route o₂ g (selected (refreshed o₁ g st a) { a with groups := (refreshAll o₁ g a.verts st.y a.groups).1 } e
          (redCost g st.y e)).1
        (selected (refreshed o₁ g st a) { a with groups := (refreshAll o₁ g a.verts st.y a.groups).1 } e
          (redCost g st.y e)).2 := by
  simp only [step2] at h
  cases hc : st.cur with
  | none =>
    rw [hc] at h
    cases hf : st.free with
    | nil =>
      rw [hf] at h
      simp at h
    | cons a rest =>
      rw [hf] at h
      simp only [Out.running.injEq] at h
      exact Or.inl ⟨rfl, a, rest, rfl, h.symm⟩
  | some a =>
    rw [hc] at h
    simp only at h
    cases hm : minBy (redCost g st.y) (heads a.verts (refreshAll o₁ g a.verts st.y a.groups).1) with
    | none =>
      rw [hm] at h
      simp at h
    | some e =>
      rw [hm] at h
      simp only [Out.running.injEq] at h
      exact Or.inr ⟨a, e, rfl, hm, h.symm⟩

theorem step2_done {o₁ o₂ : Oracle V} {g : Graph V} {st st' : St V} (h : step2 o₁ o₂ g st = .done st') :
    st' = st ∧ st.cur = none ∧ st.free = [] := by
  simp only [step2] at h
  cases hc : st.cur with
  | none =>
    rw [hc] at h
    cases hf : st.free with
    | nil =>
      rw [hf] at h
      simp only [Out.done.injEq] at h
      exact ⟨h.symm, rfl, rfl⟩
    | cons a rest =>
      rw [hf] at h
      simp at h
  | some a =>
    rw [hc] at h
    simp only at h
    cases hm : minBy (redCost g st.y) (heads a.verts (refreshAll o₁ g a.verts st.y a.groups).1) with
    | none =>
      rw [hm] at h
      simp at h
    | some e =>
      rw [hm] at h
      simp at h

theorem step2_noArb {o₁ o₂ : Oracle V} {g : Graph V} {st st' : St V} (h : step2 o₁ o₂ g st = .noArb st') :
    ∃ a, st.cur = some a ∧ st' = refreshed o₁ g st a ∧
      minBy (redCost g st.y) (heads a.verts (refreshAll o₁ g a.verts st.y a.groups).1) = none := by
  simp only [step2] at h
  cases hc : st.cur with
  | none =>
    rw [hc] at h
    cases hf : st.free with
    | nil =>
      rw [hf] at h
      simp at h
    | cons a rest =>
      rw [hf] at h
      simp at h
  | some a =>
    rw [hc] at h
    simp only at h
    cases hm : minBy (redCost g st.y) (heads a.verts (refreshAll o₁ g a.verts st.y a.groups).1) with
    | none =>
      rw [hm] at h
      simp only [Out.noArb.injEq] at h
      exact ⟨a, rfl, h.symm, hm⟩
    | some e =>
      rw [hm] at h
      simp at h

theorem step2_measure {o₁ o₂ : Oracle V} {g : Graph V} {st st' : St V} (h : step2 o₁ o₂ g st = .running st') :
    measure st' < measure st := by
  rcases step2_running h with ⟨hc, a, rest, hf, rfl⟩ | ⟨a, e, hc, _, rfl⟩
  · simp [measure, hc, hf]
    omega
  · have := route_measure o₂ g (selected (refreshed o₁ g st a)
      { a with groups := (refreshAll o₁ g a.verts st.y a.groups).1 } e (redCost g st.y e)).1
      (selected (refreshed o₁ g st a)
      { a with groups := (refreshAll o₁ g a.verts st.y a.groups).1 } e (redCost g st.y e)).2
    refine lt_of_le_of_lt this ?_
    simp [measure, hc, selected, refreshed]

theorem step2_sinv {o₁ o₂ : Oracle V} (ho₁ : o₁.Structural) (ho₂ : o₂.Structural) {g : Graph V} {us : List V}
    {st st' : St V} (h : SInv g us st) (hs : step2 o₁ o₂ g st = .running st') : SInv g us st' := by
  rcases step2_running hs with ⟨hc, a, rest, hf, rfl⟩ | ⟨a, e, hc, hm, rfl⟩
  · exact pop_sinv h hc hf
  · have h0 := refreshed_sinv ho₁ h hc
    have hc0 : (refreshed o₁ g st a).cur = some { a with groups := (refreshAll o₁ g a.verts st.y a.groups).1 } := rfl
    have h1 := selected_sinv h0 hc0 e (redCost g st.y e)
    exact route_sinv ho₂ rfl h1 (minBy_heads_source hm).1

theorem step2_cinv {o₁ o₂ : Oracle V} (ho₁ : o₁.Correct) (ho₂ : o₂.Correct) {g : Graph V} {us : List V}
    {st st' : St V} (hS : SInv g us st) (h : CInv g st) (hs : step2 o₁ o₂ g st = .running st') : CInv g st' := by
  rcases step2_running hs with ⟨hc, a, rest, hf, rfl⟩ | ⟨a, e, hc, hm, rfl⟩
  · exact pop_cinv hS h hc hf
  · have hS0 := refreshed_sinv ho₁.structural hS hc
    have h0 := refreshed_cinv ho₁ h hc
    set gs := (refreshAll o₁ g a.verts st.y a.groups).1 with hgs
    have hc0 : (refreshed o₁ g st a).cur = some { a with groups := gs } := rfl
    have hmem0 : ({ a with groups := gs } : Node V) ∈ tops (refreshed o₁ g st a) := by simp [tops, hc0]
    have hN := hS0.node _ hmem0
    have hC := h0.node _ hmem0
    have hmem : a ∈ tops st := by simp [tops, hc]
    have hcompl := refreshAll_complete (o := o₁) ho₁.structural st.y (hS.node a hmem).groups
    have he := cheapest_some (g := g) (C := a.verts) (y := st.y) (gs := gs) hN.groups hC.groups hcompl
      hN.cover hm
    have h1 := selected_cinv h0 hS0.node hS0.disj hS0.dAtt hS0.root hc0 he
    have h2 := selected_sinv hS0 hc0 e (redCost g st.y e)
    exact route_cinv ho₂ rfl h2 h1 he.2.2.1

end Arborescence
