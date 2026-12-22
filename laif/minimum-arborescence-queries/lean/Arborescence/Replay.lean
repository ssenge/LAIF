import Arborescence.Program
import Arborescence.Exact

/-!
# From the program back to the algorithm with an oracle

A good run of `solveM` is the run of `solve` for oracles that give the answers of the run. Each oracle call of the
algorithm is one query of the program, and an oracle is a function of the arguments `(items, f, K)` of the call, not
of the call itself. Two calls with the same arguments can have different answers, so the correspondence is made
call by call: the rebuilds of one step have disjoint groups, whose arguments agree only if the answers are empty,
and the contraction build of a step is a separate call. This is why `step2` has two oracles.

This file: the specification of a good answer, weights seen, and the correspondence of one build.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Finset QueryModel

namespace Arborescence

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The specification of one TopK answer** (Problem 3 of quant-ph/0401091): the entries, as edges, are a correct output for the
items `inEdges g verts`, the function `f = buildF g C y`, the types given by the sources and the budget `K`, and each
weight is the weight of its edge. -/
def TopKGood (g : Graph V) (q : TopKQ V) (r : TopKR V q) : Prop :=
  IsTopK (inEdges g q.verts) (buildF g q.C q.y) Prod.fst q.K (r.map Prod.fst).toFinset ∧
    ∀ e ∈ r, e.2 = g.w e.1.1 e.1.2

/-- The weights seen are true. -/
def WA (g : Graph V) (wl : WL V) : Prop := ∀ p ∈ wl, p.2 = g.w p.1.1 p.1.2

/-- The weight of `e` has been seen. -/
def Known (wl : WL V) (e : V × V) : Prop := ∃ p ∈ wl, p.1 = e

theorem lookupW_eq {g : Graph V} {wl : WL V} (h : WA g wl) {e : V × V} (he : Known wl e) :
    lookupW wl e = g.w e.1 e.2 := by
  obtain ⟨p, hp, rfl⟩ := he
  unfold lookupW
  cases hf : wl.find? (fun q => decide (q.1 = p.1)) with
  | none => exact absurd (List.find?_eq_none.mp hf p hp) (by simp)
  | some q =>
    have h1 := List.find?_some hf
    have h2 := List.mem_of_find?_eq_some hf
    simp only [decide_eq_true_eq] at h1
    simp only [Option.map_some, Option.getD_some]
    rw [h q h2, h1]

theorem WA.append {g : Graph V} {wl : WL V} (h : WA g wl) {ans : WL V} (ha : ∀ p ∈ ans, p.2 = g.w p.1.1 p.1.2) :
    WA g (ans ++ wl) := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact ha p hp
  · exact h p hp

theorem Known.append {wl : WL V} (ans : WL V) {e : V × V} (h : Known wl e) : Known (ans ++ wl) e := by
  obtain ⟨p, hp, rfl⟩ := h
  exact ⟨p, List.mem_append_right _ hp, rfl⟩

theorem Known.of_mem {ans wl : WL V} {e : V × V} (h : e ∈ ans.map Prod.fst) : Known (ans ++ wl) e := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact ⟨p, List.mem_append_left _ hp, rfl⟩

/-! ## Sorting depends only on the keys of the entries -/

theorem orderedInsert_congr {α : Type*} {r r' : α → α → Prop} [DecidableRel r] [DecidableRel r'] (a : α) :
    ∀ (l : List α), (∀ b ∈ l, r a b ↔ r' a b) → l.orderedInsert r a = l.orderedInsert r' a
  | [], _ => rfl
  | b :: l, h => by
    simp only [List.orderedInsert]
    have hb := h b (List.mem_cons_self ..)
    by_cases hr : r a b
    · simp [hr, hb.mp hr]
    · have : ¬ r' a b := fun h' => hr (hb.mpr h')
      simp [hr, this, orderedInsert_congr a l fun c hc => h c (List.mem_cons_of_mem _ hc)]

theorem insertionSort_congr {α : Type*} {r r' : α → α → Prop} [DecidableRel r] [DecidableRel r'] :
    ∀ (l : List α), (∀ a ∈ l, ∀ b ∈ l, r a b ↔ r' a b) → l.insertionSort r = l.insertionSort r'
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.insertionSort_cons]
    rw [insertionSort_congr l fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)]
    exact orderedInsert_congr a _ fun b hb =>
      h a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ ((List.mem_insertionSort r').mp hb))

/-- **The build of the program is the build of the algorithm.** -/
theorem buildW_eq_build {o : Oracle V} {g : Graph V} {wl : WL V} {C : Finset V} {y : V → ℤ} {verts : Finset V}
    {K : ℕ} (hwa : WA g wl)
    (ht : IsTopK (inEdges g verts) (buildF g C y) Prod.fst K (o (inEdges g verts) (buildF g C y) K).toFinset)
    (hk : ∀ e ∈ o (inEdges g verts) (buildF g C y) K, Known wl e) :
    buildW wl (o (inEdges g verts) (buildF g C y) K) C y verts K = build o g C y verts K := by
  set I := o (inEdges g verts) (buildF g C y) K with hI
  have hadj : ∀ e ∈ I, g.adj e.1 e.2 = true := fun e he =>
    (mem_inEdges.mp (ht.subset (List.mem_toFinset.mpr he))).1
  have hfin : ∀ e ∈ I, finiteAt g C e = decide (e.1 ∉ C) := fun e he => by simp [finiteAt, hadj e he]
  unfold buildW build
  simp only
  congr 1
  · rw [List.filter_congr (fun e he => (hfin e he).symm)]
    refine insertionSort_congr _ fun a ha b hb => ?_
    have ha' := (List.mem_filter.mp ha).1
    have hb' := (List.mem_filter.mp hb).1
    simp only [redCostW, redCost, lookupW_eq hwa (hk a ha'), lookupW_eq hwa (hk b hb')]
  · congr 1
    refine Bool.eq_iff_iff.mpr ?_
    simp only [List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨e, he, h⟩
      exact ⟨e, he, by simp [finiteAt, hadj e he, h]⟩
    · rintro ⟨e, he, h⟩
      refine ⟨e, he, ?_⟩
      by_contra hc
      simp [finiteAt, hadj e he, hc] at h

/-! ## Oracles that fit a list of answers -/

/-- The oracle `o` gives the answers of the list `L`. -/
def Fits (g : Graph V) (o : Oracle V) (L : List (Σ q : TopKQ V, TopKR V q)) : Prop :=
  ∀ p ∈ L, o (inEdges g p.1.verts) (buildF g p.1.C p.1.y) p.1.K = p.2.map Prod.fst

theorem Fits.nil {g : Graph V} {o : Oracle V} : Fits g o [] := fun _ h => by simp at h

theorem Fits.cons {g : Graph V} {o : Oracle V} {p : Σ q : TopKQ V, TopKR V q} {L} :
    Fits g o (p :: L) ↔ (o (inEdges g p.1.verts) (buildF g p.1.C p.1.y) p.1.K = p.2.map Prod.fst) ∧ Fits g o L := by
  simp [Fits]

theorem Fits.append {g : Graph V} {o : Oracle V} {L₁ L₂ : List (Σ q : TopKQ V, TopKR V q)} :
    Fits g o (L₁ ++ L₂) ↔ Fits g o L₁ ∧ Fits g o L₂ := by
  simp only [Fits, List.mem_append]
  constructor
  · exact fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩
  · rintro ⟨h1, h2⟩ p (hp | hp)
    exacts [h1 p hp, h2 p hp]

theorem exists_correct_oracle (V : Type) [Fintype V] [DecidableEq V] : ∃ o : Oracle V, o.Correct :=
  ⟨exactTopK (Finset.univ : Finset V).toList, exactTopK_correct (by simp)⟩

open Classical in
/-- **Existence of an oracle with the answers of a list.** If the answers of the list are correct and agree on
equal arguments, some correct oracle gives them all. -/
theorem exists_fits_oracle (g : Graph V) (L : List (Σ q : TopKQ V, TopKR V q))
    (hgood : ∀ p ∈ L, TopKGood g p.1 p.2)
    (hcons : ∀ p ∈ L, ∀ p' ∈ L, inEdges g p.1.verts = inEdges g p'.1.verts →
      buildF g p.1.C p.1.y = buildF g p'.1.C p'.1.y → p.1.K = p'.1.K → p.2.map Prod.fst = p'.2.map Prod.fst) :
    ∃ o : Oracle V, o.Correct ∧ Fits g o L := by
  obtain ⟨o₀, ho₀⟩ := exists_correct_oracle V
  let o : Oracle V := fun items f K =>
    if h : ∃ p ∈ L, inEdges g p.1.verts = items ∧ buildF g p.1.C p.1.y = f ∧ p.1.K = K then
      (Classical.choose h).2.map Prod.fst
    else o₀ items f K
  refine ⟨o, ?_, ?_⟩
  · intro items f K
    by_cases h : ∃ p ∈ L, inEdges g p.1.verts = items ∧ buildF g p.1.C p.1.y = f ∧ p.1.K = K
    · obtain ⟨hp, h1, h2, h3⟩ := Classical.choose_spec h
      have : o items f K = (Classical.choose h).2.map Prod.fst := by simp only [o, dif_pos h]
      rw [this]
      have hh := (hgood _ hp).1
      rw [h1, h2, h3] at hh
      exact hh
    · have : o items f K = o₀ items f K := by simp only [o, dif_neg h]
      rw [this]
      exact ho₀ items f K
  · intro p hp
    have h : ∃ p' ∈ L, inEdges g p'.1.verts = inEdges g p.1.verts ∧ buildF g p'.1.C p'.1.y = buildF g p.1.C p.1.y ∧
        p'.1.K = p.1.K := ⟨p, hp, rfl, rfl, rfl⟩
    have : o (inEdges g p.1.verts) (buildF g p.1.C p.1.y) p.1.K = (Classical.choose h).2.map Prod.fst := by
      simp only [o, dif_pos h]
    rw [this]
    obtain ⟨hp', h1, h2, h3⟩ := Classical.choose_spec h
    exact hcons _ hp' p hp h1 h2 h3

/-! ## One build -/

theorem askBuild_replay {g : Graph V} {wl wl' : WL V} {C : Finset V} {y : V → ℤ} {verts : Finset V} {K : ℕ}
    {G : Group V} {L : List (Σ q : TopKQ V, TopKR V q)}
    (h : GoodRet (TopKGood g) (askBuild wl C y verts K) (G, wl') L) (hwa : WA g wl) :
    ∃ ans, TopKGood g ⟨verts, C, y, K⟩ ans ∧ L = [⟨⟨verts, C, y, K⟩, ans⟩] ∧
      G = buildW (ans ++ wl) (ans.map Prod.fst) C y verts K ∧ wl' = ans ++ wl := by
  unfold askBuild at h
  cases h with
  | query hg h' =>
    obtain ⟨h1, h2⟩ := GoodRet.pure_iff.mp h'
    simp only [Prod.mk.injEq] at h1
    exact ⟨_, hg, by rw [h2], h1.1, h1.2⟩

theorem askBuild_build {g : Graph V} {wl : WL V} {C : Finset V} {y : V → ℤ} {verts : Finset V} {K : ℕ}
    {ans : TopKR V ⟨verts, C, y, K⟩} (hg : TopKGood g ⟨verts, C, y, K⟩ ans) (hwa : WA g wl)
    {o : Oracle V} (ho : Fits g o [⟨⟨verts, C, y, K⟩, ans⟩]) :
    buildW (ans ++ wl) (ans.map Prod.fst) C y verts K = build o g C y verts K := by
  have h1 : o (inEdges g verts) (buildF g C y) K = ans.map Prod.fst :=
    ho ⟨⟨verts, C, y, K⟩, ans⟩ (by simp)
  have hwa' : WA g (ans ++ wl) := hwa.append hg.2
  have hg1 := hg.1
  rw [← h1] at hg1 ⊢
  refine buildW_eq_build hwa' hg1 fun e he => ?_
  rw [h1] at he
  exact Known.of_mem he

theorem GoodRet.forall_good {Q : Type} {R : Q → Type} {α : Type} {good : (q : Q) → R q → Prop} {p : Prog Q R α}
    {a : α} {L : List (Σ q, R q)} (h : GoodRet good p a L) : ∀ x ∈ L, good x.1 x.2 := by
  induction h with
  | pure a => intro x hx; simp at hx
  | query hg h' ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hg
    · exact ih x hx

theorem buildW_entries_known {l : WL V} {I : List (V × V)} {C : Finset V} {y : V → ℤ} {verts : Finset V} {K : ℕ}
    {wl : WL V} (h : ∀ e ∈ I, Known wl e) : ∀ e ∈ (buildW l I C y verts K).entries, Known wl e := by
  intro e he
  simp only [buildW] at he
  exact h e (List.mem_filter.mp ((List.mem_insertionSort _).mp he)).1

/-! ## The rebuilds of `Cheapest` -/

/-- The build of a query, as in the list of builds of the algorithm. -/
def vk (p : Σ q : TopKQ V, TopKR V q) : Finset V × ℕ := (p.1.verts, p.1.K)


theorem refreshM_replay {g : Graph V} {wl wl' : WL V} {C : Finset V} {y : V → ℤ} {G : Group V}
    {res : (Group V × List (Finset V × ℕ))} {L : List (Σ q : TopKQ V, TopKR V q)}
    (h : GoodRet (TopKGood g) (refreshM wl C y G) (res, wl') L) (hwa : WA g wl) :
    WA g wl' ∧ (∀ e, Known wl e → Known wl' e) ∧
    (∀ o, Fits g o L → res = refresh o g C y G) ∧
    (L = [] ∨ ∃ ans, L = [⟨⟨G.verts, C, y, 2 * G.K⟩, ans⟩]) ∧
    ((∀ e ∈ G.entries, Known wl e) → ∀ e ∈ res.1.entries, Known wl' e) ∧ res.2 = (L.map vk).reverse := by
  unfold refreshM at h
  cases hh : headOut C G.entries with
  | some e0 =>
    simp only [hh] at h
    obtain ⟨h1, h2⟩ := GoodRet.pure_iff.mp h
    simp only [Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    subst h2
    refine ⟨hwa, fun e he => he, fun o _ => ?_, Or.inl rfl, fun hk => hk, rfl⟩
    simp [refresh, hh]
  | none =>
    simp only [hh] at h
    by_cases hc : G.complete = true
    · simp only [hc, if_true] at h
      obtain ⟨h1, h2⟩ := GoodRet.pure_iff.mp h
      simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      subst h2
      refine ⟨hwa, fun e he => he, fun o _ => ?_, Or.inl rfl, fun hk => hk, rfl⟩
      simp [refresh, hh, hc]
    · simp only [hc, if_false] at h
      obtain ⟨⟨r1, r2⟩, L₁, L₂, h1, h2, rfl⟩ := GoodRet.bind_iff.mp h
      obtain ⟨ans, hg, rfl, rfl, rfl⟩ := askBuild_replay h1 hwa
      obtain ⟨hb1, hb2⟩ := GoodRet.pure_iff.mp h2
      subst hb2
      simp only [Prod.mk.injEq] at hb1
      obtain ⟨rfl, rfl⟩ := hb1
      refine ⟨hwa.append hg.2, fun e he => he.append _, fun o ho => ?_, Or.inr ⟨ans, by simp⟩, fun _ e he => ?_, by simp [vk]⟩
      · simp only [refresh, hh, hc, Bool.false_eq_true, if_false]
        rw [askBuild_build hg hwa (by simpa using ho)]
      · exact buildW_entries_known (fun e he => Known.of_mem he) e he

theorem refreshAllM_replay {g : Graph V} {C : Finset V} {y : V → ℤ} :
    ∀ (gs : List (Group V)) {wl wl' : WL V} {res : List (Group V) × List (Finset V × ℕ)}
      {L : List (Σ q : TopKQ V, TopKR V q)},
    GoodRet (TopKGood g) (refreshAllM C y wl gs) (res, wl') L → WA g wl →
    WA g wl' ∧ (∀ e, Known wl e → Known wl' e) ∧
    (∀ o, Fits g o L → res = refreshAll o g C y gs) ∧
    (∃ gsub : List (Group V), gsub.Sublist gs ∧ L.map Sigma.fst = gsub.map fun G => ⟨G.verts, C, y, 2 * G.K⟩) ∧
    ((∀ G ∈ gs, ∀ e ∈ G.entries, Known wl e) → ∀ G ∈ res.1, ∀ e ∈ G.entries, Known wl' e) ∧
    res.2 = (L.map vk).reverse
  | [], wl, wl', res, L, h, hwa => by
    unfold refreshAllM at h
    obtain ⟨h1, h2⟩ := GoodRet.pure_iff.mp h
    simp only [Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    subst h2
    refine ⟨hwa, fun e he => he, fun o _ => rfl, ⟨[], List.Sublist.slnil, rfl⟩, fun _ G hG => by simp at hG, rfl⟩
  | G :: gs, wl, wl', res, L, h, hwa => by
    unfold refreshAllM at h
    obtain ⟨r, L₁, L₂', h1, h2, rfl⟩ := GoodRet.bind_iff.mp h
    obtain ⟨rs, L₂, L₃, h3, h4, rfl⟩ := GoodRet.bind_iff.mp h2
    obtain ⟨hb1, hb2⟩ := GoodRet.pure_iff.mp h4
    subst hb2
    simp only [Prod.mk.injEq] at hb1
    obtain ⟨rfl, rfl⟩ := hb1
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := refreshM_replay h1 hwa
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := refreshAllM_replay gs h3 a1
    refine ⟨b1, fun e he => b2 e (a2 e he), fun o ho => ?_, ?_, fun hk G' hG' e he => ?_, ?_⟩
    · simp only [List.append_nil] at ho
      rw [Fits.append] at ho
      simp only [refreshAll]
      rw [← a3 o ho.1, ← b3 o ho.2]
    · obtain ⟨gsub, hsub, hmap⟩ := b4
      rcases a4 with rfl | ⟨ans, rfl⟩
      · exact ⟨gsub, hsub.cons _, by simpa using hmap⟩
      · exact ⟨G :: gsub, hsub.cons₂ _, by simp [hmap]⟩
    · simp only [List.mem_cons] at hG'
      rcases hG' with rfl | hG'
      · exact b2 _ (a5 (fun e he => hk G (List.mem_cons_self ..) e he) e he)
      · exact b5 (fun G'' hG'' e he => a2 e (hk G'' (List.mem_cons_of_mem _ hG'') e he)) G' hG' e he
    · simp [b6, a6, List.map_append, List.reverse_append]

/-! ## The contraction -/

theorem absorbF_sub : ∀ (k : ℕ) (H : Finset V) (gs : List (Group V)), ∀ G ∈ (absorbF k H gs).2, G ∈ gs
  | 0, H, gs, G, hG => by simpa [absorbF] using hG
  | k + 1, H, gs, G, hG => by
    simp only [absorbF] at hG
    cases hs : split (fun G => decide (lg G.verts.card = lg H.card)) gs with
    | none => simpa [hs] using hG
    | some r =>
      obtain ⟨g1, G0, g2⟩ := r
      simp only [hs] at hG
      have h1 := (split_some hs).1
      have := absorbF_sub k _ _ G hG
      rw [h1]
      simp only [List.mem_append] at this ⊢
      rcases this with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)

theorem contractNodeM_replay {g : Graph V} {wl wl' : WL V} {y : V → ℤ} {a : Node V} {rest : List (Node V)}
    {n : Node V} {L : List (Σ q : TopKQ V, TopKR V q)}
    (h : GoodRet (TopKGood g) (contractNodeM wl y a rest) (n, wl') L) (hwa : WA g wl) :
    ∃ ans, L = [⟨⟨(absorb (unionV (pick a rest).2) (pick a rest).1.groups).1,
        (pick a rest).1.verts ∪ unionV (pick a rest).2, y,
        (absorb (unionV (pick a rest).2) (pick a rest).1.groups).1.card⟩, ans⟩] ∧ wl' = ans ++ wl ∧
      WA g wl' ∧ (∀ o, Fits g o L → n = contractNode o g y a rest) ∧
      (∀ G ∈ n.groups, (∀ e ∈ G.entries, Known wl' e) ∨ G ∈ (pick a rest).1.groups) := by
  unfold contractNodeM at h
  obtain ⟨⟨r1, r2⟩, L₁, L₂, h1, h2, rfl⟩ := GoodRet.bind_iff.mp h
  obtain ⟨ans, hg, rfl, rfl, rfl⟩ := askBuild_replay h1 hwa
  obtain ⟨hb1, hb2⟩ := GoodRet.pure_iff.mp h2
  subst hb2
  simp only [Prod.mk.injEq] at hb1
  obtain ⟨rfl, rfl⟩ := hb1
  refine ⟨ans, by simp, rfl, hwa.append hg.2, fun o ho => ?_, fun G hG => ?_⟩
  · simp only [List.append_nil] at ho
    simp only [contractNode]
    rw [askBuild_build hg hwa ho]
  · simp only [List.mem_cons] at hG
    rcases hG with rfl | hG
    · exact Or.inl (buildW_entries_known (fun e he => Known.of_mem he))
    · exact Or.inr (absorbF_sub _ _ _ G hG)

theorem mem_pushed {α : Type*} (a : α) (p f : List α) (T : α) : T ∈ a :: p ++ f ↔ T = a ∨ T ∈ p ∨ T ∈ f := by
  simp [or_assoc]

theorem routeM_replay {g : Graph V} {wl wl' : WL V} {st st' : St V} {a : Node V}
    {L : List (Σ q : TopKQ V, TopKR V q)}
    (h : GoodRet (TopKGood g) (routeM wl st a) (st', wl') L) (hwa : WA g wl) :
    WA g wl' ∧ (∀ e, Known wl e → Known wl' e) ∧ (∀ o, Fits g o L → st' = route o g st a) ∧
    st'.builds = (L.map vk).reverse ++ st.builds ∧
    (L = [] ∨ ∃ seg b pre ans, split (fun T => decide (a.inE.1 ∈ T.verts)) st.path = some (seg, b, pre) ∧
      a.inE.1 ∉ st.A.verts ∧
      L = [⟨⟨(absorb (unionV (pick a (seg ++ [b])).2) (pick a (seg ++ [b])).1.groups).1,
        (pick a (seg ++ [b])).1.verts ∪ unionV (pick a (seg ++ [b])).2, st.y,
        (absorb (unionV (pick a (seg ++ [b])).2) (pick a (seg ++ [b])).1.groups).1.card⟩, ans⟩]) ∧
    ((∀ T ∈ a :: st.path ++ st.free, ∀ G ∈ T.groups, ∀ e ∈ G.entries, Known wl e) →
      ∀ T ∈ tops st', ∀ G ∈ T.groups, ∀ e ∈ G.entries, Known wl' e) := by
  unfold routeM at h
  by_cases hu : a.inE.1 ∈ st.A.verts
  · simp only [hu, if_true] at h
    obtain ⟨h1, h2⟩ := GoodRet.pure_iff.mp h
    simp only [Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    subst h2
    refine ⟨hwa, fun e he => he, fun o _ => ?_, by simp, Or.inl rfl, fun hk T hT => ?_⟩
    · simp [route, hu]
    · apply hk
      simp only [tops, Option.toList_none, List.nil_append, List.append_nil] at hT
      exact (mem_pushed _ _ _ _).mpr (Or.inr (Or.inr hT))
  · simp only [hu, ite_false] at h
    cases hsp : split (fun T => decide (a.inE.1 ∈ T.verts)) st.path with
    | some r =>
      obtain ⟨seg, b, pre⟩ := r
      simp only [hsp] at h
      obtain ⟨⟨n, w2⟩, L₁, L₂, h1, h2, rfl⟩ := GoodRet.bind_iff.mp h
      obtain ⟨ans, rfl, rfl, hwa', hfit, hgr⟩ := contractNodeM_replay h1 hwa
      obtain ⟨hb1, hb2⟩ := GoodRet.pure_iff.mp h2
      subst hb2
      simp only [Prod.mk.injEq] at hb1
      obtain ⟨rfl, rfl⟩ := hb1
      have hmem : st.path = seg ++ b :: pre := (split_some hsp).1
      refine ⟨hwa', fun e he => he.append _, fun o ho => ?_, by simp [vk, contractH], Or.inr ⟨seg, b, pre, ans, rfl, hu, by simp⟩,
        fun hk T hT G hG e he => ?_⟩
      · simp only [List.append_nil] at ho
        simp only [route, hu, ite_false, hsp]
        rw [hfit o ho]
      · have hpre : ∀ T ∈ pre, T ∈ st.path := fun T hT => by rw [hmem]; simp [hT]
        simp only [tops, Option.toList_some, List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at hT
        rcases hT with rfl | hT | hT
        · rcases hgr G hG with h' | h'
          · exact h' e he
          · have hS : (pick a (seg ++ [b])).1 ∈ a :: st.path ++ st.free := by
              have := (pick_perm a (seg ++ [b])).mem_iff.mp (List.mem_cons_self ..)
              rw [mem_pushed]
              simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at this
              rcases this with h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl (by rw [hmem]; simp [h]))
              · exact Or.inr (Or.inl (by rw [hmem]; simp [h]))
            exact Known.append _ (hk _ hS G h' e he)
        · exact Known.append _ (hk T ((mem_pushed _ _ _ _).mpr (Or.inr (Or.inl (hpre T hT)))) G hG e he)
        · exact Known.append _ (hk T ((mem_pushed _ _ _ _).mpr (Or.inr (Or.inr hT))) G hG e he)
    | none =>
      simp only [hsp] at h
      cases hsf : split (fun T => decide (a.inE.1 ∈ T.verts)) st.free with
      | some r =>
        obtain ⟨f1, b, f2⟩ := r
        simp only [hsf] at h
        obtain ⟨h1, h2⟩ := GoodRet.pure_iff.mp h
        simp only [Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        subst h2
        have hmem : st.free = f1 ++ b :: f2 := (split_some hsf).1
        refine ⟨hwa, fun e he => he, fun o _ => ?_, by simp, Or.inl rfl, fun hk T hT => ?_⟩
        · simp [route, hu, hsp, hsf]
        · simp only [tops, Option.toList_some, List.cons_append, List.nil_append, List.mem_cons,
            List.mem_append] at hT
          have hT' : T = b ∨ T = a ∨ T ∈ st.path ∨ T ∈ f1 ∨ T ∈ f2 := by tauto
          apply hk
          rw [mem_pushed]
          rcases hT' with rfl | rfl | h | h | h
          · right; right; rw [hmem]; simp
          · left; rfl
          · right; left; exact h
          · right; right; rw [hmem]; simp [h]
          · right; right; rw [hmem]; simp [h]
      | none =>
        simp only [hsf] at h
        obtain ⟨h1, h2⟩ := GoodRet.pure_iff.mp h
        simp only [Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        subst h2
        refine ⟨hwa, fun e he => he, fun o _ => ?_, by simp, Or.inl rfl, fun hk T hT => ?_⟩
        · simp [route, hu, hsp, hsf]
        · apply hk
          simp only [tops, Option.toList_none, List.nil_append, List.append_nil] at hT
          exact (mem_pushed _ _ _ _).mpr (Or.inr (Or.inr hT))

/-! ## One step -/

/-- The state of an outcome. -/
def Out.st : Out V → St V
  | .running s => s
  | .done s => s
  | .noArb s => s
  | .outOfFuel s => s

theorem minBy_congr {α : Type*} {F F' : α → ℤ} :
    ∀ {l : List α}, (∀ x ∈ l, F x = F' x) → minBy F l = minBy F' l
  | [], _ => rfl
  | a :: l, h => by
    simp only [minBy]
    have ih := minBy_congr (F := F) (F' := F') (l := l) fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [ih]
    cases hm : minBy F' l with
    | none => rfl
    | some b =>
      have hb := (minBy_some hm).1
      simp only [h a (List.mem_cons_self ..), h b (List.mem_cons_of_mem _ hb)]

theorem heads_mem {C : Finset V} {gs : List (Group V)} {e : V × V} (h : e ∈ heads C gs) :
    ∃ G ∈ gs, e ∈ G.entries := by
  obtain ⟨G, hG, hh⟩ := List.mem_filterMap.mp h
  exact ⟨G, hG, (headOut_mem hh).1⟩

/-- Two correct answers to calls with the same items and disjoint groups are equal (and empty). -/
theorem answers_eq_of_disjoint {g : Graph V} {p p' : Σ q : TopKQ V, TopKR V q} (hp : TopKGood g p.1 p.2)
    (hp' : TopKGood g p'.1 p'.2) (hd : Disjoint p.1.verts p'.1.verts)
    (hi : inEdges g p.1.verts = inEdges g p'.1.verts) : p.2.map Prod.fst = p'.2.map Prod.fst := by
  have hempty : inEdges g p.1.verts = ∅ := by
    ext e
    simp only [Finset.notMem_empty, iff_false]
    intro he
    have he' : e ∈ inEdges g p'.1.verts := hi ▸ he
    exact Finset.disjoint_left.mp hd (mem_inEdges.mp he).2 (mem_inEdges.mp he').2
  have h1 : p.2.map Prod.fst = [] := by
    have := hp.1.subset
    rw [hempty] at this
    exact List.eq_nil_iff_forall_not_mem.mpr fun e he => by simpa using this (List.mem_toFinset.mpr he)
  have h2 : p'.2.map Prod.fst = [] := by
    have := hp'.1.subset
    rw [← hi, hempty] at this
    exact List.eq_nil_iff_forall_not_mem.mpr fun e he => by simpa using this (List.mem_toFinset.mpr he)
  rw [h1, h2]

theorem route_contract_K_pos {o : Oracle V} {g : Graph V} {us : List V} {st : St V} {a b : Node V}
    {seg pre : List (Node V)} (hsp : split (fun T => decide (a.inE.1 ∈ T.verts)) st.path = some (seg, b, pre))
    (hu : a.inE.1 ∉ st.A.verts) (hS : SInv g us (route o g st a)) :
    1 ≤ (absorb (unionV (pick a (seg ++ [b])).2) (pick a (seg ++ [b])).1.groups).1.card := by
  have hcur : (route o g st a).cur = some (contractNode o g st.y a (seg ++ [b])) := by
    simp [route, hu, hsp]
  have hmem : contractNode o g st.y a (seg ++ [b]) ∈ tops (route o g st a) := by simp [tops, hcur]
  have hN := hS.node _ hmem
  have hG := hN.groups (build o g ((pick a (seg ++ [b])).1.verts ∪ unionV (pick a (seg ++ [b])).2) st.y
    (absorb (unionV (pick a (seg ++ [b])).2) (pick a (seg ++ [b])).1.groups).1
    (absorb (unionV (pick a (seg ++ [b])).2) (pick a (seg ++ [b])).1.groups).1.card) (by simp [contractNode])
  simpa [build] using hG.K_pos

theorem stepM_replay {g : Graph V} {us : List V} {wl wl' : WL V} {st : St V} {out : Out V}
    {L : List (Σ q : TopKQ V, TopKR V q)} (hS : SInv g us st) (hwa : WA g wl)
    (hek : ∀ T ∈ tops st, ∀ G ∈ T.groups, ∀ e ∈ G.entries, Known wl e)
    (h : GoodRet (TopKGood g) (stepM wl st) (out, wl') L) :
    ∃ o₁ o₂ : Oracle V, o₁.Correct ∧ o₂.Correct ∧ step2 o₁ o₂ g st = out ∧ WA g wl' ∧
      (∀ T ∈ tops out.st, ∀ G ∈ T.groups, ∀ e ∈ G.entries, Known wl' e) ∧
      out.st.builds = (L.map vk).reverse ++ st.builds ∧ (∀ p ∈ L, 1 ≤ p.1.K) := by
  unfold stepM at h
  obtain ⟨o0, ho0⟩ := exists_correct_oracle V
  cases hc : st.cur with
  | none =>
    simp only [hc] at h
    have hp := hS.curNone hc
    cases hf : st.free with
    | nil =>
      simp only [hf] at h
      obtain ⟨h1, h2⟩ := GoodRet.pure_iff.mp h
      simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      subst h2
      exact ⟨o0, o0, ho0, ho0, by simp [step2, hc, hf], hwa, hek, by simp [Out.st], by simp⟩
    | cons a rest =>
      simp only [hf] at h
      obtain ⟨h1, h2⟩ := GoodRet.pure_iff.mp h
      simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      subst h2
      refine ⟨o0, o0, ho0, ho0, by simp [step2, hc, hf], hwa, fun T hT => hek T ?_, by simp [Out.st], by simp⟩
      simpa [tops, Out.st, hc, hp, hf] using hT
  | some a =>
    simp only [hc] at h
    have hmem : a ∈ tops st := by simp [tops, hc]
    have hN := hS.node a hmem
    obtain ⟨⟨⟨gs, bl⟩, wl1⟩, L₁, L₂', h1, h2, rfl⟩ := GoodRet.bind_iff.mp h
    obtain ⟨a1, a2, a3, ⟨gsub, hsub, hmap⟩, a5, a6⟩ := refreshAllM_replay _ h1 hwa
    simp only at a5 a6
    have hKa : ∀ p ∈ L₁, 1 ≤ p.1.K := by
      intro p hp
      have : p.1 ∈ L₁.map Sigma.fst := List.mem_map_of_mem hp
      rw [hmap] at this
      obtain ⟨G, hG, hGe⟩ := List.mem_map.mp this
      have := (hN.groups G (hsub.subset hG)).K_pos
      rw [← hGe]
      simp only
      omega
    -- the oracle of the rebuilds
    have hL₁good := h1.forall_good
    have hpw : L₁.Pairwise (fun p p' => Disjoint p.1.verts p'.1.verts) := by
      have e : L₁.map (fun p => p.1.verts) = gsub.map Group.verts := by
        have := congrArg (List.map TopKQ.verts) hmap
        simpa [List.map_map, Function.comp_def] using this
      have h3 : (L₁.map (fun p => p.1.verts)).Pairwise Disjoint := by
        rw [e]
        exact (hN.pw).sublist (hsub.map _)
      exact List.pairwise_map.mp h3
    have hcons₁ : ∀ p ∈ L₁, ∀ p' ∈ L₁, inEdges g p.1.verts = inEdges g p'.1.verts →
        buildF g p.1.C p.1.y = buildF g p'.1.C p'.1.y → p.1.K = p'.1.K → p.2.map Prod.fst = p'.2.map Prod.fst := by
      intro p hp p' hp' hi _ _
      by_cases hpp : p = p'
      · rw [hpp]
      · haveI : Std.Symm (fun p p' : Σ q : TopKQ V, TopKR V q => Disjoint p.1.verts p'.1.verts) :=
          ⟨fun _ _ hh => hh.symm⟩
        exact answers_eq_of_disjoint (hL₁good p hp) (hL₁good p' hp')
          (hpw.forall hp hp' hpp) hi
    obtain ⟨o₁, ho₁, hfit₁⟩ := exists_fits_oracle g L₁ hL₁good hcons₁
    have hR : refreshAll o₁ g a.verts st.y a.groups = (gs, bl) := (a3 o₁ hfit₁).symm
    -- known entries
    have hkA : ∀ G ∈ a.groups, ∀ e ∈ G.entries, Known wl e := fun G hG e he => hek a hmem G hG e he
    have hkgs := a5 hkA
    have hkh : ∀ e ∈ heads a.verts gs, Known wl1 e := by
      intro e he
      obtain ⟨G, hG, hGe⟩ := heads_mem he
      exact hkgs G hG e hGe
    have hmin : minBy (redCost g st.y) (heads a.verts gs) = minBy (redCostW wl1 st.y) (heads a.verts gs) :=
      minBy_congr fun e he => by simp only [redCost, redCostW, lookupW_eq a1 (hkh e he)]
    have hother : ∀ T ∈ st.path ++ st.free, ∀ G ∈ T.groups, ∀ e ∈ G.entries, Known wl1 e := by
      intro T hT G hG e he
      refine a2 e (hek T ?_ G hG e he)
      simp only [tops, List.mem_append] at hT ⊢
      tauto
    cases hm : minBy (redCostW wl1 st.y) (heads a.verts gs) with
    | none =>
      simp only [hm] at h2
      obtain ⟨hb1, hb2⟩ := GoodRet.pure_iff.mp h2
      simp only [Prod.mk.injEq] at hb1
      obtain ⟨rfl, rfl⟩ := hb1
      subst hb2
      refine ⟨o₁, o₁, ho₁, ho₁, ?_, a1, ?_, ?_, ?_⟩
      · simp only [step2, hc, refreshed, hR, hmin, hm]
      · intro T hT G hG e he
        simp only [Out.st, tops, Option.toList_some, List.cons_append, List.nil_append, List.mem_cons,
          List.mem_append] at hT
        rcases hT with rfl | hT | hT
        · simp only at hG
          exact hkgs G hG e he
        · exact hother T (List.mem_append_left _ hT) G hG e he
        · exact hother T (List.mem_append_right _ hT) G hG e he
      · simp [Out.st, a6]
      · simpa using hKa
    | some e =>
      simp only [hm] at h2
      obtain ⟨⟨t1, t2⟩, L₃, L₄, h3, h4, rfl⟩ := GoodRet.bind_iff.mp h2
      obtain ⟨hb1, hb2⟩ := GoodRet.pure_iff.mp h4
      simp only [Prod.mk.injEq] at hb1
      obtain ⟨rfl, rfl⟩ := hb1
      subst hb2
      have he_mem : e ∈ heads a.verts gs := (minBy_some hm).1
      have hrc : redCost g st.y e = redCostW wl1 st.y e := by
        simp only [redCost, redCostW, lookupW_eq a1 (hkh e he_mem)]
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := routeM_replay h3 a1
      have hs1 : ∀ p ∈ L₃, ∀ p' ∈ L₃, p = p' := by
        rcases b5 with rfl | ⟨seg, b, pre, ans, -, -, rfl⟩
        · simp
        · simp
      have hL₃good := h3.forall_good
      have hcons₂ : ∀ p ∈ L₃, ∀ p' ∈ L₃, inEdges g p.1.verts = inEdges g p'.1.verts →
          buildF g p.1.C p.1.y = buildF g p'.1.C p'.1.y → p.1.K = p'.1.K → p.2.map Prod.fst = p'.2.map Prod.fst := by
        intro p hp p' hp' _ _ _
        rw [hs1 p hp p' hp']
      obtain ⟨o₂, ho₂, hfit₂⟩ := exists_fits_oracle g L₃ hL₃good hcons₂
      have hrun : step2 o₁ o₂ g st = .running t1 := by
        simp only [step2, hc, refreshed, hR, hmin, hm]
        rw [hrc, b3 o₂ hfit₂]
      refine ⟨o₁, o₂, ho₁, ho₂, hrun, b1, ?_, ?_, ?_⟩
      · refine b6 ?_
        intro T hT G hG e' he'
        simp only [selected, List.mem_append, List.mem_cons] at hT
        rcases hT with (rfl | hT) | hT
        · exact hkgs G hG e' he'
        · exact hother T (List.mem_append_left _ hT) G hG e' he'
        · exact hother T (List.mem_append_right _ hT) G hG e' he'
      · simp only [Out.st, List.map_append, List.reverse_append]
        rw [b4]
        simp [selected, a6, List.append_assoc]
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hKa p hp
        · rcases b5 with rfl | ⟨seg, b, pre, ans, hsp, hu, rfl⟩
          · exact absurd hp (List.not_mem_nil)
          · have hp1 := List.mem_singleton.mp hp
            subst hp1
            have hsi := step2_sinv ho₁.structural ho₂.structural hS hrun
            have hrt := b3 o₂ hfit₂
            rw [hrt] at hsi
            exact route_contract_K_pos hsp hu hsi

/-! ## The initial state -/

theorem singletonM_replay {g : Graph V} {wl wl' : WL V} {v : V} {n : Node V}
    {L : List (Σ q : TopKQ V, TopKR V q)} (h : GoodRet (TopKGood g) (singletonM wl v) (n, wl') L)
    (hwa : WA g wl) :
    ∃ ans, L = [⟨⟨{v}, {v}, fun _ => 0, 1⟩, ans⟩] ∧ WA g wl' ∧ wl' = ans ++ wl ∧
      (∀ o, Fits g o L → n = Node.singleton o g v) ∧ (∀ G ∈ n.groups, ∀ e ∈ G.entries, Known wl' e) := by
  unfold singletonM at h
  obtain ⟨⟨r1, r2⟩, L₁, L₂, h1, h2, rfl⟩ := GoodRet.bind_iff.mp h
  obtain ⟨ans, hg, rfl, rfl, rfl⟩ := askBuild_replay h1 hwa
  obtain ⟨hb1, hb2⟩ := GoodRet.pure_iff.mp h2
  subst hb2
  simp only [Prod.mk.injEq] at hb1
  obtain ⟨rfl, rfl⟩ := hb1
  refine ⟨ans, by simp, hwa.append hg.2, rfl, fun o ho => ?_, fun G hG e he => ?_⟩
  · simp only [List.append_nil] at ho
    simp only [Node.singleton]
    rw [askBuild_build hg hwa ho]
  · simp only [List.mem_singleton] at hG
    subst hG
    exact buildW_entries_known (fun e he => Known.of_mem he) e he

theorem initM_replay {g : Graph V} :
    ∀ (us : List V) {wl wl' : WL V} {ns : List (Node V)} {L : List (Σ q : TopKQ V, TopKR V q)},
    GoodRet (TopKGood g) (initM wl us) (ns, wl') L → WA g wl →
    WA g wl' ∧ (∀ e, Known wl e → Known wl' e) ∧ (∀ o, Fits g o L → ns = us.map (Node.singleton o g)) ∧
    L.map Sigma.fst = us.map (fun v => (⟨{v}, {v}, fun _ => 0, 1⟩ : TopKQ V)) ∧
    ∀ T ∈ ns, ∀ G ∈ T.groups, ∀ e ∈ G.entries, Known wl' e
  | [], wl, wl', ns, L, h, hwa => by
    unfold initM at h
    obtain ⟨h1, h2⟩ := GoodRet.pure_iff.mp h
    simp only [Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    subst h2
    exact ⟨hwa, fun e he => he, fun o _ => rfl, rfl, fun T hT => by simp at hT⟩
  | v :: us, wl, wl', ns, L, h, hwa => by
    unfold initM at h
    obtain ⟨⟨n1, w1⟩, L₁, L₂', h1, h2, rfl⟩ := GoodRet.bind_iff.mp h
    obtain ⟨⟨ns2, w2⟩, L₂, L₃, h3, h4, rfl⟩ := GoodRet.bind_iff.mp h2
    obtain ⟨hb1, hb2⟩ := GoodRet.pure_iff.mp h4
    subst hb2
    simp only [Prod.mk.injEq] at hb1
    obtain ⟨rfl, rfl⟩ := hb1
    obtain ⟨ans, rfl, a1, rfl, a3, a4⟩ := singletonM_replay h1 hwa
    obtain ⟨b1, bm, b2, b3, b4⟩ := initM_replay us h3 a1
    refine ⟨b1, fun e he => bm e (Known.append _ he), fun o ho => ?_, ?_, fun T hT G hG e he => ?_⟩
    · simp only [List.append_nil] at ho
      rw [List.singleton_append, Fits.cons] at ho
      simp only [List.map_cons]
      rw [← a3 o (by simpa [Fits] using ho.1), ← b2 o ho.2]
    · simp [b3]
    · simp only [List.mem_cons] at hT
      rcases hT with rfl | hT
      · exact bm e (a4 G hG e he)
      · exact b4 T hT G hG e he

/-- The initial state of `initStM`, from the initial nodes. -/
def initStOf (root : V) (us : List V) (ns : List (Node V)) : St V :=
  { y := fun _ => 0
    duals := []
    A := ⟨{root}, id, 0, []⟩
    free := ns
    path := []
    cur := none
    builds := us.map fun v => (({v} : Finset V), 1) }

/-! ## The run -/

/-- What a finished run says. -/
def OutOK (g : Graph V) : Out V → Prop
  | .done s => IsMinArb g s.A.par
  | .noArb _ => ¬ ∃ p, IsArb g p
  | .running _ => False
  | .outOfFuel _ => False

theorem step2_ne_outOfFuel (o₁ o₂ : Oracle V) (g : Graph V) (st s : St V) :
    step2 o₁ o₂ g st ≠ .outOfFuel s := by
  unfold step2
  split
  · split <;> simp
  · dsimp only
    split <;> simp

theorem runM_replay {g : Graph V} {us : List V} :
    ∀ (k : ℕ) {wl wl' : WL V} {st : St V} {out : Out V} {L : List (Σ q : TopKQ V, TopKR V q)},
    SInv g us st → CInv g st → measure st < k → WA g wl →
    (∀ T ∈ tops st, ∀ G ∈ T.groups, ∀ e ∈ G.entries, Known wl e) →
    GoodRet (TopKGood g) (runM k wl st) (out, wl') L →
    OutOK g out ∧ SInv g us out.st ∧ out.st.builds = (L.map vk).reverse ++ st.builds ∧ (∀ p ∈ L, 1 ≤ p.1.K)
  | 0, _, _, _, _, _, _, _, hm, _, _, _ => absurd hm (Nat.not_lt_zero _)
  | k + 1, wl, wl', st, out, L, hS, hC, hm, hwa, hek, h => by
    unfold runM at h
    obtain ⟨⟨o1, w1⟩, L₁, L₂, h1, h2, rfl⟩ := GoodRet.bind_iff.mp h
    obtain ⟨oa, ob, hoa, hob, hstep, a1, a2, a3, a4⟩ := stepM_replay hS hwa hek h1
    cases o1 with
    | running st' =>
      dsimp only at h2
      have hS' := step2_sinv hoa.structural hob.structural hS hstep
      have hC' := step2_cinv hoa hob hS hC hstep
      have hmeas := step2_measure hstep
      obtain ⟨c1, c2, c3, c4⟩ := runM_replay k hS' hC' (by omega) a1 a2 h2
      refine ⟨c1, c2, ?_, ?_⟩
      · rw [c3]
        simp only [Out.st] at a3
        rw [a3]
        simp [List.map_append, List.reverse_append, List.append_assoc]
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact a4 p hp
        · exact c4 p hp
    | done s =>
      dsimp only at h2
      obtain ⟨hb1, hb2⟩ := GoodRet.pure_iff.mp h2
      simp only [Prod.mk.injEq] at hb1
      obtain ⟨rfl, rfl⟩ := hb1
      subst hb2
      obtain ⟨rfl, hc, hf⟩ := step2_done hstep
      exact ⟨done_isMinArb hS hC hc hf, hS, by simpa using a3, by simpa using a4⟩
    | noArb s =>
      dsimp only at h2
      obtain ⟨hb1, hb2⟩ := GoodRet.pure_iff.mp h2
      simp only [Prod.mk.injEq] at hb1
      obtain ⟨rfl, rfl⟩ := hb1
      subst hb2
      obtain ⟨a, hc, rfl, hmin⟩ := step2_noArb hstep
      exact ⟨noArb_correct hoa hS hC hc hmin, refreshed_sinv hoa.structural hS hc, by simpa using a3, by simpa using a4⟩
    | outOfFuel s => exact absurd hstep (step2_ne_outOfFuel _ _ _ _ _)

/-- **The program is the algorithm with correct oracles.** Along a run of `solveM` all of whose answers are
correct: an output `some p` is a minimum arborescence, an output `none` is a correct report of none, every query has
`K ≥ 1`, and the queries are the builds of a trace of the abstract machine. -/
theorem solveM_replay {g : Graph V} {vs : List V} (hvs : vs.Nodup) (hall : ∀ v, v ∈ vs)
    {a : Option (V → V)} {L : List (Σ q : TopKQ V, TopKR V q)}
    (h : GoodRet (TopKGood g) (solveM g.root vs) a L) :
    (∀ p, a = some p → IsMinArb g p) ∧ (a = none → ¬ ∃ p, IsArb g p) ∧ (∀ p ∈ L, 1 ≤ p.1.K) ∧
    ∃ us evs σ, us.Nodup ∧ Run us evs σ ∧ (allBuilds us evs).Perm (L.map vk) := by
  unfold solveM at h
  set us := vs.filter fun v => decide (v ≠ g.root) with hus
  have hroot : g.root ∉ us := by simp [hus]
  have hnd : us.Nodup := hvs.filter _
  have hall' : ∀ v, v ≠ g.root → v ∈ us := fun v hv => by simp [hus, hv, hall]
  obtain ⟨⟨st0, w0⟩, L₁, L₂', h1, h2, rfl⟩ := GoodRet.bind_iff.mp h
  obtain ⟨⟨out, w1⟩, L₂, L₃, h3, h4, rfl⟩ := GoodRet.bind_iff.mp h2
  obtain ⟨hb1, hb2⟩ := GoodRet.pure_iff.mp h4
  subst hb2
  unfold initStM at h1
  obtain ⟨⟨ns, wn⟩, L₀, L₀', hi, hi', rfl⟩ := GoodRet.bind_iff.mp h1
  obtain ⟨hc1, hc2⟩ := GoodRet.pure_iff.mp hi'
  subst hc2
  simp only [Prod.mk.injEq] at hc1
  obtain ⟨rfl, rfl⟩ := hc1
  obtain ⟨i1, -, i2, i3, i4⟩ := initM_replay us hi (by intro p hp; simp at hp)
  -- an oracle for the initial calls
  have hgood := hi.forall_good
  have hpw : (L₀.map (fun p => p.1.verts)).Pairwise Disjoint := by
    have e : L₀.map (fun p => p.1.verts) = us.map (fun v => ({v} : Finset V)) := by
      have := congrArg (List.map TopKQ.verts) i3
      simpa [List.map_map, Function.comp_def] using this
    rw [e]
    exact List.Pairwise.map _ (fun a b hab => Finset.disjoint_singleton.mpr hab) (hnd.imp (fun h => h))
  have hpw' : L₀.Pairwise (fun p p' => Disjoint p.1.verts p'.1.verts) := List.pairwise_map.mp hpw
  have hcons : ∀ p ∈ L₀, ∀ p' ∈ L₀, inEdges g p.1.verts = inEdges g p'.1.verts →
      buildF g p.1.C p.1.y = buildF g p'.1.C p'.1.y → p.1.K = p'.1.K → p.2.map Prod.fst = p'.2.map Prod.fst := by
    intro p hp p' hp' hi _ _
    by_cases hpp : p = p'
    · rw [hpp]
    · haveI : Std.Symm (fun p p' : Σ q : TopKQ V, TopKR V q => Disjoint p.1.verts p'.1.verts) :=
        ⟨fun _ _ hh => hh.symm⟩
      exact answers_eq_of_disjoint (hgood p hp) (hgood p' hp') (hpw'.forall hp hp' hpp) hi
  obtain ⟨o0, ho0, hfit0⟩ := exists_fits_oracle g L₀ hgood hcons
  have hns := i2 o0 hfit0
  have hinit : initStOf g.root us ns = initSt o0 g us := by
    simp [initStOf, initSt, hns]
  have hS0 := init_sinv (o := o0) ho0.structural g hnd hroot hall'
  have hC0 := init_cinv (o := o0) ho0 g hroot
  rw [← hinit] at hS0 hC0
  have hek0 : ∀ T ∈ tops (initStOf g.root us ns), ∀ G ∈ T.groups, ∀ e ∈ G.entries, Known w0 e := by
    intro T hT
    exact i4 T (by simpa [tops, initStOf] using hT)
  have hmeas : measure (initStOf g.root us ns) < 2 * us.length + 1 := by
    rw [hinit]
    exact measure_init o0 g us
  change GoodRet (TopKGood g) (runM (2 * us.length + 1) w0 (initStOf g.root us ns)) (out, w1) L₂ at h3
  obtain ⟨r1, r2, r3, r4⟩ := runM_replay _ hS0 hC0 hmeas i1 hek0 h3
  have hL₀vk : L₀.map vk = us.map fun v => (({v} : Finset V), 1) := by
    have := congrArg (List.map fun q : TopKQ V => (q.verts, q.K)) i3
    show L₀.map (fun p => (p.1.verts, p.1.K)) = _
    simpa [List.map_map, Function.comp_def] using this
  refine ⟨?_, ?_, ?_, us, ?_⟩
  · intro p hp
    rw [hb1] at hp
    cases out with
    | done s => simp only [Option.some.injEq] at hp; subst hp; exact r1
    | noArb s => simp at hp
    | running s => simp at hp
    | outOfFuel s => simp at hp
  · intro hn
    rw [hb1] at hn
    cases out with
    | done s => simp at hn
    | noArb s => exact r1
    | running s => exact r1.elim
    | outOfFuel s => exact r1.elim
  · intro p hp
    simp only [List.append_nil, List.mem_append] at hp
    rcases hp with hp | hp
    · have : p.1 ∈ L₀.map Sigma.fst := List.mem_map_of_mem hp
      rw [i3] at this
      obtain ⟨v, -, hv⟩ := List.mem_map.mp this
      rw [← hv]
    · exact r4 p hp
  · obtain ⟨evs, hrun, hb⟩ := r2.run
    refine ⟨evs, _, hnd, hrun, ?_⟩
    rw [hb, r3]
    show ((L₂.map vk).reverse ++ us.map fun v => (({v} : Finset V), 1)).Perm _
    rw [← hL₀vk]
    simp only [List.append_nil, List.map_append]
    exact ((List.reverse_perm _).append_right _).trans List.perm_append_comm

end Arborescence
