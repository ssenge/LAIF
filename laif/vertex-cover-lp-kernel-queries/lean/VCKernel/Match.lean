import VCKernel.Basic

/-!
# Matchings of the double cover, the alternating cover and the kernel

A bipartite graph with both sides a copy of `V` and edge relation `adj` (the double cover of a graph).
A matching is a finite set of pairs `(v, w)`, meaning the edge `v_L w_R`.
-/

namespace VCKernel

open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

variable {V : Type} [Fintype V]

/-- `S` is a vertex cover of the graph with adjacency relation `adj`. -/
def Cov (adj : V → V → Prop) (S : Finset V) : Prop := ∀ v w, adj v w → v ∈ S ∨ w ∈ S

/-- `M` is a matching of the bipartite double cover: its pairs are edges and no vertex of either side
occurs twice. -/
def IsMatch (adj : V → V → Prop) (M : Finset (V × V)) : Prop :=
  (∀ e ∈ M, adj e.1 e.2) ∧ (∀ e ∈ M, ∀ e' ∈ M, e.1 = e'.1 → e = e') ∧
    (∀ e ∈ M, ∀ e' ∈ M, e.2 = e'.2 → e = e')

/-- Matched vertices on the left side. -/
noncomputable def lm (M : Finset (V × V)) : Finset V := M.image Prod.fst

/-- Matched vertices on the right side. -/
noncomputable def rm (M : Finset (V × V)) : Finset V := M.image Prod.snd

/-- The left partner of a matched right vertex. -/
noncomputable def ptn (M : Finset (V × V)) (w : V) : V :=
  if h : ∃ v, (v, w) ∈ M then h.choose else w

theorem IsMatch.card_lm {adj : V → V → Prop} {M : Finset (V × V)} (hM : IsMatch adj M) :
    (lm M).card = M.card :=
  Finset.card_image_of_injOn fun e he e' he' h => hM.2.1 e he e' he' h

theorem IsMatch.card_rm {adj : V → V → Prop} {M : Finset (V × V)} (hM : IsMatch adj M) :
    (rm M).card = M.card :=
  Finset.card_image_of_injOn fun e he e' he' h => hM.2.2 e he e' he' h

theorem ptn_mem {adj : V → V → Prop} {M : Finset (V × V)} {w : V} (hw : w ∈ rm M) :
    (ptn M w, w) ∈ M := by
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hw
  have h : ∃ v, (v, e.2) ∈ M := ⟨e.1, by simpa using he⟩
  rw [ptn, dif_pos h]
  exact h.choose_spec

theorem ptn_eq {adj : V → V → Prop} {M : Finset (V × V)} (hM : IsMatch adj M) {v w : V}
    (h : (v, w) ∈ M) : ptn M w = v := by
  have h' : ∃ v, (v, w) ∈ M := ⟨v, h⟩
  rw [ptn, dif_pos h']
  have := hM.2.2 _ h'.choose_spec _ h rfl
  simpa using congrArg Prod.fst this

theorem ptn_mem_lm {adj : V → V → Prop} {M : Finset (V × V)} {w : V} (hw : w ∈ rm M) :
    ptn M w ∈ lm M :=
  Finset.mem_image.2 ⟨_, ptn_mem (adj := adj) hw, rfl⟩

theorem ptn_injOn {adj : V → V → Prop} {M : Finset (V × V)} (hM : IsMatch adj M) :
    Set.InjOn (ptn M) (rm M : Set V) := by
  intro w hw w' hw' h
  have h1 := ptn_mem (adj := adj) (Finset.mem_coe.1 hw)
  have h2 := ptn_mem (adj := adj) (Finset.mem_coe.1 hw')
  rw [h] at h1
  have := hM.2.1 _ h1 _ h2 rfl
  simpa using congrArg Prod.snd this

theorem lm_subset_image {adj : V → V → Prop} {M : Finset (V × V)} (hM : IsMatch adj M)
    {v : V} (hv : v ∈ lm M) : ∃ w ∈ rm M, ptn M w = v := by
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hv
  exact ⟨e.2, Finset.mem_image.2 ⟨e, he, rfl⟩, ptn_eq hM (by simpa using he)⟩

/-- Weak duality: a matching of the double cover has at most twice as many edges as a vertex cover of the
graph has vertices. -/
theorem card_le_two_mul {adj : V → V → Prop} {M : Finset (V × V)} (hM : IsMatch adj M)
    {S : Finset V} (hS : Cov adj S) : M.card ≤ 2 * S.card := by
  have hsub : M ⊆ M.filter (fun e => e.1 ∈ S) ∪ M.filter (fun e => e.2 ∈ S) := by
    intro e he
    rcases hS _ _ (hM.1 e he) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨he, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨he, h⟩)
  have h1 : (M.filter (fun e => e.1 ∈ S)).card ≤ S.card :=
    Finset.card_le_card_of_injOn Prod.fst (fun e he => (Finset.mem_filter.1 he).2)
      (fun e he e' he' h => hM.2.1 e (Finset.mem_filter.1 he).1 e' (Finset.mem_filter.1 he').1 h)
  have h2 : (M.filter (fun e => e.2 ∈ S)).card ≤ S.card :=
    Finset.card_le_card_of_injOn Prod.snd (fun e he => (Finset.mem_filter.1 he).2)
      (fun e he e' he' h => hM.2.2 e (Finset.mem_filter.1 he).1 e' (Finset.mem_filter.1 he').1 h)
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

/-- Weak duality for the vertex cover LP: a matching of the double cover has at most twice the value of
every feasible LP solution. -/
theorem card_le_lp {adj : V → V → Prop} {M : Finset (V × V)} (hM : IsMatch adj M) (y : V → ℝ)
    (hy0 : ∀ v, 0 ≤ y v) (hy : ∀ v w, adj v w → 1 ≤ y v + y w) :
    (M.card : ℝ) ≤ 2 * ∑ v, y v := by
  have h1 : (M.card : ℝ) ≤ ∑ e ∈ M, (y e.1 + y e.2) := by
    calc (M.card : ℝ) = ∑ _e ∈ M, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun e he => hy _ _ (hM.1 e he)
  rw [Finset.sum_add_distrib] at h1
  have h2 : ∑ e ∈ M, y e.1 ≤ ∑ v, y v := by
    rw [← Finset.sum_image (f := y) (g := Prod.fst) (fun e he e' he' h => hM.2.1 e he e' he' h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => hy0 v
  have h3 : ∑ e ∈ M, y e.2 ≤ ∑ v, y v := by
    rw [← Finset.sum_image (f := y) (g := Prod.snd) (fun e he e' he' h => hM.2.2 e he e' he' h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => hy0 v
  linarith

/-- König's theorem for the bipartite graph with both sides `V` and edge relation `r`: a maximum matching
has the size of a minimum vertex cover (the cover is given by its two sides `A`, `B`). Source: D. König,
1931 (classical). -/
def Konig (V : Type) [Fintype V] : Prop :=
  ∀ (r : V → V → Prop) (M : Finset (V × V)), IsMatch r M → (∀ M', IsMatch r M' → M'.card ≤ M.card) →
    ∃ A B : Finset V, (∀ v w, r v w → v ∈ A ∨ w ∈ B) ∧ A.card + B.card = M.card

/-- The two sides of a cover whose size equals the size of a matching consist of matched vertices, with
exactly one end of each matching edge. -/
theorem konig_facts {adj : V → V → Prop} {M : Finset (V × V)} (hM : IsMatch adj M) {A B : Finset V}
    (hc : ∀ v w, adj v w → v ∈ A ∨ w ∈ B) (hcard : A.card + B.card = M.card) :
    A ⊆ lm M ∧ B ⊆ rm M ∧ ∀ e ∈ M, ¬ (e.1 ∈ A ∧ e.2 ∈ B) := by
  set f₁ := M.filter (fun e => e.1 ∈ A)
  set f₂ := M.filter (fun e => e.2 ∈ B)
  have hu : f₁ ∪ f₂ = M := by
    ext e
    simp only [f₁, f₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro he; rcases hc _ _ (hM.1 e he) with h | h
      · exact Or.inl ⟨he, h⟩
      · exact Or.inr ⟨he, h⟩
  have hi : (f₁ ∪ f₂).card + (f₁ ∩ f₂).card = f₁.card + f₂.card := Finset.card_union_add_card_inter _ _
  have h1 : f₁.card ≤ (A ∩ lm M).card := by
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro e he
      have := Finset.mem_filter.1 he
      exact Finset.mem_inter.2 ⟨this.2, Finset.mem_image.2 ⟨e, this.1, rfl⟩⟩
    · intro e he e' he' h
      exact hM.2.1 e (Finset.mem_filter.1 he).1 e' (Finset.mem_filter.1 he').1 h
  have h2 : f₂.card ≤ (B ∩ rm M).card := by
    refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
    · intro e he
      have := Finset.mem_filter.1 he
      exact Finset.mem_inter.2 ⟨this.2, Finset.mem_image.2 ⟨e, this.1, rfl⟩⟩
    · intro e he e' he' h
      exact hM.2.2 e (Finset.mem_filter.1 he).1 e' (Finset.mem_filter.1 he').1 h
  have a1 : (A ∩ lm M).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
  have a2 : (B ∩ rm M).card ≤ B.card := Finset.card_le_card Finset.inter_subset_left
  rw [hu] at hi
  have e1 : (A ∩ lm M).card = A.card := by omega
  have e2 : (B ∩ rm M).card = B.card := by omega
  have e3 : (f₁ ∩ f₂).card = 0 := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    have := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := A) (s₂ := lm M)) e1.ge
    rw [← this] at hv
    exact (Finset.mem_inter.1 hv).2
  · intro v hv
    have := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := B) (s₂ := rm M)) e2.ge
    rw [← this] at hv
    exact (Finset.mem_inter.1 hv).2
  · intro e he ⟨h1', h2'⟩
    have : e ∈ f₁ ∩ f₂ := Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨he, h1'⟩, Finset.mem_filter.2 ⟨he, h2'⟩⟩
    have := Finset.card_pos.2 ⟨e, this⟩
    omega

/-- Closure properties of the set `Z` of right vertices reached by alternating paths: it contains every
matched right vertex that has an unmatched left neighbour, it is closed under moving to the partner and
then to a matched neighbour, and it is the least such set. -/
structure ZGood (adj : V → V → Prop) (M : Finset (V × V)) (Z : Finset V) : Prop where
  sub : Z ⊆ rm M
  base : ∀ w ∈ rm M, (∃ v, v ∉ lm M ∧ adj v w) → w ∈ Z
  closed : ∀ w₀ ∈ Z, ∀ w ∈ rm M, adj (ptn M w₀) w → w ∈ Z
  least : ∀ S : Finset V, (∀ w ∈ rm M, (∃ v, v ∉ lm M ∧ adj v w) → w ∈ S) →
    (∀ w₀ ∈ S, ∀ w ∈ rm M, adj (ptn M w₀) w → w ∈ S) → Z ⊆ S

/-- Left side of the cover `C`: matched left vertices that are not partners of vertices of `Z`. -/
def lpred (M : Finset (V × V)) (Z : Finset V) (v : V) : Prop := v ∈ lm M ∧ v ∉ Z.image (ptn M)

/-- Right side of the cover `C`. -/
def rpred (Z : Finset V) (w : V) : Prop := w ∈ Z

/-- Twice the LP value of `v`. -/
noncomputable def cz (M : Finset (V × V)) (Z : Finset V) (v : V) : ℕ := cnt (lpred M Z) (rpred Z) v

/-- The set `C` is a vertex cover of the double cover. -/
theorem cover_H (hK : Konig V) {adj : V → V → Prop} {M : Finset (V × V)} (hM : IsMatch adj M)
    (hmax : ∀ M', IsMatch adj M' → M'.card ≤ M.card) {Z : Finset V} (hZ : ZGood adj M Z) :
    ∀ v w, adj v w → lpred M Z v ∨ rpred Z w := by
  obtain ⟨A, B, hc, hcard⟩ := hK adj M hM hmax
  obtain ⟨hA, hB, hone⟩ := konig_facts hM hc hcard
  have hS := hZ.least ((rm M).filter (fun w => w ∈ B ∧ ptn M w ∉ A))
    (by
      intro w hw ⟨v, hv, hvw⟩
      refine Finset.mem_filter.2 ⟨hw, ?_, ?_⟩
      · rcases hc v w hvw with h | h
        · exact absurd (hA h) hv
        · exact h
      · intro hp
        have := hone _ (ptn_mem (adj := adj) hw)
        rcases hc v w hvw with h | h
        · exact hv (hA h)
        · exact this ⟨hp, h⟩)
    (by
      intro w₀ hw₀ w hw hadj
      have h0 := Finset.mem_filter.1 hw₀
      refine Finset.mem_filter.2 ⟨hw, ?_, ?_⟩
      · rcases hc _ _ hadj with h | h
        · exact absurd h h0.2.2
        · exact h
      · intro hp
        have := hone _ (ptn_mem (adj := adj) hw)
        rcases hc _ _ hadj with h | h
        · exact h0.2.2 h
        · exact this ⟨hp, h⟩)
  intro v w hvw
  by_contra hcon
  push_neg at hcon
  obtain ⟨h1, h2⟩ := hcon
  unfold lpred at h1
  unfold rpred at h2
  by_cases hv : v ∈ lm M
  · have hv2 : v ∈ Z.image (ptn M) := by by_contra h; exact h1 ⟨hv, h⟩
    obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_image.1 hv2
    have hw₀' := Finset.mem_filter.1 (hS hw₀)
    by_cases hw : w ∈ rm M
    · exact h2 (hZ.closed w₀ hw₀ w hw hvw)
    · rcases hc _ _ hvw with h | h
      · exact hw₀'.2.2 h
      · exact hw (hB h)
  · by_cases hw : w ∈ rm M
    · exact h2 (hZ.base w hw ⟨v, hv, hvw⟩)
    · rcases hc _ _ hvw with h | h
      · exact hv (hA h)
      · exact hw (hB h)

theorem sum_cz {adj : V → V → Prop} {M : Finset (V × V)} (hM : IsMatch adj M) {Z : Finset V}
    (hZ : Z ⊆ rm M) : ∑ v, cz M Z v = M.card := by
  have h1 : ∑ v, cz M Z v = (Finset.univ.filter (lpred M Z)).card + (Finset.univ.filter (rpred Z)).card := by
    unfold cz cnt
    rw [Finset.sum_add_distrib, Finset.card_filter, Finset.card_filter]
  have himg : Z.image (ptn M) ⊆ lm M := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
    exact ptn_mem_lm (adj := adj) (hZ hw)
  have hl : Finset.univ.filter (lpred M Z) = lm M \ Z.image (ptn M) := by
    ext v; simp [lpred]
  have hr : Finset.univ.filter (rpred Z) = Z := by ext v; simp [rpred]
  have hc : (Z.image (ptn M)).card = Z.card :=
    Finset.card_image_of_injOn ((ptn_injOn hM).mono (by exact_mod_cast hZ))
  rw [h1, hl, hr, Finset.card_sdiff_of_subset himg, hc, hM.card_lm]
  have := Finset.card_le_card hZ
  rw [hM.card_rm] at this
  omega
end VCKernel
