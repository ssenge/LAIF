import SmallCut.Model

/-!
# One round of the certificate algorithm (Section 2)

Given a known graph `H ≤ G` of holes, `round` computes a maximal spanning forest of `G - H`: first stars, read
entry by entry, then searches from the unfinished component with the fewest list entries.
-/

open Classical
open scoped ENNReal

namespace SmallCut

open QueryModel QueryModel.Prog

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The degree of `v` in `H`. -/
noncomputable def hd (H : SimpleGraph V) (v : V) : ℕ := (Finset.univ.filter (H.Adj v)).card

/-- The class of the label `l`. -/
noncomputable def cls (comp : V → V) (l : V) : Finset V := Finset.univ.filter (fun x => comp x = l)

theorem mem_cls {comp : V → V} {l x : V} : x ∈ cls comp l ↔ comp x = l := by simp [cls]

/-- `F` with the edge `u w`. -/
def join (F : SimpleGraph V) (u w : V) : SimpleGraph V := F ⊔ SimpleGraph.fromEdgeSet {s(u, w)}

/-- The labels after merging the class of `w` into the class of `u`. -/
noncomputable def relab (comp : V → V) (u w : V) : V → V :=
  fun x => if comp x = comp w then comp u else comp x

theorem join_adj {F : SimpleGraph V} {u w a b : V} :
    (join F u w).Adj a b ↔ F.Adj a b ∨ (((a = u ∧ b = w) ∨ (a = w ∧ b = u)) ∧ a ≠ b) := by
  simp [join, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Sym2.eq_iff]

theorem join_reach {F : SimpleGraph V} {u w : V} (huw : u ≠ w) (a b : V) :
    (join F u w).Reachable a b ↔ F.Reachable a b ∨ (F.Reachable a u ∧ F.Reachable w b)
      ∨ (F.Reachable a w ∧ F.Reachable u b) := by
  have hle : F ≤ join F u w := le_sup_left
  have he : (join F u w).Reachable u w :=
    SimpleGraph.Adj.reachable (join_adj.2 (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huw⟩))
  constructor
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact Or.inl (SimpleGraph.Reachable.refl _)
    | @tail x y _ hxy ih =>
      rcases join_adj.1 hxy with hF | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
      · have r := hF.reachable
        rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (h1.trans r)
        · exact Or.inr (Or.inl ⟨h1, h2.trans r⟩)
        · exact Or.inr (Or.inr ⟨h1, h2.trans r⟩)
      · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨h1, SimpleGraph.Reachable.refl _⟩)
        · exact Or.inr (Or.inl ⟨h1, SimpleGraph.Reachable.refl _⟩)
        · exact Or.inl h1
      · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inr ⟨h1, SimpleGraph.Reachable.refl _⟩)
        · exact Or.inl h1
        · exact Or.inr (Or.inr ⟨h1, SimpleGraph.Reachable.refl _⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h.mono hle
    · exact ((h1.mono hle).trans he).trans (h2.mono hle)
    · exact ((h1.mono hle).trans he.symm).trans (h2.mono hle)

/-- The state of a forest being built. -/
structure Inv (G H F : SimpleGraph V) (comp : V → V) : Prop where
  le : F ≤ G
  out : ∀ a b, F.Adj a b → ¬ H.Adj a b
  acyc : F.IsAcyclic
  comp_iff : ∀ a b, comp a = comp b ↔ F.Reachable a b
  idem : ∀ a, comp (comp a) = comp a
  degsum : ∑ v, hd F v + 2 * (Finset.univ.image comp).card ≤ 2 * Fintype.card V

theorem inv_start (G H : SimpleGraph V) : Inv G H ⊥ id where
  le := bot_le
  out := by simp
  acyc := SimpleGraph.isAcyclic_bot
  comp_iff a b := by simp [SimpleGraph.reachable_bot]
  idem a := rfl
  degsum := by simp [hd]

theorem Inv.join {G H F : SimpleGraph V} {comp : V → V} (h : Inv G H F comp) {u w : V}
    (hG : G.Adj u w) (hH : ¬ H.Adj u w) (hc : comp u ≠ comp w) :
    Inv G H (SmallCut.join F u w) (relab comp u w) := by
  have huw : u ≠ w := G.ne_of_adj hG
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    rcases join_adj.1 hab with h1 | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
    · exact h.le h1
    · exact hG
    · exact hG.symm
  · intro a b hab
    rcases join_adj.1 hab with h1 | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
    · exact h.out _ _ h1
    · exact hH
    · exact fun x => hH x.symm
  · exact (SimpleGraph.isAcyclic_add_edge_iff_of_not_reachable u w
      (fun r => hc ((h.comp_iff _ _).2 r))).2 h.acyc
  · intro a b
    rw [join_reach huw, ← h.comp_iff, ← h.comp_iff, ← h.comp_iff, ← h.comp_iff, ← h.comp_iff]
    unfold relab
    by_cases ha : comp a = comp w <;> by_cases hb : comp b = comp w
    · simp [ha, hb]
    · rw [if_pos ha, if_neg hb, ha]
      constructor
      · intro e; exact Or.inr (Or.inr ⟨rfl, e⟩)
      · rintro (e | ⟨e, -⟩ | ⟨-, e⟩)
        · exact absurd e.symm hb
        · exact absurd e.symm hc
        · exact e
    · rw [if_neg ha, if_pos hb, hb]
      constructor
      · intro e; exact Or.inr (Or.inl ⟨e, rfl⟩)
      · rintro (e | ⟨e, -⟩ | ⟨e, -⟩)
        · exact absurd e ha
        · exact e
        · exact absurd e ha
    · rw [if_neg ha, if_neg hb]
      constructor
      · exact Or.inl
      · rintro (e | ⟨-, e⟩ | ⟨e, -⟩)
        · exact e
        · exact absurd e.symm hb
        · exact absurd e ha
  · intro a
    have key : relab comp u w (comp u) = comp u := by
      unfold relab; rw [h.idem, if_neg hc]
    by_cases ha : comp a = comp w
    · have : relab comp u w a = comp u := by unfold relab; rw [if_pos ha]
      rw [this, key]
    · have : relab comp u w a = comp a := by unfold relab; rw [if_neg ha]
      rw [this]
      unfold relab; rw [h.idem, if_neg ha]
  · have himg : Finset.univ.image (relab comp u w) = (Finset.univ.image comp).erase (comp w) := by
      ext l
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨x, rfl⟩
        unfold relab
        split_ifs with hx
        · exact ⟨hc, u, rfl⟩
        · exact ⟨hx, x, rfl⟩
      · rintro ⟨hl, x, rfl⟩
        exact ⟨x, by unfold relab; rw [if_neg hl]⟩
    have hmem : comp w ∈ Finset.univ.image comp := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hsum : ∑ v, hd (SmallCut.join F u w) v ≤ ∑ v, hd F v + 2 := by
      have h1 : ∀ v, hd (SmallCut.join F u w) v
          ≤ hd F v + ((if v = u then 1 else 0) + (if v = w then 1 else 0)) := by
        intro v
        unfold hd
        have : Finset.univ.filter ((SmallCut.join F u w).Adj v)
            ⊆ Finset.univ.filter (F.Adj v) ∪ ((if v = u then {w} else ∅) ∪ (if v = w then {u} else ∅)) := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
          rcases join_adj.1 hx with h1 | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl (by simp))
          · exact Or.inr (Or.inr (by simp))
        refine le_trans (Finset.card_le_card this) (le_trans (Finset.card_union_le _ _) ?_)
        refine Nat.add_le_add_left (le_trans (Finset.card_union_le _ _) ?_) _
        split_ifs <;> simp
      refine le_trans (Finset.sum_le_sum fun v _ => h1 v) ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp
    rw [himg, Finset.card_erase_of_mem hmem]
    have := h.degsum
    have : 0 < (Finset.univ.image comp).card := Finset.card_pos.2 ⟨_, hmem⟩
    omega

/-- A maximal spanning forest of `G - H`. -/
structure Forest (G H F : SimpleGraph V) : Prop where
  le : F ≤ G
  out : ∀ a b, F.Adj a b → ¬ H.Adj a b
  acyc : F.IsAcyclic
  max : ∀ a b, G.Adj a b → ¬ H.Adj a b → F.Reachable a b
  degsum : ∑ v, hd F v ≤ 2 * Fintype.card V

/-! ## Reading entries -/

/-- Entries read so far. -/
abbrev Known (V : Type) := V × ℕ → Option V

/-- Read entry `i` of `v`, from memory if it was read before. -/
noncomputable def readE (known : Known V) (v : V) (i : ℕ) : Prog (Qr V) Rs (Option V × Known V) :=
  match known (v, i) with
  | some w => Prog.pure (some w, known)
  | none => Prog.query (.entry v i) fun a =>
      Prog.pure (show Option V from a, Function.update known (v, i) (show Option V from a))

def KnownOK (arr : V → List V) (known : Known V) : Prop :=
  ∀ v i w, known (v, i) = some w → (arr v)[i]? = some w

/-- The holes read so far: edges of `H` some entry of which is known. -/
noncomputable def holes (H : SimpleGraph V) (known : Known V) : ℕ :=
  (Finset.univ.filter fun p : V × V => H.Adj p.1 p.2 ∧ ∃ i, known (p.1, i) = some p.2).card

theorem holes_le (H : SimpleGraph V) (known : Known V) : holes H known ≤ ∑ v, hd H v := by
  unfold holes hd
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn (fun p => ⟨p.1, p.2⟩) ?_ ?_
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp
    simp [hp.1]
  · intro p _ q _ h
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    exact Prod.ext h.1 h.2

theorem holes_mono {H H' : SimpleGraph V} (h : H ≤ H') (known : Known V) :
    holes H known ≤ holes H' known := by
  refine Finset.card_le_card fun p hp => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact ⟨h hp.1, hp.2⟩

section
variable {c : ℕ} {arr : V → List V} {ans : (q : Qr V) → PMF (Rs q)} {G H : SimpleGraph V}

theorem readE_det (O : Oracle c arr ans) (hL : Lists G arr) {known : Known V} (hk : KnownOK arr known)
    {v : V} {i : ℕ} {w : V} (hw : (arr v)[i]? = some w) :
    Det ans qc (readE known v i) (fun r n => r.1 = some w ∧ KnownOK arr r.2 ∧
      holes H known ≤ holes H r.2 ∧ n + holes H known ≤ holes H r.2 + (if H.Adj v w then 0 else 1)) := by
  unfold readE
  split
  · next w' hw' =>
    have : w' = w := by
      have := hk _ _ _ hw'; rw [hw] at this; exact (Option.some.inj this).symm
    subst this
    exact Det.pure ⟨rfl, hk, le_rfl, by dsimp only; omega⟩
  · next hnone =>
    refine Det.query _ (O.entry v i) (Det.pure ?_)
    have hsub : ∀ p : V × V, (∃ j, known (p.1, j) = some p.2) →
        ∃ j, Function.update known (v, i) (arr v)[i]? (p.1, j) = some p.2 := by
      rintro p ⟨j, hj⟩
      refine ⟨j, ?_⟩
      rw [Function.update_of_ne (fun e => by rw [e, hnone] at hj; cases hj)]
      exact hj
    have hmono : holes H known ≤ holes H (Function.update known (v, i) (arr v)[i]?) := by
      refine Finset.card_le_card fun p hp => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1, hsub p hp.2⟩
    refine ⟨hw, ?_, hmono, ?_⟩
    · intro v' i' w' h'
      change Function.update known (v, i) (arr v)[i]? (v', i') = some w' at h'
      by_cases e : (v', i') = (v, i)
      · rw [e, Function.update_self] at h'
        cases e; exact h'
      · rw [Function.update_of_ne e] at h'
        exact hk _ _ _ h'
    · change 0 + qc (.entry v i : Qr V) + holes H known
        ≤ holes H (Function.update known (v, i) (arr v)[i]?) + (if H.Adj v w then 0 else 1)
      simp only [qc]
      split_ifs with hH
      · have : holes H known < holes H (Function.update known (v, i) (arr v)[i]?) := by
          refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨(v, w), ?_, ?_⟩)
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            exact ⟨hp.1, hsub p hp.2⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hH, i, by rw [Function.update_self]; exact hw⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_exists]
            intro _ j hj
            have hj' := hk _ _ _ hj
            have : j = i := by
              obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hj'
              obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 hw
              exact (hL.nodup v).getElem_inj_iff.1 (h2.trans h4.symm)
            rw [this, hnone] at hj; cases hj
        omega
      · omega

/-! ## Phase 1: stars -/

structure P1 (V : Type) where
  F : SimpleGraph V
  comp : V → V
  U : Finset V
  known : Known V

/-- Read the list of `v` from entry `i` on, adding new neighbours to the star. -/
noncomputable def star (H : SimpleGraph V) (dg : V → ℕ) (v : V) :
    ℕ → ℕ → P1 V → Prog (Qr V) Rs (P1 V)
  | 0, _, s => Prog.pure s
  | f + 1, i, s =>
    if i < dg v then
      (readE s.known v i).bind fun r =>
        match r.1 with
        | none => Prog.pure s
        | some w =>
          if H.Adj v w then star H dg v f (i + 1) { s with known := r.2 }
          else if w ∈ s.U then
            star H dg v f (i + 1) ⟨join s.F v w, relab s.comp v w, s.U.erase w, r.2⟩
          else Prog.pure ⟨join s.F w v, relab s.comp w v, s.U, r.2⟩
    else Prog.pure s

/-- Stars from the unassigned vertex of largest degree in `G - H`, until no vertex is unassigned. -/
noncomputable def phase1 (H : SimpleGraph V) (dg : V → ℕ) : ℕ → P1 V → Prog (Qr V) Rs (P1 V)
  | 0, s => Prog.pure s
  | f + 1, s =>
    if h : s.U.Nonempty then
      let v := Classical.choose (s.U.exists_max_image (fun x => dg x - hd H x) h)
      (star H dg v (dg v) 0 { s with U := s.U.erase v }).bind (phase1 H dg f)
    else Prog.pure s

/-- The degree of `x` in `G - H`. -/
noncomputable def rd (arr : V → List V) (H : SimpleGraph V) (x : V) : ℕ := (arr x).length - hd H x

theorem hd_le_length (hL : Lists G arr) (hHG : H ≤ G) (x : V) : hd H x ≤ (arr x).length := by
  rw [← List.toFinset_card_of_nodup (hL.nodup x)]
  refine Finset.card_le_card fun y hy => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset] at hy ⊢
  exact (hL.mem _ _).2 (hHG hy)

theorem rd_eq (hL : Lists G arr) (hHG : H ≤ G) (x : V) :
    (Finset.univ.filter fun y => G.Adj x y ∧ ¬ H.Adj x y).card = rd arr H x := by
  have h1 : Finset.univ.filter (fun y => G.Adj x y ∧ ¬ H.Adj x y)
      = (arr x).toFinset \ Finset.univ.filter (H.Adj x) := by
    ext y; simp [hL.mem]
  have h2 : Finset.univ.filter (H.Adj x) ⊆ (arr x).toFinset := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset] at hy ⊢
    exact (hL.mem _ _).2 (hHG hy)
  rw [h1, Finset.card_sdiff_of_subset h2, List.toFinset_card_of_nodup (hL.nodup x)]
  rfl

/-- The classes of assigned vertices have `Σ d ≤ |C|²` and more than `d(y)` vertices for unassigned `y`. -/
structure Good1 (G H : SimpleGraph V) (arr : V → List V) (s : P1 V) : Prop where
  inv : Inv G H s.F s.comp
  known : KnownOK arr s.known
  single : ∀ u ∈ s.U, s.comp u = u ∧ ∀ x, s.comp x = u → x = u
  sum : ∀ x ∉ s.U, ∑ y ∈ cls s.comp (s.comp x), rd arr H y ≤ (cls s.comp (s.comp x)).card ^ 2
  big : ∀ x ∉ s.U, ∀ y ∈ s.U, rd arr H y + 1 ≤ (cls s.comp (s.comp x)).card

/-- The state while the list of `v` is read, at entry `i`. -/
structure Star (G H : SimpleGraph V) (arr : V → List V) (v : V) (i : ℕ) (s : P1 V) : Prop where
  inv : Inv G H s.F s.comp
  known : KnownOK arr s.known
  notU : v ∉ s.U
  self : s.comp v = v
  single : ∀ u ∈ s.U, s.comp u = u ∧ ∀ x, s.comp x = u → x = u
  vU : ∀ x, s.comp x = v → x ∉ s.U
  mem : ∀ x, s.comp x = v → x = v ∨ (G.Adj v x ∧ ¬ H.Adj v x ∧ rd arr H x ≤ rd arr H v ∧
    ∃ j < i, (arr v)[j]? = some x)
  read : ∀ j < i, ∀ w, (arr v)[j]? = some w → H.Adj v w ∨ s.comp w = v
  max : ∀ y ∈ s.U, rd arr H y ≤ rd arr H v
  sum : ∀ x ∉ s.U, s.comp x ≠ v →
    ∑ y ∈ cls s.comp (s.comp x), rd arr H y ≤ (cls s.comp (s.comp x)).card ^ 2
  big : ∀ x ∉ s.U, s.comp x ≠ v → rd arr H v + 1 ≤ (cls s.comp (s.comp x)).card

/-- The star's list has ended: the class of `v` has `d(v) + 1` vertices and satisfies the degree bound. -/
theorem Star.done (hL : Lists G arr) (hHG : H ≤ G) {v : V} {i : ℕ} {s : P1 V} (h : Star G H arr v i s)
    (hi : (arr v).length ≤ i) : Good1 G H arr s := by
  have hcls : cls s.comp v = insert v (Finset.univ.filter fun y => G.Adj v y ∧ ¬ H.Adj v y) := by
    ext x
    simp only [mem_cls, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      rcases h.mem x hx with rfl | ⟨h1, h2, -⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h1, h2⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact h.self
      · obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem ((hL.mem _ _).2 h1)
        rcases h.read j (by omega) x (by rw [List.getElem?_eq_getElem hj, hjx]) with h' | h'
        · exact absurd h' h2
        · exact h'
  have hnot : v ∉ Finset.univ.filter (fun y => G.Adj v y ∧ ¬ H.Adj v y) := by simp
  have hcard : (cls s.comp v).card = rd arr H v + 1 := by
    rw [hcls, Finset.card_insert_of_notMem hnot, rd_eq hL hHG]
  have hsum : ∑ y ∈ cls s.comp v, rd arr H y ≤ (cls s.comp v).card ^ 2 := by
    have h1 : ∑ y ∈ Finset.univ.filter (fun y => G.Adj v y ∧ ¬ H.Adj v y), rd arr H y
        ≤ rd arr H v * rd arr H v := by
      have := Finset.sum_le_card_nsmul (Finset.univ.filter fun y => G.Adj v y ∧ ¬ H.Adj v y)
        (rd arr H) (rd arr H v) (fun y hy => by
          have hy' : s.comp y = v := mem_cls.1 (hcls ▸ Finset.mem_insert_of_mem hy)
          rcases h.mem y hy' with rfl | ⟨-, -, h3, -⟩
          · exact le_rfl
          · exact h3)
      rwa [rd_eq hL hHG, smul_eq_mul] at this
    have h2 := star_bound_end (rd arr H v) _ (Nat.add_le_add_left h1 (rd arr H v))
    rw [hcard, hcls, Finset.sum_insert hnot]
    exact h2.le
  refine ⟨h.inv, h.known, h.single, ?_, ?_⟩
  · intro x hx
    by_cases e : s.comp x = v
    · rw [e]; exact hsum
    · exact h.sum x hx e
  · intro x hx y hy
    have := h.max y hy
    by_cases e : s.comp x = v
    · rw [e, hcard]; omega
    · have := h.big x hx e; omega

theorem star_det (O : Oracle c arr ans) (hL : Lists G arr) (hHG : H ≤ G) (v : V) :
    ∀ f i s, Star G H arr v i s → (arr v).length ≤ i + f →
      Det ans qc (star H (fun x => (arr x).length) v f i s) (fun s' n =>
        Good1 G H arr s' ∧ s'.U ⊆ s.U ∧
        n + holes H s.known + s'.U.card ≤ holes H s'.known + s.U.card + 1) := by
  intro f
  induction f with
  | zero =>
    intro i s h hi
    exact Det.pure ⟨h.done hL hHG (by omega), Finset.Subset.refl _, by omega⟩
  | succ f ih =>
    intro i s h hi
    rw [star]
    split_ifs with hlt
    swap
    · exact Det.pure ⟨h.done hL hHG (by omega), Finset.Subset.refl _, by omega⟩
    have hw : (arr v)[i]? = some (arr v)[i] := List.getElem?_eq_getElem hlt
    generalize (arr v)[i] = w at hw
    refine Det.bind (readE_det (H := H) O hL h.known hw) ?_
    rintro ⟨a, known'⟩ n ⟨ha, hk', hmono, hcost⟩
    simp only at ha hk' hmono hcost ⊢
    subst ha
    simp only
    have hGvw : G.Adj v w := (hL.mem _ _).1 (List.mem_of_getElem? hw)
    split_ifs with hH hU
    · rw [if_pos hH] at hcost
      have h' : Star G H arr v (i + 1) { s with known := known' } :=
        { h with
          known := hk'
          mem := fun x hx => by
            rcases h.mem x hx with r | ⟨a, b, c', j, hj, e⟩
            · exact Or.inl r
            · exact Or.inr ⟨a, b, c', j, by omega, e⟩
          read := fun j hj x hx => by
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
            · exact h.read j hj' x hx
            · rw [hw] at hx; cases hx; exact Or.inl hH }
      refine Det.mono' (ih (i + 1) _ h' (by omega)) ?_
      intro s' m ⟨g, hsub, hc⟩
      refine ⟨g, hsub, ?_⟩
      simp only at hc ⊢
      omega
    · rw [if_neg hH] at hcost
      have hcw := h.single w hU
      have hwv : w ≠ v := fun e => G.ne_of_adj hGvw e.symm
      have hne : s.comp v ≠ s.comp w := by rw [h.self, hcw.1]; exact hwv.symm
      have hrel : ∀ x, relab s.comp v w x = if x = w then v else s.comp x := by
        intro x
        unfold relab
        rw [hcw.1, h.self]
        by_cases e : x = w
        · rw [if_pos e, if_pos (by rw [e, hcw.1])]
        · rw [if_neg e, if_neg (fun hx => e (hcw.2 x hx))]
      have hcls : ∀ x, x ≠ w → s.comp x ≠ v →
          cls (relab s.comp v w) (s.comp x) = cls s.comp (s.comp x) := by
        intro x hxw hxv
        ext y
        simp only [mem_cls, hrel]
        by_cases e : y = w
        · rw [if_pos e, e, hcw.1]
          exact iff_of_false (fun a => hxv a.symm) (fun a => hxw (hcw.2 x a.symm))
        · rw [if_neg e]
      have h' : Star G H arr v (i + 1) ⟨join s.F v w, relab s.comp v w, s.U.erase w, known'⟩ := by
        refine ⟨h.inv.join hGvw hH hne, hk', fun m => h.notU (Finset.mem_of_mem_erase m), ?_, ?_, ?_,
          ?_, ?_, fun y hy => h.max y (Finset.mem_of_mem_erase hy), ?_, ?_⟩
        · dsimp only; rw [hrel, if_neg hwv.symm, h.self]
        · intro u hu
          obtain ⟨huw, hu'⟩ := Finset.mem_erase.1 hu
          have hs := h.single u hu'
          have huv : u ≠ v := fun e => h.notU (e ▸ hu')
          refine ⟨by dsimp only; rw [hrel, if_neg huw, hs.1], fun x hx => ?_⟩
          dsimp only at hx
          rw [hrel] at hx
          split_ifs at hx with e
          · exact absurd hx.symm huv
          · exact hs.2 x hx
        · intro x hx hm
          obtain ⟨hxw, hx'⟩ := Finset.mem_erase.1 hm
          dsimp only at hx
          rw [hrel, if_neg hxw] at hx
          exact h.vU x hx hx'
        · intro x hx
          dsimp only at hx
          rw [hrel] at hx
          split_ifs at hx with e
          · subst e
            exact Or.inr ⟨hGvw, hH, h.max _ hU, i, by omega, hw⟩
          · rcases h.mem x hx with r | ⟨a, b, c', j, hj, e'⟩
            · exact Or.inl r
            · exact Or.inr ⟨a, b, c', j, by omega, e'⟩
        · intro j hj x hx
          dsimp only
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
          · rcases h.read j hj' x hx with r | r
            · exact Or.inl r
            · refine Or.inr ?_
              rw [hrel]; split_ifs
              · rfl
              · exact r
          · rw [hw] at hx; cases hx
            exact Or.inr (by rw [hrel, if_pos rfl])
        · intro x hx hxv
          dsimp only at hx hxv ⊢
          have hxw : x ≠ w := fun e => hxv (by rw [hrel, if_pos e])
          rw [hrel, if_neg hxw] at hxv
          rw [hrel, if_neg hxw, hcls x hxw hxv]
          exact h.sum x (fun m => hx (Finset.mem_erase.2 ⟨hxw, m⟩)) hxv
        · intro x hx hxv
          dsimp only at hx hxv ⊢
          have hxw : x ≠ w := fun e => hxv (by rw [hrel, if_pos e])
          rw [hrel, if_neg hxw] at hxv
          rw [hrel, if_neg hxw, hcls x hxw hxv]
          exact h.big x (fun m => hx (Finset.mem_erase.2 ⟨hxw, m⟩)) hxv
      refine Det.mono' (ih (i + 1) _ h' (by omega)) ?_
      intro s' m ⟨g, hsub, hc⟩
      refine ⟨g, hsub.trans (Finset.erase_subset _ _), ?_⟩
      simp only at hc ⊢
      have := Finset.card_erase_add_one hU
      omega
    · rw [if_neg hH] at hcost
      have hwv : s.comp w ≠ v := by
        intro e
        rcases h.mem w e with r | ⟨-, -, -, j, hj, e'⟩
        · exact G.ne_of_adj hGvw r.symm
        · have : j = i := by
            obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 e'
            obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 hw
            exact (hL.nodup v).getElem_inj_iff.1 (h2.trans h4.symm)
          omega
      have hne : s.comp w ≠ s.comp v := by rw [h.self]; exact hwv
      refine Det.pure ⟨?_, Finset.Subset.refl _, by simp only; omega⟩
      have hrel : ∀ x, relab s.comp w v x = if s.comp x = v then s.comp w else s.comp x := by
        intro x; unfold relab; rw [h.self]
      have hmerged : cls (relab s.comp w v) (s.comp w) = cls s.comp (s.comp w) ∪ cls s.comp v := by
        ext y
        simp only [mem_cls, hrel, Finset.mem_union]
        by_cases e : s.comp y = v
        · simp [e]
        · simp [e]
      have hother : ∀ l, l ≠ v → l ≠ s.comp w → cls (relab s.comp w v) l = cls s.comp l := by
        intro l hlv hlw
        ext y
        simp only [mem_cls, hrel]
        by_cases e : s.comp y = v
        · rw [if_pos e, e]
          exact iff_of_false (Ne.symm hlw) (Ne.symm hlv)
        · rw [if_neg e]
      have hdisj : Disjoint (cls s.comp (s.comp w)) (cls s.comp v) := by
        refine Finset.disjoint_left.2 fun y h1 h2 => hwv ?_
        rw [← mem_cls.1 h1, mem_cls.1 h2]
      have hA := h.big w hU hwv
      have hsumA := h.sum w hU hwv
      have hvmem : v ∈ cls s.comp v := mem_cls.2 h.self
      have hsumB : ∑ y ∈ cls s.comp v, rd arr H y ≤ (cls s.comp v).card * rd arr H v := by
        rw [← smul_eq_mul]
        refine Finset.sum_le_card_nsmul _ _ _ fun y hy => ?_
        rcases h.mem y (mem_cls.1 hy) with rfl | ⟨-, -, h3, -⟩
        · exact le_rfl
        · exact h3
      have hbm := star_bound_merge (cls s.comp (s.comp w)).card (cls s.comp v).card (rd arr H v) _ _
        (Finset.card_pos.2 ⟨v, hvmem⟩) (by omega) hsumA hsumB
      have hmsum : ∑ y ∈ cls (relab s.comp w v) (s.comp w), rd arr H y
          ≤ (cls (relab s.comp w v) (s.comp w)).card ^ 2 := by
        rw [hmerged, Finset.sum_union hdisj, Finset.card_union_of_disjoint hdisj]
        exact hbm.le
      have hmbig : rd arr H v + 1 ≤ (cls (relab s.comp w v) (s.comp w)).card := by
        rw [hmerged]
        exact le_trans hA (Finset.card_le_card Finset.subset_union_left)
      have hlabel : ∀ x, x ∉ s.U → relab s.comp w v x = s.comp w ∨
          (relab s.comp w v x = s.comp x ∧ s.comp x ≠ v ∧ s.comp x ≠ s.comp w) := by
        intro x _
        rw [hrel]
        by_cases e : s.comp x = v
        · exact Or.inl (if_pos e)
        · by_cases e' : s.comp x = s.comp w
          · exact Or.inl (by rw [if_neg e, e'])
          · exact Or.inr ⟨if_neg e, e, e'⟩
      refine ⟨h.inv.join hGvw.symm (fun a => hH a.symm) hne, hk', ?_, ?_, ?_⟩
      · intro u hu
        dsimp only at hu ⊢
        have hs := h.single u hu
        have huv : u ≠ v := fun e => h.notU (e ▸ hu)
        have huw : u ≠ s.comp w := by
          intro e
          have : w = u := hs.2 w e.symm
          exact hU (this ▸ hu)
        refine ⟨by rw [hrel, hs.1, if_neg huv], fun x hx => ?_⟩
        rw [hrel] at hx
        split_ifs at hx with e
        · exact absurd hx.symm huw
        · exact hs.2 x hx
      · intro x hx
        dsimp only at hx ⊢
        rcases hlabel x hx with e | ⟨e, e1, e2⟩
        · rw [e]; exact hmsum
        · rw [e, hother _ e1 e2]; exact h.sum x hx e1
      · intro x hx y hy
        dsimp only at hx hy ⊢
        have hm := h.max y hy
        rcases hlabel x hx with e | ⟨e, e1, e2⟩
        · rw [e]; omega
        · rw [e, hother _ e1 e2]; have := h.big x hx e1; omega

theorem phase1_det (O : Oracle c arr ans) (hL : Lists G arr) (hHG : H ≤ G) :
    ∀ f s, Good1 G H arr s → s.U.card ≤ f →
      Det ans qc (phase1 H (fun x => (arr x).length) f s) (fun s' n =>
        Good1 G H arr s' ∧ s'.U = ∅ ∧ n + holes H s.known ≤ holes H s'.known + s.U.card) := by
  intro f
  induction f with
  | zero =>
    intro s h hf
    exact Det.pure ⟨h, Finset.card_eq_zero.1 (by omega), by omega⟩
  | succ f ih =>
    intro s h hf
    rw [phase1]
    split_ifs with hne
    swap
    · exact Det.pure ⟨h, Finset.not_nonempty_iff_eq_empty.1 hne, by omega⟩
    obtain ⟨hv, hmax⟩ := Classical.choose_spec
      (s.U.exists_max_image (fun x => (arr x).length - hd H x) hne)
    simp only
    generalize Classical.choose (s.U.exists_max_image (fun x => (arr x).length - hd H x) hne) = v
      at hv hmax ⊢
    have hself := h.single v hv
    have h0 : Star G H arr v 0 { s with U := s.U.erase v } := by
      refine ⟨h.inv, h.known, Finset.notMem_erase _ _, hself.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro u hu; exact h.single u (Finset.mem_of_mem_erase hu)
      · intro x hx; rw [hself.2 x hx]; exact Finset.notMem_erase _ _
      · intro x hx; exact Or.inl (hself.2 x hx)
      · intro j hj; omega
      · intro y hy; exact hmax y (Finset.mem_of_mem_erase hy)
      · intro x hx hxv
        refine h.sum x (fun m => hx (Finset.mem_erase.2 ⟨fun e => hxv (e ▸ hself.1), m⟩)) 
      · intro x hx hxv
        exact h.big x (fun m => hx (Finset.mem_erase.2 ⟨fun e => hxv (e ▸ hself.1), m⟩)) v hv
    refine Det.bind (star_det O hL hHG v _ 0 _ h0 (by omega)) ?_
    intro s1 n1 ⟨g1, hsub, hc1⟩
    have hcard := Finset.card_erase_add_one hv
    have hsubc := Finset.card_le_card hsub
    refine Det.mono' (ih s1 g1 (by simp only at hsubc; omega)) ?_
    intro s2 n2 ⟨g2, he, hc2⟩
    refine ⟨g2, he, ?_⟩
    simp only at hc1 hsubc
    omega

/-! ## Phase 2: searches -/

/-- The number of list entries of the class `l`. -/
noncomputable def Nc (dg : V → ℕ) (comp : V → V) (l : V) : ℕ := ∑ x ∈ cls comp l, dg x

/-- The list positions of the class `l`. -/
noncomputable def Xc (dg : V → ℕ) (comp : V → V) (l : V) : Finset (V × ℕ) :=
  (cls comp l).biUnion fun x => (Finset.range (dg x)).image (Prod.mk x)

noncomputable def phase2 (H : SimpleGraph V) (dg : V → ℕ) (ℓ : ℕ) :
    ℕ → SimpleGraph V → (V → V) → Finset V → Prog (Qr V) Rs (SimpleGraph V)
  | 0, F, _, _ => Prog.pure F
  | f + 1, F, comp, Z =>
    if h : (Finset.univ.image comp \ Z).Nonempty then
      let l := Classical.choose ((Finset.univ.image comp \ Z).exists_min_image (Nc dg comp) h)
      Prog.query (.find (Xc dg comp l)
          (fun u w => decide (comp w ≠ l ∧ comp w ∉ Z ∧ ¬ H.Adj u w)) ℓ) fun r =>
        let r' : Option (V × ℕ × V) × ℕ := r
        Prog.query (.charge r'.2) fun _ =>
          match r'.1 with
          | some (u, _, w) => phase2 H dg ℓ f (join F u w) (relab comp u w) Z
          | none => phase2 H dg ℓ f F comp (insert l Z)
    else Prog.pure F

theorem csqrt_le (N : ℕ) : (csqrt N : ℝ) ≤ 2 * Real.sqrt N := by
  unfold csqrt
  rcases Nat.eq_zero_or_pos N with rfl | h
  · simp
  have h1 : (1 : ℝ) ≤ Real.sqrt N := by
    rw [Real.one_le_sqrt]; exact_mod_cast h
  have := Nat.ceil_lt_add_one (Real.sqrt_nonneg (N : ℝ))
  linarith

theorem sqrt_merge (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.sqrt (a + b) + Real.sqrt a / 2 ≤ Real.sqrt a + Real.sqrt b := by
  have hx := Real.sqrt_nonneg a
  have hxy : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
  have hx2 := Real.sq_sqrt ha
  have hy2 := Real.sq_sqrt (le_trans ha hab)
  have h : Real.sqrt (a + b) ≤ Real.sqrt a / 2 + Real.sqrt b := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hxy hx]
  linarith

theorem charge_tri {α : Type} {t : ℕ} {k : Rs (.charge t : Qr V) → Prog (Qr V) Rs α}
    {post : α → ℕ → Prop} {ε : ℝ≥0∞}
    (hk : ∀ r, Tri ans qc (k r) (fun a n => post a (n + t)) ε) :
    Tri ans qc (Prog.query (.charge t) k) post ε := by
  have := Tri.query (ans := ans) (cost := qc) (q := .charge t) (k := k) (post := post) (ε := ε)
    (δ := 0) (fun _ => True) (by simp) (fun r _ _ => hk r)
  simpa using this

theorem phase2_tri (O : Oracle c arr ans) (hL : Lists G arr) (hHG : H ≤ G) (ℓ : ℕ) :
    ∀ f F comp Z, Inv G H F comp → (∀ a b, comp a ∈ Z → G.Adj a b → ¬ H.Adj a b → comp b = comp a) →
      (Finset.univ.image comp \ Z).card ≤ f →
      Tri ans qc (phase2 H (fun x => (arr x).length) ℓ f F comp Z) (fun F' n =>
        Forest G H F' ∧ (n : ℝ) ≤ 4 * c * ℓ *
          ∑ l ∈ Finset.univ.image comp \ Z, Real.sqrt (Nc (fun x => (arr x).length) comp l))
        (f * (2⁻¹ : ℝ≥0∞) ^ ℓ) := by
  set dg := fun x => (arr x).length with hdg
  have finish : ∀ F comp Z, Inv G H F comp →
      (∀ a b, comp a ∈ Z → G.Adj a b → ¬ H.Adj a b → comp b = comp a) →
      Finset.univ.image comp \ Z = ∅ → Forest G H F := by
    intro F comp Z hI hZ he
    refine ⟨hI.le, hI.out, hI.acyc, fun a b hab hH => ?_, by have := hI.degsum; omega⟩
    have ha : comp a ∈ Z := by
      by_contra ha
      have : comp a ∈ Finset.univ.image comp \ Z :=
        Finset.mem_sdiff.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ha⟩
      rw [he] at this; simp at this
    exact (hI.comp_iff _ _).1 (hZ a b ha hab hH).symm
  have pos : ∀ (comp : V → V) (Z : Finset V), (0 : ℝ) ≤ 4 * c * ℓ *
      ∑ l ∈ Finset.univ.image comp \ Z, Real.sqrt (Nc dg comp l) := fun comp Z =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  intro f
  induction f with
  | zero =>
    intro F comp Z hI hZ hf
    refine Tri.pure ⟨finish F comp Z hI hZ (Finset.card_eq_zero.1 (by omega)), ?_⟩ _
    simpa using pos comp Z
  | succ f ih =>
    intro F comp Z hI hZ hf
    rw [phase2]
    split_ifs with hne
    swap
    · refine Tri.pure ⟨finish F comp Z hI hZ (Finset.not_nonempty_iff_eq_empty.1 hne), ?_⟩ _
      simpa using pos comp Z
    obtain ⟨hl, hmin⟩ := Classical.choose_spec
      ((Finset.univ.image comp \ Z).exists_min_image (Nc dg comp) hne)
    simp only
    generalize Classical.choose ((Finset.univ.image comp \ Z).exists_min_image (Nc dg comp) hne) = l
      at hl hmin ⊢
    set P : V → V → Bool := fun u w => decide (comp w ≠ l ∧ comp w ∉ Z ∧ ¬ H.Adj u w) with hP
    have F1 := O.find (Xc dg comp l) P ℓ
    have hεsum : ((f + 1 : ℕ) : ℝ≥0∞) * (2⁻¹) ^ ℓ = f * (2⁻¹) ^ ℓ + (2⁻¹) ^ ℓ := by
      push_cast; ring
    rw [hεsum]
    refine Tri.query (fun r => (show Option (V × ℕ × V) × ℕ from r).1 = none →
      ¬ (marked arr (Xc dg comp l) P).Nonempty) ?_ ?_
    · by_cases hm : (marked arr (Xc dg comp l) P).Nonempty
      · refine le_trans (MeasureTheory.measure_mono ?_) (F1.miss hm)
        intro r hr
        simp only [Set.mem_setOf_eq, Classical.not_imp] at hr ⊢
        exact hr.1
      · have : {r : Rs (.find (Xc dg comp l) P ℓ : Qr V) |
            ¬((show Option (V × ℕ × V) × ℕ from r).1 = none →
              ¬ (marked arr (Xc dg comp l) P).Nonempty)} = ∅ := by
          ext r; simp [hm]
        rw [this]; simp
    intro r hr hgood
    revert hr hgood
    obtain ⟨res, t⟩ := r
    intro hr hgood
    have hcap : t ≤ c * csqrt (Xc dg comp l).card * ℓ := F1.cap _ hr
    have hXN : (Xc dg comp l).card ≤ Nc dg comp l := by
      refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun x _ => ?_)
      exact le_trans Finset.card_image_le (by simp)
    have htR : (t : ℝ) ≤ 2 * c * ℓ * Real.sqrt (Nc dg comp l) := by
      have h1 : (t : ℝ) ≤ c * csqrt (Xc dg comp l).card * ℓ := by exact_mod_cast hcap
      have h2 : (csqrt (Xc dg comp l).card : ℝ) ≤ 2 * Real.sqrt (Nc dg comp l) :=
        le_trans (csqrt_le _) (by
          have := Real.sqrt_le_sqrt (show ((Xc dg comp l).card : ℝ) ≤ (Nc dg comp l : ℝ) by
            exact_mod_cast hXN)
          linarith)
      calc (t : ℝ) ≤ c * csqrt (Xc dg comp l).card * ℓ := h1
        _ ≤ c * (2 * Real.sqrt (Nc dg comp l)) * ℓ := by gcongr
        _ = _ := by ring
    have hlZ : l ∉ Z := (Finset.mem_sdiff.1 hl).2
    obtain ⟨x0, -, hx0⟩ := Finset.mem_image.1 (Finset.mem_sdiff.1 hl).1
    have hcl : comp l = l := by rw [← hx0, hI.idem]
    refine charge_tri fun _ => ?_
    simp only
    cases res with
    | none =>
      have hnm := hgood rfl
      have hZ' : ∀ a b, comp a ∈ insert l Z → G.Adj a b → ¬ H.Adj a b → comp b = comp a := by
        intro a b ha hab hH
        rcases Finset.mem_insert.1 ha with ha | ha
        swap
        · exact hZ a b ha hab hH
        by_contra hne'
        by_cases hbZ : comp b ∈ Z
        · exact hne' (hZ b a hbZ hab.symm (fun h => hH h.symm)).symm
        · obtain ⟨j, hj, hjb⟩ := List.getElem_of_mem ((hL.mem _ _).2 hab)
          refine hnm ⟨(a, j), Finset.mem_filter.2 ⟨?_, b, ?_, ?_⟩⟩
          · exact Finset.mem_biUnion.2 ⟨a, mem_cls.2 ha,
              Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩⟩
          · rw [List.getElem?_eq_getElem hj, hjb]
          · simp only [hP, decide_eq_true_eq]
            exact ⟨fun e => hne' (e.trans ha.symm), hbZ, hH⟩
      have hsd : Finset.univ.image comp \ insert l Z = (Finset.univ.image comp \ Z).erase l := by
        ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
      have hcard' : (Finset.univ.image comp \ insert l Z).card ≤ f := by
        rw [hsd, Finset.card_erase_of_mem hl]; omega
      refine (ih F comp (insert l Z) hI hZ' hcard').mono ?_ le_rfl
      intro F' n ⟨hF, hn⟩
      refine ⟨hF, ?_⟩
      have hsplit := Finset.sum_erase_add _ (fun y => Real.sqrt (Nc dg comp y)) hl
      rw [hsd] at hn
      have hqc : qc (.find (Xc dg comp l) P ℓ : Qr V) = 0 := rfl
      rw [hqc]
      push_cast
      rw [← hsplit, mul_add]
      have : (0 : ℝ) ≤ 2 * c * ℓ * Real.sqrt (Nc dg comp l) := by positivity
      linarith
    | some x =>
      obtain ⟨u, i, w⟩ := x
      obtain ⟨hX, hentry, hPuw⟩ := F1.sound _ hr u i w rfl
      simp only [hP, decide_eq_true_eq] at hPuw
      obtain ⟨hwl, hwZ, hH⟩ := hPuw
      have hu : comp u = l := by
        obtain ⟨y, hy, hm⟩ := Finset.mem_biUnion.1 hX
        obtain ⟨j, -, e⟩ := Finset.mem_image.1 hm
        cases e
        exact mem_cls.1 hy
      have hG : G.Adj u w := (hL.mem _ _).1 (List.mem_of_getElem? hentry)
      have hne' : comp u ≠ comp w := by rw [hu]; exact hwl.symm
      have hI' := hI.join hG hH hne'
      have hrel : ∀ y, relab comp u w y = if comp y = comp w then l else comp y := by
        intro y; unfold relab; rw [hu]
      have hm : comp w ∈ Finset.univ.image comp \ Z :=
        Finset.mem_sdiff.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hwZ⟩
      have himg : Finset.univ.image (relab comp u w) \ Z
          = (Finset.univ.image comp \ Z).erase (comp w) := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨z, rfl⟩, hy⟩
          rw [hrel] at hy ⊢
          split_ifs at hy ⊢ with e
          · exact ⟨hwl.symm, ⟨u, hu⟩, hlZ⟩
          · exact ⟨e, ⟨z, rfl⟩, hy⟩
        · rintro ⟨h1, ⟨z, rfl⟩, h2⟩
          exact ⟨⟨z, by rw [hrel, if_neg h1]⟩, h2⟩
      have hZ' : ∀ a b, relab comp u w a ∈ Z → G.Adj a b → ¬ H.Adj a b →
          relab comp u w b = relab comp u w a := by
        intro a b ha hab hHab
        rw [hrel] at ha
        split_ifs at ha with e
        · exact absurd ha hlZ
        have hb := hZ a b ha hab hHab
        rw [hrel, hrel, hb]
      have hcard' : (Finset.univ.image (relab comp u w) \ Z).card ≤ f := by
        rw [himg, Finset.card_erase_of_mem hm]; omega
      refine (ih _ _ Z hI' hZ' hcard').mono ?_ le_rfl
      intro F' n ⟨hF, hn⟩
      refine ⟨hF, ?_⟩
      have hlm : l ∈ (Finset.univ.image comp \ Z).erase (comp w) :=
        Finset.mem_erase.2 ⟨hwl.symm, hl⟩
      have hNl : Nc dg (relab comp u w) l = Nc dg comp l + Nc dg comp (comp w) := by
        unfold Nc
        have hunion : cls (relab comp u w) l = cls comp l ∪ cls comp (comp w) := by
          ext y
          simp only [mem_cls, Finset.mem_union, hrel]
          by_cases e : comp y = comp w
          · simp [e]
          · simp [e]
        rw [hunion, Finset.sum_union]
        refine Finset.disjoint_left.2 fun y h1 h2 => hwl ?_
        rw [← mem_cls.1 h2, mem_cls.1 h1]
      have hNo : ∀ y ∈ ((Finset.univ.image comp \ Z).erase (comp w)).erase l,
          Nc dg (relab comp u w) y = Nc dg comp y := by
        intro y hy
        obtain ⟨hyl, hy'⟩ := Finset.mem_erase.1 hy
        obtain ⟨hyw, -⟩ := Finset.mem_erase.1 hy'
        unfold Nc
        congr 1
        ext z
        simp only [mem_cls, hrel]
        by_cases e : comp z = comp w
        · rw [if_pos e, e]; exact iff_of_false (Ne.symm hyl) (Ne.symm hyw)
        · rw [if_neg e]
      have hnew : ∑ y ∈ Finset.univ.image (relab comp u w) \ Z, Real.sqrt (Nc dg (relab comp u w) y)
          = ∑ y ∈ ((Finset.univ.image comp \ Z).erase (comp w)).erase l, Real.sqrt (Nc dg comp y)
            + Real.sqrt (Nc dg comp l + Nc dg comp (comp w) : ℕ) := by
        rw [himg, ← Finset.sum_erase_add _ _ hlm, hNl]
        congr 1
        exact Finset.sum_congr rfl fun y hy => by rw [hNo y hy]
      have hold : ∑ y ∈ Finset.univ.image comp \ Z, Real.sqrt (Nc dg comp y)
          = ∑ y ∈ ((Finset.univ.image comp \ Z).erase (comp w)).erase l, Real.sqrt (Nc dg comp y)
            + Real.sqrt (Nc dg comp l) + Real.sqrt (Nc dg comp (comp w)) := by
        rw [← Finset.sum_erase_add _ _ hm, ← Finset.sum_erase_add _ _ hlm]
      have hmg := sqrt_merge (Nc dg comp l) (Nc dg comp (comp w)) (Nat.cast_nonneg _)
        (by exact_mod_cast hmin _ hm)
      rw [hnew] at hn
      rw [hold]
      have hqc : qc (.find (Xc dg comp l) P ℓ : Qr V) = 0 := rfl
      rw [hqc]
      push_cast at hn ⊢
      have hk : (0 : ℝ) ≤ 4 * c * ℓ := by positivity
      have := mul_le_mul_of_nonneg_left hmg hk
      nlinarith

/-! ## A round -/

/-- One round: the stars, then the searches. -/
noncomputable def round (H : SimpleGraph V) (dg : V → ℕ) (ℓ : ℕ) (known : Known V) :
    Prog (Qr V) Rs (SimpleGraph V × Known V) :=
  (phase1 H dg (Fintype.card V) ⟨⊥, id, Finset.univ, known⟩).bind fun s =>
    (phase2 H dg ℓ (Fintype.card V) s.F s.comp ∅).bind fun F => Prog.pure (F, s.known)

theorem round_tri (O : Oracle c arr ans) (hL : Lists G arr) (hHG : H ≤ G) (ℓ : ℕ) (known : Known V)
    (hk : KnownOK arr known) :
    Tri ans qc (round H (fun x => (arr x).length) ℓ known) (fun r n =>
      Forest G H r.1 ∧ KnownOK arr r.2 ∧ (n : ℝ) + holes H known ≤ holes H r.2 + Fintype.card V +
        4 * c * ℓ * (Fintype.card V + Real.sqrt (Fintype.card V * ∑ v, (hd H v : ℝ))))
      (Fintype.card V * (2⁻¹ : ℝ≥0∞) ^ ℓ) := by
  unfold round
  have h0 : Good1 G H arr ⟨⊥, id, Finset.univ, known⟩ :=
    ⟨inv_start G H, hk, fun u _ => ⟨rfl, fun x h => h⟩, fun x h => absurd (Finset.mem_univ x) h,
      fun x h => absurd (Finset.mem_univ x) h⟩
  refine Det.bind_tri (phase1_det O hL hHG (Fintype.card V) _ h0 le_rfl) ?_
  intro s n1 ⟨g, hU, hn1⟩
  have h2 := phase2_tri O hL hHG ℓ (Fintype.card V) s.F s.comp ∅ g.inv (by simp)
    (le_trans (Finset.card_le_card Finset.sdiff_subset) (le_trans Finset.card_image_le (by simp)))
  rw [← add_zero (_ * _ : ℝ≥0∞)]
  refine Tri.bind h2 fun F n2 ⟨hF, hn2⟩ => Tri.pure ?_ _
  refine ⟨hF, g.known, ?_⟩
  simp only [Finset.sdiff_empty] at hn2
  have hsum : ∑ l ∈ Finset.univ.image s.comp, Real.sqrt (Nc (fun x => (arr x).length) s.comp l)
      ≤ Fintype.card V + Real.sqrt (Fintype.card V * ∑ v, (hd H v : ℝ)) := by
    set I := Finset.univ.image s.comp
    have hfib : ∀ f : V → ℝ, ∑ l ∈ I, ∑ y ∈ cls s.comp l, f y = ∑ y, f y := fun f =>
      Finset.sum_fiberwise_of_maps_to (fun y _ => Finset.mem_image_of_mem _ (Finset.mem_univ _)) f
    have hle : ∀ l ∈ I, Real.sqrt (Nc (fun x => (arr x).length) s.comp l)
        ≤ Real.sqrt (((cls s.comp l).card : ℝ) ^ 2 + ∑ y ∈ cls s.comp l, (hd H y : ℝ)) := by
      intro l hl
      apply Real.sqrt_le_sqrt
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hl
      have h1 := g.sum x (by rw [hU]; simp)
      have h3 : Nc (fun x => (arr x).length) s.comp (s.comp x)
          = ∑ y ∈ cls s.comp (s.comp x), rd arr H y + ∑ y ∈ cls s.comp (s.comp x), hd H y := by
        unfold Nc
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        have := hd_le_length hL hHG y
        show (arr y).length = (arr y).length - hd H y + hd H y
        omega
      have h4 : Nc (fun x => (arr x).length) s.comp (s.comp x)
          ≤ (cls s.comp (s.comp x)).card ^ 2 + ∑ y ∈ cls s.comp (s.comp x), hd H y := by omega
      exact_mod_cast h4
    refine le_trans (Finset.sum_le_sum hle) (le_trans (sum_sqrt_le I _ _ (fun _ => by positivity)
      (fun _ => Finset.sum_nonneg fun _ _ => by positivity)) ?_)
    rw [hfib]
    refine add_le_add ?_ (Real.sqrt_le_sqrt ?_)
    · have := hfib (fun _ => 1)
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at this
      exact this.le
    · refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => by positivity)
      exact_mod_cast (le_trans Finset.card_image_le (by simp) : I.card ≤ Fintype.card V)
  have h5 := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 4 * c * ℓ by positivity)
  simp only [Finset.card_univ] at hn1
  have h6 : (n1 : ℝ) + holes H known ≤ holes H s.known + Fintype.card V := by exact_mod_cast hn1
  push_cast
  linarith

end

end SmallCut
