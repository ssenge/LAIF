import MinCutArray.Family

/-!
# The five class circulant family

Classes `A, B, C, D, Z` of `t` vertices each. Every class carries the circulant with offsets `±1, …, ±d/2`.
A cell `(i, s)` with `s < d` is the 4-cycle `A_i, B_{2i+s}, D_i, C_{i+s}`; its bit selects one of two perfect
matchings of that cycle. Finally `Z_i` is joined to `A_i` for `i < 2p`.
-/

open Finset

namespace MinCutLB

/-- The five classes. -/
inductive Cls
  | A | B | C | D | Z
  deriving DecidableEq

instance : Fintype Cls := ⟨{.A, .B, .C, .D, .Z}, by intro c; cases c <;> simp⟩

theorem Cls.sum_univ {β : Type} [AddCommMonoid β] (f : Cls → β) :
    ∑ c, f c = f .A + (f .B + (f .C + (f .D + f .Z))) := by
  have h : (univ : Finset Cls) = {Cls.A, Cls.B, Cls.C, Cls.D, Cls.Z} := rfl
  rw [h]
  simp [sum_insert]

/-- The vertices. -/
abbrev Vx (t : ℕ) := Cls × ZMod t

/-- The cells; there is one input bit per cell. -/
abbrev Cell (t d : ℕ) := ZMod t × Fin d

/-- The matching of a cell selected by its bit. -/
def mate : Bool → Cls → Cls
  | true, .A => .B
  | true, .B => .A
  | true, .C => .D
  | true, .D => .C
  | false, .A => .C
  | false, .C => .A
  | false, .B => .D
  | false, .D => .B
  | _, .Z => .Z

theorem mate_mate (b : Bool) (k : Cls) : mate b (mate b k) = k := by cases b <;> cases k <;> rfl

theorem mate_ne {b : Bool} {k : Cls} (h : k ≠ .Z) : mate b k ≠ k := by
  cases b <;> cases k <;> simp_all [mate]

theorem mate_ne_Z {b : Bool} {k : Cls} (h : k ≠ .Z) : mate b k ≠ .Z := by
  cases b <;> cases k <;> simp_all [mate]

variable {t d p : ℕ}

/-- The index of the vertex of class `k` in a cell. -/
def corner (k : Cls) (c : Cell t d) : ZMod t :=
  match k with
  | .A => c.1
  | .B => c.1 + c.1 + (c.2.val : ZMod t)
  | .C => c.1 + (c.2.val : ZMod t)
  | .D => c.1
  | .Z => 0

theorem fin_cast_inj (hd : d ≤ t) {a b : Fin d} (h : (a.val : ZMod t) = (b.val : ZMod t)) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (a.2.trans_le hd), Nat.mod_eq_of_lt (b.2.trans_le hd)] at h
  exact Fin.ext h

/-- Two adjacent corners determine the cell. -/
theorem cell_determined (hd : d ≤ t) {b : Bool} {k : Cls} (hk : k ≠ .Z) {c c' : Cell t d}
    (h1 : corner k c = corner k c') (h2 : corner (mate b k) c = corner (mate b k) c') : c = c' := by
  obtain ⟨i, s⟩ := c
  obtain ⟨j, r⟩ := c'
  have key : i = j ∧ (s.val : ZMod t) = (r.val : ZMod t) := by
    cases b <;> cases k <;> simp only [mate, corner, ne_eq, not_true_eq_false] at h1 h2 hk
    all_goals first
      | (subst h1; exact ⟨rfl, add_left_cancel h2⟩)
      | (subst h2; exact ⟨rfl, add_left_cancel h1⟩)
  rw [key.1, fin_cast_inj hd key.2]

/-- The offset of a class edge. -/
def off : Fin (d / 2) ⊕ Fin (d / 2) → ZMod t
  | .inl o => ((o.val + 1 : ℕ) : ZMod t)
  | .inr o => -((o.val + 1 : ℕ) : ZMod t)

theorem cast_ne_zero {m : ℕ} (h0 : 0 < m) (h : m < t) : (m : ZMod t) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hd
  exact absurd (Nat.le_of_dvd h0 hd) (by omega)

theorem off_ne_zero (hd : d + 1 ≤ t) (z : Fin (d / 2) ⊕ Fin (d / 2)) : (off z : ZMod t) ≠ 0 := by
  rcases z with o | o
  · exact cast_ne_zero (Nat.succ_pos _) (by have := o.2; omega)
  · exact neg_ne_zero.2 (cast_ne_zero (Nat.succ_pos _) (by have := o.2; omega))

theorem off_injective (hd : d + 1 ≤ t) : Function.Injective (off : Fin (d / 2) ⊕ Fin (d / 2) → ZMod t) := by
  have same : ∀ a b : Fin (d / 2), ((a.val + 1 : ℕ) : ZMod t) = ((b.val + 1 : ℕ) : ZMod t) → a = b := by
    intro a b h
    have ha := a.2
    have hb := b.2
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    exact Fin.ext (by omega)
  have mixed : ∀ a b : Fin (d / 2), ((a.val + 1 : ℕ) : ZMod t) ≠ -((b.val + 1 : ℕ) : ZMod t) := by
    intro a b h
    have ha := a.2
    have hb := b.2
    refine cast_ne_zero (t := t) (m := (a.val + 1) + (b.val + 1)) (by omega) (by omega) ?_
    rw [Nat.cast_add, h, neg_add_cancel]
  rintro (a | a) (b | b) h <;> simp only [off] at h
  · rw [same a b h]
  · exact absurd h (mixed a b)
  · exact absurd h.symm (mixed b a)
  · rw [same a b (neg_injective h)]

/-- The positions of the neighbour list of a vertex: class edges, one for each cell through the vertex, and the
attachment edge. The names of the positions do not depend on the input. -/
abbrev Slot (t d p : ℕ) (v : Vx t) :=
  (Fin (d / 2) ⊕ Fin (d / 2)) ⊕ {c : Cell t d // v.1 ≠ .Z ∧ corner v.1 c = v.2} ⊕
    {w : Cls // (v.1 = .A ∧ w = .Z ∨ v.1 = .Z ∧ w = .A) ∧ v.2.val < 2 * p}

/-- The neighbour in a list position. -/
def nbr (x : Cell t d → Bool) (v : Vx t) : Slot t d p v → Vx t
  | .inl z => (v.1, v.2 + off z)
  | .inr (.inl c) => (mate (x c.1) v.1, corner (mate (x c.1) v.1) c.1)
  | .inr (.inr w) => (w.1, v.2)

theorem nbr_fst_cell_ne (x : Cell t d → Bool) (v : Vx t)
    (c : {c : Cell t d // v.1 ≠ .Z ∧ corner v.1 c = v.2}) : mate (x c.1) v.1 ≠ v.1 :=
  mate_ne c.2.1

theorem nbr_ne (hd : d + 1 ≤ t) (x : Cell t d → Bool) (v : Vx t) (s : Slot t d p v) : nbr x v s ≠ v := by
  rcases s with z | c | w <;> intro h
  · have := congrArg Prod.snd h
    simp only [nbr, add_eq_left] at this
    exact off_ne_zero hd z this
  · exact nbr_fst_cell_ne x v c (congrArg Prod.fst h)
  · have h1 : w.1 = v.1 := congrArg Prod.fst h
    rcases w.2.1 with ⟨hA, hw⟩ | ⟨hZ, hw⟩
    · rw [hw, hA] at h1
      exact Cls.noConfusion h1
    · rw [hw, hZ] at h1
      exact Cls.noConfusion h1

theorem nbr_injective (hd : d + 1 ≤ t) (x : Cell t d → Bool) (v : Vx t) :
    Function.Injective (nbr (p := p) x v) := by
  have att : ∀ (z : Fin (d / 2) ⊕ Fin (d / 2)) (w : {w : Cls //
      (v.1 = .A ∧ w = .Z ∨ v.1 = .Z ∧ w = .A) ∧ v.2.val < 2 * p}),
      (v.1, v.2 + off z) ≠ (w.1, v.2) := by
    intro z w h
    have h1 : v.1 = w.1 := congrArg Prod.fst h
    rcases w.2.1 with ⟨hA, hw⟩ | ⟨hZ, hw⟩
    · rw [hw, hA] at h1
      exact Cls.noConfusion h1
    · rw [hw, hZ] at h1
      exact Cls.noConfusion h1
  have catt : ∀ (c : {c : Cell t d // v.1 ≠ .Z ∧ corner v.1 c = v.2}) (w : {w : Cls //
      (v.1 = .A ∧ w = .Z ∨ v.1 = .Z ∧ w = .A) ∧ v.2.val < 2 * p}),
      mate (x c.1) v.1 ≠ w.1 := by
    intro c w h
    rcases w.2.1 with ⟨_, hw⟩ | ⟨hZ, _⟩
    · exact mate_ne_Z c.2.1 (h.trans hw)
    · exact c.2.1 hZ
  rintro (z | c | w) (z' | c' | w') h <;> simp only [nbr] at h
  · rw [off_injective hd (add_left_cancel (congrArg Prod.snd h))]
  · exact absurd (congrArg Prod.fst h).symm (nbr_fst_cell_ne x v c')
  · exact absurd h (att z w')
  · exact absurd (congrArg Prod.fst h) (nbr_fst_cell_ne x v c)
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    rw [← h1] at h2
    have : c.1 = c'.1 := cell_determined (by omega) c.2.1 (c.2.2.trans c'.2.2.symm) h2
    rw [Subtype.ext this]
  · exact absurd (congrArg Prod.fst h) (catt c w')
  · exact absurd h.symm (att z' w)
  · exact absurd (congrArg Prod.fst h).symm (catt c' w)
  · have : w.1 = w'.1 := congrArg Prod.fst h
    rw [Subtype.ext this]

/-- Every position is matched by a position of the neighbour pointing back. -/
theorem nbr_back (x : Cell t d → Bool) (u : Vx t) (s : Slot t d p u) :
    ∃ s' : Slot t d p (nbr x u s), nbr x (nbr x u s) s' = u := by
  rcases s with z | c | w
  · refine ⟨.inl z.swap, Prod.ext rfl ?_⟩
    change u.2 + off z + off z.swap = u.2
    rcases z with o | o <;> simp [off, Sum.swap] <;> ring
  · have hm : mate (x c.1) u.1 ≠ .Z := mate_ne_Z c.2.1
    refine ⟨.inr (.inl ⟨c.1, hm, rfl⟩), ?_⟩
    show (mate (x c.1) (mate (x c.1) u.1), corner (mate (x c.1) (mate (x c.1) u.1)) c.1) = u
    rw [mate_mate, c.2.2]
  · have hw : (w.1 = .A ∧ u.1 = .Z ∨ w.1 = .Z ∧ u.1 = .A) := by
      rcases w.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl ⟨h2, h1⟩
    exact ⟨.inr (.inr ⟨u.1, hw, w.2.2⟩), rfl⟩

/-- The graph of an input. All weights are `0` or `1`. -/
def graph (p : ℕ) (hd : d + 1 ≤ t) [NeZero t] (x : Cell t d → Bool) : MinCutArray.WGraph (Vx t) where
  w u v := if ∃ s : Slot t d p u, nbr x u s = v then 1 else 0
  symm u v := by
    have key : ∀ a b : Vx t, (∃ s : Slot t d p a, nbr x a s = b) → ∃ s : Slot t d p b, nbr x b s = a := by
      rintro a b ⟨s, rfl⟩
      exact nbr_back x a s
    have : (∃ s : Slot t d p u, nbr x u s = v) ↔ ∃ s : Slot t d p v, nbr x v s = u :=
      ⟨key u v, key v u⟩
    exact if_congr this rfl rfl
  loopless v := by
    rw [if_neg]
    rintro ⟨s, hs⟩
    exact nbr_ne hd x v s hs

variable [NeZero t]

/-- The degree of a vertex; it does not depend on the input. -/
def degree (t d p : ℕ) [NeZero t] (v : Vx t) : ℕ := Fintype.card (Slot t d p v)

/-- A numbering of the list positions of every vertex. It is chosen independently of the input. -/
abbrev Order (t d p : ℕ) [NeZero t] := ∀ v : Vx t, Fin (degree t d p v) ≃ Slot t d p v

/-- Some numbering exists. -/
noncomputable def stdOrder (t d p : ℕ) [NeZero t] : Order t d p := fun _ => (Fintype.equivFin _).symm

/-- The adjacency array of an input with a given order of the neighbour lists. -/
def arr (e : Order t d p) (x : Cell t d → Bool) : MinCutArray.AdjArray (Vx t) where
  deg v := degree t d p v
  nbr v i := if h : i < degree t d p v then some (nbr x v (e v ⟨i, h⟩), 1) else none

theorem graph_w_pos (hd : d + 1 ≤ t) (x : Cell t d → Bool) (u v : Vx t) :
    0 < (graph p hd x).w u v ↔ ∃ s : Slot t d p u, nbr x u s = v := by
  show 0 < (if _ then 1 else 0) ↔ _
  split_ifs with h <;> simp [h]

theorem graph_w_nbr (hd : d + 1 ≤ t) (x : Cell t d → Bool) (u : Vx t) (s : Slot t d p u) :
    (graph p hd x).w u (nbr x u s) = 1 :=
  if_pos ⟨s, rfl⟩

theorem arr_represents (hd : d + 1 ≤ t) (e : Order t d p) (x : Cell t d → Bool) :
    (graph p hd x).Represents (arr e x) := by
  intro v
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    have hi' : i < degree t d p v := hi
    refine ⟨nbr x v (e v ⟨i, hi'⟩), ?_, ?_⟩
    · simp only [arr, hi', ↓reduceDIte, graph_w_nbr]
    · rw [graph_w_nbr]; exact Nat.one_pos
  · intro i hi
    have hi' : ¬ i < degree t d p v := Nat.not_lt.2 hi
    simp only [arr, hi', ↓reduceDIte]
  · intro i j u c c' hi hj
    simp only [arr] at hi hj
    split_ifs at hi with h
    split_ifs at hj with h'
    have h1 := congrArg Prod.fst (Option.some.inj hi)
    have h2 := congrArg Prod.fst (Option.some.inj hj)
    have := nbr_injective hd x v (h1.trans h2.symm)
    exact congrArg Fin.val ((e v).injective this)
  · intro u hu
    obtain ⟨s, hs⟩ := (graph_w_pos hd x v u).1 hu
    have hlt := ((e v).symm s).2
    refine ⟨((e v).symm s).1, 1, ?_⟩
    simp only [arr, hlt, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply, hs]

theorem graph_ratio (hd : d + 1 ≤ t) (x : Cell t d → Bool) : (graph p hd x).RatioAtMost 1 := by
  intro u v
  change (if _ then 1 else 0) = 0 ∨ (1 ≤ (if _ then 1 else 0) ∧ (if _ then 1 else 0) ≤ 1)
  split_ifs <;> simp

/-! ## Each query reads at most one bit -/

/-- The bit read by a query, if any. -/
def loc (e : Order t d p) : MinCutArray.QPos (Vx t) → Option (Cell t d)
  | .inl _ => none
  | .inr (v, i) =>
    if h : i < degree t d p v then
      match e v ⟨i, h⟩ with
      | .inr (.inl c) => some c.1
      | _ => none
    else none

theorem loc_spec (e : Order t d p) (q : MinCutArray.QPos (Vx t)) (x y : Cell t d → Bool)
    (h : ∀ c, loc e q = some c → x c = y c) : (arr e x).entry q = (arr e y).entry q := by
  rcases q with v | ⟨v, i⟩
  · rfl
  · simp only [MinCutArray.AdjArray.entry, arr]
    by_cases hi : i < degree t d p v
    · simp only [hi, ↓reduceDIte]
      have : nbr x v (e v ⟨i, hi⟩) = nbr y v (e v ⟨i, hi⟩) := by
        rcases hs : e v ⟨i, hi⟩ with z | c | w
        · rfl
        · have hc : x c.1 = y c.1 := h c.1 (by simp only [loc, hi, ↓reduceDIte, hs])
          simp only [nbr, hc]
        · rfl
      rw [this]
    · simp only [hi, ↓reduceDIte]

end MinCutLB
