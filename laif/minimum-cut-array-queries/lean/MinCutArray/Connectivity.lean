import MinCutArray.Lower

/-!
# The connectivity bound from the degree bound for Parity

For `x : ZMod p → Bool` the graph on `ZMod p × Bool` joins `(i, l)` to `(i + 1, l xor x i)`. It is one cycle if the
Hamming weight of `x` is odd and two cycles if it is even. An optional pendant vertex adjusts the parity of the number
of vertices. Every entry of its adjacency array depends on at most one bit of `x`, so an algorithm for the minimum cut
weight with `T` queries gives a sum of `2T`-juntas computing Parity on `p` bits with bounded error.
-/

open Finset

namespace MinCutArray

/-- A real multilinear polynomial of degree at most `D` on `N` bits with values in `[0, 1]` that is at least `2/3` on
odd Hamming weight and at most `1/3` on even Hamming weight has `D ≥ c N`. -/
def ParityDegreeWith (c : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (D : ℕ) (R : (ι → Bool) → ℝ), IsJuntaSum D R →
    (∀ x, 0 ≤ R x ∧ R x ≤ 1) →
    (∀ x : ι → Bool, (∑ e, ind (x e)) % 2 = 1 → 2 / 3 ≤ R x) →
    (∀ x : ι → Bool, (∑ e, ind (x e)) % 2 = 0 → R x ≤ 1 / 3) →
    c * (Fintype.card ι : ℝ) ≤ D

/-- The degree bound for Parity: the polynomial method of [3] applied to Parity. -/
def ParityDegree : Prop := ∃ c : ℝ, 0 < c ∧ ParityDegreeWith c

/-- The vertices: `p` columns with two levels, and `r` further vertices (`r ≤ 1` is used). -/
abbrev PVtx (p r : ℕ) := (ZMod p × Bool) ⊕ Fin r

variable {p r : ℕ}

/-- The neighbour list: forward neighbour, backward neighbour, then the pendant vertices at `(0, false)`. -/
def pNbrs (x : ZMod p → Bool) : PVtx p r → List (PVtx p r)
  | .inl (i, l) => .inl (i + 1, xor l (x i)) :: .inl (i - 1, xor l (x (i - 1))) ::
      (if i = 0 ∧ l = false then (List.finRange r).map .inr else [])
  | .inr _ => [.inl (0, false)]

theorem mem_pNbrs_inl (x : ZMod p → Bool) (i : ZMod p) (l : Bool) (v : PVtx p r) :
    v ∈ pNbrs x (.inl (i, l)) ↔ v = .inl (i + 1, xor l (x i)) ∨ v = .inl (i - 1, xor l (x (i - 1))) ∨
      (i = 0 ∧ l = false ∧ ∃ j, v = .inr j) := by
  simp only [pNbrs, List.mem_cons]
  refine or_congr_right (or_congr_right ?_)
  split_ifs with h
  · simp [h.1, h.2, eq_comm]
  · simp only [List.not_mem_nil, false_iff]
    exact fun h' => h ⟨h'.1, h'.2.1⟩

theorem pNbrs_symm (x : ZMod p → Bool) (u v : PVtx p r) (h : v ∈ pNbrs x u) : u ∈ pNbrs x v := by
  rcases u with ⟨i, l⟩ | j
  · rw [mem_pNbrs_inl] at h
    rcases h with rfl | rfl | ⟨rfl, rfl, j, rfl⟩
    · rw [mem_pNbrs_inl]
      refine Or.inr (Or.inl ?_)
      simp
    · rw [mem_pNbrs_inl]
      refine Or.inl ?_
      simp
    · simp [pNbrs]
  · simp only [pNbrs, List.mem_singleton] at h
    subst h
    rw [mem_pNbrs_inl]
    exact Or.inr (Or.inr ⟨rfl, rfl, j, rfl⟩)

theorem two_ne_zero_zmod (hp : 3 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  omega

theorem one_ne_zero_zmod (hp : 3 ≤ p) : (1 : ZMod p) ≠ 0 := by
  have : Fact (1 < p) := ⟨by omega⟩
  exact one_ne_zero

theorem pNbrs_nodup (hp : 3 ≤ p) (x : ZMod p → Bool) (u : PVtx p r) : (pNbrs x u).Nodup := by
  rcases u with ⟨i, l⟩ | j
  · have h1 : i + 1 ≠ i - 1 := fun h => two_ne_zero_zmod hp (by linear_combination h)
    simp only [pNbrs]
    split_ifs
    · simp [h1, (List.nodup_finRange r).map Sum.inr_injective]
    · simp [h1]
  · simp [pNbrs]

theorem pNbrs_loopless (hp : 3 ≤ p) (x : ZMod p → Bool) (u : PVtx p r) : u ∉ pNbrs x u := by
  rcases u with ⟨i, l⟩ | j
  · rw [mem_pNbrs_inl]
    rintro (h | h | ⟨-, -, j, h⟩)
    · simp only [Sum.inl.injEq, Prod.mk.injEq] at h
      exact one_ne_zero_zmod hp (by linear_combination -h.1)
    · simp only [Sum.inl.injEq, Prod.mk.injEq] at h
      exact one_ne_zero_zmod hp (by linear_combination h.1)
    · simp at h
  · simp [pNbrs]

theorem pNbrs_length (hr : r ≤ 1) (x : ZMod p → Bool) (u : PVtx p r) : (pNbrs x u).length ≤ 3 := by
  rcases u with ⟨i, l⟩ | j
  · simp only [pNbrs]
    split_ifs <;> simp <;> omega
  · simp [pNbrs]

variable {V : Type}

/-- The graph of `x`, on a vertex type labelled by `e`. -/
def pGraph (hp : 3 ≤ p) (e : V ≃ PVtx p r) (x : ZMod p → Bool) : WGraph V where
  w u v := if e v ∈ pNbrs x (e u) then 1 else 0
  symm u v := if_congr ⟨pNbrs_symm x _ _, pNbrs_symm x _ _⟩ rfl rfl
  loopless v := if_neg (pNbrs_loopless hp x _)

/-- The adjacency array of the graph of `x`. -/
def pArr (e : V ≃ PVtx p r) (x : ZMod p → Bool) : AdjArray V where
  deg v := (pNbrs x (e v)).length
  nbr v i := ((pNbrs x (e v))[i]?).map fun w => (e.symm w, 1)

/-- The graph of `x` is simple: all weights are at most one. -/
theorem pGraph_ratio (hp : 3 ≤ p) (e : V ≃ PVtx p r) (x : ZMod p → Bool) : (pGraph hp e x).RatioAtMost 1 := by
  intro u v
  simp only [pGraph]
  split_ifs <;> simp

theorem pGraph_pos (hp : 3 ≤ p) (e : V ≃ PVtx p r) (x : ZMod p → Bool) (u v : V) :
    0 < (pGraph hp e x).w u v ↔ e v ∈ pNbrs x (e u) := by
  simp only [pGraph]
  split_ifs with h <;> simp [h]

/-- The graph of `x` has at most `2 |V|` edges. -/
theorem pGraph_edges [Fintype V] [DecidableEq V] (hp : 3 ≤ p) (hr : r ≤ 1) (e : V ≃ PVtx p r)
    (x : ZMod p → Bool) : (pGraph hp e x).EdgesAtMost (2 * Fintype.card V) := by
  classical
  unfold WGraph.EdgesAtMost
  have hsub : (univ.filter fun q : V × V => (pGraph hp e x).w q.1 q.2 ≠ 0)
      ⊆ univ.biUnion fun u => ((pNbrs x (e u)).toFinset.image fun w => (u, e.symm w)) := by
    intro q hq
    rw [mem_filter] at hq
    have h := (pGraph_pos hp e x q.1 q.2).1 (Nat.pos_of_ne_zero hq.2)
    exact mem_biUnion.2 ⟨q.1, mem_univ _, mem_image.2 ⟨e q.2, List.mem_toFinset.2 h, by simp⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc _ ≤ ∑ _u : V, 3 := sum_le_sum fun u _ =>
        card_image_le.trans ((List.toFinset_card_le _).trans (pNbrs_length hr x _))
    _ ≤ 2 * (2 * Fintype.card V) := by
        rw [sum_const, card_univ, smul_eq_mul]
        omega

/-- The array of `x` represents the graph of `x`. -/
theorem pArr_represents (hp : 3 ≤ p) (e : V ≃ PVtx p r) (x : ZMod p → Bool) :
    (pGraph hp e x).Represents (pArr e x) := by
  intro v
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    change i < (pNbrs x (e v)).length at hi
    have hm : (pNbrs x (e v))[i] ∈ pNbrs x (e v) := List.getElem_mem hi
    have hw : (pGraph hp e x).w v (e.symm (pNbrs x (e v))[i]) = 1 := by
      simp [pGraph, hm]
    refine ⟨e.symm (pNbrs x (e v))[i], ?_, by rw [hw]; exact one_pos⟩
    rw [hw]
    simp [pArr, hi]
  · intro i hi
    change (pNbrs x (e v)).length ≤ i at hi
    simp [pArr, hi]
  · intro i j u c d hi hj
    simp only [pArr, Option.map_eq_some_iff, Prod.mk.injEq] at hi hj
    obtain ⟨a, ha, ha', -⟩ := hi
    obtain ⟨b, hb, hb', -⟩ := hj
    have hab : a = b := e.symm.injective (ha'.trans hb'.symm)
    subst hab
    obtain ⟨hil, -⟩ := List.getElem?_eq_some_iff.1 ha
    exact ((pNbrs_nodup hp x _).getElem?_inj hil).1 (ha.trans hb.symm)
  · intro u hu
    rw [pGraph_pos] at hu
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hu
    exact ⟨i, 1, by simp [pArr, hi]⟩

/-- The bit on which an array position depends. -/
def pLoc (e : V ≃ PVtx p r) : QPos V → Option (ZMod p)
  | .inl _ => none
  | .inr (v, k) =>
    match e v with
    | .inl (i, _) => if k = 0 then some i else if k = 1 then some (i - 1) else none
    | .inr _ => none

theorem pArr_entry_local (e : V ≃ PVtx p r) (q : QPos V) (x y : ZMod p → Bool)
    (h : ∀ i, pLoc e q = some i → x i = y i) : (pArr e x).entry q = (pArr e y).entry q := by
  rcases q with v | ⟨v, k⟩
  · simp only [AdjArray.entry, pArr, Sum.inl.injEq]
    rcases e v with ⟨i, l⟩ | j
    · simp only [pNbrs, List.length_cons]
    · rfl
  · simp only [AdjArray.entry, pArr, Sum.inr.injEq]
    congr 1
    unfold pLoc at h
    dsimp only at h
    generalize e v = w at h ⊢
    rcases w with ⟨i, l⟩ | j
    · match k with
      | 0 =>
        have := h i (by simp)
        simp [pNbrs, this]
      | 1 =>
        have := h (i - 1) (by simp)
        simp [pNbrs, this]
      | k + 2 => simp [pNbrs]
    · rfl

/-! ## Connectivity and parity -/

/-- The parity of the first `k` bits, read cyclically. -/
def pre (x : ZMod p → Bool) (k : ℕ) : Bool := decide ((∑ j ∈ range k, ind (x j)) % 2 = 1)

theorem pre_zero (x : ZMod p → Bool) : pre x 0 = false := by simp [pre]

theorem pre_succ (x : ZMod p → Bool) (k : ℕ) : pre x (k + 1) = xor (pre x k) (x k) := by
  unfold pre
  rw [sum_range_succ]
  generalize ∑ j ∈ range k, ind (x j) = s
  rcases Nat.mod_two_eq_zero_or_one s with h | h <;> cases x (k : ZMod p) <;> simp [ind, Nat.add_mod, h]

theorem sum_range_zmod [NeZero p] (f : ZMod p → ℕ) : ∑ j ∈ range p, f j = ∑ i, f i := by
  refine sum_bij' (fun j _ => (j : ZMod p)) (fun i _ => i.val) (fun _ _ => mem_univ _)
    (fun i _ => mem_range.2 (ZMod.val_lt i)) (fun j hj => ?_) (fun i _ => ZMod.natCast_zmod_val i)
    (fun _ _ => rfl)
  exact ZMod.val_cast_of_lt (mem_range.1 hj)

theorem pre_full [NeZero p] (x : ZMod p → Bool) : pre x p = decide ((∑ i, ind (x i)) % 2 = 1) := by
  unfold pre
  rw [sum_range_zmod fun i => ind (x i)]

/-- For even weight, the parities of the prefixes are consistent around the cycle. -/
theorem pre_val_add_one [NeZero p] (hp : 3 ≤ p) (x : ZMod p → Bool) (hx : (∑ i, ind (x i)) % 2 = 0)
    (i : ZMod p) : pre x (i + 1).val = xor (pre x i.val) (x i) := by
  have h := pre_succ x i.val
  rw [ZMod.natCast_zmod_val] at h
  rw [← h]
  have : Fact (1 < p) := ⟨by omega⟩
  have hlt := ZMod.val_lt i
  have hv : (i + 1).val = (i.val + 1) % p := by rw [ZMod.val_add, ZMod.val_one]
  rcases Nat.lt_or_ge (i.val + 1) p with h1 | h1
  · rw [hv, Nat.mod_eq_of_lt h1]
  · have h2 : i.val + 1 = p := by omega
    rw [hv, h2, Nat.mod_self, pre_zero, pre_full]
    simp [hx]

/-- For even weight, the graph has a nonempty proper set of vertices with no edge leaving it. -/
theorem pGraph_cut_even [Fintype V] [DecidableEq V] [NeZero p] (hp : 3 ≤ p) (e : V ≃ PVtx p r)
    (x : ZMod p → Bool) (hx : (∑ i, ind (x i)) % 2 = 0) :
    ∃ X : Finset V, X.Nonempty ∧ Xᶜ.Nonempty ∧ (pGraph hp e x).cut X = 0 := by
  classical
  let s : PVtx p r → Bool := fun w => match w with
    | .inl (i, l) => xor l (pre x i.val)
    | .inr _ => false
  have hstep : ∀ u v : PVtx p r, v ∈ pNbrs x u → s v = s u := by
    have hfw : ∀ (i : ZMod p) (l : Bool), s (.inl (i + 1, xor l (x i))) = s (.inl (i, l)) := by
      intro i l
      simp only [s]
      rw [pre_val_add_one hp x hx]
      cases l <;> cases x i <;> cases pre x i.val <;> rfl
    intro u v h
    rcases u with ⟨i, l⟩ | j
    · rw [mem_pNbrs_inl] at h
      rcases h with rfl | rfl | ⟨rfl, rfl, j, rfl⟩
      · exact hfw i l
      · have := hfw (i - 1) (xor l (x (i - 1)))
        rw [sub_add_cancel, Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at this
        exact this.symm
      · simp [s, pre_zero]
    · simp only [pNbrs, List.mem_singleton] at h
      subst h
      simp [s, pre_zero]
  refine ⟨univ.filter fun v => s (e v) = false, ⟨e.symm (.inl (0, false)), ?_⟩,
    ⟨e.symm (.inl (0, true)), ?_⟩, ?_⟩
  · simp [s, pre_zero]
  · simp [s, pre_zero]
  · refine sum_eq_zero fun u hu => sum_eq_zero fun v hv => ?_
    rw [mem_compl, mem_filter] at hv
    rw [mem_filter] at hu
    refine if_neg fun h => hv ⟨mem_univ _, ?_⟩
    rw [hstep _ _ h]
    exact hu.2

/-- For odd weight, every cut of the graph has positive weight. -/
theorem pGraph_cut_odd [Fintype V] [DecidableEq V] [NeZero p] (hp : 3 ≤ p) (e : V ≃ PVtx p r)
    (x : ZMod p → Bool) (hx : (∑ i, ind (x i)) % 2 = 1) (X : Finset V) (hX : X.Nonempty)
    (hX' : Xᶜ.Nonempty) : 1 ≤ (pGraph hp e x).cut X := by
  classical
  by_contra hcut
  have h0 : (pGraph hp e x).cut X = 0 := by omega
  have hout : ∀ u v : PVtx p r, v ∈ pNbrs x u → e.symm u ∈ X → e.symm v ∈ X := by
    intro u v h hu
    by_contra hv
    have h1 := sum_eq_zero_iff.1 h0 _ hu
    have h2 := sum_eq_zero_iff.1 h1 _ (mem_compl.2 hv)
    simp [pGraph, h] at h2
  let c : PVtx p r → Bool := fun w => decide (e.symm w ∈ X)
  have hstep : ∀ u v : PVtx p r, v ∈ pNbrs x u → c v = c u := by
    intro u v h
    exact decide_eq_decide.2 ⟨hout v u (pNbrs_symm x _ _ h), hout u v h⟩
  have hfw : ∀ (i : ZMod p) (l : Bool), c (.inl (i + 1, xor l (x i))) = c (.inl (i, l)) := fun i l =>
    hstep _ _ (by rw [mem_pNbrs_inl]; exact Or.inl rfl)
  have hwalk : ∀ (k : ℕ) (l : Bool), c (.inl ((k : ZMod p), xor l (pre x k))) = c (.inl (0, l)) := by
    intro k
    induction k with
    | zero => simp [pre_zero]
    | succ k ih =>
      intro l
      rw [pre_succ, Nat.cast_succ, ← Bool.xor_assoc, hfw]
      exact ih l
  have h01 : ∀ l, c (.inl (0, l)) = c (.inl (0, false)) := by
    have h := hwalk p false
    rw [pre_full, ZMod.natCast_self] at h
    simp only [hx, decide_true, Bool.false_xor] at h
    intro l
    cases l
    · rfl
    · exact h
  have hall : ∀ w, c w = c (.inl (0, false)) := by
    rintro (⟨i, l⟩ | j)
    · have h := hwalk i.val (xor l (pre x i.val))
      rw [ZMod.natCast_zmod_val, Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at h
      rw [h, h01]
    · exact hstep (.inl (0, false)) _ (by rw [mem_pNbrs_inl]; exact Or.inr (Or.inr ⟨rfl, rfl, j, rfl⟩))
  obtain ⟨a, ha⟩ := hX
  obtain ⟨b, hb⟩ := hX'
  have hab : c (e a) = c (e b) := (hall _).trans (hall _).symm
  simp only [c, Equiv.symm_apply_apply, decide_eq_decide] at hab
  exact mem_compl.1 hb (hab.1 ha)

/-- A minimum cut of weight `0` exists exactly when the Hamming weight of `x` is even. -/
theorem pGraph_isMinCut_zero_iff [Fintype V] [DecidableEq V] [NeZero p] (hp : 3 ≤ p) (e : V ≃ PVtx p r)
    (x : ZMod p → Bool) : (pGraph hp e x).IsMinCut 0 ↔ (∑ i, ind (x i)) % 2 = 0 := by
  constructor
  · rintro ⟨⟨X, hX, hX', h0⟩, -⟩
    rcases Nat.mod_two_eq_zero_or_one (∑ i, ind (x i)) with h | h
    · exact h
    · have := pGraph_cut_odd hp e x h X hX hX'
      omega
  · intro h
    exact ⟨pGraph_cut_even hp e x h, fun _ _ _ => Nat.zero_le _⟩

/-- For odd weight, the minimum cut weight is positive. -/
theorem pGraph_minCut_odd [Fintype V] [DecidableEq V] [NeZero p] (hp : 3 ≤ p) (e : V ≃ PVtx p r)
    (x : ZMod p → Bool) (hx : (∑ i, ind (x i)) % 2 = 1) :
    ∃ m, 1 ≤ m ∧ (pGraph hp e x).IsMinCut m := by
  classical
  let F : Finset (Finset V) := univ.filter fun X => X.Nonempty ∧ Xᶜ.Nonempty
  have hF : F.Nonempty := by
    refine ⟨{e.symm (.inl (0, false))}, mem_filter.2 ⟨mem_univ _, singleton_nonempty _,
      ⟨e.symm (.inl (0, true)), ?_⟩⟩⟩
    simp
  obtain ⟨X, hX, hmin⟩ := exists_min_image F (pGraph hp e x).cut hF
  rw [mem_filter] at hX
  exact ⟨_, pGraph_cut_odd hp e x hx X hX.2.1 hX.2.2, ⟨X, hX.2.1, hX.2.2, rfl⟩,
    fun Y hY hY' => hmin Y (mem_filter.2 ⟨mem_univ _, hY, hY'⟩)⟩

/-! ## The bound -/

/-- The connectivity bound follows from the degree bound for Parity. -/
theorem connectivityBound_of_parity : ParityDegree → ConnectivityBound := by
  rintro ⟨c, hc0, hc⟩
  refine ⟨min (c / 6) (1 / 6), lt_min (by positivity) (by norm_num), ?_⟩
  intro V _ _ T S _ _ q hq
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  rcases Nat.lt_or_ge (Fintype.card V) 6 with hn | hn
  · have h5 : (Fintype.card V : ℝ) ≤ 6 := by exact_mod_cast hn.le
    have := mul_le_mul (min_le_right (c / 6) (1 / 6)) h5 hn0 (by norm_num : (0 : ℝ) ≤ 1 / 6)
    linarith
  · set p := Fintype.card V / 2 with hpdef
    set r := Fintype.card V % 2 with hrdef
    have hp : 3 ≤ p := by omega
    have hr : r ≤ 1 := by omega
    have : NeZero p := ⟨by omega⟩
    have hcard : Fintype.card V = Fintype.card (PVtx p r) := by
      rw [Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_bool, Fintype.card_fin]
      omega
    let e : V ≃ PVtx p r := Fintype.equivOfCardEq hcard
    let R : (ZMod p → Bool) → ℝ := fun x => q.prob (pArr e x) (fun m => m ≠ 0)
    have hR : IsJuntaSum (2 * T) R :=
      q.isJuntaSum_prob (pArr e) (pLoc e) (pArr_entry_local e) (fun m => m ≠ 0)
    have hcomp : ∀ x m, (pGraph hp e x).IsMinCut m → 2 / 3 ≤ q.prob (pArr e x) (· = m) := fun x m hm =>
      hq (pGraph hp e x) (pArr e x) m (pGraph_ratio hp e x) (pGraph_edges hp hr e x)
        (pArr_represents hp e x) hm
    have hdeg := hc (ZMod p) (2 * T) R hR (fun x => ⟨q.prob_nonneg _ _, q.prob_le_one _ _⟩)
      (fun x hx => by
        obtain ⟨m, hm1, hm⟩ := pGraph_minCut_odd hp e x hx
        refine (hcomp x m hm).trans (q.prob_mono _ _ _ ?_)
        intro k hk
        omega)
      (fun x hx => by
        have h1 := hcomp x 0 ((pGraph_isMinCut_zero_iff hp e x).2 hx)
        have h2 := q.prob_add_le (pArr e x) (fun m => m ≠ 0) (· = 0) (fun _ h => h)
        change q.prob (pArr e x) (fun m => m ≠ 0) ≤ 1 / 3
        linarith)
    rw [ZMod.card] at hdeg
    push_cast at hdeg
    have h3 : (Fintype.card V : ℝ) ≤ 3 * p := by exact_mod_cast (by omega : Fintype.card V ≤ 3 * p)
    calc min (c / 6) (1 / 6) * (Fintype.card V : ℝ) ≤ c / 6 * (3 * p) :=
          mul_le_mul (min_le_left _ _) h3 hn0 (by positivity)
      _ = c * p / 2 := by ring
      _ ≤ T + 1 := by linarith

/-- The degree bound for Parity cannot hold with constant `2`: one bit has degree `1`. -/
theorem not_parityDegreeWith_two : ¬ ParityDegreeWith 2 := by
  intro h
  have hR : IsJuntaSum 1 (fun x : Unit → Bool => (ind (x ()) : ℝ)) := by
    refine ⟨Unit, inferInstance, fun _ => univ, fun _ x => (ind (x ()) : ℝ), fun _ => ⟨by simp, ?_⟩,
      fun x => by simp⟩
    intro x y hxy
    dsimp only
    rw [hxy () (mem_univ _)]
  have := h Unit 1 _ hR (fun x => by cases hx : x () <;> simp [ind])
    (fun x hx => by
      cases h' : x () <;> simp [ind, h'] at hx ⊢
      norm_num)
    (fun x hx => by
      cases h' : x () <;> simp [ind, h'] at hx ⊢)
  norm_num at this

end MinCutArray
