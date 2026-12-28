import SmallCut.Cert
import SmallCut.Scan

/-!
# The scan with capped labels as a query algorithm (Theorem 4)
-/

open Classical
open scoped ENNReal

namespace SmallCut

open QueryModel QueryModel.Prog

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## The program -/

structure ScanSt (V : Type) where
  S : Finset V
  pos : V → ℕ
  r : V → ℕ
  Fs : ℕ → SimpleGraph V

/-- The search predicate while `v` is scanned, with the found set `f`. -/
def scanP (k : ℕ) (S : Finset V) (r : V → ℕ) (v : V) (f : Finset V) : V → V → Bool :=
  fun _ w => decide (w ∉ S ∧ w ≠ v ∧ r w < k ∧ w ∉ f)

/-- The list positions of `v`. -/
def Xv (dg : V → ℕ) (v : V) : Finset (V × ℕ) := (Finset.range (dg v)).image (Prod.mk v)

/-- Find the marked entries of `v` one at a time, until a search returns nothing. -/
noncomputable def inner (k : ℕ) (dg : V → ℕ) (ℓ : ℕ) (S : Finset V) (r : V → ℕ) (v : V) :
    ℕ → Finset V → Prog (Qr V) Rs (Finset V)
  | 0, f => Prog.pure f
  | n + 1, f =>
    Prog.query (.find (Xv dg v) (scanP k S r v f) ℓ) fun a =>
      let a' : Option (V × ℕ × V) × ℕ := a
      Prog.query (.charge a'.2) fun _ =>
        match a'.1 with
        | some (_, _, w) => inner k dg ℓ S r v n (insert w f)
        | none => Prog.pure f

/-- The state after `v` has been scanned with found set `f`. -/
noncomputable def step (s : ScanSt V) (v : V) (f : Finset V) : ScanSt V where
  S := insert v s.S
  pos := Function.update s.pos v s.S.card
  r := fun w => if w ∈ f then s.r w + 1 else s.r w
  Fs := fun i => s.Fs i ⊔ SimpleGraph.fromEdgeSet ((f.filter fun w => s.r w = i).image fun w => s(v, w))

/-- Scan an unscanned vertex of largest label, at most `n` times. -/
noncomputable def scan (k : ℕ) (dg : V → ℕ) (ℓ : ℕ) : ℕ → ScanSt V → Prog (Qr V) Rs (ScanSt V)
  | 0, s => Prog.pure s
  | n + 1, s =>
    if h : (Finset.univ \ s.S).Nonempty then
      let v := Classical.choose ((Finset.univ \ s.S).exists_max_image s.r h)
      (inner k dg ℓ s.S s.r v (dg v + 1) ∅).bind fun f => scan k dg ℓ n (step s v f)
    else Prog.pure s

noncomputable def scan0 (V : Type) [Fintype V] : ScanSt V :=
  ⟨∅, fun _ => Fintype.card V, fun _ => 0, fun _ => ⊥⟩

/-! ## Invariants -/

/-- The entries of the list of `v` that are marked at the start of its scan. -/
noncomputable def Mv (G : SimpleGraph V) (k : ℕ) (S : Finset V) (r : V → ℕ) (v : V) : Finset V :=
  Finset.univ.filter fun w => G.Adj v w ∧ w ∉ S ∧ w ≠ v ∧ r w < k

structure ScanInv (G : SimpleGraph V) (k : ℕ) (s : ScanSt V) : Prop where
  lt : ∀ v ∈ s.S, s.pos v < s.S.card
  out : ∀ v ∉ s.S, s.pos v = Fintype.card V
  inj : Set.InjOn s.pos s.S
  count : ∀ w ∉ s.S, s.r w = min k (cnt G s.pos s.S.card w)
  forest : ∀ i a b, (s.Fs i).Adj a b ↔ i < k ∧ (scanF G s.pos i).Adj a b
  rule : ∀ x ∈ s.S, ∀ y, s.pos x < s.pos y →
    min k (cnt G s.pos (s.pos x) y) ≤ min k (cnt G s.pos (s.pos x) x)

theorem scanInv_start (G : SimpleGraph V) (k : ℕ) : ScanInv G k (scan0 V) where
  lt := by simp [scan0]
  out := fun _ _ => rfl
  inj := by simp [scan0]
  count w _ := by simp [scan0, cnt]
  forest i a b := by
    simp only [scan0, SimpleGraph.bot_adj, false_iff, not_and]
    intro _ h
    rw [scanF, SimpleGraph.fromRel_adj] at h
    rcases h.2 with h' | h' <;> exact absurd h'.2.1 (lt_irrefl _)
  rule := by simp [scan0]

theorem ScanInv.step {G : SimpleGraph V} {k : ℕ} {s : ScanSt V} (h : ScanInv G k s) {v : V}
    (hv : v ∉ s.S) (hmax : ∀ w ∉ s.S, s.r w ≤ s.r v) :
    ScanInv G k (step s v (Mv G k s.S s.r v)) := by
  have hn : s.S.card < Fintype.card V := Finset.card_lt_univ_of_notMem hv
  have hpv : s.pos v = Fintype.card V := h.out v hv
  set pos' := Function.update s.pos v s.S.card with hpos'
  have hpos_v : pos' v = s.S.card := Function.update_self _ _ _
  have hpos_ne : ∀ w, w ≠ v → pos' w = s.pos w := fun w hw => Function.update_of_ne hw _ _
  have hcard : (insert v s.S).card = s.S.card + 1 := Finset.card_insert_of_notMem hv
  have hpos_S : ∀ x ∈ s.S, pos' x = s.pos x := fun x hx => hpos_ne x (fun e => hv (e ▸ hx))
  have hbelow : ∀ t ≤ s.S.card, ∀ u, pos' u < t ↔ s.pos u < t := by
    intro t ht u
    by_cases e : u = v
    · rw [e, hpos_v, hpv]; omega
    · rw [hpos_ne u e]
  have hcnt : ∀ t ≤ s.S.card, ∀ w, cnt G pos' t w = cnt G s.pos t w := by
    intro t ht w
    unfold cnt
    congr 1
    exact Finset.filter_congr fun u _ => by rw [hbelow t ht u]
  have hcnt_succ : ∀ w, cnt G pos' (s.S.card + 1) w
      = cnt G s.pos s.S.card w + (if G.Adj v w then 1 else 0) := by
    intro w
    unfold cnt
    have : Finset.univ.filter (fun u => G.Adj u w ∧ pos' u < s.S.card + 1)
        = Finset.univ.filter (fun u => G.Adj u w ∧ s.pos u < s.S.card)
          ∪ (if G.Adj v w then {v} else ∅) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases e : u = v
      · subst e
        rw [hpos_v, hpv]
        by_cases hG : G.Adj u w <;> simp [hG, hn.not_gt]
      · have h1 : u ∉ (if G.Adj v w then ({v} : Finset V) else ∅) := by split_ifs <;> simp [e]
        rw [hpos_ne u e]
        simp only [h1, or_false]
        refine and_congr_right fun _ => ⟨fun hu => ?_, fun hu => by omega⟩
        by_cases hu' : u ∈ s.S
        · exact h.lt u hu'
        · rw [h.out u hu'] at hu ⊢; omega
    rw [this, Finset.card_union_of_disjoint]
    · split_ifs <;> simp
    · refine Finset.disjoint_left.2 fun u h1 h2 => ?_
      split_ifs at h2
      · rw [Finset.mem_singleton] at h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
        rw [h2, hpv] at h1; omega
      · simp at h2
  have hrv : ∀ w ∉ s.S, s.r w = min k (cnt G s.pos s.S.card w) := h.count
  have hlt_n : ∀ x ∈ s.S, s.pos x < s.S.card := h.lt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    change pos' x < (insert v s.S).card
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [hpos_v, hcard]; omega
    · rw [hpos_S x hx, hcard]; have := h.lt x hx; omega
  · intro x hx
    change x ∉ insert v s.S at hx
    rw [Finset.mem_insert, not_or] at hx
    change pos' x = _
    rw [hpos_ne x hx.1, h.out x hx.2]
  · intro a ha b hb e
    change pos' a = pos' b at e
    change a ∈ (insert v s.S : Finset V) at ha
    change b ∈ (insert v s.S : Finset V) at hb
    rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
    · rfl
    · rw [hpos_v, hpos_S b hb'] at e; have := h.lt b hb'; omega
    · rw [hpos_v, hpos_S a ha'] at e; have := h.lt a ha'; omega
    · rw [hpos_S a ha', hpos_S b hb'] at e; exact h.inj ha' hb' e
  · intro w hw
    change w ∉ insert v s.S at hw
    rw [Finset.mem_insert, not_or] at hw
    change (if w ∈ Mv G k s.S s.r v then s.r w + 1 else s.r w) = min k (cnt G pos' (insert v s.S).card w)
    rw [hcard, hcnt_succ]
    have hm : w ∈ Mv G k s.S s.r v ↔ G.Adj v w ∧ s.r w < k := by
      simp [Mv, hw.1, hw.2]
    have := hrv w hw.2
    by_cases hG : G.Adj v w
    · rw [if_pos hG]
      by_cases hr : s.r w < k
      · rw [if_pos (hm.2 ⟨hG, hr⟩)]; omega
      · rw [if_neg (fun x => hr (hm.1 x).2)]; omega
    · rw [if_neg hG, if_neg (fun x => hG (hm.1 x).1)]; omega
  · intro i a b
    change (s.Fs i ⊔ SimpleGraph.fromEdgeSet
        ((((Mv G k s.S s.r v).filter fun w => s.r w = i).image fun w => s(v, w)) : Set (Sym2 V))).Adj a b
      ↔ i < k ∧ (scanF G pos' i).Adj a b
    have orient : ∀ a b, (G.Adj a b ∧ pos' a < pos' b ∧ cnt G pos' (pos' a) b = i) ↔
        (G.Adj a b ∧ s.pos a < s.pos b ∧ cnt G s.pos (s.pos a) b = i) ∨
        (a = v ∧ G.Adj v b ∧ b ∉ s.S ∧ cnt G s.pos s.S.card b = i) := by
      intro a b
      by_cases hav : a = v
      · subst hav
        rw [hpos_v]
        have h1 : ¬ s.pos a < s.pos b := by
          rw [hpv]
          by_cases hb : b ∈ s.S
          · have := hlt_n b hb; omega
          · rw [h.out b hb]; omega
        simp only [h1, false_and, and_false, false_or, true_and]
        refine and_congr_right fun hG => ?_
        have hba : b ≠ a := (G.ne_of_adj hG).symm
        rw [hpos_ne b hba, hcnt _ le_rfl]
        refine and_congr_left fun _ => ?_
        constructor
        · intro hlt hb; have := hlt_n b hb; omega
        · intro hb; rw [h.out b hb]; exact hn
      · simp only [hav, false_and, or_false]
        refine and_congr_right fun hG => ?_
        rw [hpos_ne a hav]
        by_cases haS : a ∈ s.S
        · have hat := hlt_n a haS
          rw [hcnt _ hat.le]
          refine and_congr_left fun _ => ?_
          by_cases hbv : b = v
          · rw [hbv, hpos_v, hpv]; omega
          · rw [hpos_ne b hbv]
        · have h1 : ¬ s.pos a < s.pos b := by
            rw [h.out a haS]
            by_cases hb : b ∈ s.S
            · have := hlt_n b hb; omega
            · rw [h.out b hb]; omega
          have h2 : ¬ s.pos a < pos' b := by
            rw [h.out a haS]
            by_cases hbv : b = v
            · rw [hbv, hpos_v]; omega
            · rw [hpos_ne b hbv]
              by_cases hb : b ∈ s.S
              · have := hlt_n b hb; omega
              · rw [h.out b hb]; omega
          simp [h1, h2]
    have hnew : ∀ b, (b ∈ Mv G k s.S s.r v ∧ s.r b = i) ↔
        i < k ∧ G.Adj v b ∧ b ∉ s.S ∧ cnt G s.pos s.S.card b = i := by
      intro b
      simp only [Mv, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, h2, -, h4⟩, h5⟩
        have := hrv b h2
        exact ⟨by omega, h1, h2, by omega⟩
      · rintro ⟨h0, h1, h2, h3⟩
        have := hrv b h2
        exact ⟨⟨h1, h2, (G.ne_of_adj h1).symm, by omega⟩, by omega⟩
    have hsc : ∀ (p : V → ℕ) a b, (scanF G p i).Adj a b ↔
        (G.Adj a b ∧ p a < p b ∧ cnt G p (p a) b = i) ∨
        (G.Adj b a ∧ p b < p a ∧ cnt G p (p b) a = i) := by
      intro p a b
      rw [scanF, SimpleGraph.fromRel_adj]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      rcases h with h | h
      · exact G.ne_of_adj h.1
      · exact (G.ne_of_adj h.1).symm
    have hE : (SimpleGraph.fromEdgeSet
        ((((Mv G k s.S s.r v).filter fun w => s.r w = i).image fun w => s(v, w)) : Set (Sym2 V))).Adj a b
        ↔ (a = v ∧ b ∈ Mv G k s.S s.r v ∧ s.r b = i) ∨ (b = v ∧ a ∈ Mv G k s.S s.r v ∧ s.r a = i) := by
      rw [SimpleGraph.fromEdgeSet_adj]
      simp only [Finset.coe_image, Finset.coe_filter, Set.mem_image, Set.mem_setOf_eq, Sym2.eq_iff]
      constructor
      · rintro ⟨⟨w, hw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, -⟩
        · exact Or.inl ⟨rfl, hw⟩
        · exact Or.inr ⟨rfl, hw⟩
      · rintro (⟨rfl, hw⟩ | ⟨rfl, hw⟩)
        · have := hw.1
          simp only [Mv, Finset.mem_filter] at this
          exact ⟨⟨b, hw, Or.inl ⟨rfl, rfl⟩⟩, this.2.2.2.1.symm⟩
        · have := hw.1
          simp only [Mv, Finset.mem_filter] at this
          exact ⟨⟨a, hw, Or.inr ⟨rfl, rfl⟩⟩, this.2.2.2.1⟩
    rw [SimpleGraph.sup_adj, h.forest, hE, hsc, hsc, orient, orient, hnew, hnew]
    have aux : ∀ I X Y A B C D : Prop, (I ∧ (X ∨ Y)) ∨ (A ∧ I ∧ C) ∨ (B ∧ I ∧ D)
        ↔ I ∧ ((X ∨ (A ∧ C)) ∨ (Y ∨ (B ∧ D))) := by
      intros; tauto
    exact aux _ _ _ _ _ _ _
  · intro x hx y hxy
    change pos' x < pos' y at hxy
    change min k (cnt G pos' (pos' x) y) ≤ min k (cnt G pos' (pos' x) x)
    rcases Finset.mem_insert.1 (show x ∈ insert v s.S from hx) with rfl | hx'
    · rw [hpos_v] at hxy ⊢
      rw [hcnt _ le_rfl, hcnt _ le_rfl]
      have hyv : y ≠ x := fun e => by rw [e, hpos_v] at hxy; omega
      rw [hpos_ne y hyv] at hxy
      have hyS : y ∉ s.S := fun hy => by have := hlt_n y hy; omega
      have h1 := hrv y hyS
      have h2 := hrv x hv
      have h3 := hmax y hyS
      omega
    · rw [hpos_S x hx'] at hxy ⊢
      have hxt := hlt_n x hx'
      rw [hcnt _ hxt.le, hcnt _ hxt.le]
      refine h.rule x hx' y ?_
      by_cases hyv : y = v
      · rw [hyv, hpv]; omega
      · rwa [hpos_ne y hyv] at hxy

/-! ## Correctness with bounded error -/

section
variable {c : ℕ} {arr : V → List V} {ans : (q : Qr V) → PMF (Rs q)} {G : SimpleGraph V}

theorem marked_scan (hL : Lists G arr) (k : ℕ) (S : Finset V) (r : V → ℕ) (v : V) (f : Finset V) :
    (marked arr (Xv (fun x => (arr x).length) v) (scanP k S r v f)).card
      = (Mv G k S r v \ f).card := by
  refine Finset.card_bij (fun p _ => ((arr p.1)[p.2]?).getD v) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hX, w, hw, hP⟩ := Finset.mem_filter.1 hp
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hX
    simp only [scanP, decide_eq_true_eq] at hP
    simp only [hw, Option.getD_some]
    refine Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, hP.1, hP.2.1, hP.2.2.1⟩,
      hP.2.2.2⟩
    exact (hL.mem _ _).1 (List.mem_of_getElem? hw)
  · intro p hp q hq e
    obtain ⟨hX, w, hw, -⟩ := Finset.mem_filter.1 hp
    obtain ⟨hX', w', hw', -⟩ := Finset.mem_filter.1 hq
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hX
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hX'
    simp only [hw, hw', Option.getD_some] at e
    subst e
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hw
    obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 hw'
    have : i = j := (hL.nodup v).getElem_inj_iff.1 (h2.trans h4.symm)
    rw [this]
  · intro w hw
    obtain ⟨hM, hf⟩ := Finset.mem_sdiff.1 hw
    obtain ⟨-, hG, hS, hv, hr⟩ := Finset.mem_filter.1 hM
    obtain ⟨j, hj, hjw⟩ := List.getElem_of_mem ((hL.mem _ _).2 hG)
    have h1 : (arr v)[j]? = some w := by rw [List.getElem?_eq_getElem hj, hjw]
    refine ⟨(v, j), Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩, w, h1, ?_⟩,
      by simp [h1]⟩
    simp only [scanP, decide_eq_true_eq]
    exact ⟨hS, hv, hr, hf⟩

theorem found_mem (hL : Lists G arr) (O : Oracle c arr ans) {k ℓ : ℕ} {S : Finset V} {r : V → ℕ}
    {v : V} {f : Finset V} {a : Rs (.find (Xv (fun x => (arr x).length) v) (scanP k S r v f) ℓ : Qr V)}
    (ha : a ∈ (ans (.find (Xv (fun x => (arr x).length) v) (scanP k S r v f) ℓ)).support)
    {u w : V} {i : ℕ}
    (he : (show Option (V × ℕ × V) × ℕ from a).1 = some (u, i, w)) : w ∈ Mv G k S r v \ f := by
  obtain ⟨hX, hentry, hP⟩ := (O.find _ _ _).sound a ha u i w he
  obtain ⟨j, -, e⟩ := Finset.mem_image.1 hX
  cases e
  simp only [scanP, decide_eq_true_eq] at hP
  exact Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
    (hL.mem _ _).1 (List.mem_of_getElem? hentry), hP.1, hP.2.1, hP.2.2.1⟩, hP.2.2.2⟩

theorem inner_tri (O : Oracle c arr ans) (hL : Lists G arr) (k ℓ : ℕ) (S : Finset V) (r : V → ℕ) (v : V) :
    ∀ n f, f ⊆ Mv G k S r v → (Mv G k S r v \ f).card < n →
      Tri ans qc (inner k (fun x => (arr x).length) ℓ S r v n f) (fun f' _ => f' = Mv G k S r v)
        (n * (2⁻¹ : ℝ≥0∞) ^ ℓ) := by
  intro n
  induction n with
  | zero => intro f _ h; omega
  | succ n ih =>
    intro f hf hcard
    rw [inner]
    have hsum : ((n + 1 : ℕ) : ℝ≥0∞) * (2⁻¹) ^ ℓ = n * (2⁻¹) ^ ℓ + (2⁻¹) ^ ℓ := by
      push_cast; ring
    rw [hsum]
    set X := Xv (fun x => (arr x).length) v with hX
    set P := scanP k S r v f with hP
    refine Tri.query (fun a => (show Option (V × ℕ × V) × ℕ from a).1 = none →
      ¬ (marked arr X P).Nonempty) ?_ ?_
    · by_cases hm : (marked arr X P).Nonempty
      · refine le_trans (MeasureTheory.measure_mono ?_) ((O.find X P ℓ).miss hm)
        intro a ha
        simp only [Set.mem_setOf_eq, Classical.not_imp] at ha ⊢
        exact ha.1
      · have : {a : Rs (.find X P ℓ : Qr V) | ¬((show Option (V × ℕ × V) × ℕ from a).1 = none →
              ¬ (marked arr X P).Nonempty)} = ∅ := by
          ext a; simp [hm]
        rw [this]; simp
    intro a ha hgood
    have hfm : ∀ u i w, (show Option (V × ℕ × V) × ℕ from a).1 = some (u, i, w) →
        w ∈ Mv G k S r v \ f := fun u i w he => found_mem hL O ha he
    revert hgood hfm
    obtain ⟨res, t⟩ := a
    intro hgood hfm
    refine charge_tri fun _ => ?_
    cases res with
    | none =>
      refine Tri.pure ?_ _
      have h0 := hgood rfl
      rw [Finset.not_nonempty_iff_eq_empty, ← Finset.card_eq_zero, hP, hX, marked_scan hL,
        Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0
      exact hf.antisymm h0
    | some x =>
      obtain ⟨u, i, w⟩ := x
      have hw := hfm u i w rfl
      obtain ⟨hw1, hw2⟩ := Finset.mem_sdiff.1 hw
      have hcard' : (Mv G k S r v \ insert w f).card < n := by
        rw [Finset.sdiff_insert, Finset.card_erase_of_mem hw]
        have := Finset.card_pos.2 ⟨w, hw⟩
        omega
      exact ih (insert w f) (Finset.insert_subset hw1 hf) hcard'

/-- The result of a correct scan. -/
def ScanGood (G : SimpleGraph V) (k : ℕ) (s : ScanSt V) : Prop :=
  Function.Injective s.pos ∧
  (∀ x y, s.pos x < s.pos y → min k (cnt G s.pos (s.pos x) y) ≤ min k (cnt G s.pos (s.pos x) x)) ∧
  ∀ i a b, (s.Fs i).Adj a b ↔ i < k ∧ (scanF G s.pos i).Adj a b

theorem ScanInv.good {G : SimpleGraph V} {k : ℕ} {s : ScanSt V} (h : ScanInv G k s)
    (hS : Finset.univ \ s.S = ∅) : ScanGood G k s := by
  have hmem : ∀ x, x ∈ s.S := fun x =>
    Finset.sdiff_eq_empty_iff_subset.1 hS (Finset.mem_univ x)
  exact ⟨fun a b e => h.inj (hmem a) (hmem b) e, fun x y hxy => h.rule x (hmem x) y hxy, h.forest⟩

theorem scan_tri (O : Oracle c arr ans) (hL : Lists G arr) (k ℓ : ℕ) :
    ∀ n s, ScanInv G k s → (Finset.univ \ s.S).card ≤ n →
      Tri ans qc (scan k (fun x => (arr x).length) ℓ n s) (fun s' _ => ScanGood G k s')
        ((∑ v ∈ Finset.univ \ s.S, ((arr v).length + 1) : ℕ) * (2⁻¹ : ℝ≥0∞) ^ ℓ) := by
  intro n
  induction n with
  | zero =>
    intro s h hn
    exact Tri.pure (h.good (Finset.card_eq_zero.1 (by omega))) _
  | succ n ih =>
    intro s h hn
    rw [scan]
    split_ifs with hne
    swap
    · exact Tri.pure (h.good (Finset.not_nonempty_iff_eq_empty.1 hne)) _
    obtain ⟨hv, hmax⟩ := Classical.choose_spec ((Finset.univ \ s.S).exists_max_image s.r hne)
    simp only
    generalize Classical.choose ((Finset.univ \ s.S).exists_max_image s.r hne) = v at hv hmax ⊢
    have hvS : v ∉ s.S := (Finset.mem_sdiff.1 hv).2
    have hsd : Finset.univ \ (step s v (Mv G k s.S s.r v)).S = (Finset.univ \ s.S).erase v := by
      change Finset.univ \ insert v s.S = _
      rw [Finset.sdiff_insert]
    have hsum : ((∑ v ∈ Finset.univ \ s.S, ((arr v).length + 1) : ℕ) : ℝ≥0∞) * (2⁻¹) ^ ℓ
        = (((arr v).length + 1 : ℕ) : ℝ≥0∞) * (2⁻¹) ^ ℓ
          + ((∑ v ∈ (Finset.univ \ s.S).erase v, ((arr v).length + 1) : ℕ) : ℝ≥0∞) * (2⁻¹) ^ ℓ := by
      rw [← add_mul, ← Nat.cast_add, Finset.add_sum_erase _ (fun v => (arr v).length + 1) hv]
    rw [hsum]
    have hMlen : (Mv G k s.S s.r v \ ∅).card < (arr v).length + 1 := by
      rw [Finset.sdiff_empty, Nat.lt_succ_iff, ← List.toFinset_card_of_nodup (hL.nodup v)]
      refine Finset.card_le_card fun w hw => ?_
      exact List.mem_toFinset.2 ((hL.mem _ _).2 (Finset.mem_filter.1 hw).2.1)
    refine Tri.bind (inner_tri O hL k ℓ s.S s.r v _ ∅ (Finset.empty_subset _) hMlen) ?_
    intro f m hf
    subst hf
    have h' := h.step hvS (fun w hw => hmax w (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hw⟩))
    have := ih (step s v (Mv G k s.S s.r v)) h' (by
      rw [hsd, Finset.card_erase_of_mem hv]; omega)
    rw [hsd] at this
    exact this

/-! ## Expected cost -/

/-- `c ⌈√(deg v)⌉ ℓ`, the cut-off of one search in the list of `v`. -/
noncomputable def capv (c ℓ : ℕ) (dg : V → ℕ) (v : V) : ℝ := c * csqrt (dg v) * ℓ

/-- The queries of the searches still to come. -/
noncomputable def Phi (c ℓ : ℕ) (dg : V → ℕ) (T : Finset V) (K : ℕ) : ℝ :=
  (∑ v ∈ T, capv c ℓ dg v) + 2 * c * Real.sqrt ((∑ v ∈ T, dg v : ℕ) * K)

/-- The potential while `v` is scanned: `t` marked entries remain and the free capacity is `K`. -/
noncomputable def Psi (c ℓ : ℕ) (dg : V → ℕ) (v : V) (T : Finset V) (t K : ℕ) : ℝ :=
  capv c ℓ dg v + (Finset.range (t + 1)).sup' ⟨0, by simp⟩ fun j =>
    2 * c * Real.sqrt (dg v) * (Real.sqrt t - Real.sqrt (t - j : ℕ)) + Phi c ℓ dg T (K - j)

theorem capv_nonneg (c ℓ : ℕ) (dg : V → ℕ) (v : V) : 0 ≤ capv c ℓ dg v := by
  unfold capv; positivity

theorem Phi_nonneg (c ℓ : ℕ) (dg : V → ℕ) (T : Finset V) (K : ℕ) : 0 ≤ Phi c ℓ dg T K := by
  unfold Phi
  have := Finset.sum_nonneg (s := T) fun v _ => capv_nonneg c ℓ dg v
  positivity

theorem le_Psi (c ℓ : ℕ) (dg : V → ℕ) (v : V) (T : Finset V) (t K j : ℕ) (hj : j ≤ t) :
    capv c ℓ dg v + (2 * c * Real.sqrt (dg v) * (Real.sqrt t - Real.sqrt (t - j : ℕ))
      + Phi c ℓ dg T (K - j)) ≤ Psi c ℓ dg v T t K := by
  unfold Psi
  refine add_le_add le_rfl ?_
  exact Finset.le_sup' (fun j => 2 * c * Real.sqrt (dg v) * (Real.sqrt t - Real.sqrt (t - j : ℕ))
    + Phi c ℓ dg T (K - j)) (Finset.mem_range.2 (by omega))

theorem cap_Phi_le_Psi (c ℓ : ℕ) (dg : V → ℕ) (v : V) (T : Finset V) (t K : ℕ) :
    capv c ℓ dg v + Phi c ℓ dg T K ≤ Psi c ℓ dg v T t K := by
  have := le_Psi c ℓ dg v T t K 0 (Nat.zero_le _)
  simpa using this

theorem sqrt_step (t : ℕ) (ht : 1 ≤ t) :
    1 / Real.sqrt t ≤ 2 * (Real.sqrt t - Real.sqrt (t - 1 : ℕ)) := by
  have h1 : (0 : ℝ) < Real.sqrt t := Real.sqrt_pos.2 (by exact_mod_cast ht)
  rw [div_le_iff₀ h1]
  have h2 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) t)
  have h3 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (t - 1))
  have h4 : ((t - 1 : ℕ) : ℝ) = t - 1 := by rw [Nat.cast_sub ht]; simp
  nlinarith [sq_nonneg (Real.sqrt t - Real.sqrt (t - 1 : ℕ))]

/-- A successful search: the potential pays for it. -/
theorem Psi_step (c ℓ : ℕ) (dg : V → ℕ) (v : V) (T : Finset V) (t K : ℕ) (ht : 1 ≤ t) :
    Psi c ℓ dg v T (t - 1) (K - 1) + c * Real.sqrt (dg v / t) ≤ Psi c ℓ dg v T t K := by
  have hstep : c * Real.sqrt (dg v / t)
      ≤ 2 * c * Real.sqrt (dg v) * (Real.sqrt t - Real.sqrt (t - 1 : ℕ)) := by
    rw [Real.sqrt_div (Nat.cast_nonneg _), div_eq_mul_one_div]
    have := mul_le_mul_of_nonneg_left (sqrt_step t ht)
      (show (0 : ℝ) ≤ c * Real.sqrt (dg v) by positivity)
    linarith
  rw [← le_sub_iff_add_le]
  conv_lhs => unfold Psi
  rw [← le_sub_iff_add_le']
  refine Finset.sup'_le _ _ fun j hj => ?_
  have hj' : j + 1 ≤ t := by have := Finset.mem_range.1 hj; omega
  have h := le_Psi c ℓ dg v T t K (j + 1) hj'
  rw [show t - (j + 1) = t - 1 - j by omega, show K - (j + 1) = K - 1 - j by omega] at h
  linarith

theorem inner_cost (O : Oracle c arr ans) (hL : Lists G arr) (k ℓ : ℕ) (hℓ : 1 ≤ ℓ) (S : Finset V)
    (r : V → ℕ) (v : V) (T : Finset V) (K0 : ℕ) :
    ∀ n f, f ⊆ Mv G k S r v →
      Ex ans qc (inner k (fun x => (arr x).length) ℓ S r v n f)
          (fun f' m => (m : ℝ≥0∞) + ENNReal.ofReal (Phi c ℓ (fun x => (arr x).length) T (K0 - f'.card)))
        ≤ ENNReal.ofReal (Psi c ℓ (fun x => (arr x).length) v T (Mv G k S r v \ f).card (K0 - f.card)) := by
  set dg := fun x => (arr x).length with hdg
  have hbase : ∀ f, Ex ans qc (Prog.pure f : Prog (Qr V) Rs (Finset V))
      (fun f' m => (m : ℝ≥0∞) + ENNReal.ofReal (Phi c ℓ dg T (K0 - f'.card)))
      ≤ ENNReal.ofReal (Psi c ℓ dg v T (Mv G k S r v \ f).card (K0 - f.card)) := by
    intro f
    rw [Ex_pure, Nat.cast_zero, zero_add]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (cap_Phi_le_Psi _ _ _ _ _ _ _))
    have := capv_nonneg c ℓ dg v
    linarith
  intro n
  induction n with
  | zero => intro f _; exact hbase f
  | succ n ih =>
    intro f hf
    rw [inner, Ex_query]
    set X := Xv dg v with hX
    set P := scanP k S r v f with hP
    set t := (Mv G k S r v \ f).card with ht
    set K := K0 - f.card with hK
    set rest : Option (V × ℕ × V) → Prog (Qr V) Rs (Finset V) := fun res =>
      match res with
      | some (_, _, w) => inner k dg ℓ S r v n (insert w f)
      | none => Prog.pure f with hrest
    set g : Finset V → ℕ → ℝ≥0∞ := fun f' m =>
      (m : ℝ≥0∞) + ENNReal.ofReal (Phi c ℓ dg T (K0 - f'.card)) with hg
    have hF := O.find X P ℓ
    have hterm : ∀ a : Option (V × ℕ × V) × ℕ,
        Ex ans qc (Prog.query (.charge a.2) fun _ => rest a.1) (fun x m => g x (m + 0))
          = (a.2 : ℝ≥0∞) + Ex ans qc (rest a.1) g := by
      intro a
      rw [Ex_query]
      have h1 : Ex ans qc (rest a.1) (fun x m => g x (m + qc (.charge a.2 : Qr V) + 0))
          = (a.2 : ℝ≥0∞) + Ex ans qc (rest a.1) g := by
        rw [add_comm, ← Ex_add_const]
        congr 1; funext x m
        change ((m + a.2 + 0 : ℕ) : ℝ≥0∞) + _ = ((m : ℝ≥0∞) + _) + _
        push_cast; ring
      change ∑' u, ans (.charge a.2) u * Ex ans qc (rest a.1) (fun x m => g x (m + qc (.charge a.2 : Qr V) + 0)) = _
      rw [h1, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    change ∑' a : Option (V × ℕ × V) × ℕ, ans (.find X P ℓ) a
        * Ex ans qc (Prog.query (.charge a.2) fun _ => rest a.1) (fun x m => g x (m + 0)) ≤ _
    simp only [hterm]
    have hXcard : X.card = dg v := by
      rw [hX, Xv, Finset.card_image_of_injective _ (Prod.mk_right_injective v), Finset.card_range]
    have hmcard : (marked arr X P).card = t := marked_scan hL k S r v f
    have hcap : ∀ a ∈ (ans (.find X P ℓ)).support,
        ((show Option (V × ℕ × V) × ℕ from a).2 : ℝ) ≤ capv c ℓ dg v := by
      intro a ha
      have := hF.cap a ha
      rw [hXcard] at this
      unfold capv; exact_mod_cast this
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · refine tsum_le_of_supp _ _ _ fun a ha => ?_
      have hnone : (show Option (V × ℕ × V) × ℕ from a).1 = none := by
        rcases h : (show Option (V × ℕ × V) × ℕ from a).1 with _ | ⟨u, i, w⟩
        · rfl
        · have := Finset.card_pos.2 ⟨w, found_mem hL O ha h⟩
          omega
      have h2 := hcap a ha
      revert hnone h2
      obtain ⟨res, q⟩ := a
      intro hnone h2
      simp only at hnone h2 ⊢
      subst hnone
      change (q : ℝ≥0∞) + Ex ans qc (Prog.pure f) g ≤ _
      rw [Ex_pure]
      change (q : ℝ≥0∞) + (((0 : ℕ) : ℝ≥0∞) + ENNReal.ofReal (Phi c ℓ dg T K)) ≤ _
      rw [Nat.cast_zero, zero_add, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_add (Nat.cast_nonneg _) (Phi_nonneg _ _ _ _ _)]
      exact ENNReal.ofReal_le_ofReal (le_trans (add_le_add h2 le_rfl) (cap_Phi_le_Psi _ _ _ _ _ _ _))
    · have hne : (marked arr X P).Nonempty := Finset.card_pos.1 (by omega)
      set e := (c : ℝ) * Real.sqrt (dg v / t) with he
      have hecap : e ≤ capv c ℓ dg v := by
        have h1 : Real.sqrt (dg v / t) ≤ Real.sqrt (dg v) :=
          Real.sqrt_le_sqrt (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hpos))
        have h2 : Real.sqrt (dg v) ≤ csqrt (dg v) := Nat.le_ceil _
        have h3 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
        unfold capv
        calc e ≤ c * csqrt (dg v) := mul_le_mul_of_nonneg_left (h1.trans h2) (Nat.cast_nonneg _)
          _ ≤ c * csqrt (dg v) * ℓ := le_mul_of_one_le_right (by positivity) h3
      have hePsi : e ≤ Psi c ℓ dg v T t K := by
        refine le_trans hecap (le_trans ?_ (cap_Phi_le_Psi _ _ _ _ _ _ _))
        have := Phi_nonneg c ℓ dg T K; linarith
      have he0 : 0 ≤ e := by positivity
      have hrestb : ∀ a ∈ (ans (.find X P ℓ)).support,
          Ex ans qc (rest (show Option (V × ℕ × V) × ℕ from a).1) g
            ≤ ENNReal.ofReal (Psi c ℓ dg v T t K - e) := by
        intro a ha
        rcases h : (show Option (V × ℕ × V) × ℕ from a).1 with _ | ⟨u, i, w⟩
        · change Ex ans qc (Prog.pure f) g ≤ _
          rw [Ex_pure]
          change ((0 : ℕ) : ℝ≥0∞) + ENNReal.ofReal (Phi c ℓ dg T K) ≤ _
          rw [Nat.cast_zero, zero_add]
          refine ENNReal.ofReal_le_ofReal ?_
          have := cap_Phi_le_Psi c ℓ dg v T t K
          linarith
        · have hw := found_mem hL O ha h
          obtain ⟨hw1, hw2⟩ := Finset.mem_sdiff.1 hw
          change Ex ans qc (inner k dg ℓ S r v n (insert w f)) g ≤ _
          refine le_trans (ih (insert w f) (Finset.insert_subset hw1 hf)) (ENNReal.ofReal_le_ofReal ?_)
          have h1 : (Mv G k S r v \ insert w f).card = t - 1 := by
            rw [Finset.sdiff_insert, Finset.card_erase_of_mem hw]
          have h2 : K0 - (insert w f).card = K - 1 := by
            rw [Finset.card_insert_of_notMem hw2]; omega
          rw [h1, h2]
          have := Psi_step c ℓ dg v T t K hpos
          linarith
      calc ∑' a : Option (V × ℕ × V) × ℕ, ans (.find X P ℓ) a * ((a.2 : ℝ≥0∞) + Ex ans qc (rest a.1) g)
          = (∑' a : Option (V × ℕ × V) × ℕ, ans (.find X P ℓ) a * (a.2 : ℝ≥0∞))
            + ∑' a : Option (V × ℕ × V) × ℕ, ans (.find X P ℓ) a * Ex ans qc (rest a.1) g := by
            rw [← ENNReal.tsum_add]; exact tsum_congr fun a => mul_add _ _ _
        _ ≤ ENNReal.ofReal e + ENNReal.ofReal (Psi c ℓ dg v T t K - e) := by
            refine add_le_add ?_ (tsum_le_of_supp _ _ _ hrestb)
            have := hF.mean hne
            rwa [hXcard, hmcard] at this
        _ = ENNReal.ofReal (Psi c ℓ dg v T t K) := by
            rw [← ENNReal.ofReal_add he0 (by linarith)]; congr 1; ring

/-- The free capacity of the counters. -/
def Kr (k : ℕ) (r : V → ℕ) : ℕ := ∑ w, (k - r w)

theorem Phi_mono (c ℓ : ℕ) (dg : V → ℕ) (T : Finset V) {K K' : ℕ} (h : K ≤ K') :
    Phi c ℓ dg T K ≤ Phi c ℓ dg T K' := by
  unfold Phi
  have : (K : ℝ) ≤ K' := by exact_mod_cast h
  gcongr

theorem two_cs (a b x y z : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x ^ 2 + y ^ 2 ≤ z) :
    Real.sqrt a * x + Real.sqrt b * y ≤ Real.sqrt ((a + b) * z) := by
  apply Real.le_sqrt_of_sq_le
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  have h3 : (Real.sqrt a * x + Real.sqrt b * y) ^ 2 ≤ (a + b) * (x ^ 2 + y ^ 2) := by
    nlinarith [sq_nonneg (Real.sqrt a * y - Real.sqrt b * x)]
  exact le_trans h3 (mul_le_mul_of_nonneg_left h (by positivity))

theorem Psi_start (c ℓ : ℕ) (dg : V → ℕ) (v : V) (T : Finset V) (hv : v ∈ T) (t K : ℕ) (htK : t ≤ K) :
    Psi c ℓ dg v (T.erase v) t K ≤ Phi c ℓ dg T K := by
  unfold Psi
  have hsum := Finset.add_sum_erase T (capv c ℓ dg) hv
  have hsumd := Finset.add_sum_erase T dg hv
  rw [← le_sub_iff_add_le']
  refine Finset.sup'_le _ _ fun j hj => ?_
  have hj' : j ≤ t := by have := Finset.mem_range.1 hj; omega
  unfold Phi
  rw [← hsum, ← hsumd]
  have h1 : (Real.sqrt t - Real.sqrt (t - j : ℕ)) ^ 2 + Real.sqrt (K - j : ℕ) ^ 2 ≤ K := by
    have hsq : Real.sqrt (t - j : ℕ) ≤ Real.sqrt t :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le t j)
    have e1 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) t)
    have e2 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (t - j))
    rw [Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_sub (le_trans hj' htK)]
    have e3 : ((t - j : ℕ) : ℝ) = t - j := by rw [Nat.cast_sub hj']
    nlinarith [mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg (t - j : ℕ))]
  have h2 := two_cs (dg v) (∑ x ∈ T.erase v, dg x : ℕ) (Real.sqrt t - Real.sqrt (t - j : ℕ))
    (Real.sqrt (K - j : ℕ)) K (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (sub_nonneg.2 (Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le t j))) (Real.sqrt_nonneg _)
    (Nat.cast_nonneg _) h1
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 * c by positivity)
  push_cast at h3 ⊢
  linarith

/-- **Expected cost of the scan**, on every input and whatever the searches return. -/
theorem scan_cost (O : Oracle c arr ans) (hL : Lists G arr) (k ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∀ n s, (∀ w, s.r w ≤ k) →
      Ex ans qc (scan k (fun x => (arr x).length) ℓ n s) (fun _ m => (m : ℝ≥0∞))
        ≤ ENNReal.ofReal (Phi c ℓ (fun x => (arr x).length) (Finset.univ \ s.S) (Kr k s.r)) := by
  set dg := fun x => (arr x).length with hdg
  intro n
  induction n with
  | zero => intro s _; simp [scan]
  | succ n ih =>
    intro s hr
    rw [scan]
    split_ifs with hne
    swap
    · simp
    obtain ⟨hv, -⟩ := Classical.choose_spec ((Finset.univ \ s.S).exists_max_image s.r hne)
    simp only
    generalize Classical.choose ((Finset.univ \ s.S).exists_max_image s.r hne) = v at hv ⊢
    rw [Ex_bind]
    set T := Finset.univ \ s.S with hT
    have hMK : (Mv G k s.S s.r v).card ≤ Kr k s.r := by
      unfold Kr
      rw [Finset.card_eq_sum_ones]
      refine le_trans (Finset.sum_le_sum (g := fun w => k - s.r w) fun w hw => ?_)
        (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
      have := (Finset.mem_filter.1 hw).2.2.2.2
      omega
    have hstep : ∀ f ⊆ Mv G k s.S s.r v,
        Ex ans qc (scan k dg ℓ n (step s v f)) (fun _ m => (m : ℝ≥0∞))
          ≤ ENNReal.ofReal (Phi c ℓ dg (T.erase v) (Kr k s.r - f.card)) := by
      intro f hf
      have hlt : ∀ w ∈ f, s.r w < k := fun w hw => (Finset.mem_filter.1 (hf hw)).2.2.2.2
      have hr' : ∀ w, (step s v f).r w ≤ k := by
        intro w
        change (if w ∈ f then s.r w + 1 else s.r w) ≤ k
        split_ifs with h
        · exact hlt w h
        · exact hr w
      have hK : Kr k (step s v f).r + f.card = Kr k s.r := by
        have h1 : f.card = ∑ w : V, if w ∈ f then 1 else 0 := by simp
        unfold Kr
        rw [h1, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        change (k - if w ∈ f then s.r w + 1 else s.r w) + (if w ∈ f then 1 else 0) = k - s.r w
        split_ifs with h
        · have := hlt w h; omega
        · omega
      have hsd : Finset.univ \ (step s v f).S = T.erase v := by
        change Finset.univ \ insert v s.S = _
        rw [Finset.sdiff_insert]
      have := ih (step s v f) hr'
      rwa [hsd, show Kr k (step s v f).r = Kr k s.r - f.card by omega] at this
    have hsupp : ∀ (m : ℕ) (f : Finset V), f ⊆ Mv G k s.S s.r v →
        ∀ x ∈ (eval ans qc (inner k dg ℓ s.S s.r v m f)).support, x.1 ⊆ Mv G k s.S s.r v := by
      intro m
      induction m with
      | zero =>
        intro f hf x hx
        rw [inner, eval, PMF.support_pure, Set.mem_singleton_iff] at hx
        rw [hx]; exact hf
      | succ m ihm =>
        intro f hf x hx
        rw [inner, eval, PMF.mem_support_bind_iff] at hx
        obtain ⟨a, ha, hx⟩ := hx
        rw [PMF.support_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        have hfm : ∀ u i w, (show Option (V × ℕ × V) × ℕ from a).1 = some (u, i, w) →
            w ∈ Mv G k s.S s.r v \ f := fun u i w he => found_mem hL O ha he
        revert hfm hy
        obtain ⟨res, q⟩ := a
        intro hy hfm
        rw [eval, PMF.mem_support_bind_iff] at hy
        obtain ⟨u, -, hy⟩ := hy
        rw [PMF.support_map] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        cases res with
        | none =>
          change z ∈ (eval ans qc (Prog.pure f : Prog (Qr V) Rs (Finset V))).support at hz
          rw [eval, PMF.support_pure, Set.mem_singleton_iff] at hz
          rw [hz]; exact hf
        | some y =>
          obtain ⟨a, i, w⟩ := y
          have hw := (Finset.mem_sdiff.1 (hfm a i w rfl)).1
          exact ihm (insert w f) (Finset.insert_subset hw hf) z hz
    refine le_trans (Ex_mono_on ans qc _ (g' := fun f m =>
      (m : ℝ≥0∞) + ENNReal.ofReal (Phi c ℓ dg (T.erase v) (Kr k s.r - f.card))) fun x hx => ?_) ?_
    · have hf := hsupp _ _ (Finset.empty_subset _) x hx
      have e : (fun (_ : ScanSt V) (m : ℕ) => ((m + x.2 : ℕ) : ℝ≥0∞))
          = fun (_ : ScanSt V) (m : ℕ) => (m : ℝ≥0∞) + (x.2 : ℝ≥0∞) := by
        funext a m; push_cast; ring
      rw [e, Ex_add_const, add_comm]
      exact add_le_add le_rfl (hstep x.1 hf)
    · refine le_trans (inner_cost O hL k ℓ hℓ s.S s.r v (T.erase v) (Kr k s.r) _ ∅
        (Finset.empty_subset _)) (ENNReal.ofReal_le_ofReal ?_)
      rw [Finset.sdiff_empty, Finset.card_empty, Nat.sub_zero]
      exact Psi_start c ℓ dg v T hv _ _ hMK

/-- `2c(ℓ √(n Σ deg) + √(k n Σ deg))`, the expected number of queries of the scan. -/
noncomputable def scanE (c ℓ k : ℕ) (dg : V → ℕ) : ℝ :=
  2 * c * (ℓ * Real.sqrt (Fintype.card V * (∑ v, dg v : ℕ))
    + Real.sqrt ((∑ v, dg v : ℕ) * (k * Fintype.card V : ℕ)))

theorem scanE_nonneg (c ℓ k : ℕ) (dg : V → ℕ) : 0 ≤ scanE c ℓ k dg := by
  unfold scanE; positivity

theorem Phi_start_le (c ℓ k : ℕ) (dg : V → ℕ) :
    Phi c ℓ dg Finset.univ (Kr k (fun _ : V => 0)) ≤ scanE c ℓ k dg := by
  have hK : Kr k (fun _ : V => 0) = k * Fintype.card V := by
    simp [Kr, mul_comm]
  unfold Phi scanE
  rw [hK, mul_add]
  refine add_le_add ?_ (le_of_eq (by push_cast; ring))
  have h1 : ∑ v, capv c ℓ dg v ≤ 2 * c * ℓ * ∑ v, Real.sqrt (dg v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    unfold capv
    have := mul_le_mul_of_nonneg_left (csqrt_le (dg v)) (show (0 : ℝ) ≤ c * ℓ by positivity)
    linarith
  have h2 : ∑ v, Real.sqrt (dg v) ≤ Real.sqrt (Fintype.card V * (∑ v, dg v : ℕ)) := by
    have := sum_sqrt_le (Finset.univ : Finset V) (fun _ => 0) (fun v => (dg v : ℝ))
      (fun _ => le_rfl) (fun _ => Nat.cast_nonneg _)
    simpa using this
  have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 * c * ℓ by positivity)
  linarith

/-- The scan from the start: correct up to `n² 2^(-ℓ)`, with expected cost `scanE`. -/
theorem scan_run_spec (O : Oracle c arr ans) (hL : Lists G arr) (k ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    Tri ans qc (scan k (fun x => (arr x).length) ℓ (Fintype.card V) (scan0 V))
        (fun s _ => ScanGood G k s)
        ((Fintype.card V * Fintype.card V : ℕ) * (2⁻¹ : ℝ≥0∞) ^ ℓ) ∧
      Ex ans qc (scan k (fun x => (arr x).length) ℓ (Fintype.card V) (scan0 V))
          (fun _ m => (m : ℝ≥0∞))
        ≤ ENNReal.ofReal (scanE c ℓ k (fun x => (arr x).length)) := by
  have hS : Finset.univ \ (scan0 V).S = Finset.univ := by simp [scan0]
  constructor
  · refine (scan_tri O hL k ℓ _ _ (scanInv_start G k) (by simp [hS])).mono (fun _ _ h => h)
      (mul_le_mul' ?_ le_rfl)
    rw [hS]
    refine Nat.cast_le.2 (le_trans (Finset.sum_le_card_nsmul _ _ (Fintype.card V) fun v _ => ?_)
      (by simp))
    have : (arr v).toFinset ⊆ Finset.univ.erase v := fun w hw => by
      refine Finset.mem_erase.2 ⟨fun e => ?_, Finset.mem_univ _⟩
      exact G.ne_of_adj ((hL.mem _ _).1 (List.mem_toFinset.1 hw)) e.symm
    have h1 := Finset.card_le_card this
    rw [List.toFinset_card_of_nodup (hL.nodup v), Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ] at h1
    have := Fintype.card_pos_iff.2 ⟨v⟩
    omega
  · refine le_trans (scan_cost O hL k ℓ hℓ _ _ (fun _ => by simp [scan0])) ?_
    rw [hS]
    exact ENNReal.ofReal_le_ofReal (Phi_start_le c ℓ k _)

end

end SmallCut
