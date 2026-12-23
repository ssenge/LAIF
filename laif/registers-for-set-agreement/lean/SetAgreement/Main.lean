import SetAgreement.Model

namespace SetAgreement

universe u v w

/-- Lemma U: if three processes output at most one value in every continuation in which only they move,
then the value is the same for all these continuations. -/
def LemmaU {n : ℕ} {I : Type u} {V : Type v} (P : Protocol.{u, v, w} n I V) : Prop :=
  ∀ (x : Fin n → I) (s₀ : List (Fin n)) (p q t : Fin n), p ≠ q → p ≠ t → q ≠ t →
    (∀ s : List (Fin n), (∀ r ∈ s, r = p ∨ r = q ∨ r = t) → ∀ a b y z,
      (a = p ∨ a = q ∨ a = t) → (b = p ∨ b = q ∨ b = t) →
      (run (run (start P x) s₀) s).loc a = .done y → (run (run (start P x) s₀) s).loc b = .done z → y = z) →
    ∃ v, ∀ s : List (Fin n), (∀ r ∈ s, r = p ∨ r = q ∨ r = t) → ∀ a y,
      (a = p ∨ a = q ∨ a = t) → (run (run (start P x) s₀) s).loc a = .done y → y = v

namespace Construction

variable {n : ℕ} {I : Type u} {V : Type v} {P : Protocol.{u, v, w} n I V}
    {x : Fin n → I} {C D : Cfg P} {i j : Fin 2} {p q t : Fin n}
    {B T : Finset (Fin n)}

def Ready (C : Cfg P) (p : Fin n) (i : Fin 2) : Prop :=
  ∃ a s, C.loc p = .put i a s

def Same (C D : Cfg P) (B : Finset (Fin n)) : Prop :=
  ∀ p ∈ B, C.loc p = D.loc p

def Inside (s : List (Fin n)) (B : Finset (Fin n)) : Prop :=
  ∀ p ∈ s, p ∈ B

theorem runSame (hm : C.mem = D.mem) (hl : Same C D B) (s : List (Fin n))
    (hs : Inside s B) :
    (run C s).mem = (run D s).mem ∧ Same (run C s) (run D s) B := by
  have h := run_congr (A := (B : Set (Fin n))) hm
    (fun r hr => hl r (Finset.mem_coe.mp hr)) s
    (fun r hr => Finset.mem_coe.mpr (hs r hr))
  exact ⟨h.1, fun r hr => h.2 r (Finset.mem_coe.mpr hr)⟩

/-- Any subset of the local situations can be reproduced with its own inputs
fixed and component j empty. -/
structure Clean (x : Fin n → I) (j : Fin 2) (C : Cfg P) : Prop where
  reach : ∃ s, run (start P x) s = C
  empty : C.mem j = none
  replay : ∀ (A : Finset (Fin n)) (x' : Fin n → I), (∀ r ∈ A, x' r = x r) →
    ∃ s, (run (start P x') s).mem j = none ∧ Same C (run (start P x') s) A

/-- A schedule confined to B produces the inputs of at least m members of B. -/
def Win (x : Fin n → I) (C : Cfg P) (B : Finset (Fin n)) (m : ℕ) : Prop :=
  ∃ s, Inside s B ∧ ∃ A : Finset (Fin n), A ⊆ B ∧ m ≤ A.card ∧
    ∀ a ∈ A, ∃ r, (run C s).loc r = .done (x a)

def Goal (x : Fin n → I) (C : Cfg P) (B : Finset (Fin n)) : Prop :=
  Win x C B ((2 * B.card + 1) / 3)

theorem prepend {s : List (Fin n)} (hs : Inside s B) (h : Goal x (run C s) B) :
    Goal x C B := by
  obtain ⟨l, hl, A, ha, hc, ho⟩ := h
  refine ⟨s ++ l, ?_, A, ha, hc, ?_⟩
  · intro r hr
    exact (List.mem_append.mp hr).elim (hs r) (hl r)
  · rw [run_append]
    exact ho

theorem joinWin {m : ℕ} (ht : T ⊆ B)
    (hcount : (2 * B.card + 1) / 3 ≤ (2 * (B \ T).card + 1) / 3 + m)
    (h : Goal x C (B \ T)) (last : ∀ D, Same C D T → Win x D T m) :
    Goal x C B := by
  obtain ⟨s, hs, A, ha, ca, oa⟩ := h
  have he : Same C (run C s) T := by
    intro r hr
    exact (run_loc_of_notMem C s (fun h => (Finset.mem_sdiff.mp (hs r h)).2 hr)).symm
  obtain ⟨l, hl, E, he', ce, oe⟩ := last _ he
  have hd : Disjoint A E := Finset.disjoint_left.mpr fun r hr hr' =>
    (Finset.mem_sdiff.mp (ha hr)).2 (he' hr')
  refine ⟨s ++ l, ?_, A ∪ E, Finset.union_subset (ha.trans Finset.sdiff_subset) (he'.trans ht),
    ?_, ?_⟩
  · intro r hr
    exact (List.mem_append.mp hr).elim (fun h => (Finset.mem_sdiff.mp (hs r h)).1)
      (fun h => ht (hl r h))
  · rw [Finset.card_union_of_disjoint hd]
    omega
  · rw [run_append]
    intro a hmem
    rcases Finset.mem_union.mp hmem with hmem | hmem
    · obtain ⟨r, hr⟩ := oa a hmem
      exact ⟨r, run_done _ _ hr⟩
    · exact oe a hmem

theorem takeDone (hp : p ∈ B) (hd : C.loc p = .done (x p))
    (h : Goal x C (B \ {p})) : Goal x C B := by
  have ht : ({p} : Finset (Fin n)) ⊆ B := Finset.singleton_subset_iff.mpr hp
  refine joinWin (m := 1) ht ?_ h ?_
  · rw [Finset.card_sdiff_of_subset ht, Finset.card_singleton]
    omega
  · intro D e
    refine ⟨[], by simp [Inside], {p}, by simp, by simp, ?_⟩
    intro a ha
    rw [Finset.mem_singleton.mp ha]
    exact ⟨p, (e p (by simp)).symm.trans hd⟩

theorem emptyGoal (hb : B.card = 0) : Goal x C B := by
  exact ⟨[], by simp [Inside], ∅, Finset.empty_subset _, by simp [hb], by simp⟩

def scanned (P : Protocol.{u, v, w} n I V) (x : Fin n → I) : Cfg P :=
  ⟨fun _ => none, fun r => (step (start P x) r).loc r⟩

theorem firstReach (P : Protocol.{u, v, w} n I V) (x : Fin n → I) :
    ∃ s, run (start P x) s = scanned P x := by
  have aux (A : Finset (Fin n)) :
      ∃ s, (run (start P x) s).mem = (start P x).mem ∧
        ∀ r, (run (start P x) s).loc r =
          if r ∈ A then (scanned P x).loc r else (start P x).loc r := by
    induction A using Finset.induction_on with
    | empty => exact ⟨[], rfl, by simp⟩
    | @insert a A ha ih =>
      obtain ⟨s, hm, hl⟩ := ih
      have ea := hl a
      rw [if_neg ha] at ea
      refine ⟨s ++ [a], ?_, ?_⟩
      · rw [run_append, run_cons, run_nil, step_mem, ea, hm]
        simp only [start, act]
        split <;> rfl
      · intro r
        rw [run_append, run_cons, run_nil]
        by_cases h : r = a
        · subst r
          rw [if_pos (Finset.mem_insert_self _ _), step_loc_self, ea, hm]
          exact (step_loc_self (start P x) a).symm
        · rw [step_loc_ne _ h, hl]
          simp [h]
  obtain ⟨s, hm, hl⟩ := aux Finset.univ
  refine ⟨s, Cfg.ext' ?_ ?_⟩
  · exact hm
  · intro r
    simpa using hl r

theorem firstClean : Clean x j (scanned P x) := by
  refine ⟨firstReach P x, rfl, ?_⟩
  intro A x' hx
  obtain ⟨s, hs⟩ := firstReach P x'
  refine ⟨s, ?_⟩
  rw [hs]
  refine ⟨rfl, ?_⟩
  intro r hr
  simp only [scanned, step_loc_self, start, hx r hr]

theorem firstCases (P : Protocol.{u, v, w} n I V) (x : Fin n → I) (p : Fin n) :
    (∃ y, (scanned P x).loc p = .done y) ∨ ∃ i, Ready (scanned P x) p i := by
  simp only [Ready, scanned, step_loc_self, start, act]
  cases P.scan p (P.initial p (x p)) (fun _ => none) with
  | inl y => exact Or.inl ⟨y, rfl⟩
  | inr v =>
    obtain ⟨i, a, s⟩ := v
    exact Or.inr ⟨i, a, s, rfl⟩

theorem cleanSolo (hOF : ObstructionFree P) (hc : Clean x j C) (p : Fin n) :
    ∃ y, Solo C p y := by
  obtain ⟨s, rfl⟩ := hc.reach
  exact hOF x s p

theorem ownDone (hV : Valid P) (hc : Clean x j C) {y : I}
    (hy : C.loc p = .done y) : C.loc p = .done (x p) := by
  obtain ⟨s, _, hl⟩ := hc.replay {p} (fun _ => x p) (by simp)
  obtain ⟨r, hr⟩ := hV (fun _ => x p) s p y ((hl p (by simp)).symm.trans hy)
  exact hy.trans (congrArg Cell.done hr.symm)

theorem onlySelf {m : ℕ} {r : Fin n} (hr : r ≠ p) :
    (run C (List.replicate m p)).loc r = C.loc r :=
  run_loc_of_notMem _ _ fun h => hr (List.eq_of_mem_replicate h)

theorem replaySolo (hc : Clean x j C) (hij : i ≠ j) (hp : Ready C p i)
    {A : Finset (Fin n)} (ha : p ∈ A) {x' : Fin n → I} (hx : ∀ r ∈ A, x' r = x r)
    (m : ℕ) :
    ∃ s, (run (start P x') s).mem = (run C (List.replicate (m+1) p)).mem ∧
      Same (run C (List.replicate (m+1) p)) (run (start P x') s) A := by
  obtain ⟨l, hm, hl⟩ := hc.replay A x' hx
  obtain ⟨a, u, hu⟩ := hp
  have hm' : (step C p).mem = (step (run (start P x') l) p).mem := by
    rw [step_mem, step_mem, ← hl p ha, hu]
    funext k
    by_cases h : k = i
    · subst k
      simp [act]
    · have hk : k = j := by omega
      subst k
      simp [act, Function.update_of_ne h, hm, hc.empty]
  have hl' : Same (step C p) (step (run (start P x') l) p) A := by
    intro r hr
    by_cases e : r = p
    · subst r
      rw [step_loc_self, step_loc_self, ← hl p ha, hu]
      rfl
    · rw [step_loc_ne _ e, step_loc_ne _ e, hl r hr]
  refine ⟨l ++ List.replicate (m+1) p, ?_⟩
  rw [run_append, List.replicate_succ, run_cons, run_cons]
  have h := runSame hm' hl' (List.replicate m p) (by
    intro r hr
    rw [List.eq_of_mem_replicate hr]
    exact ha)
  exact ⟨h.1.symm, h.2⟩

theorem soloOwn (hOF : ObstructionFree P) (hV : Valid P) (hc : Clean x j C)
    (hij : i ≠ j) (hp : Ready C p i) : Solo C p (x p) := by
  obtain ⟨y, m, hy⟩ := cleanSolo hOF hc p
  have hd := run_done _ [p] hy
  rw [← run_append, ← List.replicate_one, ← List.replicate_add] at hd
  obtain ⟨s, _, hl⟩ := replaySolo hc hij hp (A := {p}) (by simp)
    (x' := fun _ => x p) (by simp) m
  obtain ⟨r, hr⟩ := hV (fun _ => x p) s p y ((hl p (by simp)).symm.trans hd)
  exact ⟨m, by rw [show x p = y from hr, hy]⟩

theorem stopSolo {m : ℕ} {y : I} (hj : C.mem j = none)
    (hy : (run C (List.replicate m p)).loc p = .done y) :
    ∃ l, (run C (List.replicate l p)).mem j = none ∧
      ((run C (List.replicate l p)).loc p = .done y ∨
        Ready (run C (List.replicate l p)) p j) := by
  induction m generalizing C with
  | zero => exact ⟨0, hj, Or.inl hy⟩
  | succ m ih =>
    by_cases h : Ready C p j
    · exact ⟨0, hj, Or.inr h⟩
    have hm : (step C p).mem j = none := by
      rw [step_mem]
      cases he : C.loc p with
      | read u =>
        simp only [act]
        split <;> exact hj
      | done y => exact hj
      | put k a u =>
        have hk : j ≠ k := by
          intro e
          subst k
          exact h ⟨a, u, he⟩
        simp [act, Function.update_of_ne hk, hj]
    rw [List.replicate_succ, run_cons] at hy
    obtain ⟨l, hl⟩ := ih hm hy
    exact ⟨l+1, by rw [List.replicate_succ, run_cons]; exact hl⟩

structure Move (C D : Cfg P) (p : Fin n) : Prop where
  schedule : ∃ m, run C (List.replicate m p) = D

theorem Move.other (h : Move C D p) {r : Fin n} (hr : r ≠ p) : D.loc r = C.loc r := by
  obtain ⟨m, rfl⟩ := h.schedule
  exact onlySelf hr

theorem Move.ready (h : Move C D p) {r : Fin n} (hr : r ≠ p) (hri : Ready C r i) :
    Ready D r i := by
  unfold Ready
  rw [h.other hr]
  exact hri

theorem Move.back (h : Move C D p) (hp : p ∈ B) (hg : Goal x D B) : Goal x C B := by
  obtain ⟨m, rfl⟩ := h.schedule
  refine prepend ?_ hg
  intro r hr
  rw [List.eq_of_mem_replicate hr]
  exact hp

theorem advance (hOF : ObstructionFree P) (hV : Valid P) (hc : Clean x j C)
    (hij : i ≠ j) (hp : Ready C p i) :
    ∃ D, Move C D p ∧ Clean x j D ∧ (D.loc p = .done (x p) ∨ Ready D p j) := by
  obtain ⟨m, hm⟩ := soloOwn hOF hV hc hij hp
  obtain ⟨l, hl, hout⟩ := stopSolo hc.empty hm
  refine ⟨_, ⟨⟨l, rfl⟩⟩, ⟨?_, hl, ?_⟩, hout⟩
  · obtain ⟨s, hs⟩ := hc.reach
    exact ⟨s ++ List.replicate l p, by rw [run_append, hs]⟩
  · intro A x' hx
    by_cases ha : p ∈ A
    · cases l with
      | zero => exact hc.replay A x' hx
      | succ l =>
        obtain ⟨s, hs, he⟩ := replaySolo hc hij hp ha hx l
        exact ⟨s, by rw [hs]; exact hl, he⟩
    · obtain ⟨s, hs, he⟩ := hc.replay A x' hx
      refine ⟨s, hs, ?_⟩
      intro r hr
      have h : r ≠ p := fun e => ha (e ▸ hr)
      exact (onlySelf h).trans (he r hr)

theorem afterPair (hij : i ≠ j) (hpq : p ≠ q) (hp : Ready C p i) (hq : Ready C q j)
    (ha : p ∈ T) (hb : q ∈ T) (he : Same C D T) :
    (run C [p,q]).mem = (run D [p,q]).mem ∧ Same (run C [p,q]) (run D [p,q]) T := by
  obtain ⟨a, u, hu⟩ := hp
  obtain ⟨b, v, hv⟩ := hq
  obtain ⟨hm, h1, h2⟩ := two_puts hpq hij hu hv
  obtain ⟨hm', h1', h2'⟩ := two_puts hpq hij ((he p ha).symm.trans hu) ((he q hb).symm.trans hv)
  refine ⟨hm.trans hm'.symm, ?_⟩
  intro r hr
  by_cases e : r = p
  · subst r
    exact h1.trans h1'.symm
  by_cases f : r = q
  · subst r
    exact h2.trans h2'.symm
  have h : r ∉ [p,q] := by simp [e, f]
  rw [run_loc_of_notMem _ _ h, run_loc_of_notMem _ _ h, he r hr]

theorem pairValid (hV : Valid P) {k : Fin 2} (hc : Clean x k C)
    (hij : i ≠ j) (hpq : p ≠ q) (hp : Ready C p i) (hq : Ready C q j)
    (ha : p ∈ T) (hb : q ∈ T) {s : List (Fin n)} (hs : Inside s T)
    {r : Fin n} (hr : r ∈ T) {y : I} (hy : (run (run C [p,q]) s).loc r = .done y) :
    ∃ a ∈ T, x a = y := by
  let x' := fun a => if a ∈ T then x a else x p
  obtain ⟨l, _, hl⟩ := hc.replay T x' (by intro a h; simp [x', h])
  obtain ⟨hm, he⟩ := afterPair hij hpq hp hq ha hb hl
  have hd := (runSame hm he s hs).2 r hr
  have hy' : (run (start P x') (l ++ [p,q] ++ s)).loc r = .done y := by
    rw [run_append, run_append]
    exact hd.symm.trans hy
  obtain ⟨a, h⟩ := hV x' _ _ _ hy'
  by_cases e : a ∈ T
  · exact ⟨a, e, by simpa [x', e] using h⟩
  · exact ⟨p, ha, by simpa [x', e] using h⟩

theorem pairSolo (hV : Valid P) {k : Fin 2} (hc : Clean x k C)
    (hij : i ≠ j) (hpq : p ≠ q) (hp : Ready C p i) (hq : Ready C q j)
    {r : Fin n} (hr : r = p ∨ r = q) {y : I} (hy : Solo (run C [p,q]) r y) :
    x p = y ∨ x q = y := by
  obtain ⟨m, hm⟩ := hy
  have ha : r ∈ ({p,q} : Finset (Fin n)) := by simpa using hr
  obtain ⟨a, h, e⟩ := pairValid hV hc hij hpq hp hq (by simp : p ∈ ({p,q} : Finset (Fin n)))
    (by simp) (s := List.replicate m r) (by
      intro b hb
      rw [List.eq_of_mem_replicate hb]
      exact ha) ha hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl
  · exact Or.inl e
  · exact Or.inr e

theorem predict (hOF : ObstructionFree P) (hV : Valid P) {k : Fin 2} (hc : Clean x k C)
    (hij : i ≠ j) (hpq : p ≠ q) (hp : Ready C p i) (hq : Ready C q j) :
    Solo (run C [p,q]) p (x p) ∨ Solo (run C [p,q]) p (x q) := by
  obtain ⟨s, hs⟩ := hc.reach
  obtain ⟨y, hy⟩ := hOF x (s ++ [p,q]) p
  rw [run_append, hs] at hy
  rcases pairSolo hV hc hij hpq hp hq (Or.inl rfl) hy with e | e
  · exact Or.inl (e.symm ▸ hy)
  · exact Or.inr (e.symm ▸ hy)

theorem overwritten (hV : Valid P) {k : Fin 2} (hc : Clean x k C)
    (hij : i ≠ j) (hpt : p ≠ t) (hp : Ready C p i) (ht : Ready C t j)
    (hm : D.mem i = (step C p).mem i) (hl : D.loc t = C.loc t)
    {y : I} (hy : Solo D t y) : x p = y ∨ x t = y := by
  obtain ⟨b, v, hv⟩ := ht
  have he : (step D t).mem = (run C [p,t]).mem := by
    rw [run_cons, run_cons, run_nil, step_mem, step_mem, step_loc_ne _ hpt.symm, hl, hv]
    funext a
    by_cases h : a = j
    · subst a
      simp [act]
    · have ha : a = i := by omega
      subst a
      simp [act, Function.update_of_ne h, hm]
  have hloc : (step D t).loc t = (run C [p,t]).loc t := by
    rw [run_cons, run_cons, run_nil, step_loc_self, step_loc_self, step_loc_ne _ hpt.symm, hl, hv]
    rfl
  exact pairSolo hV hc hij hpt hp ⟨b, v, hv⟩ (Or.inr rfl)
    ((solo_congr he hloc).mp (solo_step.mpr hy))

theorem excludeThird (hV : Valid P) (hx : Function.Injective x) {k : Fin 2}
    (hc : Clean x k C) (hij : i ≠ j) (hpq : p ≠ q) (hpt : p ≠ t) (hqt : q ≠ t)
    (hp : Ready C p i) (hq : Ready C q j) {y : I}
    (choice : (y = x p ∧ Ready C t i) ∨ (y = x q ∧ Ready C t j)) :
    ¬ Solo (run C [p,q]) t y := by
  intro hy
  have hl : (run C [p,q]).loc t = C.loc t :=
    run_loc_of_notMem _ _ (by simp [Ne.symm hpt, Ne.symm hqt])
  obtain ⟨a, u, hu⟩ := hp
  obtain ⟨b, v, hv⟩ := hq
  have hm := (two_puts hpq hij hu hv).1
  rcases choice with ⟨rfl, ht⟩ | ⟨rfl, ht⟩
  · have he : (run C [p,q]).mem j = (step C q).mem j := by
      rw [hm, step_mem, hv]
      simp [act, Ne.symm hij]
    exact (overwritten hV hc hij.symm hqt ⟨b, v, hv⟩ ht he hl hy).elim
      (fun h => hpq (hx h.symm)) (fun h => hpt (hx h.symm))
  · have he : (run C [p,q]).mem i = (step C p).mem i := by
      rw [hm, step_mem, hu]
      simp [act]
    exact (overwritten hV hc hij hpt ⟨a, u, hu⟩ ht he hl hy).elim
      (fun h => hpq (hx h)) (fun h => hqt (hx h.symm))

theorem splitOutputs (hU : LemmaU P) (hOF : ObstructionFree P)
    (reach : ∃ l, run (start P x) l = C)
    (hpq : p ≠ q) (hpt : p ≠ t) (hqt : q ≠ t)
    {y : I} (hp : Solo C p y) (ht : ¬ Solo C t y) :
    ∃ s, Inside s {p,q,t} ∧ ∃ a ∈ ({p,q,t} : Finset (Fin n)),
      ∃ b ∈ ({p,q,t} : Finset (Fin n)), ∃ u v, Cfg.loc (run C s) a = .done u ∧
        (run C s).loc b = .done v ∧ u ≠ v := by
  obtain ⟨l, rfl⟩ := reach
  by_contra hn
  have hu := hU x l p q t hpq hpt hqt
  have single : ∃ v, ∀ s : List (Fin n), (∀ r ∈ s, r = p ∨ r = q ∨ r = t) → ∀ a y,
      (a = p ∨ a = q ∨ a = t) → (run (run (start P x) l) s).loc a = .done y → y = v := by
    apply hu
    intro s hs a b y z ha hb h1 h2
    by_contra hne
    exact hn ⟨s, by simpa [Inside] using hs, a, by simpa using ha, b, by simpa using hb,
      y, z, h1, h2, hne⟩
  obtain ⟨v, hv⟩ := single
  obtain ⟨m, hm⟩ := hp
  obtain ⟨z, d, hd⟩ := hOF x l t
  have h1 := hv (List.replicate m p) (fun r h => Or.inl (List.eq_of_mem_replicate h)) p y (Or.inl rfl) hm
  have h2 := hv (List.replicate d t) (fun r h => Or.inr (Or.inr (List.eq_of_mem_replicate h))) t z
    (Or.inr (Or.inr rfl)) hd
  apply ht
  rw [h1, ← h2]
  exact ⟨d, hd⟩

theorem block (hU : LemmaU P) (hOF : ObstructionFree P) (hV : Valid P)
    (hx : Function.Injective x) {k : Fin 2} (hc : Clean x k C)
    (hij : i ≠ j) (hpq : p ≠ q) (hpt : p ≠ t) (hqt : q ≠ t)
    (hp : Ready C p i) (hq : Ready C q j) {y : I} (hy : Solo (run C [p,q]) p y)
    (choice : (y = x p ∧ Ready C t i) ∨ (y = x q ∧ Ready C t j)) :
    ∀ D, Same C D {p,q,t} → Win x D {p,q,t} 2 := by
  have hn := excludeThird hV hx hc hij hpq hpt hqt hp hq choice
  obtain ⟨l, hl⟩ := hc.reach
  have reach : ∃ s, run (start P x) s = run C [p,q] :=
    ⟨l ++ [p,q], by rw [run_append, hl]⟩
  obtain ⟨s, hs, a, ha, b, hb, u, v, hu, hv, hne⟩ :=
    splitOutputs hU hOF reach hpq hpt hqt hy hn
  let T : Finset (Fin n) := {p,q,t}
  have pa : p ∈ T := by simp [T]
  have qa : q ∈ T := by simp [T]
  obtain ⟨r, hr, er⟩ := pairValid hV hc hij hpq hp hq pa qa hs ha hu
  obtain ⟨w, hw, ew⟩ := pairValid hV hc hij hpq hp hq pa qa hs hb hv
  have hrw : r ≠ w := fun h => hne (er.symm.trans ((congrArg x h).trans ew))
  intro D he
  obtain ⟨hm, he'⟩ := afterPair hij hpq hp hq pa qa he
  have he'' := (runSame hm he' s hs).2
  refine ⟨[p,q] ++ s, ?_, {r,w}, ?_, ?_, ?_⟩
  · intro c h
    rcases List.mem_append.mp h with h | h
    · simp at h
      rcases h with rfl | rfl
      · exact pa
      · exact qa
    · exact hs c h
  · exact Finset.insert_subset hr (Finset.singleton_subset_iff.mpr hw)
  · simp [hrw]
  · rw [run_append]
    intro c h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact ⟨a, by rw [er, ← he'' a ha, hu]⟩
    · exact ⟨b, by rw [ew, ← he'' b hb, hv]⟩

theorem takeBlock (hp : p ∈ B) (hq : q ∈ B) (ht : t ∈ B)
    (hpq : p ≠ q) (hpt : p ≠ t) (hqt : q ≠ t)
    (last : ∀ D, Same C D {p,q,t} → Win x D {p,q,t} 2)
    (h : Goal x C (B \ {p,q,t})) : Goal x C B := by
  have sub : ({p,q,t} : Finset (Fin n)) ⊆ B :=
    Finset.insert_subset hp (Finset.insert_subset hq (Finset.singleton_subset_iff.mpr ht))
  refine joinWin sub ?_ h last
  have hcard : ({p,q,t} : Finset (Fin n)).card = 3 := by simp [hpq, hpt, hqt]
  rw [Finset.card_sdiff_of_subset sub, hcard]
  omega

theorem tripleSmaller (hp : p ∈ B) (hq : q ∈ B) (ht : t ∈ B) :
    B \ {p,q,t} ⊂ B :=
  Finset.sdiff_ssubset
    (Finset.insert_subset hp (Finset.insert_subset hq (Finset.singleton_subset_iff.mpr ht)))
    ⟨p, by simp⟩

theorem singleSmaller (hp : p ∈ B) : B \ {p} ⊂ B :=
  Finset.sdiff_ssubset (Finset.singleton_subset_iff.mpr hp) ⟨p, by simp⟩

def Major (C : Cfg P) (B : Finset (Fin n)) (i j : Fin 2) : Prop :=
  (∀ r ∈ B, Ready C r i) ∨
    ∃ q ∈ B, Ready C q j ∧ (∀ r ∈ B, r ≠ q → Ready C r i) ∧ ∃ p ∈ B, p ≠ q

theorem Move.stay (C : Cfg P) (p : Fin n) : Move C C p :=
  ⟨⟨0, rfl⟩⟩

theorem preparePair (hOF : ObstructionFree P) (hV : Valid P) (hc : Clean x j C)
    (hij : i ≠ j) (h : Major C B i j) (hb : B.Nonempty) :
    ∃ q ∈ B, ∃ D, Move C D q ∧ Clean x j D ∧ (D.loc q = .done (x q) ∨ Ready D q j) ∧
      ∀ r ∈ B, r ≠ q → Ready D r i := by
  rcases h with hall | ⟨q, hq, rq, hrest, _⟩
  · obtain ⟨q, hq⟩ := hb
    obtain ⟨D, hm, hd, ho⟩ := advance hOF hV hc hij (hall q hq)
    exact ⟨q, hq, D, hm, hd, ho, fun r hr e => hm.ready e (hall r hr)⟩
  · exact ⟨q, hq, C, Move.stay _ _, hc, Or.inr rq, hrest⟩

theorem prepareThird (hOF : ObstructionFree P) (hV : Valid P) (hc : Clean x j C)
    (hij : i ≠ j) (hpq : p ≠ q) (hpt : p ≠ t) (hqt : q ≠ t)
    (hp : Ready C p i) (hq : Ready C q j) (ht : Ready C t i) :
    ∃ D, Move C D t ∧ Clean x j D ∧
      (D.loc t = .done (x t) ∨ ∃ y, Solo (run D [p,q]) p y ∧
        ((y = x p ∧ Ready D t i) ∨ (y = x q ∧ Ready D t j))) := by
  rcases predict hOF hV hc hij hpq hp hq with h | h
  · exact ⟨C, Move.stay _ _, hc, Or.inr ⟨x p, h, Or.inl ⟨rfl, ht⟩⟩⟩
  obtain ⟨D, hm, hd, ho⟩ := advance hOF hV hc hij ht
  refine ⟨D, hm, hd, ?_⟩
  rcases ho with ho | ho
  · exact Or.inl ho
  have he : Same C D {p,q} := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact (hm.other hpt).symm
    · exact (hm.other hqt).symm
  obtain ⟨em, el⟩ := afterPair hij hpq hp hq (by simp : p ∈ ({p,q} : Finset (Fin n)))
    (by simp) he
  exact Or.inr ⟨x q, (solo_congr em (el p (by simp))).mp h, Or.inr ⟨rfl, ho⟩⟩

theorem majorSmall (hOF : ObstructionFree P) (hV : Valid P) (hc : Clean x j C)
    (hij : i ≠ j) (h : Major C B i j) (hb : B.card ≤ 2) : Goal x C B := by
  by_cases e : B.card = 0
  · exact emptyGoal e
  have ha : ∃ p ∈ B, Ready C p i := by
    rcases h with h | ⟨q, _, _, h, p, hp, hn⟩
    · obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero e)
      exact ⟨p, hp, h p hp⟩
    · exact ⟨p, hp, h p hp hn⟩
  obtain ⟨p, hp, hr⟩ := ha
  obtain ⟨m, hm⟩ := soloOwn hOF hV hc hij hr
  refine ⟨List.replicate m p, ?_, {p}, Finset.singleton_subset_iff.mpr hp, ?_, ?_⟩
  · intro r hr
    rw [List.eq_of_mem_replicate hr]
    exact hp
  · rw [Finset.card_singleton]
    omega
  · intro a ha
    rw [Finset.mem_singleton.mp ha]
    exact ⟨p, hm⟩

theorem majorGoal (hU : LemmaU P) (hOF : ObstructionFree P) (hV : Valid P)
    (hx : Function.Injective x) (hij : i ≠ j)
    (hc : Clean x j C) (h : Major C B i j) : Goal x C B := by
  induction B using Finset.strongInductionOn generalizing C with
  | _ B ih =>
    by_cases hb : B.card ≤ 2
    · exact majorSmall hOF hV hc hij h hb
    obtain ⟨q, hq, D, md, cd, oq, rest⟩ :=
      preparePair hOF hV hc hij h (Finset.card_pos.mp (by omega))
    apply md.back hq
    rcases oq with oq | rq
    · apply takeDone hq oq
      apply ih _ (singleSmaller hq)
      · exact cd
      left
      intro r hr
      obtain ⟨hr, hn⟩ := Finset.mem_sdiff.mp hr
      exact rest r hr (by simpa using hn)
    have hcard : 1 < (B \ {q}).card := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hq), Finset.card_singleton]
      omega
    obtain ⟨p, hp, t, ht, hpt⟩ := Finset.one_lt_card.mp hcard
    simp only [Finset.mem_sdiff, Finset.mem_singleton] at hp ht
    have hpq := hp.2
    have hqt := Ne.symm ht.2
    have rp := rest p hp.1 hpq
    have rt := rest t ht.1 ht.2
    obtain ⟨E, me, ce, ot⟩ := prepareThird hOF hV cd hij hpq hpt hqt rp rq rt
    apply me.back ht.1
    have rq' := me.ready hqt rq
    have allRest : ∀ r ∈ B, r ≠ q → r ≠ t → Ready E r i :=
      fun r hr h1 h2 => me.ready h2 (rest r hr h1)
    rcases ot with ot | ⟨y, hy, choice⟩
    · apply takeDone ht.1 ot
      apply ih _ (singleSmaller ht.1)
      · exact ce
      refine Or.inr ⟨q, ?_, rq', ?_, p, ?_, hpq⟩
      · simp [hq, hqt]
      · intro r hr hn
        simp only [Finset.mem_sdiff, Finset.mem_singleton] at hr
        exact allRest r hr.1 hn hr.2
      · simp [hp.1, hpt]
    · have last := block hU hOF hV hx ce hij hpq hpt hqt (me.ready hpt rp) rq' hy choice
      apply takeBlock hp.1 hq ht.1 hpq hpt hqt last
      apply ih _ (tripleSmaller hp.1 hq ht.1)
      · exact ce
      left
      intro r hr
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      exact allRest r hr.1 hr.2.2.1 hr.2.2.2

theorem differentSides (hij : i ≠ j) (hp : Ready C p i) (hq : Ready C q j) : p ≠ q := by
  intro e
  subst q
  obtain ⟨a, u, hu⟩ := hp
  obtain ⟨b, v, hv⟩ := hq
  exact hij (Cell.put.inj (hu.symm.trans hv)).1

def Two (C : Cfg P) (B : Finset (Fin n)) (i : Fin 2) : Prop :=
  ∃ p ∈ B, ∃ t ∈ B, p ≠ t ∧ Ready C p i ∧ Ready C t i

theorem rareSide (hij : i ≠ j) (h : ∀ r ∈ B, Ready C r i ∨ Ready C r j)
    (hi : ∃ p ∈ B, Ready C p i) (hj : ¬ Two C B j) : Major C B i j := by
  obtain ⟨p, hp, rp⟩ := hi
  by_cases e : ∃ q ∈ B, Ready C q j
  · obtain ⟨q, hq, rq⟩ := e
    refine Or.inr ⟨q, hq, rq, ?_, p, hp, differentSides hij rp rq⟩
    intro r hr hn
    exact (h r hr).resolve_right (fun rr => hj ⟨r, hr, q, hq, hn, rr, rq⟩)
  · exact Or.inl fun r hr => (h r hr).resolve_right fun rr => e ⟨r, hr, rr⟩

theorem chooseSides (hij : i ≠ j) (h : ∀ r ∈ B, Ready C r i ∨ Ready C r j) :
    Major C B i j ∨ Major C B j i ∨ (Two C B i ∧ Two C B j) := by
  by_cases hi : ∃ p ∈ B, Ready C p i
  · by_cases hj : Two C B j
    · by_cases he : Two C B i
      · exact Or.inr (Or.inr ⟨he, hj⟩)
      · obtain ⟨q, hq, _, _, _, rq, _⟩ := hj
        exact Or.inr (Or.inl (rareSide hij.symm (fun r hr => (h r hr).symm) ⟨q, hq, rq⟩ he))
    · exact Or.inl (rareSide hij h hi hj)
  · exact Or.inr (Or.inl (Or.inl fun r hr => (h r hr).resolve_left fun rr => hi ⟨r, hr, rr⟩))

theorem allGoal (hU : LemmaU P) (hOF : ObstructionFree P) (hV : Valid P)
    (hx : Function.Injective x) (B : Finset (Fin n)) : Goal x (scanned P x) B := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    have hc : Clean x 1 (scanned P x) := firstClean
    have hij : (0 : Fin 2) ≠ 1 := by decide
    by_cases hd : ∃ p ∈ B, ∃ y, (scanned P x).loc p = .done y
    · obtain ⟨p, hp, y, hy⟩ := hd
      exact takeDone hp (ownDone hV hc hy) (ih _ (singleSmaller hp))
    have h : ∀ r ∈ B, Ready (scanned P x) r 0 ∨ Ready (scanned P x) r 1 := by
      intro r hr
      rcases firstCases P x r with h | ⟨k, hk⟩
      · exact (hd ⟨r, hr, h⟩).elim
      have e : k = 0 ∨ k = 1 := by omega
      rcases e with rfl | rfl
      · exact Or.inl hk
      · exact Or.inr hk
    rcases chooseSides hij h with hm | hm | ⟨h0, h1⟩
    · exact majorGoal hU hOF hV hx hij hc hm
    · exact majorGoal hU hOF hV hx hij.symm firstClean hm
    obtain ⟨p, hp, a, ha, hpa, rp, ra⟩ := h0
    obtain ⟨q, hq, b, hb, hqb, rq, rb⟩ := h1
    have hpq := differentSides hij rp rq
    rcases predict hOF hV hc hij hpq rp rq with hy | hy
    · have hqa := differentSides hij.symm rq ra
      exact takeBlock hp hq ha hpq hpa hqa
        (block hU hOF hV hx hc hij hpq hpa hqa rp rq hy (Or.inl ⟨rfl, ra⟩))
        (ih _ (tripleSmaller hp hq ha))
    · have hpb := differentSides hij rp rb
      exact takeBlock hp hq hb hpq hpb hqb
        (block hU hOF hV hx hc hij hpq hpb hqb rp rq hy (Or.inr ⟨rfl, rb⟩))
        (ih _ (tripleSmaller hp hq hb))

end Construction

open Construction

/-- With pairwise different inputs some execution has at least `⌊(2n+1)/3⌋` different outputs. -/
theorem many_outputs {n : ℕ} {I : Type u} {V : Type v} {P : Protocol.{u, v, w} n I V} (hU : LemmaU P)
    (hOF : ObstructionFree P) (hV : Valid P) (hn : 0 < n) (x : Fin n → I) (hx : Function.Injective x) :
    ∃ (s : List (Fin n)) (A : Finset I), (∀ y ∈ A, ∃ p, (run (start P x) s).loc p = .done y) ∧
      (2 * n + 1) / 3 ≤ A.card := by
  classical
  obtain ⟨l, hl⟩ := firstReach P x
  obtain ⟨s, _, A, _, hcard, ho⟩ := allGoal hU hOF hV hx Finset.univ
  refine ⟨l ++ s, A.image x, ?_, ?_⟩
  · rw [run_append, hl]
    intro y hy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
    exact ho r hr
  · rw [Finset.card_image_of_injective _ hx]
    simpa using hcard

/-- Two components are not enough for `k`-set agreement among `n ≥ k + 1 + ⌈k/2⌉` processes. -/
theorem not_kAgree {n k : ℕ} {I : Type u} {V : Type v} {P : Protocol.{u, v, w} n I V} (hU : LemmaU P)
    (hOF : ObstructionFree P) (hV : Valid P) (hn : k + 1 + (k + 1) / 2 ≤ n) (e : Fin n ↪ I) : ¬ KAgree P k := by
  intro hk
  obtain ⟨s, A, ha, hc⟩ := many_outputs hU hOF hV (by omega) e e.injective
  have := hk e s A ha
  omega

/-- Obstruction-freedom and validity can hold together: every process outputs its own input. -/
theorem echo_ok (n : ℕ) (I : Type u) (V : Type v) :
    ∃ P : Protocol.{u, v, u} n I V, ObstructionFree P ∧ Valid P := by
  let P : Protocol.{u, v, u} n I V :=
    { S := fun _ => I
      initial := fun _ x => x
      scan := fun _ x _ => .inl x }
  have inv (x : Fin n → I) (s : List (Fin n)) (p : Fin n) :
      (run (start P x) s).loc p = .read (x p) ∨ (run (start P x) s).loc p = .done (x p) := by
    have preserve (C : Cfg P) (q : Fin n)
        (h : C.loc p = .read (x p) ∨ C.loc p = .done (x p)) :
        (step C q).loc p = .read (x p) ∨ (step C q).loc p = .done (x p) := by
      by_cases e : p = q
      · subst q
        right
        rw [step_loc_self]
        rcases h with he | he <;> rw [he] <;> rfl
      · rw [step_loc_ne _ e]
        exact h
    induction s using List.reverseRecOn with
    | nil => exact Or.inl rfl
    | append_singleton _ _ ih =>
      rw [run_append, run_cons, run_nil]
      exact preserve _ _ ih
  refine ⟨P, ?_, ?_⟩
  · intro x s p
    refine ⟨x p, 1, ?_⟩
    change (step (run (start P x) s) p).loc p = .done (x p)
    rw [step_loc_self]
    rcases inv x s p with he | he <;> rw [he] <;> rfl
  · intro x s p y hy
    rcases inv x s p with h | h
    · rw [h] at hy
      contradiction
    · exact ⟨p, Cell.done.inj (h.symm.trans hy)⟩


end SetAgreement
