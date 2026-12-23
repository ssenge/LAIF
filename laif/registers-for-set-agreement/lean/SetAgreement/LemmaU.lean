import SetAgreement.Model

namespace SetAgreement

universe u v w

namespace LemmaU

variable {n : ℕ} {I : Type u} {V : Type v} {P : Protocol.{u, v, w} n I V}
    {p q t : Fin n} {C D A B : Cfg P}

/-- The admissible configurations and the solo value of the third process. -/
structure World (P : Protocol.{u, v, w} n I V) (p q t : Fin n) where
  pq : p ≠ q
  pt : p ≠ t
  qt : q ≠ t
  ok : Cfg P → Prop
  move : ∀ {C r}, ok C → (r = p ∨ r = q ∨ r = t) → ok (step C r)
  finish : ∀ {C}, ok C → ∀ r, ∃ y, Solo C r y
  val : Cfg P → I
  spec : ∀ {C}, ok C → Solo C t (val C)
  decided : ∀ {C r y}, ok C → (r = p ∨ r = q ∨ r = t) → C.loc r = .done y → y = val C

/-- Two processes have the same local states and see the same memory. -/
structure View (p q : Fin n) (C D : Cfg P) : Prop where
  mem : C.mem = D.mem
  fst : C.loc p = D.loc p
  snd : C.loc q = D.loc q

theorem View.flip (h : View p q C D) : View q p C D := ⟨h.mem, h.snd, h.fst⟩

theorem View.next (h : View p q C D) (hne : p ≠ q) :
    View p q (step C p) (step D p) := by
  constructor
  · rw [step_mem, step_mem, h.fst, h.mem]
  · rw [step_loc_self, step_loc_self, h.fst, h.mem]
  · rw [step_loc_ne _ hne.symm, step_loc_ne _ hne.symm, h.snd]

theorem read_step {s : P.S p} (h : C.loc p = .read s) :
    (step C p).mem = C.mem ∧
      ((∃ y, (step C p).loc p = .done y) ∨
       ∃ j a u, (step C p).loc p = .put j a u) := by
  rw [step_mem, step_loc_self, h]
  cases e : P.scan p s C.mem with
  | inl y => exact ⟨by simp [act, e], Or.inl ⟨y, by simp [act, e]⟩⟩
  | inr z =>
    obtain ⟨j, a, u⟩ := z
    exact ⟨by simp [act, e], Or.inr ⟨j, a, u, by simp [act, e]⟩⟩

theorem put_step {j : Fin 2} {a : V} {s : P.S p} (h : C.loc p = .put j a s) :
    (step C p).mem = Function.update C.mem j (some a) ∧ (step C p).loc p = .read s := by
  rw [step_mem, step_loc_self, h]
  exact ⟨rfl, rfl⟩

theorem other_loc {r : Fin n} (h : r ≠ p) (m : ℕ) :
    (run C (List.replicate m p)).loc r = C.loc r :=
  run_loc_of_notMem C _ (fun hr => h (List.eq_of_mem_replicate hr))

namespace World

variable (W : World P p q t)

theorem mp (h : W.ok C) : W.ok (step C p) := W.move h (.inl rfl)
theorem mq (h : W.ok C) : W.ok (step C q) := W.move h (.inr (.inl rfl))
theorem mt (h : W.ok C) : W.ok (step C t) := W.move h (.inr (.inr rfl))

theorem repeat_ok (h : W.ok C) {r : Fin n} (hr : r = p ∨ r = q ∨ r = t) (m : ℕ) :
    W.ok (run C (List.replicate m r)) := by
  induction m generalizing C with
  | zero => exact h
  | succ m ih =>
    rw [List.replicate_succ, run_cons]
    exact ih (C := step C r) (W.move h hr)

theorem same_val (hc : W.ok C) (hd : W.ok D) (hm : C.mem = D.mem)
    (ht : C.loc t = D.loc t) : W.val C = W.val D :=
  ((solo_congr hm ht).mp (W.spec hc)).unique (W.spec hd)

theorem val_t (hc : W.ok C) : W.val (step C t) = W.val C :=
  (solo_step.mp (W.spec (W.mt hc))).unique (W.spec hc)

/-- A decision at one history agrees with the solo value of any of the three
processes in that history. -/
theorem match_solo (hc : W.ok C) {r b : Fin n} {y z : I}
    (hr : r = p ∨ r = q ∨ r = t) (hb : b = p ∨ b = q ∨ b = t)
    (hy : C.loc r = .done y) (hz : Solo C b z) : y = z := by
  obtain ⟨m, hm⟩ := hz
  have he := W.repeat_ok hc hb m
  exact (W.decided he hr (run_done _ _ hy)).trans (W.decided he hb hm).symm

/-- Alternative histories agree on the hidden process's pending write.
Its component differs from the component indexed by the witness. -/
def Cover (C D : Cfg P) (j : Fin 2) : Prop :=
  ∃ A B : Cfg P, W.ok A ∧ W.ok B ∧ View p t C A ∧ View p t D B ∧
    A.loc q = B.loc q ∧ ∃ k b s, k ≠ j ∧ A.loc q = .put k b s

variable {j : Fin 2} {a : V} {s : P.S p}

theorem reverse_cover (h : W.Cover C D j) : W.Cover D C j := by
  obtain ⟨A, B, ha, hb, ca, db, eq, k, b, u, hk, hu⟩ := h
  exact ⟨B, A, hb, ha, db, ca, eq.symm, k, b, u, hk, eq.symm.trans hu⟩

theorem cover_p (h : W.Cover C D j) : W.Cover (step C p) (step D p) j := by
  obtain ⟨A, B, ha, hb, ca, db, eq, k, b, u, hk, hu⟩ := h
  refine ⟨step A p, step B p, W.mp ha, W.mp hb, ca.next W.pt, db.next W.pt,
    ?_, k, b, u, hk, ?_⟩
  · rw [step_loc_ne _ W.pq.symm, step_loc_ne _ W.pq.symm, eq]
  · rw [step_loc_ne _ W.pq.symm, hu]

theorem cover_t (h : W.Cover C D j) : W.Cover (step C t) D j := by
  obtain ⟨A, B, ha, hb, ca, db, eq, k, b, u, hk, hu⟩ := h
  refine ⟨step A t, B, W.mt ha, hb, (ca.flip.next W.pt.symm).flip, db,
    ?_, k, b, u, hk, ?_⟩
  · rw [step_loc_ne _ W.qt, eq]
  · rw [step_loc_ne _ W.qt, hu]

theorem cover_scan (h : W.Cover C D j) : W.Cover C (step C t) j := by
  obtain ⟨A, B, ha, hb, ca, db, eq, k, b, u, hk, hu⟩ := h
  exact ⟨A, step A t, ha, W.mt ha, ca, (ca.flip.next W.pt.symm).flip,
    (step_loc_ne A W.qt).symm, k, b, u, hk, hu⟩

/-- After the third process finishes, the two pending writes determine
both the memory and the local state from which the first process resumes. -/
theorem erase (hc : W.ok C) (ha : W.ok A) (ca : View p t C A)
    (hp : C.loc p = .put j a s) {k : Fin 2} {b : V} {u : P.S q}
    (hk : k ≠ j) (hq : A.loc q = .put k b u) :
    ∃ E : Cfg P, W.ok E ∧ E.loc t = .done (W.val C) ∧
      E.mem = (fun i => if i = j then some a else some b) ∧ E.loc p = .read s := by
  obtain ⟨m, hm⟩ := (solo_congr ca.mem ca.snd).mp (W.spec hc)
  let F := run A (List.replicate m t)
  have hf : W.ok F := W.repeat_ok ha (.inr (.inr rfl)) m
  have fp : F.loc p = .put j a s :=
    (other_loc (C := A) W.pt m).trans (ca.fst.symm.trans hp)
  have fq : F.loc q = .put k b u := (other_loc (C := A) W.qt m).trans hq
  have h := two_puts W.pq hk.symm fp fq
  exact ⟨run F [p, q], W.mq (W.mp hf), run_done F [p, q] hm, h.1, h.2.1⟩

theorem covered (hc : W.ok C) (hd : W.ok D) (v : View p q C D)
    (hp : C.loc p = .put j a s) (h : W.Cover C D j) : W.val C = W.val D := by
  obtain ⟨A, B, ha, hb, ca, db, eq, k, b, u, hk, hu⟩ := h
  obtain ⟨E, he, et, em, ep⟩ := W.erase hc ha ca hp hk hu
  obtain ⟨F, hf, ft, fm, fp⟩ :=
    W.erase hd hb db (v.fst.symm.trans hp) hk (eq.symm.trans hu)
  obtain ⟨y, hy⟩ := W.finish he p
  have hy' : Solo F p y := (solo_congr (em.trans fm.symm) (ep.trans fp.symm)).mp hy
  exact (W.match_solo he (.inr (.inr rfl)) (.inl rfl) et hy).trans
    (W.match_solo hf (.inr (.inr rfl)) (.inl rfl) ft hy').symm

/-- Stop before the first write away from the specified component,
or at a decision if one comes first. -/
theorem stop_before (j : Fin 2) {m : ℕ} {y : I}
    (hm : (run C (List.replicate m q)).loc q = .done y) :
    ∃ l : ℕ, (∀ i, i ≠ j → (run C (List.replicate l q)).mem i = C.mem i) ∧
      ((run C (List.replicate l q)).loc q = .done y ∨
       ∃ k b u, k ≠ j ∧ (run C (List.replicate l q)).loc q = .put k b u) := by
  induction m generalizing C with
  | zero => exact ⟨0, fun _ _ => rfl, .inl hm⟩
  | succ m ih =>
    by_cases h : ∃ k b u, k ≠ j ∧ C.loc q = .put k b u
    · exact ⟨0, fun _ _ => rfl, .inr h⟩
    have unchanged : ∀ i, i ≠ j → (step C q).mem i = C.mem i := by
      intro i hij
      cases e : C.loc q with
      | read u => rw [(read_step e).1]
      | done z => simp only [step_mem, e, act]
      | put k b u =>
        have ek : k = j := by
          by_contra hn
          exact h ⟨k, b, u, hn, e⟩
        rw [(put_step e).1, ek, Function.update_of_ne hij]
    rw [List.replicate_succ, run_cons] at hm
    obtain ⟨l, hl, hs⟩ := ih (C := step C q) hm
    refine ⟨l + 1, ?_⟩
    rw [List.replicate_succ, run_cons]
    exact ⟨fun i hi => (hl i hi).trans (unchanged i hi), hs⟩

theorem hide_run (hp : C.loc p = .put j a s) (l : ℕ)
    (hm : ∀ i, i ≠ j → (run C (List.replicate l q)).mem i = C.mem i)
    (hpq : p ≠ q) (htq : t ≠ q) (htp : t ≠ p) :
    View p t (step C p) (step (run C (List.replicate l q)) p) := by
  have hp' := (other_loc (C := C) hpq l).trans hp
  constructor
  · rw [(put_step hp).1, (put_step hp').1]
    funext i
    by_cases hi : i = j
    · subst i
      simp
    · rw [Function.update_of_ne hi, Function.update_of_ne hi, hm i hi]
  · exact (put_step hp).2.trans (put_step hp').2.symm
  · rw [step_loc_ne _ htp, step_loc_ne _ htp, other_loc (C := C) htq l]

/-- Insert the same solo prefix of the second process in each history.
The first process overwrites every change made by that prefix. -/
theorem new_cover (hc : W.ok C) (hd : W.ok D) (v : View p q C D)
    (hp : C.loc p = .put j a s) (hne : W.val (step C p) ≠ W.val (step D p)) :
    W.Cover (step C p) (step D p) j := by
  obtain ⟨y, m, hm⟩ := W.finish hc q
  obtain ⟨l, hl, hs⟩ := stop_before j hm
  let A := run C (List.replicate l q)
  let B := run D (List.replicate l q)
  have ha : W.ok A := W.repeat_ok hc (.inr (.inl rfl)) l
  have hb : W.ok B := W.repeat_ok hd (.inr (.inl rfl)) l
  have cong := run_congr (A := {q}) v.mem (by simpa using v.snd)
    (List.replicate l q) (fun _ h => List.eq_of_mem_replicate h)
  have hab : A.mem = B.mem := cong.1
  have hq : (step A p).loc q = (step B p).loc q := by
    rw [step_loc_ne _ W.pq.symm, step_loc_ne _ W.pq.symm]
    exact cong.2 q rfl
  have hl' : ∀ i, i ≠ j → B.mem i = D.mem i := by
    intro i hi
    rw [← hab, ← v.mem]
    exact hl i hi
  have ca := hide_run hp l hl W.pq W.qt.symm W.pt.symm
  have db := hide_run (v.fst.symm.trans hp) l hl' W.pq W.qt.symm W.pt.symm
  rcases hs with hy | ⟨k, b, u, hk, hu⟩
  · have ay : (step A p).loc q = .done y := (step_loc_ne A W.pq.symm).trans hy
    have yA := W.decided (W.mp ha) (.inr (.inl rfl)) ay
    have yB := W.decided (W.mp hb) (.inr (.inl rfl)) (hq.symm.trans ay)
    exact (hne (calc
      W.val (step C p) = W.val (step A p) := W.same_val (W.mp hc) (W.mp ha) ca.mem ca.snd
      _ = W.val (step B p) := yA.symm.trans yB
      _ = W.val (step D p) := (W.same_val (W.mp hd) (W.mp hb) db.mem db.snd).symm)).elim
  · exact ⟨step A p, step B p, W.mp ha, W.mp hb, ca, db, hq, k, b, u, hk,
      (step_loc_ne A W.pq.symm).trans hu⟩

/-- While the third process is writing, its step either erases the first
process's write or commutes with it as seen by the third process. -/
theorem cross_write (hc : W.ok C) (hp : C.loc p = .put j a s)
    (hne : W.val C ≠ W.val (step C p)) {k : Fin 2} {b : V} {u : P.S t}
    (ht : C.loc t = .put k b u) :
    W.val (step C p) = W.val (step (step C t) p) := by
  have ht' := (step_loc_ne C W.pt.symm).trans ht
  have hp' := (step_loc_ne C W.pt).trans hp
  by_cases e : j = k
  · exfalso
    apply hne
    rw [← W.val_t hc, ← W.val_t (W.mp hc)]
    apply W.same_val (W.mt hc) (W.mt (W.mp hc))
    · rw [(put_step ht).1, (put_step ht').1, (put_step hp).1, e, Function.update_idem]
    · exact (put_step ht).2.trans (put_step ht').2.symm
  · rw [← W.val_t (W.mp hc)]
    apply W.same_val (W.mt (W.mp hc)) (W.mp (W.mt hc))
    · rw [(put_step ht').1, (put_step hp').1, (put_step hp).1, (put_step ht).1]
      exact Function.update_comm e _ _ _
    · rw [step_loc_ne (step C t) W.pt.symm, (put_step ht').2, (put_step ht).2]

/-- A write changing the solo value yields two histories separated by
a scan, whose values after that write are different. -/
theorem critical (hc : W.ok C) (hp : C.loc p = .put j a s)
    (hne : W.val C ≠ W.val (step C p)) {m : ℕ} {y : I}
    (hm : (run C (List.replicate m t)).loc t = .done y) (D : Cfg P) :
    ∃ E F : Cfg P, W.ok E ∧ W.ok F ∧ View p q E F ∧ E.loc p = .put j a s ∧
      W.val (step E p) ≠ W.val (step F p) ∧
      ∀ i, W.Cover C D i → W.Cover E F i := by
  induction m generalizing C with
  | zero =>
    have hy : C.loc t = .done y := hm
    exact (hne ((W.decided hc (.inr (.inr rfl)) hy).symm.trans
      (W.decided (W.mp hc) (.inr (.inr rfl)) ((step_loc_ne C W.pt.symm).trans hy)))).elim
  | succ m ih =>
    by_cases he : W.val (step C p) = W.val (step (step C t) p)
    · have hne' : W.val (step C t) ≠ W.val (step (step C t) p) := by
        rw [W.val_t hc, ← he]
        exact hne
      rw [List.replicate_succ, run_cons] at hm
      obtain ⟨E, F, hE, hF, v, ep, diff, grow⟩ :=
        ih (C := step C t) (W.mt hc) ((step_loc_ne C W.pt).trans hp) hne' hm
      exact ⟨E, F, hE, hF, v, ep, diff, fun i h => grow i (W.cover_t h)⟩
    · have mem : (step C t).mem = C.mem := by
        cases ht : C.loc t with
        | read u => exact (read_step ht).1
        | done z => simp only [step_mem, ht, act]
        | put k b u => exact (he (W.cross_write hc hp hne ht)).elim
      exact ⟨C, step C t, hc, W.mt hc,
        ⟨mem.symm, (step_loc_ne C W.pt).symm, (step_loc_ne C W.qt).symm⟩,
        hp, he, fun _ h => W.cover_scan h⟩

/-- Two admissible histories look identical to the first two processes
but give the third process different solo values. -/
def Bad (C D : Cfg P) : Prop :=
  W.ok C ∧ W.ok D ∧ View p q C D ∧ W.val C ≠ W.val D

/-- A disagreeing pair with all earlier witnesses and a witness for `j`. -/
def More (C D : Cfg P) (j : Fin 2) : Prop :=
  ∃ E F : Cfg P, W.Bad E F ∧ W.Cover E F j ∧ ∀ i, W.Cover C D i → W.Cover E F i

theorem after_put (hc : W.ok C) (hd : W.ok D) (v : View p q C D)
    (hp : C.loc p = .put j a s) (hne : W.val (step C p) ≠ W.val (step D p)) :
    W.More C D j :=
  ⟨step C p, step D p, ⟨W.mp hc, W.mp hd, v.next W.pq, hne⟩,
    W.new_cover hc hd v hp hne, fun _ h => W.cover_p h⟩

theorem after_change (hc : W.ok C) (hp : C.loc p = .put j a s)
    (hne : W.val C ≠ W.val (step C p)) (D : Cfg P) : W.More C D j := by
  obtain ⟨y, m, hm⟩ := W.finish hc t
  obtain ⟨E, F, hE, hF, v, ep, diff, keep⟩ := W.critical hc hp hne hm D
  obtain ⟨A, B, bad, cov, grow⟩ := W.after_put hE hF v ep diff
  exact ⟨A, B, bad, cov, fun i h => grow i (keep i h)⟩

theorem grow_put (bad : W.Bad C D) (hp : C.loc p = .put j a s) :
    ¬ W.Cover C D j ∧ W.More C D j := by
  obtain ⟨hc, hd, v, diff⟩ := bad
  refine ⟨fun h => diff (W.covered hc hd v hp h), ?_⟩
  by_cases e : W.val (step C p) = W.val (step D p)
  · by_cases ec : W.val C = W.val (step C p)
    · have ed : W.val D ≠ W.val (step D p) :=
        fun h => diff (ec.trans (e.trans h.symm))
      obtain ⟨A, B, bad', cov, keep⟩ := W.after_change hd (v.fst.symm.trans hp) ed C
      exact ⟨A, B, bad', cov, fun i h => keep i (W.reverse_cover h)⟩
    · exact W.after_change hc hp ec D
  · exact W.after_put hc hd v hp e

theorem grow (bad : W.Bad C D) : ∃ j, ¬ W.Cover C D j ∧ W.More C D j := by
  have hc := bad.1
  have hd := bad.2.1
  have v := bad.2.2.1
  have diff := bad.2.2.2
  cases hp : C.loc p with
  | put j a s => exact ⟨j, W.grow_put bad hp⟩
  | done y =>
    exact (diff ((W.decided hc (.inl rfl) hp).symm.trans
      (W.decided hd (.inl rfl) (v.fst.symm.trans hp)))).elim
  | read s =>
    have c := read_step hp
    have d := read_step (v.fst.symm.trans hp)
    have ec := W.same_val (W.mp hc) hc c.1 (step_loc_ne C W.pt.symm)
    have ed := W.same_val (W.mp hd) hd d.1 (step_loc_ne D W.pt.symm)
    have v' := v.next W.pq
    have diff' : W.val (step C p) ≠ W.val (step D p) :=
      fun h => diff (ec.symm.trans (h.trans ed))
    rcases c.2 with ⟨y, hy⟩ | ⟨j, a, u, hu⟩
    · exact (diff' ((W.decided (W.mp hc) (.inl rfl) hy).symm.trans
        (W.decided (W.mp hd) (.inl rfl) (v'.fst.symm.trans hy)))).elim
    · obtain ⟨hn, A, B, bad', cov, keep⟩ :=
        W.grow_put (C := step C p) (D := step D p) ⟨W.mp hc, W.mp hd, v', diff'⟩ hu
      exact ⟨j, fun h => hn (W.cover_p h), A, B, bad', cov,
        fun i h => keep i (W.cover_p h)⟩

/-- Three successive strict increases would require three distinct components. -/
theorem no_bad (bad : W.Bad C D) : False := by
  obtain ⟨i, _, E, F, b₁, hi, _⟩ := W.grow bad
  obtain ⟨j, nj, G, H, b₂, hj, keep⟩ := W.grow b₁
  obtain ⟨k, nk, _⟩ := W.grow b₂
  have hij : i ≠ j := by
    rintro rfl
    exact nj hi
  have hik : i ≠ k := by
    rintro rfl
    exact nk (keep _ hi)
  have hjk : j ≠ k := by
    rintro rfl
    exact nk hj
  omega

theorem val_p (hc : W.ok C) : W.val (step C p) = W.val C := by
  cases hp : C.loc p with
  | done y =>
    exact W.same_val (W.mp hc) hc (by simp only [step_mem, hp, act]) (step_loc_ne C W.pt.symm)
  | read s => exact W.same_val (W.mp hc) hc (read_step hp).1 (step_loc_ne C W.pt.symm)
  | put j a s =>
    by_contra h
    obtain ⟨A, B, bad, _⟩ := W.after_change hc hp (Ne.symm h) C
    exact W.no_bad bad

def swap : World P q p t where
  pq := W.pq.symm
  pt := W.qt
  qt := W.pt
  ok := W.ok
  move := by
    intro C r hc hr
    apply W.move hc
    rcases hr with h | h | h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr h)
  finish := W.finish
  val := W.val
  spec := W.spec
  decided := by
    intro C r y hc hr hy
    refine W.decided hc ?_ hy
    rcases hr with h | h | h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr h)

theorem invariant (hc : W.ok C) (l : List (Fin n))
    (hl : ∀ r ∈ l, r = p ∨ r = q ∨ r = t) : W.val (run C l) = W.val C := by
  induction l generalizing C with
  | nil => rfl
  | cons r l ih =>
    have hr := hl r (by simp)
    rw [run_cons, ih (C := step C r) (W.move hc hr) (fun b hb => hl b (List.mem_cons_of_mem _ hb))]
    rcases hr with rfl | rfl | rfl
    · exact W.val_p hc
    · exact W.swap.val_p (C := C) hc
    · exact W.val_t hc

end World

end LemmaU

/-- If three processes output at most one value in every continuation from `H` in which only they move,
then the value is the same for all these continuations. -/
theorem lemmaU {n : ℕ} {I : Type u} {V : Type v} {P : Protocol.{u, v, w} n I V} (hOF : ObstructionFree P)
    (x : Fin n → I) (s₀ : List (Fin n)) {p q t : Fin n} (hpq : p ≠ q) (hpt : p ≠ t) (hqt : q ≠ t)
    (hone : ∀ s : List (Fin n), (∀ r ∈ s, r = p ∨ r = q ∨ r = t) → ∀ a b y z,
      (a = p ∨ a = q ∨ a = t) → (b = p ∨ b = q ∨ b = t) →
      (run (run (start P x) s₀) s).loc a = .done y → (run (run (start P x) s₀) s).loc b = .done z → y = z) :
    ∃ v, ∀ s : List (Fin n), (∀ r ∈ s, r = p ∨ r = q ∨ r = t) → ∀ a y,
      (a = p ∨ a = q ∨ a = t) → (run (run (start P x) s₀) s).loc a = .done y → y = v := by
  classical
  let H := run (start P x) s₀
  let ok := fun C : Cfg P => ∃ s : List (Fin n),
    (∀ r ∈ s, r = p ∨ r = q ∨ r = t) ∧ run H s = C
  have finish : ∀ {C}, ok C → ∀ r, ∃ y, Solo C r y := by
    rintro C ⟨s, _, rfl⟩ r
    have h := hOF x (s₀ ++ s) r
    rw [run_append] at h
    exact h
  let f := fun C : Cfg P => if h : ok C then Classical.choose (finish h t) else x t
  have spec : ∀ {C}, ok C → Solo C t (f C) := by
    intro C hc
    dsimp only [f]
    rw [dif_pos hc]
    exact Classical.choose_spec (finish hc t)
  have move : ∀ {C r}, ok C → (r = p ∨ r = q ∨ r = t) → ok (step C r) := by
    rintro C r ⟨s, hs, rfl⟩ hr
    refine ⟨s ++ [r], ?_, run_append H s [r]⟩
    intro b hb
    rcases List.mem_append.mp hb with h | h
    · exact hs b h
    · rw [List.mem_singleton.mp h]
      exact hr
  have decided : ∀ {C r y}, ok C → (r = p ∨ r = q ∨ r = t) →
      C.loc r = .done y → y = f C := by
    intro C r y hc hr hy
    obtain ⟨m, hm⟩ := spec hc
    obtain ⟨s, hs, rfl⟩ := hc
    have hl : ∀ b ∈ s ++ List.replicate m t, b = p ∨ b = q ∨ b = t := by
      intro b hb
      rcases List.mem_append.mp hb with h | h
      · exact hs b h
      · exact .inr (.inr (List.eq_of_mem_replicate h))
    apply hone _ hl r t _ _ hr (.inr (.inr rfl))
    · rw [run_append]
      exact run_done _ _ hy
    · rw [run_append]
      exact hm
  let W : LemmaU.World P p q t :=
    ⟨hpq, hpt, hqt, ok, move, finish, f, spec, decided⟩
  have hH : W.ok H := ⟨[], by simp, rfl⟩
  refine ⟨f H, ?_⟩
  intro s hs a y ha hy
  have hc : ok (run H s) := ⟨s, hs, rfl⟩
  exact (decided hc ha hy).trans (W.invariant hH s hs)


end SetAgreement
