import Mathlib
import CdsBcastMsg
import CongestCode

/-!
# The connection step in broadcast CONGEST

`alg` is the connection step of the broadcast CONGEST algorithm with messages of `K` slots. Its
input at a vertex is whether it lies in `T` and its rank. Round 0 sends membership in `T`, after
which every vertex knows its centre; round 1 sends membership, centre and rank; rounds
`2, …, I + 1` are the iterations of the tables, with every vertex sending the finite entries of
its tables with fewer than `L` crossing edges; in round `I + 2` every vertex takes the table of its
centre, and in round `I + 3` the table of the centre of every neighbour. A vertex outputs `true`
when it lies in `T` or is an end of a crossing edge that the tables keep.

* `alg_out`: after `I + 4` rounds the output is membership in `sC`, for `I = 3 L - 2`, when the
  finite entries of every table fit into `K` slots and the ranks are at most `R`.
-/

namespace CdsBcast

open SimpleGraph Finset CdsConnect CdsLocal CdsCongest CdsTables CdsTabRec CdsBcastCore
  CdsBcastMsg CongestCode
open Classical

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
variable (id : V → ℕ) (L R K I : ℕ)

/-- Message slots. -/
abbrev Slot (V : Type) (L R : ℕ) := (Bool × V × Fin (R + 1)) ⊕ Ent V L R

/-- Messages. -/
abbrev Mess (V : Type) (L R K : ℕ) := Fin K → Option (Slot V L R)

/-- The state of a vertex. -/
structure St (V : Type) where
  tb : Bool
  rv : ℕ
  c : ℕ
  cv : V
  nT : V → Option Bool
  nI : V → Option (Bool × V × ℕ)
  rk : V → Option ℕ
  tab : S3 → V × S3 → ℕ → Val
  ctab : S3 → V × S3 → ℕ → Val
  nct : V → S3 → V × S3 → ℕ → Val

variable {L R K}

/-- A message carrying one value in every slot. -/
def infoMsg (x : Bool × V × Fin (R + 1)) : Mess V L R K := fun _ => some (Sum.inl x)

/-- The value carried by an information message. -/
noncomputable def infoOf (m : Mess V L R K) : Option (Bool × V × Fin (R + 1)) :=
  if hx : ∃ x j, m j = some (Sum.inl x) then some (Classical.choose hx) else none

/-- The entries of a message. -/
def ents (m : Mess V L R K) : Fin K → Option (Ent V L R) :=
  fun j => match m j with
    | some (Sum.inr e) => some e
    | _ => none

variable (L R K)

/-- A table as a message. -/
noncomputable def tabMsg (tb : S3 → V × S3 → ℕ → Val) (rk : V → ℕ) : Mess V L R K :=
  fun j => (encT id L R K tb rk j).map Sum.inr

variable {L R K}

theorem infoOf_infoMsg (hK : 0 < K) (x : Bool × V × Fin (R + 1)) :
    infoOf (infoMsg (L := L) (K := K) x) = some x := by
  unfold infoOf
  have hx : ∃ x' j, infoMsg (L := L) (K := K) x j = some (Sum.inl x') := ⟨x, ⟨0, hK⟩, rfl⟩
  rw [dif_pos hx]
  have hs := Classical.choose_spec hx
  generalize Classical.choose hx = y at hs ⊢
  obtain ⟨j, hj⟩ := hs
  simp only [infoMsg, Option.some.injEq, Sum.inl.injEq] at hj
  rw [hj]

theorem ents_tabMsg (tb : S3 → V × S3 → ℕ → Val) (rk : V → ℕ) :
    ents (tabMsg id L R K tb rk) = encT id L R K tb rk := by
  funext j
  simp only [ents, tabMsg]
  cases encT id L R K tb rk j <;> rfl

/-! ## The local view of a vertex -/

/-- `T` as seen from `v`. -/
noncomputable def Tl (st : St V) (v : V) : Finset V :=
  Finset.univ.filter (fun w => if w = v then st.tb = true else (st.nI w).map Prod.fst = some true)

/-- The centres as seen from `v`. -/
def ctrl (st : St V) (v : V) : V → V :=
  fun w => if w = v then st.cv else ((st.nI w).map (fun x => x.2.1)).getD w

/-- The graph as seen from `v`. -/
def Gl (st : St V) (v : V) : SimpleGraph V :=
  SimpleGraph.fromRel (fun a b => a = v ∧ (st.nI b).isSome)

/-- The centre computed from the memberships of the neighbours. -/
noncomputable def cvOf (v : V) (tb : Bool) (nT : V → Option Bool) : V :=
  if tb = true then v else if ∃ a, nT a = some true then Classical.epsilon (fun a => nT a = some true)
  else v

/-- The ranks received with the entries of the neighbours. -/
noncomputable def recvRk (m : V → Option (Mess V L R K)) (x : V) : Option ℕ :=
  if hx : ∃ w msg, m w = some msg ∧ (rkT L R K (ents msg) x).isSome then
    rkT L R K (ents (Classical.choose (Classical.choose_spec hx))) x
  else none

/-- The tables of the neighbours. -/
noncomputable def recvTab (m : V → Option (Mess V L R K)) : V × S3 → V × S3 → ℕ → Val :=
  fun r q h => match m r.1 with
    | some msg => decT id L R K (ents msg) r.2 q h
    | none => ⊤

/-- One iteration of the tables at `v`. -/
noncomputable def newTab (st : St V) (v : V) (m : V → Option (Mess V L R K)) :
    S3 → V × S3 → ℕ → Val :=
  fun s q h => if h < L then
    (if (if q.1 = v then st.rv else (recvRk m q.1).getD 0) ≤ st.rv
      then body (Gl st v) (Tl st v) (ctrl st v) id (recvTab id m) (v, s) q h else ⊤)
    else ⊤

/-- The deletion rule with two tables. -/
def DelL (A B : V × S3 → ℕ → Val) (κ : Key) : Prop :=
  ∃ (m : V) (t : S3) (h₁ h₂ : ℕ), h₁ + h₂ + 1 ≤ L ∧
    max (A (m, t) h₁) (B (m, flip t) h₂) < ((κ : WithBot Key) : Val)

variable (L R K)

/-- The connection step in broadcast CONGEST. -/
noncomputable def alg : TAlg V (Bool × ℕ) (St V) (Mess V L R K) where
  init v i := ⟨i.1, i.2, 0, v, fun _ => none, fun _ => none, fun _ => none, fun _ _ _ => ⊤,
    fun _ _ _ => ⊤, fun _ _ _ _ => ⊤⟩
  send v st _ :=
    if st.c = 0 then infoMsg (st.tb, v, 0)
    else if st.c = 1 then infoMsg (st.tb, st.cv, ⟨st.rv % (R + 1), Nat.mod_lt _ (Nat.succ_pos R)⟩)
    else if st.c < I + 3 then tabMsg id L R K st.tab (fun x => (st.rk x).getD 0)
    else if st.c = I + 3 then tabMsg id L R K st.ctab (fun _ => 0)
    else fun _ => none
  step v st m :=
    if st.c = 0 then
      let nT : V → Option Bool := fun w => (m w).bind (fun msg => (infoOf msg).map Prod.fst)
      { st with c := 1, nT := nT, cv := cvOf v st.tb nT }
    else if st.c = 1 then
      { st with
        c := 2,
        nI := fun w => (m w).bind (fun msg => (infoOf msg).map (fun x => (x.1, x.2.1, x.2.2.1))),
        rk := fun x => if x = v then some st.rv else none,
        tab := fun s q h => if h < L ∧ (v, s) = q ∧ h = 0 then ((⊥ : WithBot Key) : Val) else ⊤ }
    else if st.c < I + 2 then
      { st with
        c := st.c + 1,
        rk := fun x => if x = v then some st.rv else recvRk m x,
        tab := newTab id st v m }
    else if st.c = I + 2 then
      { st with
        c := st.c + 1,
        ctab := if st.cv = v then st.tab else
          (match m st.cv with
            | some msg => decT id L R K (ents msg)
            | none => fun _ _ _ => ⊤) }
    else if st.c = I + 3 then
      { st with
        c := st.c + 1,
        nct := fun w => match m w with
          | some msg => decT id L R K (ents msg)
          | none => fun _ _ _ => ⊤ }
    else st
  out v st := decide (v ∈ Tl st v ∨ ∃ w, (st.nI w).isSome ∧ ctrl st v v ≠ ctrl st v w ∧
    (¬ DelL (L := L) (st.ctab .C) (st.nct w .C) (key5 (Tl st v) (ctrl st v) id (v, w)) ∨
     ¬ DelL (L := L) (st.nct w .C) (st.ctab .C) (key5 (Tl st v) (ctrl st v) id (w, v))))

theorem alg_broadcast : (alg id L R K I).IsBroadcast := fun _ _ _ _ => rfl

/-! ## Correctness -/

section Correct

variable (G : SimpleGraph V) (inp : V → Bool × ℕ)

/-- The set `T` given by the inputs. -/
noncomputable def Tg : Finset V := Finset.univ.filter (fun v => (inp v).1 = true)

/-- The ranks given by the inputs. -/
def rg : V → ℕ := fun v => (inp v).2

/-- The centres. -/
noncomputable def cg : V → V := ctrL G (Tg inp)

/-- A table restricted to fewer than `L` crossing edges. -/
noncomputable def rt (i : ℕ) (w : V) : S3 → V × S3 → ℕ → Val :=
  fun s q h => if h < L then tab G (Tg inp) (cg G inp) id (rg inp) i (w, s) q h else ⊤

theorem mem_Tg (v : V) : v ∈ Tg inp ↔ (inp v).1 = true := by simp [Tg]

theorem cvOf_eq (v : V) (nT : V → Option Bool)
    (hnT : ∀ w, nT w = if G.Adj w v then some (inp w).1 else none) :
    cvOf v (inp v).1 nT = cg G inp v := by
  have hp : ∀ a, nT a = some true ↔ (a ∈ Tg inp ∧ G.Adj v a) := by
    intro a
    rw [hnT a, mem_Tg]
    by_cases h : G.Adj a v
    · simp [h, h.symm]
    · have h2 : ¬ G.Adj v a := fun h' => h h'.symm
      simp [h, h2]
  have hfun : (fun a => nT a = some true) = (fun a => a ∈ Tg inp ∧ G.Adj v a) :=
    funext fun a => propext (hp a)
  unfold cvOf cg ctrL
  by_cases hv : (inp v).1 = true
  · rw [if_pos hv, if_pos ((mem_Tg inp v).mpr hv)]
  · rw [if_neg hv, if_neg (fun h => hv ((mem_Tg inp v).mp h))]
    by_cases hex : ∃ a, nT a = some true
    · have hex' : ∃ a ∈ Tg inp, G.Adj v a := by
        obtain ⟨a, ha⟩ := hex
        exact ⟨a, ((hp a).mp ha).1, ((hp a).mp ha).2⟩
      rw [if_pos hex, if_pos hex', hfun]
    · have hex' : ¬ ∃ a ∈ Tg inp, G.Adj v a := by
        rintro ⟨a, ha, hadj⟩
        exact hex ⟨a, (hp a).mpr ⟨ha, hadj⟩⟩
      rw [if_neg hex, if_neg hex']

/-- What a vertex knows after round 1. -/
structure Known (st : St V) (v : V) : Prop where
  tb : st.tb = (inp v).1
  rv : st.rv = (inp v).2
  cv : st.cv = cg G inp v
  nI : ∀ w, st.nI w = if G.Adj w v then some ((inp w).1, cg G inp w, (inp w).2) else none

theorem agree_of_known {st : St V} {v : V} (hk : Known G inp st v) :
    AgreeAt G (Tg inp) (cg G inp) (Gl st v) (Tl st v) (ctrl st v) v := by
  have hnI : ∀ w, (st.nI w).isSome ↔ G.Adj v w := by
    intro w; rw [hk.nI w]; by_cases h : G.Adj w v <;> simp [h, G.adj_comm v w]
  refine ⟨fun w => ?_, ?_, fun w hw => ?_, ?_, fun w hw => ?_⟩
  · simp only [Gl, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨hne, ⟨-, h⟩ | ⟨rfl, -⟩⟩
      · exact (hnI w).mp h
      · exact absurd rfl hne
    · intro h
      exact ⟨h.ne, Or.inl ⟨trivial, (hnI w).mpr h⟩⟩
  · simp [Tl, hk.tb, mem_Tg]
  · simp only [Tl, Finset.mem_filter, Finset.mem_univ, true_and, if_neg hw.ne', hk.nI w,
      if_pos hw.symm, mem_Tg]
    simp
  · simp [ctrl, hk.cv]
  · simp [ctrl, hw.ne', hk.nI w, hw.symm]

/-- The state after round `i + 2`, for `i ≤ I`. -/
structure Inv (i : ℕ) (st : St V) (v : V) : Prop where
  known : Known G inp st v
  c : st.c = i + 2
  tab : st.tab = rt id L G inp i v
  rk1 : ∀ x y, st.rk x = some y → y = (inp x).2
  rk2 : ∀ x, (∃ s t h, h < L ∧ rt id L G inp i v s (x, t) h < ⊤) → (st.rk x).isSome

theorem send_one (v w : V) (st : St V) (h : st.c = 1) :
    (alg id L R K I).send v st w = infoMsg (L := L) (K := K)
      (st.tb, st.cv, ⟨st.rv % (R + 1), Nat.mod_lt _ (Nat.succ_pos R)⟩) := by
  simp only [alg]
  rw [if_neg (by omega), if_pos h]

theorem send_tab (v w : V) (st : St V) (h2 : 2 ≤ st.c) (h3 : st.c < I + 3) :
    (alg id L R K I).send v st w = tabMsg id L R K st.tab (fun x => (st.rk x).getD 0) := by
  simp only [alg]
  rw [if_neg (by omega), if_neg (by omega), if_pos h3]

theorem step_mid (v : V) (st : St V) (m : V → Option (Mess V L R K)) (h2 : 2 ≤ st.c)
    (h3 : st.c < I + 2) :
    (alg id L R K I).step v st m = { st with
      c := st.c + 1
      rk := fun x => if x = v then some st.rv else recvRk m x
      tab := newTab id st v m } := by
  simp only [alg]
  rw [if_neg (by omega), if_neg (by omega), if_pos h3]

theorem send_ctab (v w : V) (st : St V) (h : st.c = I + 3) :
    (alg id L R K I).send v st w = tabMsg id L R K st.ctab (fun _ => 0) := by
  simp only [alg]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h]

theorem step_I2 (v : V) (st : St V) (m : V → Option (Mess V L R K)) (h : st.c = I + 2) :
    (alg id L R K I).step v st m = { st with
      c := st.c + 1
      ctab := if st.cv = v then st.tab else
        (match m st.cv with
          | some msg => decT id L R K (ents msg)
          | none => fun _ _ _ => ⊤) } := by
  simp only [alg]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h]

theorem step_I3 (v : V) (st : St V) (m : V → Option (Mess V L R K)) (h : st.c = I + 3) :
    (alg id L R K I).step v st m = { st with
      c := st.c + 1
      nct := fun w => match m w with
        | some msg => decT id L R K (ents msg)
        | none => fun _ _ _ => ⊤ } := by
  simp only [alg]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h]

theorem run_one (hK : 0 < K) (v : V) :
    ((alg id L R K I).run G inp 1 v).c = 1 ∧ ((alg id L R K I).run G inp 1 v).tb = (inp v).1 ∧
    ((alg id L R K I).run G inp 1 v).rv = (inp v).2 ∧
    ((alg id L R K I).run G inp 1 v).cv = cg G inp v ∧
    ∀ w, ((alg id L R K I).run G inp 1 v).nT w = if G.Adj w v then some (inp w).1 else none := by
  have hnT : ∀ w, ((alg id L R K I).run G inp 1 v).nT w =
      if G.Adj w v then some (inp w).1 else none := by
    intro w
    simp only [TAlg.run, alg, if_pos]
    by_cases h : G.Adj w v <;> simp [h, infoOf_infoMsg hK]
  refine ⟨rfl, rfl, rfl, ?_, hnT⟩
  rw [← cvOf_eq G inp v _ hnT]
  rfl

theorem step_one (v : V) (st : St V) (m : V → Option (Mess V L R K)) (h : st.c = 1) :
    (alg id L R K I).step v st m = { st with
      c := 2
      nI := fun w => (m w).bind (fun msg => (infoOf msg).map (fun x => (x.1, x.2.1, x.2.2.1)))
      rk := fun x => if x = v then some st.rv else none
      tab := fun s q h => if h < L ∧ (v, s) = q ∧ h = 0 then ((⊥ : WithBot Key) : Val) else ⊤ } := by
  show (if _ then _ else _ : St V) = _
  rw [if_neg (by omega), if_pos h]

theorem known_two (hK : 0 < K) (hR : ∀ v, (inp v).2 ≤ R) (v : V) :
    Known G inp ((alg id L R K I).run G inp 2 v) v ∧ ((alg id L R K I).run G inp 2 v).c = 2 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := run_one id L R K I G inp hK v
  have hc : ∀ u, ((alg id L R K I).run G inp 1 u).c = 1 := fun u => (run_one id L R K I G inp hK u).1
  have e : (alg id L R K I).run G inp 2 v = (alg id L R K I).step v ((alg id L R K I).run G inp 1 v)
      (fun w => if G.Adj w v then some ((alg id L R K I).send w ((alg id L R K I).run G inp 1 w) v)
        else none) := rfl
  rw [e, step_one id L R K I v _ _ h1]
  refine ⟨⟨h2, h3, h4, fun w => ?_⟩, rfl⟩
  dsimp only
  by_cases hw : G.Adj w v
  · obtain ⟨-, hw2, hw3, hw4, -⟩ := run_one id L R K I G inp hK w
    have hsend : (alg id L R K I).send w ((alg id L R K I).run G inp 1 w) v =
        infoMsg (L := L) (K := K) ((inp w).1, cg G inp w,
          ⟨(inp w).2 % (R + 1), Nat.mod_lt _ (Nat.succ_pos R)⟩) := by
      rw [send_one id L R K I w v _ (hc w)]
      simp only [hw2, hw3, hw4]
    simp only [hw, if_true, Option.bind_some, hsend, infoOf_infoMsg hK, Option.map_some]
    simp [Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hR w))]
  · simp [hw]

theorem exists_of_body_ne_top {T : Finset V} {ctr : V → V} (f : V × S3 → V × S3 → ℕ → Val)
    {v : V} {s : S3} {q : V × S3} {h : ℕ} (hq : (v, s) ≠ q) (hb : body G T ctr id f (v, s) q h ≠ ⊤) :
    ∃ r : V × S3, G.Adj v r.1 ∧ ∃ h' ≤ h, f r q h' ≠ ⊤ := by
  by_contra hc
  push_neg at hc
  exact hb (body_top id f hq h hc)

theorem rt_lt_top {i : ℕ} {w : V} {s : S3} {q : V × S3} {h : ℕ}
    (hf : rt id L G inp i w s q h < ⊤) :
    h < L ∧ tab G (Tg inp) (cg G inp) id (rg inp) i (w, s) q h < ⊤ := by
  unfold rt at hf
  split_ifs at hf with hh
  · exact ⟨hh, hf⟩
  · exact absurd hf (lt_irrefl _)

theorem rt_code (i : ℕ) (w : V) :
    ∀ s q h, rt id L G inp i w s q h < ⊤ → ∃ c : Code V, valOf id c = rt id L G inp i w s q h := by
  intro s q h hf
  exact code_exists id (tab_val G (Tg inp) (cg G inp) id (rg inp) i (w, s) q h |> fun hv => by
    unfold rt; split_ifs
    · exact hv
    · exact Or.inl rfl) hf

theorem recvRk_spec (m : V → Option (Mess V L R K)) (x : V) (y : ℕ) (h : recvRk m x = some y) :
    ∃ w msg, m w = some msg ∧ rkT L R K (ents msg) x = some y := by
  unfold recvRk at h
  split_ifs at h with hx
  exact ⟨_, _, (Classical.choose_spec (Classical.choose_spec hx)).1, h⟩

/-- One iteration of the tables. -/
theorem inv_step (hR : ∀ v, (inp v).2 ≤ R)
    (hKey : ∀ j ≤ I, ∀ w, (keys L (rt id L G inp j w)).card ≤ K) {i : ℕ} (hi : i < I)
    (h : ∀ u, Inv id L G inp i ((alg id L R K I).run G inp (i + 2) u) u) (v : V) :
    Inv id L G inp (i + 1) ((alg id L R K I).run G inp (i + 3) v) v := by
  set S := (alg id L R K I).run G inp (i + 2) with hS
  set msgs : V → Option (Mess V L R K) := fun w =>
    if G.Adj w v then some ((alg id L R K I).send w (S w) v) else none with hmsgs
  have hsend : ∀ w, (alg id L R K I).send w (S w) v =
      tabMsg id L R K (rt id L G inp i w) (fun x => ((S w).rk x).getD 0) := by
    intro w
    have hc : (S w).c = i + 2 := (h w).c
    rw [send_tab id L R K I w v (S w) (by omega) (by omega), (h w).tab]
  have hrun : (alg id L R K I).run G inp (i + 3) v =
      { S v with
        c := (S v).c + 1
        rk := fun x => if x = v then some (S v).rv else recvRk msgs x
        tab := newTab id (S v) v msgs } := by
    have hc : (S v).c = i + 2 := (h v).c
    show (alg id L R K I).step v (S v) msgs = _
    exact step_mid id L R K I v (S v) msgs (by omega) (by omega)
  have hmw : ∀ w, G.Adj w v → msgs w = some (tabMsg id L R K (rt id L G inp i w)
      (fun x => ((S w).rk x).getD 0)) := by
    intro w hw
    simp only [hmsgs]
    rw [if_pos hw, hsend]
  -- decoding the tables of the neighbours
  have hdec : ∀ w, G.Adj w v → ∀ s q h', decT id L R K (ents (tabMsg id L R K (rt id L G inp i w)
      (fun x => ((S w).rk x).getD 0))) s q h' = rt id L G inp i w s q h' := by
    intro w _ s q h'
    rw [ents_tabMsg, decT_encT (hKey i hi.le w) (rt_code id L G inp i w)]
    unfold rt; split_ifs <;> rfl
  have hrecv : ∀ r : V × S3, G.Adj v r.1 → ∀ q h', recvTab id msgs r q h' = rt id L G inp i r.1 r.2 q h' := by
    intro r hr q h'
    simp only [recvTab, hmw r.1 hr.symm]
    exact hdec r.1 hr.symm r.2 q h'
  -- ranks received
  have hrk1 : ∀ x y, recvRk msgs x = some y → y = (inp x).2 := by
    intro x y hy
    obtain ⟨w, msg, hm, hy⟩ := recvRk_spec L R K msgs x y hy
    have hw : G.Adj w v := by
      by_contra hn
      have hn' : msgs w = none := by simp only [hmsgs]; rw [if_neg hn]
      rw [hn'] at hm; exact absurd hm (by simp)
    rw [hmw w hw, Option.some.injEq] at hm
    rw [← hm, ents_tabMsg] at hy
    obtain ⟨⟨e₀, he₀, hx₀⟩, hy'⟩ := (rkT_encT (id := id) (R := R) (hKey i hi.le w) x).1 y hy
    have hfin := (Finset.mem_filter.mp he₀).2
    rw [hx₀] at hfin
    have hsome := (h w).rk2 x ⟨e₀.1, e₀.2.2.1, e₀.2.2.2.1, e₀.2.2.2.2, hfin⟩
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hsome
    rw [hy', hz, Option.getD_some, (h w).rk1 x z hz]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hR x))
  have hrk2 : ∀ x, (∃ r : V × S3, G.Adj v r.1 ∧ ∃ t h', h' < L ∧ rt id L G inp i r.1 r.2 (x, t) h' < ⊤) →
      (recvRk msgs x).isSome := by
    rintro x ⟨r, hr, t, h', hh', hf⟩
    have hsome := (rkT_encT (id := id) (R := R) (hKey i hi.le r.1) (rk := fun x => ((S r.1).rk x).getD 0)
      x).2 ⟨r.2, t, h', hh', hf⟩
    have hx : ∃ w msg, msgs w = some msg ∧ (rkT L R K (ents msg) x).isSome :=
      ⟨r.1, _, hmw r.1 hr.symm, by rw [ents_tabMsg]; exact hsome⟩
    unfold recvRk
    rw [dif_pos hx]
    exact (Classical.choose_spec (Classical.choose_spec hx)).2
  -- the rank of a target with a finite body
  have hbody : ∀ s q h', h' < L → q.1 ≠ v →
      body G (Tg inp) (cg G inp) id (tab G (Tg inp) (cg G inp) id (rg inp) i) (v, s) q h' ≠ ⊤ →
      recvRk msgs q.1 = some (inp q.1).2 := by
    intro s q h' hh' hqv hb
    obtain ⟨r, hr, h'', hle, hne⟩ := exists_of_body_ne_top id G _ (fun e => hqv (by rw [← e])) hb
    have hfin : rt id L G inp i r.1 r.2 (q.1, q.2) h'' < ⊤ := by
      unfold rt; rw [if_pos (by omega)]; exact lt_top_iff_ne_top.mpr hne
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hrk2 q.1 ⟨r, hr, q.2, h'', by omega, hfin⟩)
    rw [hy, hrk1 _ _ hy]
  have hk := (h v).known
  have ha := agree_of_known G inp hk
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hrun]; exact ⟨hk.tb, hk.rv, hk.cv, hk.nI⟩
  · rw [hrun]; show (S v).c + 1 = _; rw [(h v).c]
  · rw [hrun]
    funext s q h'
    show newTab id (S v) v msgs s q h' = _
    unfold newTab rt
    by_cases hh : h' < L
    · rw [if_pos hh, if_pos hh, tab_succ, body_congr id ha (tab G (Tg inp) (cg G inp) id (rg inp) i)
        (recvTab id msgs) s q h' (fun r hr h'' hle => by
          rw [hrecv r hr q h'']; unfold rt; rw [if_pos (by omega)])]
      rw [hk.rv]
      apply ite_rank
      intro hb
      by_cases hqv : q.1 = v
      · rw [if_pos hqv, hqv]; try rfl
      · rw [if_neg hqv, hbody s q h' hh hqv hb]; rfl
    · rw [if_neg hh, if_neg hh]
  · rw [hrun]
    intro x y hy
    simp only at hy
    split_ifs at hy with hxv
    · cases hy; rw [hxv, hk.rv]
    · exact hrk1 x y hy
  · rw [hrun]
    rintro x ⟨s, t, h', hh', hf⟩
    simp only
    split_ifs with hxv
    · rfl
    · obtain ⟨-, hf'⟩ := rt_lt_top id L G inp hf
      rw [tab_succ] at hf'
      split_ifs at hf' with hρ
      · rw [hbody s (x, t) h' hh' hxv (ne_of_lt hf')]; rfl
      · exact absurd hf' (lt_irrefl _)

theorem inv_zero (hK : 0 < K) (hR : ∀ v, (inp v).2 ≤ R) (v : V) :
    Inv id L G inp 0 ((alg id L R K I).run G inp 2 v) v := by
  obtain ⟨hk, hc⟩ := known_two id L R K I G inp hK hR v
  have h1 := (run_one id L R K I G inp hK v).1
  have htab : ((alg id L R K I).run G inp 2 v).tab =
      fun s q h => if h < L ∧ (v, s) = q ∧ h = 0 then ((⊥ : WithBot Key) : Val) else ⊤ := by
    show (if _ then _ else _ : St V).tab = _
    rw [if_neg (by rw [h1]; omega), if_pos h1]
  have hrk : ((alg id L R K I).run G inp 2 v).rk =
      fun x => if x = v then some ((alg id L R K I).run G inp 1 v).rv else none := by
    show (if _ then _ else _ : St V).rk = _
    rw [if_neg (by rw [h1]; omega), if_pos h1]
  have hrv : ((alg id L R K I).run G inp 1 v).rv = (inp v).2 := (run_one id L R K I G inp hK v).2.2.1
  refine ⟨hk, hc, ?_, ?_, ?_⟩
  · rw [htab]
    funext s q h
    unfold rt
    rw [tab_zero]
    by_cases hh : h < L
    · rw [if_pos hh]
      by_cases hq : (v, s) = q ∧ h = 0
      · rw [if_pos ⟨hh, hq⟩, if_pos ⟨hq.1, hq.2, by rw [← hq.1]⟩]
      · rw [if_neg (fun h' => hq ⟨h'.2.1, h'.2.2⟩), if_neg (fun h' => hq ⟨h'.1, h'.2.1⟩)]
    · rw [if_neg (fun h' => hh h'.1), if_neg hh]
  · rw [hrk]
    intro x y hy
    simp only at hy
    split_ifs at hy with hxv
    · cases hy; rw [hxv, hrv]
  · rw [hrk]
    rintro x ⟨s, t, h, hh, hf⟩
    obtain ⟨-, hf'⟩ := rt_lt_top id L G inp hf
    rw [tab_zero] at hf'
    split_ifs at hf' with hq
    · simp only
      rw [if_pos (by have := congrArg Prod.fst hq.1; exact this.symm)]
      rfl
    · exact absurd hf' (lt_irrefl _)

theorem inv_all (hK : 0 < K) (hR : ∀ v, (inp v).2 ≤ R)
    (hKey : ∀ j ≤ I, ∀ w, (keys L (rt id L G inp j w)).card ≤ K) :
    ∀ i ≤ I, ∀ u, Inv id L G inp i ((alg id L R K I).run G inp (i + 2) u) u := by
  intro i
  induction i with
  | zero => intro _ u; exact inv_zero id L R K I G inp hK hR u
  | succ i ih => intro hi u; exact inv_step id L R K I G inp hR hKey (by omega) (ih (by omega)) u

/-- The state after the two relay rounds. -/
structure Fin4 (st : St V) (v : V) : Prop where
  known : Known G inp st v
  ctab : st.ctab = rt id L G inp I (cg G inp v)
  nct : ∀ w, G.Adj w v → st.nct w = rt id L G inp I (cg G inp w)

theorem fin_relay (hK : 0 < K) (hR : ∀ v, (inp v).2 ≤ R)
    (hdom : ∀ x, x ∉ Tg inp → ∃ a, a ∈ Tg inp ∧ G.Adj x a)
    (hKey : ∀ j ≤ I, ∀ w, (keys L (rt id L G inp j w)).card ≤ K) (v : V) :
    Fin4 id L I G inp ((alg id L R K I).run G inp (I + 4) v) v := by
  have hI := inv_all id L R K I G inp hK hR hKey I le_rfl
  -- after round I + 2
  set S := (alg id L R K I).run G inp (I + 2) with hS
  have h3 : ∀ u, ((alg id L R K I).run G inp (I + 3) u).ctab = rt id L G inp I (cg G inp u) ∧
      Known G inp ((alg id L R K I).run G inp (I + 3) u) u ∧
      ((alg id L R K I).run G inp (I + 3) u).c = I + 3 := by
    intro u
    have hc := (hI u).c
    have hk := (hI u).known
    have hrun : (alg id L R K I).run G inp (I + 3) u =
        { S u with
          c := (S u).c + 1
          ctab := if (S u).cv = u then (S u).tab else
            (match (if G.Adj (S u).cv u then some ((alg id L R K I).send (S u).cv (S (S u).cv) u)
                else none) with
              | some msg => decT id L R K (ents msg)
              | none => fun _ _ _ => ⊤) } := by
      show (alg id L R K I).step u (S u) _ = _
      exact step_I2 id L R K I u (S u) _ (by omega)
    rw [hrun]
    refine ⟨?_, ⟨hk.tb, hk.rv, hk.cv, hk.nI⟩, by show (S u).c + 1 = _; omega⟩
    show (if (S u).cv = u then (S u).tab else _) = _
    rw [hk.cv]
    by_cases hcu : cg G inp u = u
    · rw [if_pos hcu, (hI u).tab, hcu]
    · rw [if_neg hcu]
      have huT : u ∉ Tg inp := fun h' => hcu (ctrL_fix h')
      have hadj : G.Adj u (cg G inp u) := (ctrL_spec huT (hdom u huT)).2
      rw [if_pos hadj.symm]
      have hc' := (hI (cg G inp u)).c
      have hsend : (alg id L R K I).send (cg G inp u) (S (cg G inp u)) u =
          tabMsg id L R K (rt id L G inp I (cg G inp u))
            (fun x => ((S (cg G inp u)).rk x).getD 0) := by
        rw [send_tab id L R K I _ _ _ (by omega) (by omega), (hI (cg G inp u)).tab]
      simp only [hsend]
      funext s q h
      rw [ents_tabMsg, decT_encT (hKey I le_rfl _) (rt_code id L G inp I _)]
      unfold rt; split_ifs <;> rfl
  set S3' := (alg id L R K I).run G inp (I + 3) with hS3
  have hrun : (alg id L R K I).run G inp (I + 4) v =
      { S3' v with
        c := (S3' v).c + 1,
        nct := fun w => match (if G.Adj w v then some ((alg id L R K I).send w (S3' w) v) else none) with
          | some msg => decT id L R K (ents msg)
          | none => fun _ _ _ => ⊤ } := by
    have hc := (h3 v).2.2
    show (alg id L R K I).step v (S3' v) _ = _
    exact step_I3 id L R K I v (S3' v) _ (by omega)
  rw [hrun]
  obtain ⟨hct, hk, -⟩ := h3 v
  refine ⟨⟨hk.tb, hk.rv, hk.cv, hk.nI⟩, hct, fun w hw => ?_⟩
  show (match (if G.Adj w v then some ((alg id L R K I).send w (S3' w) v) else none) with
    | some msg => decT id L R K (ents msg)
    | none => fun _ _ _ => ⊤) = _
  rw [if_pos hw]
  have hcw := (h3 w).2.2
  have hsend : (alg id L R K I).send w (S3' w) v =
      tabMsg id L R K (rt id L G inp I (cg G inp w)) (fun _ => 0) := by
    rw [send_ctab id L R K I _ _ _ (by omega), (h3 w).1]
  simp only [hsend]
  funext s q h
  rw [ents_tabMsg, decT_encT (hKey I le_rfl _) (rt_code id L G inp I _)]
  unfold rt; split_ifs <;> rfl

theorem key5_local {st : St V} {v w : V} (hk : Known G inp st v) (hw : G.Adj v w) :
    key5 (Tl st v) (ctrl st v) id (v, w) = key5 (Tg inp) (cg G inp) id (v, w) ∧
    key5 (Tl st v) (ctrl st v) id (w, v) = key5 (Tg inp) (cg G inp) id (w, v) := by
  have ha := agree_of_known G inp hk
  constructor <;>
  · simp only [key5, tri, cost, ha.memv, ha.memw w hw, ha.ctrv, ha.ctrw w hw]
    split_ifs <;> rfl

/-- The output after `I + 4` rounds is membership in `sC`. -/
theorem alg_out (hK : 0 < K) (hR : ∀ v, (inp v).2 ≤ R)
    (hdom : ∀ x, x ∉ Tg inp → ∃ a, a ∈ Tg inp ∧ G.Adj x a)
    (hKey : ∀ j ≤ I, ∀ w, (keys L (rt id L G inp j w)).card ≤ K) (hI : I = 3 * L - 2) (v : V) :
    (alg id L R K I).out v ((alg id L R K I).run G inp (I + 4) v) =
      decide (v ∈ sC G (Tg inp) (cg G inp) id L) := by
  have hf := fin_relay id L R K I G inp hK hR hdom hKey v
  set st := (alg id L R K I).run G inp (I + 4) v
  have hk := hf.known
  have ha := agree_of_known G inp hk
  have hfix : ∀ u ∈ Tg inp, cg G inp u = u := fun u hu => ctrL_fix hu
  have hctr : ∀ u, cg G inp u ∈ Tg inp := by
    intro u
    by_cases hu : u ∈ Tg inp
    · rw [hfix u hu]; exact hu
    · exact (ctrL_spec hu (hdom u hu)).1
  have hadj : ∀ u ∉ Tg inp, G.Adj u (cg G inp u) := fun u hu => (ctrL_spec hu (hdom u hu)).2
  have hnI : ∀ w, (st.nI w).isSome ↔ G.Adj v w := by
    intro w; rw [hk.nI w]; by_cases h : G.Adj w v <;> simp [h, G.adj_comm v w]
  -- the local deletion rule is the deletion rule with tables
  have hdel : ∀ w, G.Adj v w →
      ((DelL (L := L) (st.ctab .C) (st.nct w .C) (key5 (Tl st v) (ctrl st v) id (v, w)) ↔
        DelC G (Tg inp) (cg G inp) id L (v, w)) ∧
       (DelL (L := L) (st.nct w .C) (st.ctab .C) (key5 (Tl st v) (ctrl st v) id (w, v)) ↔
        DelC G (Tg inp) (cg G inp) id L (w, v))) := by
    intro w hw
    obtain ⟨k1, k2⟩ := key5_local id G inp hk hw
    rw [k1, k2, hf.ctab, hf.nct w hw.symm,
      ← delF_iff_delC G (Tg inp) (cg G inp) id (rg inp) hfix hctr hadj L v w,
      ← delF_iff_delC G (Tg inp) (cg G inp) id (rg inp) hfix hctr hadj L w v, ← hI]
    have hrt : ∀ (a : V) (m : V) (t : S3) (h : ℕ), h < L →
        rt id L G inp I a .C (m, t) h = tab G (Tg inp) (cg G inp) id (rg inp) I (a, .C) (m, t) h :=
      fun a m t h hh => by unfold rt; rw [if_pos hh]
    constructor
    · constructor
      · rintro ⟨m, t, h₁, h₂, hL, hlt⟩
        refine ⟨m, t, h₁, h₂, hL, ?_⟩
        rwa [hrt _ _ _ _ (by omega), hrt _ _ _ _ (by omega)] at hlt
      · rintro ⟨m, t, h₁, h₂, hL, hlt⟩
        refine ⟨m, t, h₁, h₂, hL, ?_⟩
        rwa [hrt _ _ _ _ (by omega), hrt _ _ _ _ (by omega)]
    · constructor
      · rintro ⟨m, t, h₁, h₂, hL, hlt⟩
        refine ⟨m, t, h₁, h₂, hL, ?_⟩
        rwa [hrt _ _ _ _ (by omega), hrt _ _ _ _ (by omega)] at hlt
      · rintro ⟨m, t, h₁, h₂, hL, hlt⟩
        refine ⟨m, t, h₁, h₂, hL, ?_⟩
        rwa [hrt _ _ _ _ (by omega), hrt _ _ _ _ (by omega)]
  show decide _ = decide _
  congr 1
  apply propext
  rw [ha.memv]
  simp only [sC, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨w, hw, hne, hd⟩
    have hw' := (hnI w).mp hw
    rw [ha.ctrv, ha.ctrw w hw'] at hne
    rcases hd with hd | hd
    · exact ⟨(v, w), ⟨hw', hne⟩, fun h' => hd ((hdel w hw').1.mpr h'), Or.inl rfl⟩
    · exact ⟨(w, v), ⟨hw'.symm, fun e => hne e.symm⟩, fun h' => hd ((hdel w hw').2.mpr h'),
        Or.inr rfl⟩
  · rintro ⟨p, ⟨hp, hpne⟩, hnd, hv⟩
    rcases hv with hv | hv
    · have hp' : G.Adj v p.2 := by rw [hv]; exact hp
      have hne' : cg G inp v ≠ cg G inp p.2 := by rw [hv]; exact hpne
      have hpe : p = (v, p.2) := by rw [hv]
      refine ⟨p.2, (hnI _).mpr hp', by rw [ha.ctrv, ha.ctrw _ hp']; exact hne', Or.inl ?_⟩
      rw [hpe] at hnd
      exact fun h' => hnd ((hdel p.2 hp').1.mp h')
    · have hp' : G.Adj v p.1 := by rw [hv]; exact hp.symm
      have hne' : cg G inp v ≠ cg G inp p.1 := by
        intro e; apply hpne; rw [← hv]; exact e.symm
      have hpe : p = (p.1, v) := by rw [hv]
      refine ⟨p.1, (hnI _).mpr hp', by rw [ha.ctrv, ha.ctrw _ hp']; exact hne', Or.inr ?_⟩
      rw [hpe] at hnd
      exact fun h' => hnd ((hdel p.1 hp').2.mp h')

theorem wreach_mono {ρ : V → ℕ} {k k' : ℕ} (hk : k ≤ k') {w m : V} (h : WReach G ρ k w m) :
    WReach G ρ k' w m := by
  obtain ⟨W, hW, hs⟩ := h
  exact ⟨W, hW.trans hk, hs⟩

/-- The number of finite table entries is at most `9 L` times the number of weakly reachable
vertices. -/
theorem keys_card (i : ℕ) (w : V) :
    (keys L (rt id L G inp i w)).card ≤
      9 * L * (Finset.univ.filter (fun m => WReach G (rg inp) i w m)).card := by
  set W := Finset.univ.filter (fun m => WReach G (rg inp) i w m)
  have hsub : keys L (rt id L G inp i w) ⊆
      (Finset.univ : Finset S3) ×ˢ (W ×ˢ ((Finset.univ : Finset S3) ×ˢ (Finset.univ : Finset (Fin L)))) := by
    intro e he
    have hf := (Finset.mem_filter.mp he).2
    obtain ⟨-, hf'⟩ := rt_lt_top id L G inp hf
    simp only [Finset.mem_product, Finset.mem_univ, true_and, and_true, W, Finset.mem_filter]
    exact reach_of_tab_lt_top G (Tg inp) (cg G inp) id (rg inp) hf'
  have h3 : (Finset.univ : Finset S3).card = 3 := rfl
  calc (keys L (rt id L G inp i w)).card ≤ _ := Finset.card_le_card hsub
    _ = 9 * L * W.card := by
      simp only [Finset.card_product, h3, Finset.card_univ, Fintype.card_fin]
      ring

/-- The key bound from a bound `d` on the weakly `3L`-reachable sets. -/
theorem hKey_of (hI : I = 3 * L - 2) {d : ℕ}
    (hd : ∀ w, (Finset.univ.filter (fun m => WReach G (rg inp) (3 * L) w m)).card ≤ d)
    (hK : 9 * L * d ≤ K) : ∀ j ≤ I, ∀ w, (keys L (rt id L G inp j w)).card ≤ K := by
  intro j hj w
  refine (keys_card id L G inp j w).trans (le_trans ?_ hK)
  apply Nat.mul_le_mul_left
  refine le_trans (Finset.card_le_card ?_) (hd w)
  intro m hm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
  exact wreach_mono G (by omega) hm

end Correct

end CdsBcast
