import Mathlib
import CdsPlanar

/-!
# The LOCAL model without knowledge of the network

`UAlg I O` is a deterministic algorithm of the LOCAL model: a vertex starts with its identifier and
its input, and in every round it receives the set of the states of its neighbours (messages of
unbounded size). The algorithm is fixed before the vertex set, the graph and the identifiers, and
the vertices know none of them, nor the number of vertices.

* `conn A₀ r₀ L`: run `A₀` for `r₀` rounds, which gives `T`; learn the centre, the neighbour in `T`
  of smallest identifier; then collect the records of the crossing edges for `3 L + 1` rounds and
  apply the deletion rule to them.
* `outU_conn`: after `r₀ + 3 L + 2` rounds the output is `sC`, the output of the connection step.
* `cds_theorem1_uniform`, `cds_theorem2_uniform`, `cds_corollary3_uniform`,
  `cds_corollary4_uniform`: the results in this model, for classes of connected planar networks.
-/

namespace CdsUniform

open SimpleGraph Finset CdsConnect CdsCompose CdsRatio CdsCongest CdsPlanar
open Classical

/-! ## The model -/

/-- A deterministic algorithm of the LOCAL model: the first state from the identifier and the
input, the next state from the own state and the set of the states of the neighbours, and the
output from the state. -/
structure UAlg (I O : Type) where
  St : Type
  init : ℕ → I → St
  step : St → Set St → St
  out : St → O

/-- The states after `t` rounds on the network `G` with identifiers `id` and inputs `inp`. -/
def UAlg.run {I O V : Type} (A : UAlg I O) (G : SimpleGraph V) (id : V → ℕ) (inp : V → I) :
    ℕ → V → A.St
  | 0 => fun v => A.init (id v) (inp v)
  | t + 1 => fun v =>
      A.step (A.run G id inp t v) {s | ∃ w, G.Adj w v ∧ A.run G id inp t w = s}

/-- The set of the vertices that output `true` after `t` rounds. -/
noncomputable def outU {I V : Type} [Fintype V] (A : UAlg I Bool) (G : SimpleGraph V) (id : V → ℕ)
    (inp : V → I) (t : ℕ) : Finset V :=
  Finset.univ.filter (fun v => A.out (A.run G id inp t v) = true)

/-! ## Records of crossing edges -/

/-- The record of an ordered pair `(x, y)`: the identifiers of `x` and `y`, whether they lie outside
`T` (`0` or `1`), and the identifiers of their centres. -/
abbrev Rec := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)

/-- The key of a crossing edge, read off its record. -/
def rkey (r : Rec) : (ℕ ×ₗ (ℕ ×ₗ ℕ)) ×ₗ (ℕ ×ₗ ℕ) :=
  toLex (toLex (r.1.2.1 + r.1.2.2, toLex (max r.2.1 r.2.2, min r.2.1 r.2.2)),
    toLex (min r.1.1.1 r.1.1.2, max r.1.1.1 r.1.1.2))

/-- `0` in `T` and `1` outside. -/
noncomputable def bit {V : Type} (T : Finset V) (v : V) : ℕ := if v ∈ T then 0 else 1

noncomputable def recOf {V : Type} (T : Finset V) (ctr : V → V) (id : V → ℕ) (p : V × V) : Rec :=
  (((id p.1, id p.2), (bit T p.1, bit T p.2)), (id (ctr p.1), id (ctr p.2)))

theorem rkey_recOf {V : Type} [Fintype V] (T : Finset V) (ctr : V → V) (id : V → ℕ) (p : V × V) :
    rkey (recOf T ctr id p) = key5 T ctr id p := by
  have h : cost T p = bit T p.1 + bit T p.2 := by
    unfold cost bit; split_ifs <;> rfl
  simp only [rkey, recOf, key5, tri, h]

/-- A walk along records of `K`, from the cell with centre `a` to the cell with centre `b`. -/
def RWalk (K : Set Rec) : ℕ → ℕ → List Rec → Prop
  | a, b, [] => a = b
  | a, b, e :: l => e ∈ K ∧ e.2.1 = a ∧ RWalk K e.2.2 b l

/-- The deletion rule on records. -/
def RDel (K : Set Rec) (L : ℕ) (r : Rec) : Prop :=
  ∃ l, RWalk K r.2.1 r.2.2 l ∧ l.length + 1 ≤ L ∧ ∀ e ∈ l, rkey e < rkey r

/-! ## The algorithm -/

/-- The state: the round, the state of the given algorithm, the own identifier, the identifier of
the centre, and the known records. -/
structure CSt (σ : Type) where
  t : ℕ
  a : σ
  me : ℕ
  c : ℕ
  K : Set Rec

def bitB (b : Bool) : ℕ := if b = true then 0 else 1

/-- The record of the pair of a vertex and its neighbour from their states. -/
def mkRec {I : Type} (A₀ : UAlg I Bool) (s n : CSt A₀.St) : Rec :=
  (((s.me, n.me), (bitB (A₀.out s.a), bitB (A₀.out n.a))), (s.c, n.c))

/-- The connection step after `r₀` rounds of `A₀`. -/
noncomputable def conn {I : Type} (A₀ : UAlg I Bool) (r₀ L : ℕ) : UAlg I Bool where
  St := CSt A₀.St
  init i x := ⟨0, A₀.init i x, i, 0, ∅⟩
  step s N :=
    if s.t < r₀ then ⟨s.t + 1, A₀.step s.a (CSt.a '' N), s.me, 0, ∅⟩
    else if s.t = r₀ then
      ⟨s.t + 1, s.a, s.me,
        if A₀.out s.a = true then s.me else sInf {m | ∃ n ∈ N, A₀.out n.a = true ∧ n.me = m}, ∅⟩
    else
      ⟨s.t + 1, s.a, s.me, s.c,
        {r | (∃ n ∈ N, s.c ≠ n.c ∧ r = mkRec A₀ s n) ∨ r ∈ s.K ∨ ∃ n ∈ N, r ∈ n.K}⟩
  out s := decide (A₀.out s.a = true ∨
    ∃ r ∈ s.K, (s.me = r.1.1.1 ∨ s.me = r.1.1.2) ∧ ¬ RDel s.K L r)

/-! ## Centres and distances -/

section Net

variable {V : Type} [Fintype V] (G : SimpleGraph V) (T : Finset V) (id : V → ℕ)

/-- The centre of a vertex: itself in `T`, and otherwise its neighbour in `T` of smallest
identifier. -/
noncomputable def ctrM (x : V) : V :=
  if x ∈ T then x
  else @Classical.epsilon V ⟨x⟩ (fun a => a ∈ T ∧ G.Adj x a ∧
    id a = sInf {m | ∃ b, b ∈ T ∧ G.Adj x b ∧ id b = m})

theorem ctrM_fix {x : V} (hx : x ∈ T) : ctrM G T id x = x := by
  unfold ctrM; rw [if_pos hx]

theorem ctrM_spec {x : V} (hx : x ∉ T) (hd : ∃ a, a ∈ T ∧ G.Adj x a) :
    ctrM G T id x ∈ T ∧ G.Adj x (ctrM G T id x) ∧
      id (ctrM G T id x) = sInf {m | ∃ b, b ∈ T ∧ G.Adj x b ∧ id b = m} := by
  unfold ctrM
  rw [if_neg hx]
  have hne : {m | ∃ b, b ∈ T ∧ G.Adj x b ∧ id b = m}.Nonempty := by
    obtain ⟨a, ha, hxa⟩ := hd; exact ⟨id a, a, ha, hxa, rfl⟩
  obtain ⟨b, hb, hxb, hbe⟩ := Nat.sInf_mem hne
  exact @Classical.epsilon_spec V (fun a => a ∈ T ∧ G.Adj x a ∧
    id a = sInf {m | ∃ b, b ∈ T ∧ G.Adj x b ∧ id b = m}) ⟨b, hb, hxb, hbe⟩

theorem ctrM_mem (hd : IsDom G T) (x : V) : ctrM G T id x ∈ T := by
  by_cases hx : x ∈ T
  · rw [ctrM_fix G T id hx]; exact hx
  · exact (ctrM_spec G T id hx (hd x hx)).1

/-- `Near j u v`: the distance from `u` to `v` is less than `j`. -/
def Near : ℕ → V → V → Prop
  | 0, _, _ => False
  | j + 1, u, v => u = v ∨ Near j u v ∨ ∃ w, G.Adj w v ∧ Near j u w

theorem near_succ {j : ℕ} {u v : V} (h : Near G j u v) : Near G (j + 1) u v := Or.inr (Or.inl h)

theorem near_mono {j j' : ℕ} (hj : j ≤ j') {u v : V} (h : Near G j u v) : Near G j' u v := by
  induction hj with
  | refl => exact h
  | step _ ih => exact near_succ G ih

theorem near_adj : ∀ {j : ℕ} {u u' v : V}, G.Adj u u' → Near G j u' v → Near G (j + 1) u v
  | 0, _, _, _, _, h => h.elim
  | j + 1, u, u', v, hu, h => by
    rcases h with rfl | h | ⟨w, hw, h⟩
    · exact Or.inr (Or.inr ⟨u, hu, Or.inl rfl⟩)
    · exact near_succ G (near_adj hu h)
    · exact Or.inr (Or.inr ⟨w, hw, near_adj hu h⟩)

theorem ctrM_near (hd : IsDom G T) (x : V) :
    ctrM G T id x = x ∨ G.Adj x (ctrM G T id x) := by
  by_cases hx : x ∈ T
  · exact Or.inl (ctrM_fix G T id hx)
  · exact Or.inr (ctrM_spec G T id hx (hd x hx)).2.1

/-- Two vertices of the same cell have distance at most two. -/
theorem near_cell (hd : IsDom G T) {j : ℕ} {x y v : V} (h : ctrM G T id y = ctrM G T id x)
    (hx : Near G j x v) : Near G (j + 2) y v := by
  have h1 : Near G (j + 1) (ctrM G T id x) v := by
    rcases ctrM_near G T id hd x with h' | h'
    · rw [h']; exact near_succ G hx
    · exact near_adj G h'.symm hx
  rcases ctrM_near G T id hd y with h' | h'
  · rw [← h', h]; exact near_succ G h1
  · rw [h] at h'; exact near_adj G h' h1

/-- The crossing edges of a walk that starts in the cell of `x` are near. -/
theorem near_of_cwalk (hd : IsDom G T) {v b : V} : ∀ (l : List (V × V)) {j : ℕ} {x : V},
    Near G j x v → CWalk G (ctrM G T id) (ctrM G T id x) b l →
      ∀ e ∈ l, Near G (j + 3 * l.length) e.1 v
  | [], _, _, _, _, e, he => by simp at he
  | e₀ :: l, j, x, hx, hw, e, he => by
    obtain ⟨hc, h1, hw'⟩ := hw
    have h2 : Near G (j + 2) e₀.1 v := near_cell G T id hd h1 hx
    have h3 : Near G (j + 3) e₀.2 v := near_adj G hc.1.symm h2
    rw [List.length_cons]
    rcases List.mem_cons.1 he with rfl | he
    · exact near_mono G (by omega) h2
    · exact near_mono G (by omega) (near_of_cwalk hd l h3 hw' e he)

/-- The records that `v` knows after `j` rounds of collecting. -/
def recs (j : ℕ) (v : V) : Set Rec :=
  {r | ∃ p, Crossing G (ctrM G T id) p ∧ Near G j p.1 v ∧ r = recOf T (ctrM G T id) id p}

theorem rwalk_of_cwalk {j : ℕ} {v b : V} : ∀ (l : List (V × V)) {a : V},
    CWalk G (ctrM G T id) a b l → (∀ e ∈ l, Near G j e.1 v) →
      RWalk (recs G T id j v) (id a) (id b) (l.map (recOf T (ctrM G T id) id))
  | [], _, h, _ => congrArg id h
  | e :: l, _, ⟨hc, h1, hw⟩, hn =>
    ⟨⟨e, hc, hn e (by simp), rfl⟩, congrArg id h1,
      rwalk_of_cwalk l hw (fun e' he' => hn e' (by simp [he']))⟩

theorem cwalk_of_rwalk (hid : Function.Injective id) {j : ℕ} {v b : V} : ∀ (m : List Rec) {a : V},
    RWalk (recs G T id j v) (id a) (id b) m →
      ∃ l, CWalk G (ctrM G T id) a b l ∧ l.map (recOf T (ctrM G T id) id) = m
  | [], _, h => ⟨[], hid h, rfl⟩
  | _ :: m, _, ⟨⟨p, hc, _, rfl⟩, h1, hw⟩ => by
    obtain ⟨l, hl, hm⟩ := cwalk_of_rwalk hid m (a := ctrM G T id p.2) hw
    exact ⟨p :: l, ⟨hc, hid h1, hl⟩, by rw [List.map_cons, hm]⟩

/-- The rule on the known records agrees with the deletion rule. -/
theorem rdel_iff [DecidableEq V] [Nonempty V] (hd : IsDom G T) (hid : Function.Injective id)
    {L j : ℕ} {p : V × V} {v : V} (hp : Near G 2 p.1 v) (hj : 3 * L ≤ j) :
    RDel (recs G T id j v) L (recOf T (ctrM G T id) id p) ↔ DelC G T (ctrM G T id) id L p := by
  constructor
  · rintro ⟨m, hw, hlen, hk⟩
    obtain ⟨l, hl, rfl⟩ := cwalk_of_rwalk G T id hid m (a := ctrM G T id p.1)
      (b := ctrM G T id p.2) hw
    refine ⟨l, hl, by simpa using hlen, fun e he => ?_⟩
    have := hk _ (List.mem_map_of_mem he)
    rwa [rkey_recOf, rkey_recOf] at this
  · rintro ⟨l, hl, hlen, hk⟩
    refine ⟨l.map (recOf T (ctrM G T id) id), rwalk_of_cwalk G T id l hl fun e he =>
      near_mono G (by omega) (near_of_cwalk G T id hd l hp hl e he), by simpa using hlen, ?_⟩
    intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
    rw [rkey_recOf, rkey_recOf]
    exact hk e he

end Net

/-! ## The run of the algorithm -/

section Run

variable {V I : Type} [Fintype V] (A₀ : UAlg I Bool) (r₀ L : ℕ) (G : SimpleGraph V) (id : V → ℕ)
  (inp : V → I)

theorem run_phase1 : ∀ t ≤ r₀, ∀ v,
    (conn A₀ r₀ L).run G id inp t v = (⟨t, A₀.run G id inp t v, id v, 0, ∅⟩ : CSt A₀.St)
  | 0, _, _ => rfl
  | t + 1, ht, v => by
    have ih := run_phase1 t (by omega)
    have hset : CSt.a '' {s : CSt A₀.St | ∃ w, G.Adj w v ∧ (conn A₀ r₀ L).run G id inp t w = s} =
        {s | ∃ w, G.Adj w v ∧ A₀.run G id inp t w = s} := by
      ext s
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨w, hw, by rw [ih w]⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨_, ⟨w, hw, rfl⟩, by rw [ih w]⟩
    have h1 : (conn A₀ r₀ L).run G id inp (t + 1) v = (conn A₀ r₀ L).step
      ((conn A₀ r₀ L).run G id inp t v)
        {s | ∃ w, G.Adj w v ∧ (conn A₀ r₀ L).run G id inp t w = s} := rfl
    rw [h1, ih v]
    simp only [conn] at hset ⊢
    rw [if_pos (by omega : t < r₀), hset]
    rfl

theorem conn_step2 (s : CSt A₀.St) (N : Set (CSt A₀.St)) (h : s.t = r₀) :
    (conn A₀ r₀ L).step s N = (⟨s.t + 1, s.a, s.me,
      if A₀.out s.a = true then s.me else sInf {m | ∃ n ∈ N, A₀.out n.a = true ∧ n.me = m},
      ∅⟩ : CSt A₀.St) := by
  show (if s.t < r₀ then _ else if s.t = r₀ then _ else _) = _
  exact (if_neg (show ¬ s.t < r₀ by omega)).trans (if_pos h)

theorem conn_step3 (s : CSt A₀.St) (N : Set (CSt A₀.St)) (h : r₀ < s.t) :
    (conn A₀ r₀ L).step s N = (⟨s.t + 1, s.a, s.me, s.c,
      {r | (∃ n ∈ N, s.c ≠ n.c ∧ r = mkRec A₀ s n) ∨ r ∈ s.K ∨ ∃ n ∈ N, r ∈ n.K}⟩ :
        CSt A₀.St) := by
  show (if s.t < r₀ then _ else if s.t = r₀ then _ else _) = _
  exact (if_neg (show ¬ s.t < r₀ by omega)).trans (if_neg (show ¬ s.t = r₀ by omega))

theorem mem_outU {t : ℕ} {v : V} : v ∈ outU A₀ G id inp t ↔ A₀.out (A₀.run G id inp t v) = true := by
  simp [outU]

theorem bitB_out (v : V) : bitB (A₀.out (A₀.run G id inp r₀ v)) = bit (outU A₀ G id inp r₀) v := by
  unfold bitB bit
  by_cases h : A₀.out (A₀.run G id inp r₀ v) = true
  · rw [if_pos h, if_pos ((mem_outU A₀ G id inp).2 h)]
  · rw [if_neg h, if_neg (fun h' => h ((mem_outU A₀ G id inp).1 h'))]

theorem run_phase2 (hd : IsDom G (outU A₀ G id inp r₀)) (v : V) :
    (conn A₀ r₀ L).run G id inp (r₀ + 1) v = (⟨r₀ + 1, A₀.run G id inp r₀ v, id v,
      id (ctrM G (outU A₀ G id inp r₀) id v), ∅⟩ : CSt A₀.St) := by
  have ih := run_phase1 A₀ r₀ L G id inp r₀ le_rfl
  have h1 : (conn A₀ r₀ L).run G id inp (r₀ + 1) v = (conn A₀ r₀ L).step
      ((conn A₀ r₀ L).run G id inp r₀ v)
        {s | ∃ w, G.Adj w v ∧ (conn A₀ r₀ L).run G id inp r₀ w = s} := rfl
  have hset : {m | ∃ n ∈ {s : CSt A₀.St | ∃ w, G.Adj w v ∧ (conn A₀ r₀ L).run G id inp r₀ w = s},
      A₀.out n.a = true ∧ n.me = m} =
      {m | ∃ b, b ∈ outU A₀ G id inp r₀ ∧ G.Adj v b ∧ id b = m} := by
    ext m
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, ho, rfl⟩
      rw [ih w] at ho ⊢
      exact ⟨w, (mem_outU A₀ G id inp).2 ho, hw.symm, rfl⟩
    · rintro ⟨w, ho, hw, rfl⟩
      refine ⟨_, ⟨w, hw.symm, rfl⟩, ?_, ?_⟩
      · rw [ih w]; exact (mem_outU A₀ G id inp).1 ho
      · rw [ih w]
  rw [h1, ih v]
  refine (conn_step2 A₀ r₀ L _ _ rfl).trans ?_
  refine congrArg (fun c => (⟨r₀ + 1, A₀.run G id inp r₀ v, id v, c, ∅⟩ : CSt A₀.St)) ?_
  by_cases hv : v ∈ outU A₀ G id inp r₀
  · rw [ctrM_fix G _ id hv]
    exact if_pos ((mem_outU A₀ G id inp).1 hv)
  · rw [(ctrM_spec G _ id hv (hd v hv)).2.2]
    exact (if_neg (fun h => hv ((mem_outU A₀ G id inp).2 h))).trans (congrArg sInf hset)

theorem run_phase3 (hid : Function.Injective id) (hd : IsDom G (outU A₀ G id inp r₀)) :
    ∀ j v, (conn A₀ r₀ L).run G id inp (r₀ + 1 + j) v = (⟨r₀ + 1 + j, A₀.run G id inp r₀ v, id v,
      id (ctrM G (outU A₀ G id inp r₀) id v), recs G (outU A₀ G id inp r₀) id j v⟩ : CSt A₀.St)
  | 0, v => by
    have h0 : recs G (outU A₀ G id inp r₀) id 0 v = ∅ := by
      ext r
      simp only [recs, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨p, -, h, -⟩
      exact h
    rw [h0]
    exact run_phase2 A₀ r₀ L G id inp hd v
  | j + 1, v => by
    have ih := run_phase3 hid hd j
    have h1 : (conn A₀ r₀ L).run G id inp (r₀ + 1 + (j + 1)) v = (conn A₀ r₀ L).step
      ((conn A₀ r₀ L).run G id inp (r₀ + 1 + j) v)
        {s | ∃ w, G.Adj w v ∧ (conn A₀ r₀ L).run G id inp (r₀ + 1 + j) w = s} := rfl
    have hmk : ∀ w, mkRec A₀ ⟨r₀ + 1 + j, A₀.run G id inp r₀ v, id v,
          id (ctrM G (outU A₀ G id inp r₀) id v), recs G (outU A₀ G id inp r₀) id j v⟩
        ⟨r₀ + 1 + j, A₀.run G id inp r₀ w, id w,
          id (ctrM G (outU A₀ G id inp r₀) id w), recs G (outU A₀ G id inp r₀) id j w⟩ =
        recOf (outU A₀ G id inp r₀) (ctrM G (outU A₀ G id inp r₀) id) id (v, w) := by
      intro w
      simp only [mkRec, recOf, bitB_out]
    rw [h1, ih v]
    refine (conn_step3 A₀ r₀ L _ _ (by show r₀ < r₀ + 1 + j; omega)).trans ?_
    have hK : ∀ r : Rec, ((∃ n ∈ {s : CSt A₀.St | ∃ w, G.Adj w v ∧
          (conn A₀ r₀ L).run G id inp (r₀ + 1 + j) w = s},
          id (ctrM G (outU A₀ G id inp r₀) id v) ≠ n.c ∧
            r = mkRec A₀ ⟨r₀ + 1 + j, A₀.run G id inp r₀ v, id v,
              id (ctrM G (outU A₀ G id inp r₀) id v), recs G (outU A₀ G id inp r₀) id j v⟩ n) ∨
          r ∈ recs G (outU A₀ G id inp r₀) id j v ∨
          ∃ n ∈ {s : CSt A₀.St | ∃ w, G.Adj w v ∧
            (conn A₀ r₀ L).run G id inp (r₀ + 1 + j) w = s}, r ∈ n.K) ↔
        r ∈ recs G (outU A₀ G id inp r₀) id (j + 1) v := by
      intro r
      constructor
      · rintro (⟨_, ⟨w, hw, rfl⟩, hne, rfl⟩ | ⟨p, hc, hn, rfl⟩ | ⟨_, ⟨w, hw, rfl⟩, hr⟩)
        · rw [ih w] at hne ⊢
          exact ⟨(v, w), ⟨hw.symm, fun h => hne (congrArg id h)⟩, Or.inl rfl, hmk w⟩
        · exact ⟨p, hc, Or.inr (Or.inl hn), rfl⟩
        · rw [ih w] at hr
          obtain ⟨p, hc, hn, rfl⟩ := hr
          exact ⟨p, hc, Or.inr (Or.inr ⟨w, hw, hn⟩), rfl⟩
      · rintro ⟨⟨x, y⟩, hc, hn, rfl⟩
        rcases hn with h | hn | ⟨w, hw, hn⟩
        · obtain rfl : x = v := h
          refine Or.inl ⟨_, ⟨y, hc.1.symm, rfl⟩, ?_, ?_⟩
          · rw [ih y]; exact fun h => hc.2 (hid h)
          · rw [ih y]; exact (hmk y).symm
        · exact Or.inr (Or.inl ⟨(x, y), hc, hn, rfl⟩)
        · refine Or.inr (Or.inr ⟨_, ⟨w, hw, rfl⟩, ?_⟩)
          rw [ih w]; exact ⟨(x, y), hc, hn, rfl⟩
    refine congrArg (fun K => (⟨r₀ + 1 + (j + 1), A₀.run G id inp r₀ v, id v,
      id (ctrM G (outU A₀ G id inp r₀) id v), K⟩ : CSt A₀.St)) (Set.ext fun r => ?_)
    exact hK r

/-- After `r₀ + 3 L + 2` rounds the output is the output of the connection step. -/
theorem outU_conn [DecidableEq V] [Nonempty V] (hL : 1 ≤ L) (hid : Function.Injective id)
    (hd : IsDom G (outU A₀ G id inp r₀)) :
    outU (conn A₀ r₀ L) G id inp (r₀ + 3 * L + 2) =
      sC G (outU A₀ G id inp r₀) (ctrM G (outU A₀ G id inp r₀) id) id L := by
  ext v
  have hr := run_phase3 A₀ r₀ L G id inp hid hd (3 * L + 1) v
  rw [show r₀ + 1 + (3 * L + 1) = r₀ + 3 * L + 2 by omega] at hr
  rw [mem_outU, hr]
  simp only [conn, decide_eq_true_eq, sC, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and]
  refine or_congr (mem_outU A₀ G id inp).symm ⟨?_, ?_⟩
  · rintro ⟨_, ⟨p, hc, -, rfl⟩, hv, hdel⟩
    have hv' : v = p.1 ∨ v = p.2 := hv.imp (fun h => hid h) (fun h => hid h)
    have hn : Near G 2 p.1 v := by
      rcases hv' with h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr ⟨p.1, h ▸ hc.1, Or.inl rfl⟩)
    exact ⟨p, hc, fun h => hdel ((rdel_iff G _ id hd hid hn (by omega)).2 h), hv'⟩
  · rintro ⟨p, hc, hdel, hv⟩
    have hn : Near G 2 p.1 v := by
      rcases hv with h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr ⟨p.1, h ▸ hc.1, Or.inl rfl⟩)
    exact ⟨_, ⟨p, hc, near_mono G (by omega) hn, rfl⟩, hv.imp (congrArg id) (congrArg id),
      fun h => hdel ((rdel_iff G _ id hd hid hn (by omega)).1 h)⟩

end Run

/-! ## The connection step on planar networks -/

section Step

variable {V I : Type} [Fintype V] [DecidableEq V] [Nonempty V] (hE : EulerGirth) (A₀ : UAlg I Bool)
  (r₀ L : ℕ) (G : SimpleGraph V) (id : V → ℕ) (inp : V → I)

include hE

theorem conn_total (hL : 3 ≤ L) (hp : PlanarG G) (hG : G.Connected) (hid : Function.Injective id)
    (hT : IsTotalDom G (outU A₀ G id inp r₀)) :
    IsCDS G (outU (conn A₀ r₀ L) G id inp (r₀ + 3 * L + 2)) ∧
      ((outU (conn A₀ r₀ L) G id inp (r₀ + 3 * L + 2)).card : ℝ) <
        (2 + 4 / ((L : ℝ) - 1)) * (outU A₀ G id inp r₀).card := by
  have hd : IsDom G (outU A₀ G id inp r₀) := fun x _ => hT x
  have hctr := ctrM_mem G _ id hd
  have hfix : ∀ v ∈ outU A₀ G id inp r₀, ctrM G (outU A₀ G id inp r₀) id v = v :=
    fun v hv => ctrM_fix G _ id hv
  have hadj : ∀ v, v ∉ outU A₀ G id inp r₀ → G.Adj v (ctrM G (outU A₀ G id inp r₀) id v) :=
    fun v hv => (ctrM_spec G _ id hv (hd v hv)).2.1
  rw [outU_conn A₀ r₀ L G id inp (by omega) hid hd, sC_eq_connSet G _ _ id hid hctr (by omega)]
  exact connection_total G _ _ id L _ hG hid hctr hfix hadj
    (fun a _ => by obtain ⟨b, hb, hab⟩ := hT a; exact ⟨b, hb, hab⟩) hL
    (hE _ _ (L + 1) (by omega) (planarG_of_isMinor (clusterGraph_isMinor G _ _ hctr hfix hadj) hp))
    (rpK_isRealizing G _ _ id)

theorem conn_dom (hL : 3 ≤ L) (hp : PlanarG G) (hG : G.Connected) (hid : Function.Injective id)
    (hd : IsDom G (outU A₀ G id inp r₀)) :
    IsCDS G (outU (conn A₀ r₀ L) G id inp (r₀ + 3 * L + 2)) ∧
      ((outU (conn A₀ r₀ L) G id inp (r₀ + 3 * L + 2)).card : ℝ) ≤
        (3 + 4 / ((L : ℝ) - 1)) * (outU A₀ G id inp r₀).card := by
  have hctr := ctrM_mem G _ id hd
  have hfix : ∀ v ∈ outU A₀ G id inp r₀, ctrM G (outU A₀ G id inp r₀) id v = v :=
    fun v hv => ctrM_fix G _ id hv
  have hadj : ∀ v, v ∉ outU A₀ G id inp r₀ → G.Adj v (ctrM G (outU A₀ G id inp r₀) id v) :=
    fun v hv => (ctrM_spec G _ id hv (hd v hv)).2.1
  rw [outU_conn A₀ r₀ L G id inp (by omega) hid hd, sC_eq_connSet G _ _ id hid hctr (by omega)]
  exact connection_dom G _ _ id L _ hG hid hctr hfix hadj hL
    (hE _ _ (L + 1) (by omega) (planarG_of_isMinor (clusterGraph_isMinor G _ _ hctr hfix hadj) hp))
    (rpK_isRealizing G _ _ id)

end Step

/-! ## The results -/

/-- A class of networks: a property of the graph and the identifiers, for every finite vertex
set. -/
abbrev NetClass := ∀ (V : Type) [Fintype V], SimpleGraph V → (V → ℕ) → Prop

/-- All networks of the class are connected and planar and have distinct identifiers. -/
def PlanarClass (P : NetClass) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (id : V → ℕ), P V G id →
    PlanarG G ∧ G.Connected ∧ Function.Injective id

theorem coef_nonneg {b : ℝ} (hb : 0 ≤ b) {L : ℕ} (hL : 3 ≤ L) : 0 ≤ b + 4 / ((L : ℝ) - 1) := by
  have h3 : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have : (0 : ℝ) < (L : ℝ) - 1 := by linarith
  positivity

theorem three_le_of_twelve {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {L : ℕ} (hL : 12 / ε + 1 ≤ L) :
    3 ≤ L := by
  have h12 : (12 : ℝ) ≤ 12 / ε := by rw [le_div_iff₀ hε]; nlinarith
  have : (3 : ℝ) ≤ L := by linarith
  exact_mod_cast this

/-- Theorem 1 in the LOCAL model, with the algorithm of [1, Theorem F.1]: one algorithm for all
networks of the class. -/
theorem cds_theorem1_uniform (hE : EulerGirth) (P : NetClass) (hP : PlanarClass P) {I : Type}
    (A₀ : UAlg I Bool) (r₀ : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (L : ℕ) (hL : 24 / ε + 1 ≤ L)
    (hA₀ : ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) (id : V → ℕ)
      (inp : V → I), P V G id → IsTotalDom G (outU A₀ G id inp r₀) ∧
        ((outU A₀ G id inp r₀).card : ℝ) ≤ 6 * gammaTF G) :
    ∃ A : UAlg I Bool, ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
      (id : V → ℕ) (inp : V → I), P V G id →
        IsCDS G (outU A G id inp (r₀ + 3 * L + 2)) ∧
        ((outU A G id inp (r₀ + 3 * L + 2)).card : ℝ) ≤ (12 + ε) * gammaTF G ∧
        (2 ≤ gammaC G → ((outU A G id inp (r₀ + 3 * L + 2)).card : ℝ) ≤ (12 + ε) * gammaC G) := by
  have hL' : 4 * 6 / ε + 1 ≤ L := by norm_num; exact hL
  have hL3 := three_le_of 6 ε (by norm_num) hε hε1 L hL'
  refine ⟨conn A₀ r₀ L, fun V _ _ _ G id inp h => ?_⟩
  obtain ⟨hp, hc, hid⟩ := hP V G id h
  obtain ⟨hT, hTc⟩ := hA₀ V G id inp h
  obtain ⟨hcds, hS⟩ := conn_total hE A₀ r₀ L G id inp hL3 hp hc hid hT
  have hg := gammaTF_nonneg G
  have hb : ((outU (conn A₀ r₀ L) G id inp (r₀ + 3 * L + 2)).card : ℝ) ≤ (12 + ε) * gammaTF G := by
    calc _ ≤ (2 + 4 / ((L : ℝ) - 1)) * ((outU A₀ G id inp r₀).card : ℝ) := hS.le
      _ ≤ (2 + 4 / ((L : ℝ) - 1)) * (6 * gammaTF G) :=
          mul_le_mul_of_nonneg_left hTc (coef_nonneg (by norm_num) hL3)
      _ = ((2 + 4 / ((L : ℝ) - 1)) * 6) * gammaTF G := by ring
      _ ≤ (6 * 2 + ε) * gammaTF G :=
          mul_le_mul_of_nonneg_right (ratio_le 6 2 ε (by norm_num) hε L hL') hg
      _ = (12 + ε) * gammaTF G := by ring
  exact ⟨hcds, hb, fun h2 => hb.trans
    (mul_le_mul_of_nonneg_left (gammaTF_le_gammaC G h2) (by linarith))⟩

/-- Theorem 2 in the LOCAL model, with the algorithm of [1, Theorem C]. -/
theorem cds_theorem2_uniform (hE : EulerGirth) (P : NetClass) (hP : PlanarClass P) {I : Type}
    (A₀ : UAlg I Bool) (r₀ : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (L : ℕ) (hL : 28 / ε + 1 ≤ L)
    (hA₀ : ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) (id : V → ℕ)
      (inp : V → I), P V G id → IsDom G (outU A₀ G id inp r₀) ∧
        ((outU A₀ G id inp r₀).card : ℝ) ≤ 7 * gammaF G) :
    ∃ A : UAlg I Bool, ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
      (id : V → ℕ) (inp : V → I), P V G id →
        IsCDS G (outU A G id inp (r₀ + 3 * L + 2)) ∧
        ((outU A G id inp (r₀ + 3 * L + 2)).card : ℝ) ≤ (21 + ε) * gammaF G := by
  have hL' : 4 * 7 / ε + 1 ≤ L := by norm_num; exact hL
  have hL3 := three_le_of 7 ε (by norm_num) hε hε1 L hL'
  refine ⟨conn A₀ r₀ L, fun V _ _ _ G id inp h => ?_⟩
  obtain ⟨hp, hc, hid⟩ := hP V G id h
  obtain ⟨hT, hTc⟩ := hA₀ V G id inp h
  obtain ⟨hcds, hS⟩ := conn_dom hE A₀ r₀ L G id inp hL3 hp hc hid hT
  refine ⟨hcds, ?_⟩
  calc _ ≤ (3 + 4 / ((L : ℝ) - 1)) * ((outU A₀ G id inp r₀).card : ℝ) := hS
    _ ≤ (3 + 4 / ((L : ℝ) - 1)) * (7 * gammaF G) :=
        mul_le_mul_of_nonneg_left hTc (coef_nonneg (by norm_num) hL3)
    _ = ((3 + 4 / ((L : ℝ) - 1)) * 7) * gammaF G := by ring
    _ ≤ (7 * 3 + ε) * gammaF G :=
        mul_le_mul_of_nonneg_right (ratio_le 7 3 ε (by norm_num) hε L hL') (gammaF_nonneg G)
    _ = (21 + ε) * gammaF G := by ring

/-- Corollary 4 in the LOCAL model, with the algorithm of [1, Theorem D (ii)] for `δ = ε / 6`. A
common bound `N` on the identifiers is known when the class, `A₀` and `r₀` are those for `N`. -/
theorem cds_corollary4_uniform (hE : EulerGirth) (P : NetClass) (hP : PlanarClass P) {I : Type}
    (A₀ : UAlg I Bool) (r₀ : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (L : ℕ) (hL : 12 / ε + 1 ≤ L)
    (hA₀ : ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) (id : V → ℕ)
      (inp : V → I), P V G id → IsTotalDom G (outU A₀ G id inp r₀) ∧
        ((outU A₀ G id inp r₀).card : ℝ) ≤ (1 + ε / 6) * gammaT G) :
    ∃ A : UAlg I Bool, ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
      (id : V → ℕ) (inp : V → I), P V G id →
        IsCDS G (outU A G id inp (r₀ + 3 * L + 2)) ∧
        ((outU A G id inp (r₀ + 3 * L + 2)).card : ℝ) ≤ (2 + ε) * gammaT G ∧
        (2 ≤ gammaC G → ((outU A G id inp (r₀ + 3 * L + 2)).card : ℝ) ≤ (2 + ε) * gammaC G) := by
  have hL3 := three_le_of_twelve hε hε1 hL
  refine ⟨conn A₀ r₀ L, fun V _ _ _ G id inp h => ?_⟩
  obtain ⟨hp, hc, hid⟩ := hP V G id h
  obtain ⟨hT, hTc⟩ := hA₀ V G id inp h
  obtain ⟨hcds, hS⟩ := conn_total hE A₀ r₀ L G id inp hL3 hp hc hid hT
  have hb : ((outU (conn A₀ r₀ L) G id inp (r₀ + 3 * L + 2)).card : ℝ) ≤ (2 + ε) * gammaT G := by
    calc _ ≤ (2 + 4 / ((L : ℝ) - 1)) * ((outU A₀ G id inp r₀).card : ℝ) := hS.le
      _ ≤ (2 + 4 / ((L : ℝ) - 1)) * ((1 + ε / 6) * gammaT G) :=
          mul_le_mul_of_nonneg_left hTc (coef_nonneg (by norm_num) hL3)
      _ = ((2 + 4 / ((L : ℝ) - 1)) * (1 + ε / 6)) * gammaT G := by ring
      _ ≤ (2 + ε) * gammaT G :=
          mul_le_mul_of_nonneg_right (two_add_le ε hε hε1 L hL) (Nat.cast_nonneg _)
  exact ⟨hcds, hb, fun h2 => hb.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast gammaT_le_gammaC G h2) (by linarith))⟩

/-- Random inputs for the vertices of `V`: a finite probability space and the inputs at each of its
points. -/
structure RandInput (V I : Type) where
  Ω : Type
  [fin : Fintype Ω]
  μ : Ω → ℝ
  μ_nonneg : ∀ ω, 0 ≤ μ ω
  μ_sum : ∑ ω, μ ω = 1
  X : Ω → V → I

attribute [instance] RandInput.fin

/-- Corollary 3 in the LOCAL model, with the algorithm of [1, Theorem D (i)] for `δ = ε / 6`; the
random bits of the vertices are their inputs. -/
theorem cds_corollary3_uniform (hE : EulerGirth) (P : NetClass) (hP : PlanarClass P) {I : Type}
    (D : ∀ (V : Type) [Fintype V], RandInput V I)
    (A₀ : UAlg I Bool) (r₀ : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (L : ℕ) (hL : 12 / ε + 1 ≤ L)
    (hA₀ : ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) (id : V → ℕ),
      P V G id → (∀ inp, IsTotalDom G (outU A₀ G id inp r₀)) ∧
        ∑ ω, (D V).μ ω * ((outU A₀ G id ((D V).X ω) r₀).card : ℝ) ≤ (1 + ε / 6) * gammaT G) :
    ∃ A : UAlg I Bool, ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
      (id : V → ℕ), P V G id →
        (∀ inp, IsCDS G (outU A G id inp (r₀ + 3 * L + 2))) ∧
        ∑ ω, (D V).μ ω * ((outU A G id ((D V).X ω) (r₀ + 3 * L + 2)).card : ℝ) ≤
          (2 + ε) * gammaT G ∧
        (2 ≤ gammaC G →
          ∑ ω, (D V).μ ω * ((outU A G id ((D V).X ω) (r₀ + 3 * L + 2)).card : ℝ) ≤
            (2 + ε) * gammaC G) := by
  have hL3 := three_le_of_twelve hε hε1 hL
  refine ⟨conn A₀ r₀ L, fun V _ _ _ G id h => ?_⟩
  obtain ⟨hp, hc, hid⟩ := hP V G id h
  obtain ⟨hT, hTc⟩ := hA₀ V G id h
  have hstep := fun inp => conn_total hE A₀ r₀ L G id inp hL3 hp hc hid (hT inp)
  have hb : ∑ ω, (D V).μ ω * ((outU (conn A₀ r₀ L) G id ((D V).X ω) (r₀ + 3 * L + 2)).card : ℝ) ≤
      (2 + ε) * gammaT G := by
    calc _ ≤ ∑ ω, (2 + 4 / ((L : ℝ) - 1)) *
            ((D V).μ ω * ((outU A₀ G id ((D V).X ω) r₀).card : ℝ)) := by
          refine Finset.sum_le_sum fun ω _ => ?_
          have := mul_le_mul_of_nonneg_left (hstep ((D V).X ω)).2.le ((D V).μ_nonneg ω)
          linarith
      _ = (2 + 4 / ((L : ℝ) - 1)) *
            ∑ ω, (D V).μ ω * ((outU A₀ G id ((D V).X ω) r₀).card : ℝ) := by rw [Finset.mul_sum]
      _ ≤ (2 + 4 / ((L : ℝ) - 1)) * ((1 + ε / 6) * gammaT G) :=
          mul_le_mul_of_nonneg_left hTc (coef_nonneg (by norm_num) hL3)
      _ = ((2 + 4 / ((L : ℝ) - 1)) * (1 + ε / 6)) * gammaT G := by ring
      _ ≤ (2 + ε) * gammaT G :=
          mul_le_mul_of_nonneg_right (two_add_le ε hε hε1 L hL) (Nat.cast_nonneg _)
  exact ⟨fun inp => (hstep inp).1, hb, fun h2 => hb.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast gammaT_le_gammaC G h2) (by linarith))⟩

/-! ## Non-vacuity -/

/-- The connected networks with two vertices and distinct identifiers. -/
def TwoNets : NetClass := fun V _ G id =>
  Fintype.card V = 2 ∧ G.Connected ∧ Function.Injective id

/-- The algorithm in which every vertex outputs `true`. -/
def allTrueU (I : Type) : UAlg I Bool := ⟨Unit, fun _ _ => (), fun _ _ => (), fun _ => true⟩

theorem twoNets_planar : PlanarClass TwoNets := fun _ _ G _ h =>
  ⟨planarG_of_card_lt G (by rw [h.1]; norm_num), h.2.1, h.2.2⟩

theorem outU_allTrueU {V I : Type} [Fintype V] (G : SimpleGraph V) (id : V → ℕ) (inp : V → I) :
    outU (allTrueU I) G id inp 0 = Finset.univ := by
  ext v; simp [outU, allTrueU]

theorem two_le_card_of_isTotalDom {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {T : Finset V} (h : IsTotalDom G T) : 2 ≤ T.card := by
  obtain ⟨a, ha, -⟩ := h (Classical.arbitrary V)
  obtain ⟨b, hb, hab⟩ := h a
  exact Finset.one_lt_card.2 ⟨a, ha, b, hb, hab.ne⟩

/-- The hypotheses of the four theorems on the given algorithm hold for `TwoNets` with `allTrueU`
in `0` rounds and `ε = 1`, and the class has a member for every pair of distinct identifiers. -/
theorem uniform_nonvacuous :
    PlanarClass TwoNets ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) (id : V → ℕ)
      (inp : V → Bool), TwoNets V G id →
        IsTotalDom G (outU (allTrueU Bool) G id inp 0) ∧ IsDom G (outU (allTrueU Bool) G id inp 0) ∧
        ((outU (allTrueU Bool) G id inp 0).card : ℝ) ≤ 6 * gammaTF G ∧
        ((outU (allTrueU Bool) G id inp 0).card : ℝ) ≤ 7 * gammaF G ∧
        ((outU (allTrueU Bool) G id inp 0).card : ℝ) ≤ (1 + 1 / 6) * gammaT G) ∧
    ∀ a b : ℕ, a ≠ b → TwoNets (Fin 2) ⊤ ![a, b] := by
  refine ⟨twoNets_planar, ?_, ?_⟩
  · rintro V _ _ _ G id inp ⟨hcard, hc, -⟩
    rw [outU_allTrueU]
    haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    have hT : IsTotalDom G (Finset.univ : Finset V) := fun x => by
      obtain ⟨a, ha⟩ := hc.preconnected.exists_adj_of_nontrivial x
      exact ⟨a, Finset.mem_univ a, ha⟩
    have hu : ((Finset.univ : Finset V).card : ℝ) = 2 := by
      rw [Finset.card_univ, hcard]; norm_num
    have hTF : 1 ≤ gammaTF G := by
      obtain ⟨v⟩ := ‹Nonempty V›
      refine le_csInf ⟨_, fun _ => 1, fun _ => zero_le_one, fun v => ?_, rfl⟩ ?_
      · obtain ⟨a, -, ha⟩ := hT v
        exact Finset.single_le_sum (f := fun _ : V => (1 : ℝ)) (fun _ _ => zero_le_one)
          (Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩)
      · rintro s ⟨x, hx, hs, rfl⟩
        exact (hs v).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun u _ _ => hx u))
    have hF : 1 ≤ gammaF G := by
      obtain ⟨v⟩ := ‹Nonempty V›
      refine le_csInf ⟨_, fun _ => 1, fun _ => zero_le_one, fun v => ?_, rfl⟩ ?_
      · exact Finset.single_le_sum (f := fun _ : V => (1 : ℝ)) (fun _ _ => zero_le_one)
          (Finset.mem_filter.2 ⟨Finset.mem_univ v, Or.inl rfl⟩)
      · rintro s ⟨x, hx, hs, rfl⟩
        exact (hs v).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun u _ _ => hx u))
    have hTn : (2 : ℝ) ≤ gammaT G := by
      have : 2 ≤ gammaT G := by
        obtain ⟨T, hTc, hTd⟩ := Nat.sInf_mem
          (s := {k | ∃ T : Finset V, T.card = k ∧ IsTotalDom G T}) ⟨_, _, rfl, hT⟩
        show 2 ≤ sInf {k | ∃ T : Finset V, T.card = k ∧ IsTotalDom G T}
        rw [← hTc]; exact two_le_card_of_isTotalDom hTd
      exact_mod_cast this
    exact ⟨hT, fun x _ => hT x, by rw [hu]; linarith, by rw [hu]; linarith, by rw [hu]; linarith⟩
  · intro a b hab
    refine ⟨by simp, connected_top, fun i j h => ?_⟩
    fin_cases i <;> fin_cases j <;> simp_all

/-- The hypotheses of `cds_corollary3_uniform` on the given algorithm hold for `TwoNets` with
`allTrueU` in `0` rounds, `ε = 1` and a probability space with one point. -/
theorem uniform_nonvacuous_random :
    ∃ D : ∀ (V : Type) [Fintype V], RandInput V Bool,
      ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) (id : V → ℕ),
        TwoNets V G id → (∀ inp, IsTotalDom G (outU (allTrueU Bool) G id inp 0)) ∧
          ∑ ω, (D V).μ ω * ((outU (allTrueU Bool) G id ((D V).X ω) 0).card : ℝ) ≤
            (1 + 1 / 6) * gammaT G := by
  refine ⟨fun V _ => RandInput.mk Unit (fun _ => (1 : ℝ)) (fun _ => zero_le_one) (by simp)
    (fun _ _ => false), fun V _ _ _ G id h =>
      ⟨fun inp => (uniform_nonvacuous.2.1 V G id inp h).1, ?_⟩⟩
  have h2 := (uniform_nonvacuous.2.1 V G id (fun _ => false) h).2.2.2.2
  exact le_of_eq_of_le ((Fintype.sum_unique (fun _ : Unit =>
    (1 : ℝ) * ((outU (allTrueU Bool) G id (fun _ => false) 0).card : ℝ))).trans (one_mul _)) h2

/-- After `0` rounds the output of a vertex depends only on its identifier and its input, not on the
network. -/
theorem out_zero {V V' I O : Type} (A : UAlg I O) (G : SimpleGraph V) (G' : SimpleGraph V')
    (id : V → ℕ) (id' : V' → ℕ) (inp : V → I) (inp' : V' → I) (v : V) (v' : V')
    (h : id v = id' v') (hi : inp v = inp' v') :
    A.out (A.run G id inp 0 v) = A.out (A.run G' id' inp' 0 v') := by
  simp only [UAlg.run, h, hi]

end CdsUniform
