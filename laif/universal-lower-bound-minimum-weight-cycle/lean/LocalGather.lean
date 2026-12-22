import Mathlib
import Cslib.Computability.Distributed.Congest.LowerBound

/-!
# Local decisions in the message model

In the LOCAL model messages have unbounded size. With the vertex set `V` and the input type `I`
fixed and finite, a message of `bits V I` bits can carry any knowledge a node may hold, so the
model `Cslib.Congest.Algorithm V I σ (bits V I)` contains the LOCAL algorithms on `V`.

* `gather f`: every node collects the inputs and neighbour sets of all nodes within distance `t`
  in `t + 1` rounds (`gather_run`) and outputs `f` of what it knows.
* `local_of_ball`: every decision that depends only on the inputs and neighbour sets of the
  nodes within distance `R` is computed by an algorithm in `R + 1` rounds. The algorithm is fixed
  before the graph.
-/

namespace LocalGather

open Cslib.Congest SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] {I : Type} [Fintype I] [DecidableEq I]

/-- What a node knows: for some nodes, their input and their set of neighbours. -/
abbrev Know (V I : Type) := V → Option (I × Finset V)

/-- Message length: one bit for every possible knowledge value. -/
noncomputable def bits (V I : Type) [Fintype V] [DecidableEq V] [Fintype I] : ℕ :=
  Fintype.card (Know V I)

/-- A knowledge value as a message (one-hot). -/
noncomputable def enc (k : Know V I) : Msg (bits V I) :=
  fun i => i.val == (Fintype.equivFin (Know V I) k).val

theorem enc_inj : Function.Injective (enc (V := V) (I := I)) := by
  intro a b h
  have h1 := congrFun h
    ⟨(Fintype.equivFin (Know V I) a).val, (Fintype.equivFin (Know V I) a).isLt⟩
  have ha : enc a
      ⟨(Fintype.equivFin (Know V I) a).val, (Fintype.equivFin (Know V I) a).isLt⟩ = true :=
    beq_self_eq_true _
  rw [h1] at ha
  exact (Fintype.equivFin (Know V I)).injective (Fin.ext (Nat.eq_of_beq_eq_true ha))

open Classical in
/-- Decoding of a message. -/
noncomputable def dec (m : Msg (bits V I)) : Know V I :=
  if h : ∃ k, enc k = m then h.choose else fun _ => none

theorem dec_enc (k : Know V I) : dec (enc k) = k := by
  have h : ∃ k', enc k' = enc k := ⟨k, rfl⟩
  rw [dec, dif_pos h]
  exact enc_inj h.choose_spec

/-- Merge the knowledge received from the neighbours: the first entry found for each node. -/
noncomputable def merge (ks : V → Option (Know V I)) : Know V I := fun u =>
  (Finset.univ : Finset V).toList.findSome? (fun w => (ks w).bind (fun k => k u))

theorem merge_none (ks : V → Option (Know V I)) (u : V)
    (h : ∀ w k, ks w = some k → k u = none) : merge ks u = none := by
  simp only [merge]
  rw [List.findSome?_eq_none_iff]
  intro w _
  cases hw : ks w with
  | none => rfl
  | some k => simpa using h w k hw

theorem merge_some (ks : V → Option (Know V I)) (u : V) (d0 : I × Finset V)
    (hex : ∃ w k, ks w = some k ∧ k u = some d0)
    (hall : ∀ w k d, ks w = some k → k u = some d → d = d0) : merge ks u = some d0 := by
  cases hm : merge ks u with
  | none =>
    exfalso
    obtain ⟨w, k, hw, hk⟩ := hex
    simp only [merge] at hm
    rw [List.findSome?_eq_none_iff] at hm
    have := hm w (by simp)
    simp [hw, hk] at this
  | some b =>
    simp only [merge] at hm
    obtain ⟨w, -, hw⟩ := List.exists_of_findSome?_eq_some hm
    cases hkw : ks w with
    | none => simp [hkw] at hw
    | some k =>
      simp only [hkw, Option.bind_some] at hw
      rw [hall w k b hkw hw]

/-- The state of a node: its input, its neighbours once known, and its knowledge. -/
abbrev St (V I : Type) := I × Option (Finset V) × Know V I

/-- Collect the knowledge of the neighbours in every round; output `f` of the knowledge. -/
noncomputable def gather (f : V → Know V I → Bool) : Algorithm V I (St V I) (bits V I) where
  init _ i := (i, none, fun _ => none)
  send _ s _ := enc s.2.2
  step v s m :=
    (s.1, some (Finset.univ.filter (fun w => (m w).isSome)),
      Function.update (merge (fun w => (m w).map dec)) v
        (some (s.1, Finset.univ.filter (fun w => (m w).isSome))))
  out v s := f v s.2.2

/-- `u` is within distance `t` of `v`. -/
def Within (G : SimpleGraph V) (t : ℕ) (u v : V) : Prop := ∃ p : G.Walk u v, p.length ≤ t

variable {G : SimpleGraph V}

theorem within_symm {t : ℕ} {u v : V} (h : Within G t u v) : Within G t v u := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, by simpa using hp⟩

theorem within_comm {t : ℕ} {u v : V} : Within G t u v ↔ Within G t v u :=
  ⟨within_symm, within_symm⟩

theorem within_zero {u v : V} : Within G 0 u v ↔ u = v := by
  constructor
  · rintro ⟨p, hp⟩
    cases p with
    | nil => rfl
    | cons h q => simp at hp
  · rintro rfl
    exact ⟨Walk.nil, le_rfl⟩

theorem within_succ {t : ℕ} {u v : V} :
    Within G (t + 1) u v ↔ u = v ∨ ∃ w, G.Adj u w ∧ Within G t w v := by
  constructor
  · rintro ⟨p, hp⟩
    cases p with
    | nil => exact Or.inl rfl
    | cons h q => exact Or.inr ⟨_, h, q, by simp at hp; omega⟩
  · rintro (rfl | ⟨w, h, q, hq⟩)
    · exact ⟨Walk.nil, by simp⟩
    · exact ⟨Walk.cons h q, by simp; omega⟩

/-- Last-step form of `within_succ`. -/
theorem within_succ' {t : ℕ} {u v : V} :
    Within G (t + 1) u v ↔ u = v ∨ ∃ w, G.Adj w v ∧ Within G t u w := by
  rw [within_comm, within_succ]
  constructor
  · rintro (h | ⟨w, h, hw⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨w, h.symm, within_symm hw⟩
  · rintro (h | ⟨w, h, hw⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨w, h.symm, within_symm hw⟩

theorem within_mono {t t' : ℕ} (h : t ≤ t') {u v : V} (hw : Within G t u v) : Within G t' u v := by
  obtain ⟨p, hp⟩ := hw
  exact ⟨p, hp.trans h⟩

/-- Walks of length at most `R` ending at `v` carry over to a graph that has every edge of `G`
at the nodes within distance `R` of `v`. -/
theorem walk_transport {G G' : SimpleGraph V} {v : V} (R : ℕ)
    (hnear : ∀ u, Within G R u v → ∀ b, G.Adj u b → G'.Adj u b) :
    ∀ {u : V} (p : G.Walk u v), p.length ≤ R → ∃ p' : G'.Walk u v, p'.length = p.length
  | _, .nil, _ => ⟨.nil, rfl⟩
  | _, .cons h q, hlen => by
    have hq : q.length ≤ R := by simp at hlen; omega
    obtain ⟨q', hq'⟩ := walk_transport R hnear q hq
    exact ⟨.cons (hnear _ ⟨.cons h q, hlen⟩ _ h) q', by simp [hq']⟩

open Classical in
/-- The inputs and neighbour sets of the nodes within distance `t` of `v`. -/
noncomputable def ballData (G : SimpleGraph V) (inp : V → I) (t : ℕ) (v : V) : Know V I :=
  fun u => if Within G t u v then some (inp u, Finset.univ.filter (G.Adj u)) else none

variable (f : V → Know V I → Bool) (G) [DecidableRel G.Adj] (inp : V → I)

/-- One round of `gather`, written out. -/
theorem gather_step (t : ℕ) (v : V) (k : V → Know V I)
    (hk : ∀ w, ((gather f).run G inp t w).2.2 = k w) (hi : ((gather f).run G inp t v).1 = inp v) :
    (gather f).run G inp (t + 1) v =
      (inp v, some (Finset.univ.filter (G.Adj v)),
        Function.update (merge (fun w => if G.Adj w v then some (k w) else none)) v
          (some (inp v, Finset.univ.filter (G.Adj v)))) := by
  have hstep : ∀ s m, (gather f).step v s m =
      (s.1, some (Finset.univ.filter (fun w => (m w).isSome)),
        Function.update (merge (fun w => (m w).map dec)) v
          (some (s.1, Finset.univ.filter (fun w => (m w).isSome)))) := fun _ _ => rfl
  have hsend : ∀ w s u, (gather f).send w s u = enc s.2.2 := fun _ _ _ => rfl
  have hnb : Finset.univ.filter (fun w => (if G.Adj w v then
      some (enc ((gather f).run G inp t w).2.2) else none).isSome) =
      Finset.univ.filter (G.Adj v) := by
    ext w
    by_cases h : G.Adj w v
    · simp [h, G.adj_symm h]
    · have h' : ¬ G.Adj v w := fun h'' => h (G.adj_symm h'')
      simp [h, h']
  have hm : (fun w => (if G.Adj w v then
      some (enc ((gather f).run G inp t w).2.2) else none).map dec) =
      (fun w => if G.Adj w v then some (k w) else none) := by
    funext w
    by_cases h : G.Adj w v
    · simp only [h, if_true, Option.map_some, hk w, dec_enc]
    · simp [h]
  show (gather f).step v ((gather f).run G inp t v) (fun w => if G.Adj w v then
    some ((gather f).send w ((gather f).run G inp t w) v) else none) = _
  rw [hstep]
  simp only [hsend]
  rw [hnb, hm, hi]

/-- After `t + 1` rounds, every node knows the inputs and neighbour sets of all nodes within
distance `t`. -/
theorem gather_run : ∀ t v, (gather f).run G inp (t + 1) v =
    (inp v, some (Finset.univ.filter (G.Adj v)), ballData G inp t v) := by
  intro t
  induction t with
  | zero =>
    intro v
    rw [gather_step G f inp 0 v (fun _ _ => none) (fun _ => rfl) rfl]
    congr 2
    funext u
    by_cases huv : u = v
    · subst huv
      simp [ballData, within_zero] <;> (ext; simp)
    · rw [Function.update_of_ne huv, merge_none]
      · simp [ballData, within_zero, huv]
      · intro w k hw
        by_cases h : G.Adj w v
        · simp only [h, if_true, Option.some.injEq] at hw
          rw [← hw]
        · simp [h] at hw
  | succ t ih =>
    intro v
    rw [gather_step G f inp (t + 1) v (fun w => ballData G inp t w) (fun w => by rw [ih w])
      (by rw [ih v])]
    congr 2
    funext u
    by_cases huv : u = v
    · subst huv
      simp [ballData, within_succ'] <;> (ext; simp)
    · rw [Function.update_of_ne huv]
      by_cases hin : Within G (t + 1) u v
      · have hin' := hin
        rw [within_succ'] at hin'
        rcases hin' with h | ⟨w, hwv, hw⟩
        · exact absurd h huv
        · rw [merge_some _ u (inp u, Finset.univ.filter (G.Adj u))]
          · simp [ballData, hin] <;> (ext; simp)
          · refine ⟨w, ballData G inp t w, by simp [hwv], ?_⟩
            simp [ballData, hw] <;> (ext; simp)
          · intro w' k d hw' hk
            by_cases h : G.Adj w' v
            · simp only [h, if_true, Option.some.injEq] at hw'
              rw [← hw'] at hk
              simp only [ballData] at hk
              by_cases h2 : Within G t u w'
              · rw [if_pos h2] at hk
                rw [← Option.some.inj hk]
                exact Prod.ext rfl (by ext; simp)
              · rw [if_neg h2] at hk
                exact absurd hk (by simp)
            · simp [h] at hw'
      · rw [merge_none]
        · simp [ballData, hin]
        · intro w k hw
          by_cases h : G.Adj w v
          · simp only [h, if_true, Option.some.injEq] at hw
            rw [← hw]
            simp only [ballData]
            rw [if_neg]
            intro hwu
            exact hin (within_succ'.mpr (Or.inr ⟨w, h, hwu⟩))
          · simp [h] at hw

/-- The output of `gather` after `R + 1` rounds is `f` of the ball of radius `R`. -/
theorem gather_out (R : ℕ) (v : V) :
    (gather f).out v ((gather f).run G inp (R + 1) v) = f v (ballData G inp R v) := by
  rw [gather_run]
  rfl

/-- The graph read off a knowledge value: `a` and `b` are adjacent if one lists the other. -/
def reGraph (k : Know V I) : SimpleGraph V :=
  SimpleGraph.fromRel (fun a b => ∃ d, k a = some d ∧ b ∈ d.2)

open Classical in
/-- The inputs read off a knowledge value. -/
noncomputable def reInp [Nonempty I] (k : Know V I) : V → I :=
  fun u => (k u).elim (Classical.arbitrary I) Prod.fst

omit [DecidableRel G.Adj] in
/-- The ball data of the graph read off the ball data of `G` is the ball data of `G`. -/
theorem ballData_re [Nonempty I] (R : ℕ) (v : V) :
    ballData (reGraph (ballData G inp R v)) (reInp (ballData G inp R v)) R v =
      ballData G inp R v := by
  classical
  set k := ballData G inp R v with hk
  have hle : reGraph k ≤ G := by
    intro a b hab
    rw [reGraph, SimpleGraph.fromRel_adj] at hab
    rcases hab.2 with ⟨d, hd, hb⟩ | ⟨d, hd, hb⟩
    · simp only [hk, ballData] at hd
      by_cases hw : Within G R a v
      · rw [if_pos hw] at hd
        rw [← Option.some.inj hd] at hb
        simpa using hb
      · rw [if_neg hw] at hd
        exact absurd hd (by simp)
    · simp only [hk, ballData] at hd
      by_cases hw : Within G R b v
      · rw [if_pos hw] at hd
        rw [← Option.some.inj hd] at hb
        exact G.adj_symm (by simpa using hb)
      · rw [if_neg hw] at hd
        exact absurd hd (by simp)
  have hnear : ∀ u, Within G R u v → ∀ b, (reGraph k).Adj u b ↔ G.Adj u b := by
    intro u hu b
    refine ⟨fun h => hle h, fun h => ?_⟩
    rw [reGraph, SimpleGraph.fromRel_adj]
    refine ⟨G.ne_of_adj h, Or.inl ⟨(inp u, Finset.univ.filter (G.Adj u)), ?_, by simpa using h⟩⟩
    simp [hk, ballData, hu]
  have hwalk : ∀ (u : V) (p : G.Walk u v), p.length ≤ R →
      ∃ p' : (reGraph k).Walk u v, p'.length = p.length :=
    fun u p hp => walk_transport R (fun u hu b h => (hnear u hu b).mpr h) p hp
  have hwithin : ∀ u, Within (reGraph k) R u v ↔ Within G R u v := by
    intro u
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨p.mapLe hle, by simpa using hp⟩
    · rintro ⟨p, hp⟩
      obtain ⟨p', hp'⟩ := hwalk u p hp
      exact ⟨p', hp' ▸ hp⟩
  funext u
  by_cases hu : Within G R u v
  · have hu' := (hwithin u).mpr hu
    have hfil : Finset.univ.filter ((reGraph k).Adj u) = Finset.univ.filter (G.Adj u) := by
      ext b; simp [hnear u hu b]
    have hinp : reInp k u = inp u := by
      simp [reInp, hk, ballData, hu]
    have hku : k u = some (inp u, Finset.univ.filter (G.Adj u)) := by simp [hk, ballData, hu]
    rw [hku]
    simp only [ballData, if_pos hu', hfil, hinp]
  · have hu' : ¬ Within (reGraph k) R u v := fun h => hu ((hwithin u).mp h)
    have hku : k u = none := by simp [hk, ballData, hu]
    rw [hku]
    simp only [ballData, if_neg hu']

omit [DecidableRel G.Adj] in
/-- **Local decisions.** If a decision `F G inp v` depends only on the inputs and neighbour sets
of the nodes within distance `R` of `v`, then one algorithm, fixed before the graph, computes it
in `R + 1` rounds on every graph. -/
theorem local_of_ball [Nonempty I] (F : SimpleGraph V → (V → I) → V → Bool) (R : ℕ)
    (hF : ∀ (G G' : SimpleGraph V) (inp inp' : V → I) (v : V),
      ballData G inp R v = ballData G' inp' R v → F G inp v = F G' inp' v) :
    ∃ A : Algorithm V I (St V I) (bits V I), ∀ (G : SimpleGraph V) [DecidableRel G.Adj]
      (inp : V → I) (v : V), A.out v (A.run G inp (R + 1) v) = F G inp v := by
  refine ⟨gather (fun v k => F (reGraph k) (reInp k) v), fun G _ inp v => ?_⟩
  rw [gather_out]
  exact hF _ _ _ _ v (ballData_re G inp R v)

/-- `Within` has content: two distinct vertices are not within distance zero. -/
theorem not_within_zero : ¬ Within (⊤ : SimpleGraph (Fin 2)) 0 0 1 := by
  rw [within_zero]; decide

end LocalGather
