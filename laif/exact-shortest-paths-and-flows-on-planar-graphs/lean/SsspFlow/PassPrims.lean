import SsspFlow.Congest
import SsspFlow.PathPipe
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Pointer iteration and summation in CONGEST

A pointer step copies a value from the selected neighbour. A missing pointer
acts as a fixed point.

For summation, the first signal from the root fixes a parent. Each round moves
all mass at a vertex to its parent, with undiscovered vertices and the root
retaining their mass. The root's running total travels in the other direction.
Discovery, transfer and broadcast overlap, so the algorithm needs no radius bound.
-/

set_option autoImplicit false

namespace SsspFlow.Congest

open Cslib.Congest Cslib.Congest.Algorithm

private noncomputable def chase (V : Type) (B : ℕ) :
    Algorithm V (Option V × ℕ) (Option V × ℕ) B where
  init _ i := i
  send _ s _ := toMsg B s.2
  step _ s m := (s.1, match s.1 with
    | none => s.2
    | some u => ((m u).map ofMsg).getD s.2)
  out _ _ := true

/-- After `t` rounds a node holds the value of the node `t` pointer steps away. -/
theorem chase_spec (V : Type) [DecidableEq V] (B : ℕ) :
    ∃ (σ : Type) (A : Algorithm V (Option V × ℕ) σ B) (out : σ → ℕ),
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (inp : V → Option V × ℕ),
        (∀ v u, (inp v).1 = some u → G.Adj u v) → (∀ v, (inp v).2 < 2 ^ B) →
        ∀ (t : ℕ) (v : V), out (A.run G inp t v) = (inp ((fun w => ((inp w).1).getD w)^[t] v)).2 := by
  refine ⟨_, chase V B, Prod.snd, ?_⟩
  intro G inst inp ha hb t v
  let f := fun w => ((inp w).1).getD w
  have state : ∀ n w, (chase V B).run G inp n w = ((inp w).1, (inp (f^[n] w)).2) := by
    intro n
    induction n with
    | zero => intro w; rfl
    | succ n ih =>
      intro w
      simp only [Algorithm.run, Function.iterate_succ_apply, ih]
      cases h : (inp w).1 with
      | none =>
        have hf : f w = w := by simp [f, h]
        simp [chase, hf]
      | some u =>
        have hf : f w = u := by simp [f, h]
        simp [chase, hf, ha w u h, ofMsg_toMsg (hb (f^[n] u))]
  rw [state t v]

/-- On a triangle, the first vertex copies the second vertex's value. -/
theorem chase_spec_nonvacuous :
    let i : Fin 3 → Option (Fin 3) × ℕ := ![(some 1, 0), (some 2, 1), (none, 2)]
    (∀ v u, (i v).1 = some u → triNet.G.Adj u v) ∧ (∀ v, (i v).2 < 2 ^ 2) ∧
    ∃ (σ : Type) (A : Algorithm (Fin 3) (Option (Fin 3) × ℕ) σ 2) (out : σ → ℕ),
      (∀ t v, out (A.run triNet.G i t v) = (i ((fun w => (i w).1.getD w)^[t] v)).2) ∧
      out (A.run triNet.G i 1 0) = 1 ∧ out (A.run triNet.G i 1 0) ≠ (i 0).2 := by
  intro i
  have ha : ∀ v u, (i v).1 = some u → triNet.G.Adj u v := by dsimp only [i]; decide
  have hb : ∀ v, (i v).2 < 2 ^ 2 := by dsimp only [i]; decide
  obtain ⟨σ, A, out, h⟩ := chase_spec (Fin 3) 2
  have he : out (A.run triNet.G i 1 0) = 1 := h triNet.G i ha hb 1 0
  refine ⟨ha, hb, σ, A, out, h triNet.G i ha hb, he, ?_⟩
  rw [he]
  change (1 : ℕ) ≠ 0
  decide

namespace PassTree

variable {V : Type}

/-- An absent link denotes an undiscovered vertex. The root has link `some none`. -/
structure Node (V : Type) where
  link : Option (Option V)
  mass : ℕ
  echo : ℕ

def dest (v : V) (s : Node V) : V := s.link.join.getD v

def startNode (i : Bool × ℕ) : Node V :=
  ⟨if i.1 then some none else none, i.2, 0⟩

open Classical in
noncomputable def attach (l : Option (Option V)) (P : V → Prop) : Option (Option V) :=
  if l.isSome then l else if h : ∃ u, P u then some (some h.choose) else none

def reply (s : Node V) (recv : V → ℕ) : ℕ :=
  match s.link.join with
  | none => s.mass
  | some p => recv p

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) (inp : V → Bool × ℕ)

/-- The simultaneous evolution of the links, mass and return values. -/
noncomputable def model : ℕ → V → Node V
  | 0 => fun v => startNode (inp v)
  | t + 1 => fun v =>
    let s := model t
    ⟨attach (s v).link (fun u => G.Adj u v ∧ (s u).link.isSome = true),
     ∑ u, if dest u (s u) = v then (s u).mass else 0,
     reply (s v) (fun u => (s u).echo)⟩

def Seen (t : ℕ) (v : V) : Prop := (model G inp t v).link.isSome = true

theorem link_step (t : ℕ) (v : V) :
    (model G inp (t + 1) v).link =
      attach (model G inp t v).link (fun u => G.Adj u v ∧ Seen G inp t u) := rfl

theorem stay {k t : ℕ} {v : V} (hv : Seen G inp k v) (ht : k ≤ t) :
    (model G inp t v).link = (model G inp k v).link := by
  induction ht with
  | refl => rfl
  | step t ih =>
    unfold Seen at hv
    rw [link_step, ih, attach, ite_eq_left hv]

theorem later {k t : ℕ} {v : V} (hv : Seen G inp k v) (ht : k ≤ t) :
    Seen G inp t v := by
  unfold Seen
  rw [stay G inp hv ht]
  exact hv

theorem seen_zero (v : V) : Seen G inp 0 v ↔ (inp v).1 = true := by
  cases h : (inp v).1 <;> simp [Seen, model, startNode, h]

theorem seen_adj {u v : V} {k : ℕ} (h : G.Adj u v) (hu : Seen G inp k u) :
    Seen G inp (k + 1) v := by
  by_cases hv : Seen G inp k v
  · exact later G inp hv (Nat.le_succ k)
  have he : ∃ w, G.Adj w v ∧ Seen G inp k w := ⟨u, h, hu⟩
  unfold Seen at hv ⊢
  rw [link_step, attach, ite_eq_right hv, dite_eq_left he] <;> rfl

theorem seen_walk {a b : V} (p : G.Walk a b) (k : ℕ) (ha : Seen G inp k a) :
    Seen G inp (k + p.length) b := by
  induction p generalizing k with
  | nil => exact ha
  | cons h q ih =>
    rw [SimpleGraph.Walk.length_cons, show k + (q.length + 1) = k + 1 + q.length by omega]
    exact ih (k + 1) (seen_adj G inp h ha)

/-- A vertex reached by round `k` keeps a parent reached by round `k - 1`,
unless it was marked initially. -/
theorem predecessor {k t : ℕ} {v : V} (hv : Seen G inp k v) (ht : k ≤ t) :
    ((inp v).1 = true ∧ (model G inp t v).link = some none) ∨
    ∃ p, (model G inp t v).link = some (some p) ∧ G.Adj p v ∧ Seen G inp (k - 1) p := by
  induction k with
  | zero =>
    have h := (seen_zero G inp v).1 hv
    left
    refine ⟨h, ?_⟩
    rw [stay G inp hv ht]
    simp [model, startNode, h]
  | succ k ih =>
    by_cases hold : Seen G inp k v
    · rcases ih hold (by omega) with h | ⟨p, hp, ha, hs⟩
      · exact Or.inl h
      · exact Or.inr ⟨p, hp, ha, later G inp hs (by omega)⟩
    unfold Seen at hold
    rw [stay G inp hv ht, link_step, attach, ite_eq_right hold]
    by_cases he : ∃ u, G.Adj u v ∧ Seen G inp k u
    · rw [dite_eq_left he]
      exact Or.inr ⟨he.choose, rfl, he.choose_spec.1, he.choose_spec.2⟩
    · unfold Seen at hv
      rw [link_step, attach, ite_eq_right hold, dite_eq_right he] at hv
      cases hv

theorem valid {t : ℕ} {v p : V} (h : (model G inp t v).link.join = some p) :
    G.Adj p v := by
  have hv : Seen G inp t v := by
    unfold Seen
    cases hl : (model G inp t v).link with
    | none => rw [hl] at h; cases h
    | some l => rfl
  rcases predecessor G inp hv le_rfl with ⟨_, hl⟩ | ⟨u, hl, hu, _⟩
  · rw [hl] at h
    cases h
  · rw [hl] at h
    have e : u = p := Option.some.inj h
    exact e ▸ hu

theorem move_seen {k t : ℕ} {v : V} (hv : Seen G inp (k + 1) v) (ht : k + 1 ≤ t) :
    Seen G inp k (dest v (model G inp t v)) := by
  rcases predecessor G inp hv ht with ⟨h, hl⟩ | ⟨p, hl, _, hp⟩
  · rw [dest, hl]
    exact later G inp ((seen_zero G inp v).2 h) (Nat.zero_le k)
  · rw [dest, hl]
    exact hp

theorem at_root {r : V} (hr : ∀ v, (inp v).1 = true ↔ v = r)
    {k t : ℕ} (ht : k ≤ t) (v : V) (hv : Seen G inp k v) :
    (fun w => dest w (model G inp t w))^[k] v = r := by
  induction k generalizing v with
  | zero => exact (hr v).1 ((seen_zero G inp v).1 hv)
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (by omega) _ (move_seen G inp hv ht)

theorem mass_step (t : ℕ) (v : V) :
    (model G inp (t + 1) v).mass =
      ∑ u, if dest u (model G inp t u) = v then (model G inp t u).mass else 0 := rfl

theorem echo_step (t : ℕ) (v : V) :
    (model G inp (t + 1) v).echo =
      reply (model G inp t v) (fun u => (model G inp t u).echo) := rfl

theorem total (t : ℕ) : ∑ v, (model G inp t v).mass = ∑ v, (inp v).2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [mass_step]
    rw [Finset.sum_comm]
    simpa only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] using ih

theorem mass_le (t : ℕ) (v : V) : (model G inp t v).mass ≤ ∑ u, (inp u).2 := by
  rw [← total G inp t]
  exact Finset.single_le_sum (f := fun u => (model G inp t u).mass)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)

theorem echo_le (t : ℕ) (v : V) : (model G inp t v).echo ≤ ∑ u, (inp u).2 := by
  induction t generalizing v with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    rw [echo_step, reply]
    cases (model G inp t v).link.join with
    | none => exact mass_le G inp t v
    | some p => exact ih p

/-- After discovery, each additional round confines the mass to one fewer layer. -/
theorem support_mass {D : ℕ} (hall : ∀ v, Seen G inp D v) (t : ℕ) (ht : D ≤ t)
    (k : ℕ) (hk : k ≤ D) (v : V) (hv : ¬ Seen G inp (D - k) v) :
    (model G inp (t + k) v).mass = 0 := by
  induction k generalizing v with
  | zero => exact (hv (hall v)).elim
  | succ k ih =>
    rw [Nat.add_succ, mass_step]
    apply Finset.sum_eq_zero
    intro u _
    by_cases he : dest u (model G inp (t + k) u) = v
    · rw [ite_eq_left he]
      apply ih (by omega) u
      intro hu
      rw [show D - k = D - (k + 1) + 1 by omega] at hu
      have hm := move_seen G inp hu (show D - (k + 1) + 1 ≤ t + k by omega)
      rw [he] at hm
      exact hv hm
    · exact ite_eq_right he

theorem root_mass {D : ℕ} {r : V} (hr : ∀ v, (inp v).1 = true ↔ v = r)
    (hall : ∀ v, Seen G inp D v) {t : ℕ} (ht : 2 * D ≤ t) :
    (model G inp t r).mass = ∑ u, (inp u).2 := by
  rw [← total G inp t, Finset.sum_eq_single r]
  · intro u _ hu
    have hz : ¬ Seen G inp (D - D) u := by
      rw [Nat.sub_self, seen_zero, hr]
      exact hu
    have h := support_mass G inp hall (t - D) (by omega) D le_rfl u hz
    rwa [Nat.sub_add_cancel (by omega : D ≤ t)] at h
  · simp

theorem broadcast {D : ℕ} {r : V} (hr : ∀ v, (inp v).1 = true ↔ v = r)
    (hall : ∀ v, Seen G inp D v) (k : ℕ) (v : V) (hv : Seen G inp k v)
    (t : ℕ) (ht : 2 * D + 1 + k ≤ t) :
    (model G inp t v).echo = ∑ u, (inp u).2 := by
  induction k generalizing v t with
  | zero =>
    cases t with
    | zero => omega
    | succ t =>
      have hi := (seen_zero G inp v).1 hv
      have hl : (model G inp t v).link = some none := by
        rw [stay G inp hv (Nat.zero_le t)]
        simp [model, startNode, hi]
      rw [echo_step, reply, hl]
      have he := (hr v).1 hi
      subst v
      exact root_mass G inp hr hall (by omega)
  | succ k ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [echo_step, reply]
      rcases predecessor G inp hv (show k + 1 ≤ t by omega) with ⟨hi, hl⟩ | ⟨p, hl, _, hp⟩
      · rw [hl]
        have he := (hr v).1 hi
        subst v
        exact root_mass G inp hr hall (by omega)
      · rw [hl]
        exact ih p hp t (by omega)

/-- Two flags and two numerical fields fill the available bandwidth. -/
noncomputable def wire (B : ℕ) :
    (Bool × Bool × Msg B × Msg B) ≃ Msg (2 * B + 2) :=
  Fintype.equivOfCardEq (by
    simp only [Msg, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [two_mul B, pow_add, pow_add]
    ring)

noncomputable def sendTree (B : ℕ) (u : V) (s : Node V) (v : V) : Msg (2 * B + 2) :=
  wire B (s.link.isSome, decide (dest u s = v), toMsg B s.mass, toMsg B s.echo)

abbrev Packet := Bool × ℕ × ℕ

noncomputable def receive (B : ℕ) : Option (Msg (2 * B + 2)) → Packet
  | none => (false, 0, 0)
  | some m =>
    let x := (wire B).symm m
    (x.1, if x.2.1 then ofMsg x.2.2.1 else 0, ofMsg x.2.2.2)

theorem receive_send (B : ℕ) (u : V) (s : Node V) (v : V)
    (hm : s.mass < 2 ^ B) (he : s.echo < 2 ^ B) :
    receive B (some (sendTree B u s v)) =
      (s.link.isSome, if dest u s = v then s.mass else 0, s.echo) := by
  simp [receive, sendTree, ofMsg_toMsg hm, ofMsg_toMsg he]

noncomputable def updateNode (v : V) (s : Node V) (m : V → Packet) : Node V :=
  ⟨attach s.link (fun u => (m u).1 = true),
   ∑ u, if u = v then (if dest v s = v then s.mass else 0) else (m u).2.1,
   reply s (fun u => (m u).2.2)⟩

noncomputable def treeAlg (V : Type) [Fintype V] [DecidableEq V] (B : ℕ) :
    Algorithm V (Bool × ℕ) (Node V) (2 * B + 2) where
  init _ i := startNode i
  send := sendTree B
  step v s m := updateNode v s (fun u => receive B (m u))
  out _ _ := true

variable [DecidableRel G.Adj]

noncomputable def inbox (t : ℕ) (v u : V) : Packet :=
  let s := model G inp t u
  if G.Adj u v then (s.link.isSome, if dest u s = v then s.mass else 0, s.echo)
  else (false, 0, 0)

theorem update_model (t : ℕ) (v : V) :
    updateNode v (model G inp t v) (inbox G inp t v) = model G inp (t + 1) v := by
  have hl : (fun u => (inbox G inp t v u).1 = true) =
      (fun u => G.Adj u v ∧ Seen G inp t u) := by
    funext u
    by_cases h : G.Adj u v <;> simp [inbox, h, Seen]
  have hm : ∀ u, (if u = v then
      (if dest v (model G inp t v) = v then (model G inp t v).mass else 0)
      else (inbox G inp t v u).2.1) =
      if dest u (model G inp t u) = v then (model G inp t u).mass else 0 := by
    intro u
    by_cases huv : u = v
    · subst u
      rw [ite_eq_left rfl]
    rw [ite_eq_right huv]
    by_cases ha : G.Adj u v
    · simp [inbox, ha]
    have hn : dest u (model G inp t u) ≠ v := by
      unfold dest
      cases hp : (model G inp t u).link.join with
      | none => exact huv
      | some p =>
        change p ≠ v
        intro he
        subst p
        exact ha (valid G inp hp).symm
    simp [inbox, ha, hn]
  have he : reply (model G inp t v) (fun u => (inbox G inp t v u).2.2) =
      reply (model G inp t v) (fun u => (model G inp t u).echo) := by
    unfold reply
    cases hp : (model G inp t v).link.join with
    | none => rfl
    | some p => simp [inbox, valid G inp hp]
  unfold updateNode
  rw [hl, he]
  simp only [hm] <;> rfl

theorem run_model (B : ℕ) (hb : ∑ v, (inp v).2 < 2 ^ B) (t : ℕ) :
    (treeAlg V B).run G inp t = model G inp t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext v
    rw [Algorithm.run, ih]
    have hm : (fun u => receive B (if G.Adj u v then
        some (sendTree B u (model G inp t u) v) else none)) = inbox G inp t v := by
      funext u
      by_cases ha : G.Adj u v
      · rw [ite_eq_left ha, receive_send B u _ v ((mass_le G inp t u).trans_lt hb)
          ((echo_le G inp t u).trans_lt hb)]
        simp [inbox, ha]
      · simp [ha, receive, inbox]
    change updateNode v (model G inp t v) (fun u => receive B (if G.Adj u v then
        some (sendTree B u (model G inp t u) v) else none)) = _
    rw [hm, update_model]

end PassTree

open PassTree in
/-- A tree towards the root and the sum of all numbers at every node, in `3 D + 3` rounds. -/
theorem treeSum_spec (V : Type) [Fintype V] [DecidableEq V] (B : ℕ) :
    ∃ (σ : Type) (A : Algorithm V (Bool × ℕ) σ (2 * B + 2)) (out : σ → ℕ × Option V),
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (inp : V → Bool × ℕ) (r : V) (D : ℕ),
        (∀ v, (inp v).1 = true ↔ v = r) → (∀ v, ∃ p : G.Walk r v, p.length ≤ D) →
        ∑ v, (inp v).2 < 2 ^ B →
        ∀ t, 3 * D + 3 ≤ t → ∀ v,
          (out (A.run G inp t v)).1 = ∑ u, (inp u).2 ∧
          (∀ p, (out (A.run G inp t v)).2 = some p → G.Adj p v) ∧
          (fun w => ((out (A.run G inp t w)).2).getD w)^[D] v = r := by
  refine ⟨Node V, treeAlg V B, fun s => (s.echo, s.link.join), ?_⟩
  intro G inst inp r D hr hd hb t ht v
  have hall : ∀ w, Seen G inp D w := by
    intro w
    obtain ⟨p, hp⟩ := hd w
    have hs := seen_walk G inp p 0 ((seen_zero G inp r).2 ((hr r).2 rfl))
    rw [zero_add] at hs
    exact later G inp hs hp
  rw [run_model G inp B hb t]
  exact ⟨broadcast G inp hr hall D v (hall v) t (by omega),
    fun _ h => valid G inp h, at_root G inp hr (show D ≤ t by omega) v (hall v)⟩

/-- On a triangle with unit inputs the root's total is three. -/
theorem treeSum_spec_nonvacuous :
    let i : Fin 3 → Bool × ℕ := fun v => (decide (v = 0), 1)
    (∀ v, (i v).1 = true ↔ v = 0) ∧
    (∀ v, ∃ p : triNet.G.Walk 0 v, p.length ≤ 1) ∧
    (∑ v, (i v).2 < 2 ^ 2) ∧
    ∃ (σ : Type) (A : Algorithm (Fin 3) (Bool × ℕ) σ (2 * 2 + 2))
      (out : σ → ℕ × Option (Fin 3)),
      (∀ t, 6 ≤ t → ∀ v,
        (out (A.run triNet.G i t v)).1 = ∑ u, (i u).2 ∧
        (∀ p, (out (A.run triNet.G i t v)).2 = some p → triNet.G.Adj p v) ∧
        (fun w => ((out (A.run triNet.G i t w)).2).getD w)^[1] v = 0) ∧
      (out (A.run triNet.G i 6 0)).1 = 3 ∧ (out (A.run triNet.G i 6 0)).1 ≠ (i 0).2 := by
  intro i
  have hr : ∀ v, (i v).1 = true ↔ v = 0 := by simp [i]
  have hd : ∀ v, ∃ p : triNet.G.Walk 0 v, p.length ≤ 1 := triNet_diam 0
  have hs : ∑ v, (i v).2 = 3 := by simp [i]
  have hb : ∑ v, (i v).2 < 2 ^ 2 := by rw [hs]; decide
  obtain ⟨σ, A, out, h⟩ := treeSum_spec (Fin 3) 2
  have he := (h triNet.G i 0 1 hr hd hb 6 (by decide) 0).1.trans hs
  refine ⟨hr, hd, hb, σ, A, out, h triNet.G i 0 1 hr hd hb, he, ?_⟩
  rw [he]
  change (3 : ℕ) ≠ 1
  decide


end SsspFlow.Congest
