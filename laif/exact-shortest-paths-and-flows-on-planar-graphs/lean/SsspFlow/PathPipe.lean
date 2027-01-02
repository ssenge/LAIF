import SsspFlow.Congest
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.IntervalCases

/-!
# Pipelined delivery along a path

The source keeps the first entry and sends the remaining entries in order.
Each other vertex keeps the first value received from its predecessor and
forwards each subsequent value in the next round. At position `0 < j ≤ m`,
entry `j ≤ k ≤ m` arrives in round `k + j - 1`. In particular, vertex `s j`
keeps `w j` from round `2 * j - 1` onward. Only consecutive vertices exchange
values, even when the path has chords.
-/

set_option autoImplicit false

namespace SsspFlow.PathPipe

open Cslib.Congest

abbrev PipeIn (V : Type) := Option V × Option V × List ℕ

variable {V : Type}

private def inputAt (s : ℕ → V) (m : ℕ) (w : ℕ → ℕ) (j : ℕ) : PipeIn V :=
  (if 0 < j then some (s (j - 1)) else none,
   if j < m then some (s (j + 1)) else none,
   if j = 0 then (List.range (m + 1)).map w else [])

open Classical in
/-- The two path neighbours of a vertex and the list at the source. -/
noncomputable def pipeIn (s : ℕ → V) (m : ℕ) (w : ℕ → ℕ) (v : V) : PipeIn V :=
  if h : ∃ j, j ≤ m ∧ s j = v then inputAt s m w h.choose else (none, none, [])

private theorem pipeIn_at (s : ℕ → V) (m : ℕ)
    (hinj : ∀ j k, j ≤ m → k ≤ m → s j = s k → j = k) (w : ℕ → ℕ)
    (j : ℕ) (hj : j ≤ m) : pipeIn s m w (s j) = inputAt s m w j := by
  have h : ∃ k, k ≤ m ∧ s k = s j := ⟨j, hj, rfl⟩
  rw [pipeIn, dite_eq_left h, hinj h.choose j h.choose_spec.1 hj h.choose_spec.2]

/-- The local input, the number of completed rounds, the retained entry and
the entry to be sent in the next round. -/
structure PipeState (V : Type) where
  inp : PipeIn V
  time : ℕ
  kept : Option ℕ
  pending : Option ℕ

def pipeOut (_ : V) (q : PipeState V) : Option ℕ := q.kept

private def encode (B : ℕ) : Option ℕ → Msg (B + 1)
  | none => Algorithm.toMsg (B + 1) 0
  | some x => Algorithm.toMsg (B + 1) (x + 1)

private def fromCode : ℕ → Option ℕ
  | 0 => none
  | x + 1 => some x

private noncomputable def readMsg {b : ℕ} : Option (Msg b) → Option ℕ
  | none => none
  | some a => fromCode (Algorithm.ofMsg a)

private def relay (q : PipeState V) (x : Option ℕ) : PipeState V :=
  match q.kept with
  | none => ⟨q.inp, q.time + 1, x, none⟩
  | some y => ⟨q.inp, q.time + 1, some y, x⟩

/-- The source advances one index per round. Each relay consults only its predecessor. -/
noncomputable def pipeAlg (V : Type) [DecidableEq V] (B : ℕ) :
    Algorithm V (PipeIn V) (PipeState V) (B + 1) where
  init _ i := ⟨i, 0, i.2.2[0]?, i.2.2[1]?⟩
  send _ q v := if q.inp.2.1 = some v then encode B q.pending else encode B none
  step _ q msgs :=
    match q.inp.1 with
    | none => ⟨q.inp, q.time + 1, q.kept, q.inp.2.2[q.time + 2]?⟩
    | some u => relay q (readMsg (msgs u))
  out _ _ := true

private theorem entry (m : ℕ) (w : ℕ → ℕ) (k : ℕ) (hk : k ≤ m) :
    ((List.range (m + 1)).map w)[k]? = some (w k) := by
  have hl : k < ((List.range (m + 1)).map w).length := by
    rw [List.length_map, List.length_range]
    omega
  rw [List.getElem?_eq_getElem hl, List.getElem_map, List.getElem_range]

/-- Position `j` begins forwarding at time `2 * j`, starting with entry `j + 1`. -/
private def slot (m : ℕ) (w : ℕ → ℕ) (t j : ℕ) : Option ℕ :=
  if 2 * j ≤ t then ((List.range (m + 1)).map w)[t - j + 1]? else none

private theorem read_slot (B m : ℕ) (w : ℕ → ℕ) (hw : ∀ k, k ≤ m → w k < 2 ^ B)
    (t j : ℕ) : readMsg (some (encode B (slot m w t j))) = slot m w t j := by
  have hz : readMsg (some (encode B none)) = none := by
    have h : 0 < (2 : ℕ) ^ (B + 1) := Nat.pow_pos (by decide)
    rw [encode, readMsg, Algorithm.ofMsg_toMsg h, fromCode]
  unfold slot
  by_cases ht : 2 * j ≤ t
  · rw [ite_eq_left ht]
    by_cases hk : t - j + 1 ≤ m
    · have h : w (t - j + 1) + 1 < 2 ^ (B + 1) := by
        have := hw _ hk
        rw [pow_succ]
        omega
      rw [entry m w _ hk, encode, readMsg, Algorithm.ofMsg_toMsg h, fromCode]
    · have hl : ((List.range (m + 1)).map w).length ≤ t - j + 1 := by
        rw [List.length_map, List.length_range]
        omega
      rw [List.getElem?_eq_none hl]
      exact hz
  · rw [ite_eq_right ht]
    exact hz

private def model (s : ℕ → V) (m : ℕ) (w : ℕ → ℕ) (t j : ℕ) : PipeState V :=
  ⟨inputAt s m w j, t, if 2 * j ≤ t + 1 then some (w j) else none, slot m w t j⟩

private theorem relay_model (s : ℕ → V) (m : ℕ) (w : ℕ → ℕ) (t j : ℕ) (hj : j + 1 ≤ m) :
    relay (model s m w t (j + 1)) (slot m w t j) = model s m w (t + 1) (j + 1) := by
  rcases lt_trichotomy t (2 * j) with h | h | h
  · simp only [relay, model, slot, show ¬ 2 * j ≤ t by omega,
      show ¬ 2 * (j + 1) ≤ t + 1 by omega,
      show ¬ 2 * (j + 1) ≤ t + 1 + 1 by omega, ite_false]
  · have he : t - j + 1 = j + 1 := by omega
    simp only [relay, model, slot, show 2 * j ≤ t by omega,
      show ¬ 2 * (j + 1) ≤ t + 1 by omega,
      show 2 * (j + 1) ≤ t + 1 + 1 by omega, ite_true, ite_false, he, entry m w _ hj]
  · have he : t + 1 - (j + 1) = t - j := by omega
    simp only [relay, model, slot, show 2 * j ≤ t by omega,
      show 2 * (j + 1) ≤ t + 1 by omega,
      show 2 * (j + 1) ≤ t + 1 + 1 by omega, ite_true, he]

variable [DecidableEq V]

private theorem init_model (B : ℕ) (s : ℕ → V) (m : ℕ) (w : ℕ → ℕ) (j : ℕ) :
    (pipeAlg V B).init (s j) (inputAt s m w j) = model s m w 0 j := by
  cases j with
  | zero =>
    simp only [pipeAlg, model, slot, inputAt, ite_true, Nat.mul_zero, Nat.zero_le,
      Nat.sub_zero, Nat.zero_add, entry m w 0 (Nat.zero_le m)]
  | succ j =>
    simp only [pipeAlg, model, slot, inputAt, Nat.succ_ne_zero,
      show ¬ 2 * j.succ ≤ 0 + 1 by omega,
      show ¬ 2 * j.succ ≤ 0 by omega, ite_false]
    rfl

private theorem source_step (B : ℕ) (s : ℕ → V) (m : ℕ) (w : ℕ → ℕ) (t : ℕ)
    (msgs : V → Option (Msg (B + 1))) :
    (pipeAlg V B).step (s 0) (model s m w t 0) msgs = model s m w (t + 1) 0 := by
  simp only [pipeAlg, model, slot, inputAt, Nat.lt_irrefl, ite_true, ite_false,
    Nat.mul_zero, Nat.zero_le, Nat.sub_zero]

private theorem relay_step (B : ℕ) (s : ℕ → V) (m : ℕ) (w : ℕ → ℕ) (t j : ℕ)
    (msgs : V → Option (Msg (B + 1))) :
    (pipeAlg V B).step (s (j + 1)) (model s m w t (j + 1)) msgs =
      relay (model s m w t (j + 1)) (readMsg (msgs (s j))) := by
  simp only [pipeAlg, model, inputAt, show 0 < j + 1 by omega, ite_true, Nat.add_sub_cancel]

private theorem send_model (B : ℕ) (s : ℕ → V) (m : ℕ) (w : ℕ → ℕ) (t j : ℕ) (hj : j < m) :
    (pipeAlg V B).send (s j) (model s m w t j) (s (j + 1)) = encode B (slot m w t j) := by
  simp [pipeAlg, model, inputAt, hj]

private theorem run_model (B : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : ℕ → V) (m : ℕ) (hadj : ∀ j, j < m → G.Adj (s j) (s (j + 1)))
    (hinj : ∀ j k, j ≤ m → k ≤ m → s j = s k → j = k) (w : ℕ → ℕ) (hw : ∀ j, j ≤ m → w j < 2 ^ B) :
    ∀ t j, j ≤ m → (pipeAlg V B).run G (pipeIn s m w) t (s j) = model s m w t j := by
  intro t
  induction t with
  | zero =>
    intro j hj
    simp only [Algorithm.run, pipeIn_at s m hinj w j hj, init_model]
  | succ t ih =>
    intro j hj
    cases j with
    | zero => simp only [Algorithm.run, ih 0 hj, source_step]
    | succ j =>
      have h : j < m := hj
      change (pipeAlg V B).run G (pipeIn s m w) (t + 1) (s (j + 1)) =
        model s m w (t + 1) (j + 1)
      simp only [Algorithm.run, ih (j + 1) hj, relay_step, hadj j h, ite_true,
        ih j h.le, send_model B s m w t j h, read_slot B m w hw, relay_model s m w t j hj]

theorem pipe_spec {V : Type} [DecidableEq V] (B : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : ℕ → V) (m : ℕ) (hadj : ∀ j, j < m → G.Adj (s j) (s (j + 1)))
    (hinj : ∀ j k, j ≤ m → k ≤ m → s j = s k → j = k) (w : ℕ → ℕ) (hw : ∀ j, j ≤ m → w j < 2 ^ B) :
    ∀ t, 2 * m ≤ t → ∀ j, j ≤ m →
      pipeOut (s j) ((pipeAlg V B).run G (pipeIn s m w) t (s j)) = some (w j) := by
  intro t ht j hj
  rw [run_model B G s m hadj hinj w hw t j hj]
  simp only [pipeOut, model, show 2 * j ≤ t + 1 by omega, ite_true]

/-- On the three-vertex path, the last two vertices receive distinct entries. -/
theorem pipe_spec_nonvacuous :
    let s : ℕ → Fin 3 := fun j => ⟨j % 3, Nat.mod_lt _ (by decide)⟩
    let w : ℕ → ℕ := fun j => if h : j < 3 then ![1, 2, 3] ⟨j, h⟩ else 0
    (∀ j, j < 2 → (SimpleGraph.pathGraph 3).Adj (s j) (s (j + 1))) ∧
    (∀ j k, j ≤ 2 → k ≤ 2 → s j = s k → j = k) ∧
    (∀ j, j ≤ 2 → w j < 2 ^ 2) ∧
    w 2 ≠ w 1 ∧
    pipeOut (2 : Fin 3) ((pipeAlg (Fin 3) 2).run (SimpleGraph.pathGraph 3) (pipeIn s 2 w) 4 2) =
      some 3 := by
  intro s w
  have hadj : ∀ j, j < 2 → (SimpleGraph.pathGraph 3).Adj (s j) (s (j + 1)) := by
    intro j hj
    rw [SimpleGraph.pathGraph_adj]
    dsimp only [s]
    interval_cases j <;> decide
  have hinj : ∀ j k, j ≤ 2 → k ≤ 2 → s j = s k → j = k := by
    intro j k hj hk
    dsimp only [s]
    interval_cases j <;> interval_cases k <;> decide
  have hw : ∀ j, j ≤ 2 → w j < 2 ^ 2 := by
    intro j hj
    dsimp only [w]
    interval_cases j <;> decide
  refine ⟨hadj, hinj, hw, ?_, ?_⟩
  · change (3 : ℕ) ≠ 2
    decide
  exact pipe_spec 2 (SimpleGraph.pathGraph 3) s 2 hadj hinj w hw 4 (by decide) 2 (by decide)


end SsspFlow.PathPipe
