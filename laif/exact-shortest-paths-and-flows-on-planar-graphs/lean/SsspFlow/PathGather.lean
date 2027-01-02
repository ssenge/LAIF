import SsspFlow.Congest
import SsspFlow.PathPipe

/-!
# Gathering words along a path

Each vertex first sends its own word to its predecessor. In each subsequent
round it forwards the word just received from its successor. Code zero marks
an empty slot and code `x + 1` carries word `x`. After `t` rounds, vertex `s j`
has the words at positions `j` through `min (j + t) m` in order. Once the last
word has arrived, empty slots leave this list unchanged.
-/

set_option autoImplicit false

namespace SsspFlow.Congest

open Cslib.Congest Cslib.Congest.Algorithm

namespace Gather

variable {V : Type}

/-- The local input, the next code to send and the words gathered so far. -/
structure State (V : Type) where
  inp : Option V × Option V × ℕ
  pending : ℕ
  words : List ℕ

private def advance (q : State V) : ℕ → State V
  | 0 => ⟨q.inp, 0, q.words⟩
  | x + 1 => ⟨q.inp, x + 1, q.words ++ [x]⟩

private noncomputable def readCode {b : ℕ} : Option (Msg b) → ℕ
  | none => 0
  | some a => ofMsg a

private noncomputable def receive {b : ℕ} (msgs : V → Option (Msg b)) : Option V → ℕ
  | none => 0
  | some u => readCode (msgs u)

/-- Each vertex reads from its successor and sends to its predecessor. -/
noncomputable def alg (V : Type) [DecidableEq V] (B : ℕ) :
    Algorithm V (Option V × Option V × ℕ) (State V) (B + 1) where
  init _ i := ⟨i, i.2.2 + 1, [i.2.2]⟩
  send _ q v := if q.inp.1 = some v then toMsg (B + 1) q.pending else toMsg (B + 1) 0
  step _ q msgs := advance q (receive msgs q.inp.2.1)
  out _ _ := true

private def code (m : ℕ) (w : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k ≤ m then w k + 1 else 0

private theorem code_lt (B m : ℕ) (w : ℕ → ℕ) (hw : ∀ k, w k < 2 ^ B) (k : ℕ) :
    code m w k < 2 ^ (B + 1) := by
  have := hw k
  rw [code, pow_succ]
  split <;> omega

private def model (i : Option V × Option V × ℕ) (m : ℕ) (w : ℕ → ℕ) (t j : ℕ) : State V :=
  ⟨i, code m w (j + t), (List.range (min t (m - j) + 1)).map fun k => w (j + k)⟩

private theorem advance_model (i : Option V × Option V × ℕ) (m : ℕ) (w : ℕ → ℕ) (t j : ℕ) :
    advance (model i m w t j) (code m w (j + (t + 1))) = model i m w (t + 1) j := by
  by_cases h : j + (t + 1) ≤ m
  · simp only [model, code, if_pos h, advance, min_eq_left (show t ≤ m - j by omega),
      min_eq_left (show t + 1 ≤ m - j by omega), List.range_succ, List.map_append,
      List.map_singleton]
  · simp only [model, code, if_neg h, advance, min_eq_right (show m - j ≤ t by omega),
      min_eq_right (show m - j ≤ t + 1 by omega)]

variable [DecidableEq V]

private theorem step_model (B : ℕ) (v : V) (i : Option V × Option V × ℕ)
    (m : ℕ) (w : ℕ → ℕ) (t j : ℕ) (msgs : V → Option (Msg (B + 1))) :
    (alg V B).step v (model i m w t j) msgs =
      advance (model i m w t j) (receive msgs i.2.1) := rfl

private theorem send_model (B : ℕ) (u v : V) (i : Option V × Option V × ℕ)
    (m : ℕ) (w : ℕ → ℕ) (t j : ℕ) (hp : i.1 = some v) :
    (alg V B).send u (model i m w t j) v = toMsg (B + 1) (code m w (j + t)) := by
  simp [alg, model, hp]

private theorem run_model (B : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (inp : V → Option V × Option V × ℕ) (s : ℕ → V) (m : ℕ)
    (hadj : ∀ j, j < m → G.Adj (s j) (s (j + 1)))
    (hprev : ∀ j, j ≤ m → (inp (s j)).1 = if j = 0 then none else some (s (j - 1)))
    (hnext : ∀ j, j ≤ m → (inp (s j)).2.1 = if j < m then some (s (j + 1)) else none)
    (hw : ∀ v, (inp v).2.2 < 2 ^ B) :
    ∀ t j, j ≤ m → (alg V B).run G inp t (s j) =
      model (inp (s j)) m (fun k => (inp (s k)).2.2) t j := by
  let w : ℕ → ℕ := fun k => (inp (s k)).2.2
  change ∀ t j, j ≤ m → (alg V B).run G inp t (s j) = model (inp (s j)) m w t j
  intro t
  induction t with
  | zero =>
    intro j hj
    simp only [Algorithm.run, model, code, Nat.add_zero, if_pos hj, Nat.zero_min]
    rfl
  | succ t ih =>
    intro j hj
    change (alg V B).run G inp (t + 1) (s j) = model (inp (s j)) m w (t + 1) j
    simp only [Algorithm.run, ih j hj, step_model]
    rw [← advance_model (inp (s j)) m w t j]
    apply congrArg (advance (model (inp (s j)) m w t j))
    rw [hnext j hj]
    by_cases h : j < m
    · have hp : (inp (s (j + 1))).1 = some (s j) := by
        rw [hprev (j + 1) h, if_neg (show j + 1 ≠ 0 by omega), Nat.add_sub_cancel]
      have hcode := code_lt B m w (fun k => hw (s k)) (j + 1 + t)
      simp only [if_pos h, receive, if_pos (hadj j h).symm, ih (j + 1) h]
      rw [send_model B (s (j + 1)) (s j) (inp (s (j + 1))) m w t (j + 1) hp,
        readCode, ofMsg_toMsg hcode, show j + 1 + t = j + (t + 1) by omega]
    · rw [if_neg h, receive, code, if_neg (show ¬ j + (t + 1) ≤ m by omega)]

theorem first_words (B : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (inp : V → Option V × Option V × ℕ) (s : ℕ → V) (m : ℕ)
    (hadj : ∀ j, j < m → G.Adj (s j) (s (j + 1)))
    (hprev : ∀ j, j ≤ m → (inp (s j)).1 = if j = 0 then none else some (s (j - 1)))
    (hnext : ∀ j, j ≤ m → (inp (s j)).2.1 = if j < m then some (s (j + 1)) else none)
    (hw : ∀ v, (inp v).2.2 < 2 ^ B) (t : ℕ) (ht : m ≤ t) :
    ((alg V B).run G inp t (s 0)).words = (List.range (m + 1)).map fun j => (inp (s j)).2.2 := by
  rw [run_model B G inp s m hadj hprev hnext hw t 0 (Nat.zero_le m)]
  simp only [model, Nat.sub_zero, min_eq_right ht, Nat.zero_add]

end Gather

/-- The first node of a path learns the words of all its nodes in `m` rounds. The input is the previous
node, the next node and the own word. -/
theorem gather_spec (V : Type) [DecidableEq V] (B : ℕ) :
    ∃ (σ : Type) (A : Algorithm V (Option V × Option V × ℕ) σ (B + 1)) (out : σ → List ℕ),
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (inp : V → Option V × Option V × ℕ) (s : ℕ → V) (m : ℕ),
        (∀ j, j < m → G.Adj (s j) (s (j + 1))) → (∀ j k, j ≤ m → k ≤ m → s j = s k → j = k) →
        (∀ j, j ≤ m → (inp (s j)).1 = if j = 0 then none else some (s (j - 1))) →
        (∀ j, j ≤ m → (inp (s j)).2.1 = if j < m then some (s (j + 1)) else none) →
        (∀ v, (inp v).2.2 < 2 ^ B) →
        ∀ t, m ≤ t → out (A.run G inp t (s 0)) = (List.range (m + 1)).map fun j => (inp (s j)).2.2 := by
  refine ⟨Gather.State V, Gather.alg V B, Gather.State.words, ?_⟩
  intro G _ inp s m hadj _hinj hprev hnext hw t ht
  exact Gather.first_words B G inp s m hadj hprev hnext hw t ht

/-- On a three-vertex path, the first vertex learns both a zero word and the last word. -/
theorem gather_spec_nonvacuous :
    let s : ℕ → Fin 3 := fun j => ⟨j % 3, Nat.mod_lt _ (by decide)⟩
    let inp : Fin 3 → Option (Fin 3) × Option (Fin 3) × ℕ :=
      ![(none, some 1, 1), (some 0, some 2, 0), (some 1, none, 3)]
    (∀ j, j < 2 → (SimpleGraph.pathGraph 3).Adj (s j) (s (j + 1))) ∧
    (∀ j k, j ≤ 2 → k ≤ 2 → s j = s k → j = k) ∧
    (∀ j, j ≤ 2 → (inp (s j)).1 = if j = 0 then none else some (s (j - 1))) ∧
    (∀ j, j ≤ 2 → (inp (s j)).2.1 = if j < 2 then some (s (j + 1)) else none) ∧
    (∀ v, (inp v).2.2 < 2 ^ 2) ∧
    ((Gather.alg (Fin 3) 2).run (SimpleGraph.pathGraph 3) inp 2 (s 0)).words = [1, 0, 3] ∧
    [1, 0, 3] ≠ [(inp (s 0)).2.2] := by
  intro s inp
  have hadj : ∀ j, j < 2 → (SimpleGraph.pathGraph 3).Adj (s j) (s (j + 1)) := by
    intro j hj
    rw [SimpleGraph.pathGraph_adj]
    dsimp only [s]
    interval_cases j <;> decide
  have hinj : ∀ j k, j ≤ 2 → k ≤ 2 → s j = s k → j = k := by
    intro j k hj hk
    dsimp only [s]
    interval_cases j <;> interval_cases k <;> decide
  have hprev : ∀ j, j ≤ 2 → (inp (s j)).1 = if j = 0 then none else some (s (j - 1)) := by
    intro j hj
    dsimp only [s, inp]
    interval_cases j <;> decide
  have hnext : ∀ j, j ≤ 2 → (inp (s j)).2.1 = if j < 2 then some (s (j + 1)) else none := by
    intro j hj
    dsimp only [s, inp]
    interval_cases j <;> decide
  have hw : ∀ v, (inp v).2.2 < 2 ^ 2 := by
    dsimp only [inp]
    decide
  refine ⟨hadj, hinj, hprev, hnext, hw, ?_, ?_⟩
  · exact Gather.first_words 2 (SimpleGraph.pathGraph 3) inp s 2 hadj hprev hnext hw 2 le_rfl
  · change [1, 0, 3] ≠ [1]
    decide

end SsspFlow.Congest

