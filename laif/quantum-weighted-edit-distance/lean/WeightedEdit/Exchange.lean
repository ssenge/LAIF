import Mathlib

/-!
# Alignments as lattice paths and the exchange step

An alignment is a start point in `ℕ × ℕ` and a list of moves (diagonal, deletion, insertion). Its cost is the sum
of a step cost `c p m` over its steps, where `p` is the point before move `m`.

* `endp_append`, `cost_append`: concatenation.
* `exchange`: if `a₁ a₂ a₃` is least-cost from `s` to `t` and `b₁ b₂ b₃` is least-cost among the paths whose
  start and end satisfy `Local`, and both pass `p` and then `q`, then `a₂` and `b₂` have equal cost and
  `a₁ b₂ a₃` is least-cost from `s` to `t` (the exchange step of Lemma 2, weighted anchors).
-/

namespace WeightedEdit.Exchange

inductive Move
  | diag
  | del
  | ins
  deriving DecidableEq

def step : ℕ × ℕ → Move → ℕ × ℕ
  | (x, y), .diag => (x + 1, y + 1)
  | (x, y), .del => (x + 1, y)
  | (x, y), .ins => (x, y + 1)

def endp : ℕ × ℕ → List Move → ℕ × ℕ
  | p, [] => p
  | p, m :: ms => endp (step p m) ms

def cost (c : ℕ × ℕ → Move → ℝ) : ℕ × ℕ → List Move → ℝ
  | _, [] => 0
  | p, m :: ms => c p m + cost c (step p m) ms

theorem endp_append (p : ℕ × ℕ) (a b : List Move) : endp p (a ++ b) = endp (endp p a) b := by
  induction a generalizing p with
  | nil => rfl
  | cons m a ih => exact ih (step p m)

theorem cost_append (c : ℕ × ℕ → Move → ℝ) (p : ℕ × ℕ) (a b : List Move) :
    cost c p (a ++ b) = cost c p a + cost c (endp p a) b := by
  induction a generalizing p with
  | nil => simp [cost, endp]
  | cons m a ih => simp only [List.cons_append, cost, endp, ih]; ring

theorem exchange (c : ℕ × ℕ → Move → ℝ) (Local : ℕ × ℕ → ℕ × ℕ → Prop)
    {s t s' p q : ℕ × ℕ} {a₁ a₂ a₃ b₁ b₂ b₃ : List Move}
    (ha₁ : endp s a₁ = p) (ha₂ : endp p a₂ = q) (ha₃ : endp q a₃ = t)
    (hb₁ : endp s' b₁ = p) (hb₂ : endp p b₂ = q)
    (hA : ∀ B, endp s B = t → cost c s (a₁ ++ a₂ ++ a₃) ≤ cost c s B)
    (hloc : Local s' (endp q b₃))
    (hA' : ∀ s'' B, Local s'' (endp s'' B) → cost c s' (b₁ ++ b₂ ++ b₃) ≤ cost c s'' B) :
    cost c p a₂ = cost c p b₂ ∧ ∀ B, endp s B = t → cost c s (a₁ ++ b₂ ++ a₃) ≤ cost c s B := by
  have eA : cost c s (a₁ ++ a₂ ++ a₃) = cost c s a₁ + cost c p a₂ + cost c q a₃ := by
    rw [cost_append, cost_append, endp_append, ha₁, ha₂]
  have eS : cost c s (a₁ ++ b₂ ++ a₃) = cost c s a₁ + cost c p b₂ + cost c q a₃ := by
    rw [cost_append, cost_append, endp_append, ha₁, hb₂]
  have eA' : cost c s' (b₁ ++ b₂ ++ b₃) = cost c s' b₁ + cost c p b₂ + cost c q b₃ := by
    rw [cost_append, cost_append, endp_append, hb₁, hb₂]
  have eT : cost c s' (b₁ ++ a₂ ++ b₃) = cost c s' b₁ + cost c p a₂ + cost c q b₃ := by
    rw [cost_append, cost_append, endp_append, hb₁, ha₂]
  have endS : endp s (a₁ ++ b₂ ++ a₃) = t := by rw [endp_append, endp_append, ha₁, hb₂, ha₃]
  have endT : endp s' (b₁ ++ a₂ ++ b₃) = endp q b₃ := by rw [endp_append, endp_append, hb₁, ha₂]
  have h1 := hA _ endS
  have h2 := hA' s' _ (by rw [endT]; exact hloc)
  have heq : cost c p a₂ = cost c p b₂ := by
    rw [eA, eS] at h1; rw [eA', eT] at h2; linarith
  refine ⟨heq, fun B hB => ?_⟩
  rw [eS, ← heq, ← eA]
  exact hA B hB

end WeightedEdit.Exchange
