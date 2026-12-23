import Mathlib

/-!
# Threshold networks whose edge latencies change in every round

A spike that `u` sends to `v` in round `s` arrives in round `s + lat l u v s`. Self-loops have latency `1`. Neuron `v ≠ x`
fires in round `τ ≥ 1` if and only if the total weight that arrives in round `τ` is at least `b v`. The input `x` fires in the
rounds given by `X`. The neurons of `S` other than `x` fire in round `0`.
-/

noncomputable section

namespace VaryingLatencyNot

open Finset Classical

variable {V : Type*} [Fintype V]

/-- Latency of the spike sent on `(u, v)` in round `s`. -/
def lat (l : V → V → ℕ → ℕ) (u v : V) (s : ℕ) : ℕ := if u = v then 1 else l u v s

/-- `Fires w b S x X l τ v`: neuron `v` fires in round `τ`. -/
def Fires (w : V → V → ℝ) (b : V → ℝ) (S : Finset V) (x : V) (X : ℕ → Prop) (l : V → V → ℕ → ℕ) : ℕ → V → Prop
  | 0, v => if v = x then X 0 else v ∈ S
  | τ + 1, v => if v = x then X (τ + 1) else
      b v ≤ ∑ u, ∑ s : Fin (τ + 1), if s.1 + lat l u v s.1 = τ + 1 ∧ Fires w b S x X l s.1 u then w u v else 0
termination_by τ => τ
decreasing_by exact s.2

/-- The weight that arrives at `v` from `u` in round `τ + 1`. -/
def arr (w : V → V → ℝ) (l : V → V → ℕ → ℕ) (F : ℕ → V → Prop) (τ : ℕ) (u v : V) : ℝ :=
  ∑ s ∈ range (τ + 1), if s + lat l u v s = τ + 1 ∧ F s u then w u v else 0

variable {w : V → V → ℝ} {b : V → ℝ} {S : Finset V} {x : V} {X : ℕ → Prop} {l : V → V → ℕ → ℕ}

theorem fires_zero {v : V} (hv : v ≠ x) : Fires w b S x X l 0 v ↔ v ∈ S := by
  rw [Fires, if_neg hv]

theorem fires_input (τ : ℕ) : Fires w b S x X l τ x ↔ X τ := by
  cases τ <;> rw [Fires, if_pos rfl]

theorem fires_succ {v : V} (hv : v ≠ x) (τ : ℕ) :
    Fires w b S x X l (τ + 1) v ↔ b v ≤ ∑ u, arr w l (Fires w b S x X l) τ u v := by
  rw [Fires, if_neg hv]
  have : ∀ u, (∑ s : Fin (τ + 1), if s.1 + lat l u v s.1 = τ + 1 ∧ Fires w b S x X l s.1 u then w u v else 0) =
      arr w l (Fires w b S x X l) τ u v := fun u =>
    Fin.sum_univ_eq_sum_range (fun s => if s + lat l u v s = τ + 1 ∧ Fires w b S x X l s u then w u v else 0) (τ + 1)
  rw [Finset.sum_congr rfl (fun u _ => this u)]

/-- The network computes NOT of the input `x` at the output `z` for all latencies in `{1, ..., L}`: if `x` never fires, then `z`
fires in some round, and if `x` fires in the rounds given by `X₁`, then `z` never fires. -/
def ComputesNot (w : V → V → ℝ) (b : V → ℝ) (S : Finset V) (x z : V) (X₁ : ℕ → Prop) (L : ℕ) : Prop :=
  ∀ l : V → V → ℕ → ℕ, (∀ u v s, 1 ≤ l u v s ∧ l u v s ≤ L) →
    (∃ τ, Fires w b S x (fun _ => False) l τ z) ∧ ∀ τ, ¬ Fires w b S x X₁ l τ z

/-- Every neuron is excitatory or inhibitory. -/
def Signed (w : V → V → ℝ) : Prop := ∀ u, (∀ v, 0 ≤ w u v) ∨ ∀ v, w u v ≤ 0

/-- `u` is excitatory. -/
def Exc (w : V → V → ℝ) (u : V) : Prop := ∀ v, 0 ≤ w u v

theorem arr_nonneg {F : ℕ → V → Prop} {τ : ℕ} {u v : V} (h : 0 ≤ w u v) : 0 ≤ arr w l F τ u v :=
  sum_nonneg fun s _ => by split_ifs <;> simp [h]

theorem arr_nonpos {F : ℕ → V → Prop} {τ : ℕ} {u v : V} (h : w u v ≤ 0) : arr w l F τ u v ≤ 0 :=
  sum_nonpos fun s _ => by split_ifs <;> simp [h]

theorem arr_eq_zero {F : ℕ → V → Prop} {τ : ℕ} {u v : V}
    (h : ∀ s, s ≤ τ → s + lat l u v s = τ + 1 → ¬ F s u) : arr w l F τ u v = 0 :=
  sum_eq_zero fun s hs => if_neg fun h' => h s (by simpa [Nat.lt_succ_iff] using hs) h'.1 h'.2

/-- Spikes known to arrive give a lower bound. -/
theorem le_arr {F : ℕ → V → Prop} {τ : ℕ} {u v : V} (h : 0 ≤ w u v) (A : Finset ℕ)
    (hA : ∀ s ∈ A, s ≤ τ ∧ s + lat l u v s = τ + 1 ∧ F s u) : w u v * (A.card : ℝ) ≤ arr w l F τ u v := by
  have h1 : ∑ s ∈ A, (if s + lat l u v s = τ + 1 ∧ F s u then w u v else 0) = w u v * (A.card : ℝ) := by
    rw [sum_congr rfl (fun s hs => if_pos (hA s hs).2), sum_const, nsmul_eq_mul, mul_comm]
  rw [← h1]
  refine sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) (fun s _ _ => by split_ifs <;> simp [h])
  have := (hA s hs).1
  simp; omega

/-- If all spikes that arrive are sent in rounds of `A`, their number is at most the size of `A`. -/
theorem arr_le {F : ℕ → V → Prop} {τ : ℕ} {u v : V} (h : 0 ≤ w u v) (A : Finset ℕ)
    (hA : ∀ s, s ≤ τ → s + lat l u v s = τ + 1 → F s u → s ∈ A) : arr w l F τ u v ≤ w u v * (A.card : ℝ) := by
  have h1 : arr w l F τ u v ≤ ∑ s ∈ range (τ + 1), if s ∈ A then w u v else 0 := by
    refine sum_le_sum fun s hs => ?_
    have hs' : s ≤ τ := by simpa [Nat.lt_succ_iff] using hs
    by_cases h' : s + lat l u v s = τ + 1 ∧ F s u
    · rw [if_pos h', if_pos (hA s hs' h'.1 h'.2)]
    · rw [if_neg h']; split_ifs <;> simp [h]
  refine h1.trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ h
  exact_mod_cast card_le_card fun s hs => (mem_filter.1 hs).2

end VaryingLatencyNot
