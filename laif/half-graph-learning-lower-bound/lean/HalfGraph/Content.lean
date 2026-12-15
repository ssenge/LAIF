import HalfGraph.Theorem1

/-!
# Non-vacuity of Theorem 1

* A one-query algorithm for `n = 2` meets the success hypothesis with error `0`.
* The lower bound is strictly positive, so it excludes algorithms with no queries; a constant-output
  algorithm fails the success hypothesis.
* Hilbert's inequality and the adversary bound carry content: each gives a nontrivial consequence.
-/

namespace HalfGraph

open Finset Matrix

variable {n : ℕ}

/-- A one-query algorithm for `n = 2`: query `M[0,0]` and output the identity if the answer is `1`,
the exchange otherwise. -/
noncomputable def exAlg : QAlg (Fin 2 × Fin 2) (Equiv.Perm (Fin 2)) Unit 1 where
  init := fun k => if k = ((0, 0), false, ()) then 1 else 0
  init_norm := by
    rw [Finset.sum_eq_single (((0, 0) : Fin 2 × Fin 2), false, ())]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  U := fun _ => 1
  out := fun k => if k.2.1 then 1 else Equiv.swap 0 1

theorem exAlg_state (x : Fin 2 × Fin 2 → Bool) (k) :
    exAlg.state x 1 k = if k = ((0, 0), x (0, 0), ()) then 1 else 0 := by
  simp only [QAlg.state, exAlg, Matrix.unitaryGroup]
  simp only [Submonoid.coe_one, Matrix.one_mulVec]
  obtain ⟨q, b, w⟩ := k
  by_cases hq : q = (0, 0)
  · subst hq
    cases hx : x (0, 0) <;> cases b <;> simp [oracleApply, hx]
  · simp [oracleApply, hq]

theorem exAlg_prob (π : Equiv.Perm (Fin 2)) : exAlg.prob (halfInput π) π = 1 := by
  have hπ : π = 1 ∨ π = Equiv.swap 0 1 := by revert π; decide
  unfold QAlg.prob
  simp only [exAlg_state]
  rw [Finset.sum_eq_single (((0, 0) : Fin 2 × Fin 2), halfInput π (0, 0), ())]
  · rcases hπ with rfl | rfl
    · simp [halfInput, exAlg]
    · simp [halfInput, exAlg]
  · intro k _ hk
    simp [hk]
  · intro h
    exfalso; apply h
    rcases hπ with rfl | rfl
    · simp [exAlg, halfInput]
    · simp [exAlg, halfInput]

/-- The success hypothesis of Theorem 1 is met (error `0`, `n = 2`, one query). -/
theorem exAlg_succeeds (π : Equiv.Perm (Fin 2)) : 1 - (0 : ℝ) ≤ exAlg.prob (halfInput π) π := by
  rw [exAlg_prob]; norm_num

/-- The hypotheses of Theorem 1 hold together on a concrete instance (given the cited statements),
and the conclusion is then the true inequality `1/(2π) ≤ 1`. -/
theorem theorem1_instance (hadv : SpectralAdversary) (hH : HilbertIneq) :
    (1 - 2 * Real.sqrt ((0 : ℝ) * (1 - 0))) / 2 *
        (((2 : ℕ) * (∑ d ∈ Ico (1 : ℕ) 2, (1 : ℝ) / (d : ℝ)) - (2 : ℕ) + 1) / Real.pi) ≤ (1 : ℕ) :=
  theorem1 hadv hH (le_refl 2) 0 le_rfl (by norm_num) exAlg exAlg_succeeds

/-- The lower bound is positive for `n ≥ 2` and `ε < 1/2`. -/
theorem bound_pos (hn : 2 ≤ n) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1 / 2) :
    0 < (1 - 2 * Real.sqrt (ε * (1 - ε))) / 2 *
        ((n * (∑ d ∈ Ico 1 n, (1 : ℝ) / d) - n + 1) / Real.pi) := by
  have hc : 0 < 1 - 2 * Real.sqrt (ε * (1 - ε)) := by
    have : Real.sqrt (ε * (1 - ε)) < 1 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      nlinarith [sq_nonneg (ε - 1 / 2), sq_nonneg (1 / 2 - ε)]
    linarith
  have hR : 0 < pairSum n := by
    rw [rowSum]
    refine Finset.sum_pos (fun d hd => ?_) ⟨1, by simp; omega⟩
    have h1 := Finset.mem_Ico.mp hd
    have : (d : ℝ) < n := by exact_mod_cast h1.2
    have : (0 : ℝ) < d := by exact_mod_cast h1.1
    apply div_pos <;> linarith
  rw [pairSum_closed (by omega)] at hR
  positivity

/-- No algorithm without queries learns the half graph with error below `1/2`. -/
theorem zero_query_impossible (hadv : SpectralAdversary) (hH : HilbertIneq) (hn : 2 ≤ n) {ε : ℝ}
    (h0 : 0 ≤ ε) (h1 : ε < 1 / 2) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n × Fin n) (Equiv.Perm (Fin n)) W 0) :
    ¬ ∀ π, 1 - ε ≤ A.prob (halfInput π) π := by
  intro hA
  have := theorem1 hadv hH hn ε h0 h1 A hA
  have h2 := bound_pos hn h0 h1
  rw [Nat.cast_zero] at this
  linarith

/-- A constant-output algorithm without queries (for `n = 2`). -/
noncomputable def constAlg : QAlg (Fin 2 × Fin 2) (Equiv.Perm (Fin 2)) Unit 0 where
  init := exAlg.init
  init_norm := exAlg.init_norm
  U := fun _ => 1
  out := fun _ => 1

/-- The success hypothesis can fail: a constant-output algorithm errs on the exchange. -/
theorem constAlg_fails : ¬ ∀ π, 1 - (0 : ℝ) ≤ constAlg.prob (halfInput π) π := by
  intro h
  have := h (Equiv.swap 0 1)
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have e : (Finset.univ.filter fun k : (Fin 2 × Fin 2) × Bool × Unit => constAlg.out k = Equiv.swap 0 1)
      = ∅ := Finset.filter_eq_empty_iff.mpr (fun k _ => hne)
  unfold QAlg.prob at this
  rw [e] at this
  norm_num at this

/-- Hilbert's inequality has content: it bounds the all-ones sum `∑_{s,t<m} 1/(s+t+1) ≤ π m`. -/
theorem hilbert_content (hH : HilbertIneq) (m : ℕ) :
    ∑ s ∈ range m, ∑ t ∈ range m, (1 : ℝ) / ((s : ℝ) + t + 1) ≤ Real.pi * m := by
  have h := hH (range m) (range m) (fun _ => 1) (fun _ => 1) (fun _ _ => zero_le_one)
    (fun _ _ => zero_le_one)
  simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, one_mul] at h
  have hm : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = m := Real.mul_self_sqrt (Nat.cast_nonneg _)
  rw [mul_assoc, hm] at h
  exact h

end HalfGraph
