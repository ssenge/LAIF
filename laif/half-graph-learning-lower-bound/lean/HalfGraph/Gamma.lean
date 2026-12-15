import HalfGraph.Basic
import HalfGraph.Norms

/-!
# The adversary matrix of the half-graph class

The inputs are the permutations `π` of `Fin n`. The matrix `Γ[π, π']` is `1 / |π j - π k|` when
`π' = π ∘ (j k)` for a pair of distinct columns `j, k`, and `0` otherwise.
-/

namespace HalfGraph

open Finset Matrix

variable {n : ℕ}

/-- The weight `1 / |a - b|` of an exchange of the values `a` and `b`. -/
noncomputable def wt (a b : Fin n) : ℝ := 1 / |((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)|

theorem wt_comm (a b : Fin n) : wt a b = wt b a := by
  simp [wt, abs_sub_comm]

theorem wt_self (a : Fin n) : wt a a = 0 := by simp [wt]

theorem wt_nonneg (a b : Fin n) : 0 ≤ wt a b := by unfold wt; positivity

/-- The adversary matrix. Each unordered pair of columns is counted twice in the double sum. -/
noncomputable def gamma (n : ℕ) : Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) ℝ :=
  Matrix.of fun π π' =>
    (1 / 2) * ∑ j, ∑ k, if π' = π * Equiv.swap j k then wt (π j) (π k) else 0

theorem gamma_nonneg (π π' : Equiv.Perm (Fin n)) : 0 ≤ gamma n π π' := by
  unfold gamma
  simp only [Matrix.of_apply]
  refine mul_nonneg (by norm_num) (sum_nonneg fun j _ => sum_nonneg fun k _ => ?_)
  split_ifs
  · exact wt_nonneg _ _
  · exact le_rfl

theorem gamma_symm (π π' : Equiv.Perm (Fin n)) : gamma n π π' = gamma n π' π := by
  unfold gamma
  simp only [Matrix.of_apply]
  congr 1
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  by_cases h : π' = π * Equiv.swap j k
  · have h' : π = π' * Equiv.swap j k := by
      rw [h, mul_assoc, Equiv.swap_mul_self, mul_one]
    rw [if_pos h, if_pos h', h]
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, wt_comm]
  · have h' : ¬ π = π' * Equiv.swap j k := by
      intro h2
      apply h
      rw [h2, mul_assoc, Equiv.swap_mul_self, mul_one]
    rw [if_neg h, if_neg h']

theorem gamma_isSymm : (gamma n).IsSymm := by
  ext π π'
  simpa [Matrix.transpose_apply] using (gamma_symm π' π)

theorem gamma_diag_zero (π : Equiv.Perm (Fin n)) : gamma n π π = 0 := by
  unfold gamma
  simp only [Matrix.of_apply]
  rw [mul_eq_zero]; right
  refine sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_
  by_cases hjk : j = k
  · subst hjk; simp [wt_self]
  · have : π ≠ π * Equiv.swap j k := by
      intro h
      have h2 : (Equiv.swap j k) j = j := by
        have := congrArg (fun σ => π.symm (σ j)) h
        simpa [Equiv.Perm.mul_apply] using this.symm
      rw [Equiv.swap_apply_left] at h2
      exact hjk h2.symm
    rw [if_neg this]

/-- The double sum of the weights over all ordered pairs of values is twice `pairSum`. -/
theorem double_wt_sum (m : ℕ) :
    ∑ a ∈ range m, ∑ b ∈ range m, (1 : ℝ) / |(a : ℝ) - b| = 2 * pairSum m := by
  induction m with
  | zero => simp [pairSum]
  | succ k ih =>
    have hp : pairSum (k + 1) = pairSum k + ∑ a ∈ range k, (1 : ℝ) / ((k : ℝ) - a) := by
      simp [pairSum, Finset.sum_range_succ]
    rw [hp]
    have h1 : ∀ a ∈ range k, ∑ b ∈ range (k + 1), (1 : ℝ) / |(a : ℝ) - b| =
        ∑ b ∈ range k, (1 : ℝ) / |(a : ℝ) - b| + 1 / ((k : ℝ) - a) := by
      intro a ha
      rw [Finset.sum_range_succ]
      congr 2
      rw [abs_sub_comm, abs_of_pos]
      have := Finset.mem_range.mp ha
      have : (a : ℝ) < k := by exact_mod_cast this
      linarith
    rw [Finset.sum_range_succ, Finset.sum_congr rfl h1, Finset.sum_add_distrib, ih]
    have h2 : ∑ b ∈ range k, (1 : ℝ) / |(k : ℝ) - b| = ∑ a ∈ range k, 1 / ((k : ℝ) - a) := by
      refine sum_congr rfl fun b hb => ?_
      have : (b : ℝ) < k := by exact_mod_cast Finset.mem_range.mp hb
      rw [abs_of_pos (by linarith)]
    rw [Finset.sum_range_succ, h2]
    simp
    ring

theorem sum_wt (n : ℕ) : ∑ a : Fin n, ∑ b : Fin n, wt a b = 2 * pairSum n := by
  rw [← double_wt_sum]
  have h : ∀ a : Fin n, ∑ b : Fin n, wt a b = ∑ b ∈ range n, (1 : ℝ) / |((a : ℕ) : ℝ) - b| := by
    intro a
    exact Fin.sum_univ_eq_sum_range (fun b => (1 : ℝ) / |((a : ℕ) : ℝ) - b|) n
  simp only [h]
  exact Fin.sum_univ_eq_sum_range (fun a => ∑ b ∈ range n, (1 : ℝ) / |(a : ℝ) - b|) n

theorem gamma_rowsum (π : Equiv.Perm (Fin n)) : ∑ π', gamma n π π' = pairSum n := by
  unfold gamma
  simp only [Matrix.of_apply]
  rw [← Finset.mul_sum]
  have h1 : ∑ π' : Equiv.Perm (Fin n), ∑ j : Fin n, ∑ k : Fin n,
      (if π' = π * Equiv.swap j k then wt (π j) (π k) else 0) =
      ∑ j : Fin n, ∑ k : Fin n, wt (π j) (π k) := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun k _ => ?_
    simp
  rw [h1]
  have h2 : ∑ j : Fin n, ∑ k : Fin n, wt (π j) (π k) = ∑ a : Fin n, ∑ b : Fin n, wt a b := by
    rw [← Equiv.sum_comp π (fun a => ∑ b : Fin n, wt a b)]
    refine sum_congr rfl fun j _ => ?_
    exact Equiv.sum_comp π (fun b => wt (π j) b)
  rw [h2, sum_wt]
  ring

end HalfGraph
