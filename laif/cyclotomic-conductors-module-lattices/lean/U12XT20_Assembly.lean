import Mathlib
import CycE
import U12XT20_Arith
import U12XT20_Packing
import U12XT20_Filtration

/-!
# Theorem 20: assembly of the list size bound (Step 5) and the key dichotomy (Step 2)

For rational `γ > 1` and `c ≥ 3`, let `J` be the least integer with `v_J < γ ν_c^(1/J)` and `B = v_J ν_c^(-1/J)`.
If every nonzero sublattice of `Λ` has normalized determinant above `B ϱ` (in particular the minimum of `Λ`),
then the lattice points within `ϱ` of `t` that lie in an affine subspace of dimension at most `J - 1` number at
most `(1 + 2/v_J)^(J-1)`.
-/

namespace U12XT20
open CycE

/-- The separation used in Step 5: `ndmin > B ϱ` and `ndmin ≤ ‖x - y‖` give `‖x - y‖ ≥ v_J ϱ`. -/
lemma sep_of_ndmin {J : ℕ} (hJ : 1 ≤ J) {c : ℕ} {ϱ ndmin d : ℝ} (hϱ : 0 < ϱ)
    (hnd : vJ J * ϱ < ndmin * nu c ^ (1 / (J : ℝ))) (hd : ndmin ≤ d) : vJ J * ϱ ≤ d := by
  have hr : nu c ^ (1 / (J : ℝ)) ≤ 1 :=
    Real.rpow_le_one (nu_pos c).le (nu_le_one c) (by positivity)
  have hr0 : 0 ≤ nu c ^ (1 / (J : ℝ)) := Real.rpow_nonneg (nu_pos c).le _
  have hv := vJ_pos hJ
  have h1 : 0 < ndmin := by
    by_contra hneg
    have : ndmin * nu c ^ (1 / (J : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) hr0
    nlinarith [mul_pos hv hϱ]
  nlinarith

/-- **Theorem 20 (iii), the list size bound.**  Let `γ > 1` be rational, `c ≥ 3`, `J = Jleast γ c`, and let
`S` be a finite set of points within `ϱ` of `t`, lying in an affine subspace `x0 + W` with
`dim W ≤ J - 1`, whose pairwise distances are at least `ndmin`, where `ndmin > B ϱ` for
`B = v_J ν_c^(-1/J)`.  Then `|S| ≤ (1 + 2/v_J)^(J-1)`. -/
theorem theorem20_list_bound (γ : ℚ) (hγ : 1 < γ) (c : ℕ) (hc : 3 ≤ c)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : Submodule ℝ E) [FiniteDimensional ℝ W] (hd : Module.finrank ℝ W ≤ Jleast γ c - 1)
    (x0 t : E) (S : Finset E) {ϱ ndmin : ℝ} (hϱ : 0 < ϱ)
    (hnd : vJ (Jleast γ c) * ϱ < ndmin * nu c ^ (1 / (Jleast γ c : ℝ)))
    (hmem : ∀ x ∈ S, x - x0 ∈ W) (hnear : ∀ x ∈ S, ‖t - x‖ ≤ ϱ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ndmin ≤ ‖x - y‖) :
    (S.card : ℝ) ≤ listBound γ c := by
  obtain ⟨hJ, hgood⟩ := (theorem20_constants γ hγ c hc).1
  have hv := vJ_pos hJ
  exact list_bound W hd x0 t S hϱ hv hmem hnear
    (fun x hx y hy hxy => sep_of_ndmin hJ hϱ hnd (hsep x hx y hy hxy))


/-- `γ = 3`, `c = 3`: `J = 1`. -/
lemma jleast_three : Jleast (3 : ℚ) 3 = 1 := by
  have hgood : Good ((3 : ℚ) : ℝ) 3 1 := by
    refine ⟨le_rfl, ?_⟩
    rw [vJ_lt_iff le_rfl (by norm_num)]
    have h3 : (3 : ℕ).primeFactors = {3} := Nat.Prime.primeFactors Nat.prime_three
    have hn : (1 / 2 : ℝ) ≤ nuSq 3 := by
      rw [nuSq, h3, Finset.prod_singleton]
      have : (1 : ℝ) ≤ ((3 : ℕ) : ℝ) ^ (1 - 1 / (((3 : ℕ) : ℝ) - 1)) :=
        Real.one_le_rpow (by norm_num) (by norm_num)
      have e : (((3 : ℕ) : ℝ) - 1) = 2 := by norm_num
      rw [e]
      linarith [div_le_div_of_nonneg_right this (show (0 : ℝ) ≤ 2 by norm_num)]
    push_cast
    nlinarith
  have h1 := (theorem20_constants (3 : ℚ) (by norm_num) 3 le_rfl).1.1
  have h2 := Jleast_le hgood
  omega

/-- Non-vacuity of `theorem20_list_bound`: all hypotheses hold for `γ = 3`, `c = 3` (`J = 1`, so `W = 0`),
with one point; the bound is `1`. -/
theorem theorem20_list_bound_content :
    ∃ (W : Submodule ℝ ℝ) (_ : FiniteDimensional ℝ W) (S : Finset ℝ) (ϱ ndmin : ℝ),
      Module.finrank ℝ W ≤ Jleast (3 : ℚ) 3 - 1 ∧ 0 < ϱ ∧
      vJ (Jleast (3 : ℚ) 3) * ϱ < ndmin * nu 3 ^ (1 / (Jleast (3 : ℚ) 3 : ℝ)) ∧
      (∀ x ∈ S, x - 0 ∈ W) ∧ (∀ x ∈ S, ‖(0 : ℝ) - x‖ ≤ ϱ) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ndmin ≤ ‖x - y‖) ∧ S.Nonempty := by
  have hJ := jleast_three
  refine ⟨⊥, inferInstance, {0}, 1, 3, by simp [hJ], one_pos, ?_, by simp, by simp, by simp, ⟨0, by simp⟩⟩
  rw [hJ, vJ_one]
  have : (2 : ℝ) / 3 < nu 3 := by
    have h3 : (3 : ℕ).primeFactors = {3} := Nat.Prime.primeFactors Nat.prime_three
    have hn : (1 / 2 : ℝ) ≤ nuSq 3 := by
      rw [nuSq, h3, Finset.prod_singleton]
      have : (1 : ℝ) ≤ ((3 : ℕ) : ℝ) ^ (1 - 1 / (((3 : ℕ) : ℝ) - 1)) :=
        Real.one_le_rpow (by norm_num) (by norm_num)
      have e : (((3 : ℕ) : ℝ) - 1) = 2 := by norm_num
      rw [e]
      linarith [div_le_div_of_nonneg_right this (show (0 : ℝ) ≤ 2 by norm_num)]
    unfold nu
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  norm_num
  linarith

/-- Without the hypothesis that the points lie in an affine subspace of dimension `≤ J - 1`, the conclusion
of `list_bound` fails: two points of `ℝ` at distance `1`, `ϱ = v = 1`, `d = 0`. -/
theorem list_bound_fails_without_dim :
    (∀ x ∈ ({0, 1} : Finset ℝ), ‖(1 / 2 : ℝ) - x‖ ≤ 1) ∧
    (∀ x ∈ ({0, 1} : Finset ℝ), ∀ y ∈ ({0, 1} : Finset ℝ), x ≠ y → (1 : ℝ) * 1 ≤ ‖x - y‖) ∧
    ¬ ((({0, 1} : Finset ℝ).card : ℝ) ≤ (1 + 2 / (1 : ℝ)) ^ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> norm_num [abs_of_pos]
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
  · simp

end U12XT20
