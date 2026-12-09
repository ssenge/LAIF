import Mathlib

/-!
# Scalar steps of tree tomography for matrix product states

* `block_loss`: the support of a fidelity-accurate estimate loses at most `4 (1 - F²)` of a low-rank state.
  Here `u² = x` is the weight of the true state outside the kept support, `v² = y` the weight of the estimate
  outside it, `u'² = 1 - x`, `v'² = 1 - y`, and `F ≤ u' v' + u v` is two-outcome monotonicity of the fidelity.
* `union_commuting`: `1 - ∏ xⱼ ≤ ∑ (1 - xⱼ)` for `xⱼ ∈ [0, 1]` (joint eigenvalues of commuting projectors).
* `telescope`: nested losses add up: if each step keeps a fraction `1 - 4 sₜ`, the final weight is at least `1 - 4 ∑ sₜ`.
-/

namespace MPSTomo

/-- Block lemma: with `u² + u'² = 1`, `v² + v'² = 1`, `0 ≤ F ≤ u' v' + u v` and `v² ≤ 1 - F²`, the loss `u²` is at most
`4 (1 - F²)`. -/
theorem block_loss {u u' v v' F : ℝ} (hF : 0 ≤ F)
    (h1 : u ^ 2 + u' ^ 2 = 1) (h2 : v ^ 2 + v' ^ 2 = 1) (hFle : F ≤ u' * v' + u * v)
    (hy : v ^ 2 ≤ 1 - F ^ 2) : u ^ 2 ≤ 4 * (1 - F ^ 2) := by
  -- c = u v + u' v', k = u v' - u' v, with c² + k² = 1 and u = v c + v' k
  have hid : (u * v + u' * v') ^ 2 + (u * v' - u' * v) ^ 2 = 1 := by
    linear_combination (v ^ 2 + v' ^ 2) * h1 + h2
  have hu_eq : u = v * (u * v + u' * v') + v' * (u * v' - u' * v) := by linear_combination (-u) * h2
  have hc0 : F ≤ u * v + u' * v' := by linarith
  have hc2 : F ^ 2 ≤ (u * v + u' * v') ^ 2 := by nlinarith
  have hk2 : (u * v' - u' * v) ^ 2 ≤ 1 - F ^ 2 := by nlinarith
  have hcle : (u * v + u' * v') ^ 2 ≤ 1 := by nlinarith [sq_nonneg (u * v' - u' * v)]
  have hv'le : v' ^ 2 ≤ 1 := by nlinarith
  have hsq : u ^ 2 ≤ 2 * (v * (u * v + u' * v')) ^ 2 + 2 * (v' * (u * v' - u' * v)) ^ 2 := by
    have h := congrArg (fun z : ℝ => z ^ 2) hu_eq
    rw [h]; nlinarith [sq_nonneg (v * (u * v + u' * v') - v' * (u * v' - u' * v))]
  have e1 : (v * (u * v + u' * v')) ^ 2 ≤ v ^ 2 := by
    rw [mul_pow]; nlinarith [sq_nonneg v]
  have e2 : (v' * (u * v' - u' * v)) ^ 2 ≤ 1 - F ^ 2 := by
    rw [mul_pow]; nlinarith [sq_nonneg (u * v' - u' * v), sq_nonneg v']
  linarith

/-- `block_loss` has content: the hypotheses hold with loss exactly `1 - F²` (`u = 3/5`, `F = 4/5`), so the
constant cannot go below `1`. -/
theorem block_loss_sat :
    let u : ℝ := 3 / 5; let u' : ℝ := 4 / 5; let v : ℝ := 0; let v' : ℝ := 1; let F : ℝ := 4 / 5
    u ^ 2 + u' ^ 2 = 1 ∧ v ^ 2 + v' ^ 2 = 1 ∧ F ≤ u' * v' + u * v ∧ v ^ 2 ≤ 1 - F ^ 2 ∧ u ^ 2 = 1 - F ^ 2 := by
  norm_num

/-- A product of numbers in `[0, 1]` lies in `[0, 1]`. -/
theorem prod_unit {ι : Type*} (s : Finset ι) (x : ι → ℝ) (h0 : ∀ j ∈ s, 0 ≤ x j) (h1 : ∀ j ∈ s, x j ≤ 1) :
    0 ≤ ∏ j ∈ s, x j ∧ ∏ j ∈ s, x j ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    obtain ⟨p0, p1⟩ := ih (fun j hj => h0 j (Finset.mem_insert_of_mem hj))
      (fun j hj => h1 j (Finset.mem_insert_of_mem hj))
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    exact ⟨mul_nonneg ha0 p0, by nlinarith⟩

/-- Union bound for commuting projectors, on joint eigenvalues: `1 - ∏ xⱼ ≤ ∑ (1 - xⱼ)` for `xⱼ ∈ [0, 1]`. -/
theorem union_commuting {ι : Type*} (s : Finset ι) (x : ι → ℝ) (h0 : ∀ j ∈ s, 0 ≤ x j)
    (h1 : ∀ j ∈ s, x j ≤ 1) : 1 - ∏ j ∈ s, x j ≤ ∑ j ∈ s, (1 - x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have h0' : ∀ j ∈ s, 0 ≤ x j := fun j hj => h0 j (Finset.mem_insert_of_mem hj)
    have h1' : ∀ j ∈ s, x j ≤ 1 := fun j hj => h1 j (Finset.mem_insert_of_mem hj)
    obtain ⟨_, hp1⟩ := prod_unit s x h0' h1'
    have ih' := ih h0' h1'
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    nlinarith

/-- `union_commuting` is not an equality in general: for two values `1/2` the left side is `3/4` and the right side `1`. -/
theorem union_commuting_strict :
    (1 : ℝ) - ∏ _j ∈ (Finset.univ : Finset (Fin 2)), (1 / 2 : ℝ) = 3 / 4 ∧
      ∑ _j ∈ (Finset.univ : Finset (Fin 2)), (1 - (1 / 2 : ℝ)) = 1 := by
  norm_num

/-- Telescoping of nested losses: if `p 0 = 1`, `p t ≤ 1`, `0 ≤ s t` and `p (t+1) ≥ p t - 4 s t * p t`, then
`p M ≥ 1 - 4 ∑_{t < M} s t`. -/
theorem telescope (p s : ℕ → ℝ) (hp0 : p 0 = 1) (hp1 : ∀ t, p t ≤ 1) (hs : ∀ t, 0 ≤ s t)
    (hstep : ∀ t, p t - 4 * s t * p t ≤ p (t + 1)) :
    ∀ M, 1 - 4 * ∑ t ∈ Finset.range M, s t ≤ p M := by
  intro M
  induction M with
  | zero => simp [hp0]
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have := hstep M
    have h4 : 4 * s M * p M ≤ 4 * s M := by nlinarith [hs M, hp1 M]
    linarith

/-- `telescope` has content: with constant loss fraction `4 s = 1/10`, `p t = (9/10)^t` meets every hypothesis, and at
`M = 2` the bound `1 - 2/10 = 4/5` is below `p 2 = 81/100`. -/
theorem telescope_sat :
    let p : ℕ → ℝ := fun t => (9 / 10) ^ t
    (∀ t, p t - 4 * (1 / 40) * p t ≤ p (t + 1)) ∧ p 0 = 1 ∧ 1 - 4 * ∑ _t ∈ Finset.range 2, (1 / 40 : ℝ) = 4 / 5 ∧
      p 2 = 81 / 100 := by
  refine ⟨fun t => ?_, by norm_num, by norm_num [Finset.sum_range_succ], by norm_num⟩
  simp only [pow_succ]
  nlinarith [pow_nonneg (show (0 : ℝ) ≤ 9 / 10 by norm_num) t]

end MPSTomo
