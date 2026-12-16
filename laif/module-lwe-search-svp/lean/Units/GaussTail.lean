import Mathlib

/-!
# Decay of Gaussian sums over a lattice in Euclidean space

For a lattice `Λ` in `EuclideanSpace ℝ (Fin n)`, the sum of `exp (-a ‖x‖²)` over the nonzero
vectors of `Λ` tends to `0` as `a → ∞`.
-/
open Filter Topology

noncomputable section
namespace MlweUnits

/-- The Gaussian weight on a lattice, zero at the origin. -/
def gw {n : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (a : ℝ) (x : Λ) : ℝ :=
  if x = 0 then 0 else Real.exp (-a * ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2)

lemma gw_nonneg {n : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (a : ℝ) (x : Λ) :
    0 ≤ gw Λ a x := by
  unfold gw; split_ifs <;> positivity

lemma exp_neg_sq_le (t : ℝ) (ht : 0 < t) (k : ℕ) : Real.exp (-t) ≤ k.factorial * (t ^ k)⁻¹ := by
  have h := Real.pow_div_factorial_le_exp t ht.le k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hp : 0 < t ^ k := by positivity
  rw [Real.exp_neg]
  have h2 : (Real.exp t)⁻¹ ≤ (t ^ k / k.factorial)⁻¹ := inv_anti₀ (by positivity) h
  simpa [inv_div, div_eq_mul_inv, mul_comm] using h2

theorem gw_tendsto {n : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    Summable (gw Λ 1) ∧ Tendsto (fun a : ℝ => ∑' x : Λ, gw Λ a x) atTop (𝓝 0) := by
  set k := n + 1 with hk
  have hrank : (Module.finrank ℤ Λ : ℝ) < 2 * k := by
    have h : Module.finrank ℤ Λ < 2 * k := by
      rw [ZLattice.rank ℝ Λ]; simp [finrank_euclideanSpace, hk]; omega
    exact_mod_cast h
  have hsum : Summable fun z : Λ => (k.factorial : ℝ) * ‖(z : EuclideanSpace ℝ (Fin n))‖ ^ (-(2 * k : ℤ)) := by
    refine Summable.mul_left _ ?_
    have := ZLattice.summable_norm_zpow Λ (-(2 * k : ℤ)) (by
      have : (Module.finrank ℤ Λ : ℤ) < 2 * k := by exact_mod_cast hrank
      omega)
    simpa using this
  have hbound : ∀ a : ℝ, 1 ≤ a → ∀ x : Λ, ‖gw Λ a x‖ ≤
      (k.factorial : ℝ) * ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ (-(2 * k : ℤ)) := by
    intro a ha x
    rw [Real.norm_of_nonneg (gw_nonneg Λ a x)]
    unfold gw
    split_ifs with hx
    · simp only [hx, if_true]; positivity
    · have hx' : (x : EuclideanSpace ℝ (Fin n)) ≠ 0 := by simpa using hx
      have hpos : 0 < ‖(x : EuclideanSpace ℝ (Fin n))‖ := norm_pos_iff.2 hx'
      have h1 : Real.exp (-a * ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) ≤
          Real.exp (-(‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2)) := by
        apply Real.exp_le_exp.2; nlinarith [sq_nonneg ‖(x : EuclideanSpace ℝ (Fin n))‖]
      refine h1.trans ((exp_neg_sq_le _ (by positivity) k).trans ?_)
      apply le_of_eq
      have : ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ (-(2 * k : ℤ)) =
          ((‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) ^ k)⁻¹ := by
        rw [zpow_neg, ← pow_mul]; norm_cast
      rw [this]
  have hlim : Tendsto (fun a : ℝ => ∑' x : Λ, gw Λ a x) atTop (𝓝 (∑' x : Λ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hsum (fun x => ?_) ?_
    · by_cases hx : x = 0
      · simp [gw, hx]
      · have hx' : (x : EuclideanSpace ℝ (Fin n)) ≠ 0 := by simpa using hx
        have hpos : 0 < ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
          have := norm_pos_iff.2 hx'; positivity
        simp only [gw, hx, if_false]
        have h1 : Tendsto (fun a : ℝ => -(a * ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hpos)
        have h2 := Real.tendsto_exp_atBot.comp h1
        refine h2.congr (fun a => ?_)
        simp [neg_mul]
    · exact eventually_ge_atTop 1 |>.mono fun a ha x => hbound a ha x
  refine ⟨?_, by simpa using hlim⟩
  exact Summable.of_norm_bounded hsum (fun x => hbound 1 le_rfl x)

end MlweUnits
end
