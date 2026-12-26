import LVUnique.MainC
import LVUnique.MainReg
import LVUnique.Count
import LVUnique.DetFull

/-!
# Uniqueness of the uninvadable equilibrium

For interaction strength `K` below `√2` a random Lotka-Volterra community has exactly one uninvadable equilibrium, up to a probability
that is exponentially small in the number of species.
-/

namespace LVUnique

open Matrix MeasureTheory ProbabilityTheory Set

noncomputable section

/-- For `0 < K < √2` the probability that `x = (1 + K G x)_+` does not have exactly one solution is at most `C exp (-c S)`, with
constants that depend on `K` only. The homotopy invariance of the degree is a hypothesis. -/
theorem main {K : ℝ} (hK : 0 < K) (hK2 : K < √2) (hdeg : ∀ n, DegreeInvariance n) :
    ∃ C > 0, ∃ c > 0, ∀ S : ℕ, 1 ≤ S →
      (gaussMat S).real {G | ¬ ∃! x, IsSol K (Matrix.of G) x} ≤ C * Real.exp (-(c * S)) := by
  obtain ⟨C₁, hC₁, c₁, hc₁, h1⟩ := homog_small_full hK hK2
  obtain ⟨C₂, hC₂, c₂, hc₂, h2⟩ := neg_moment hK hK2
  refine ⟨C₁ * (48 / c₁ ^ 3) + C₂, by positivity, min (c₁ / 2) c₂, lt_min (by positivity) hc₂, fun S hS => ?_⟩
  have hs : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have : IsProbabilityMeasure (gaussMat S) := by
    unfold gaussMat
    infer_instance
  let H := {G : Fin S → Fin S → ℝ | Homog K (Matrix.of G)}
  let N := {G : Fin S → Fin S → ℝ | ∃ x, IsSol K (Matrix.of G) x ∧ detSupp K (Matrix.of G) x < 0}
  let Z := {G : Fin S → Fin S → ℝ | ¬ ∀ x, IsSol K (Matrix.of G) x →
    detSupp K (Matrix.of G) x ≠ 0 ∧ ∀ i, 1 + K * (Matrix.of G *ᵥ x) i ≠ 0}
  have hsub : {G : Fin S → Fin S → ℝ | ¬ ∃! x, IsSol K (Matrix.of G) x} ⊆ (H ∪ N) ∪ Z := by
    intro G hG
    by_contra hn
    have hH : ¬ Homog K (Matrix.of G) := fun h => hn (Or.inl (Or.inl h))
    have hN : ¬ ∃ x, IsSol K (Matrix.of G) x ∧ detSupp K (Matrix.of G) x < 0 := fun h => hn (Or.inl (Or.inr h))
    have hZ : ∀ x, IsSol K (Matrix.of G) x →
        detSupp K (Matrix.of G) x ≠ 0 ∧ ∀ i, 1 + K * (Matrix.of G *ᵥ x) i ≠ 0 :=
      not_not.mp fun h => hn (Or.inr h)
    exact hG (existsUnique_solution (hdeg S) K (Matrix.of G) hH
      (fun x hx => lt_of_le_of_ne (not_lt.mp fun h => hN ⟨x, hx, h⟩) (hZ x hx).1.symm) fun x hx => (hZ x hx).2)
  have hZ0 : (gaussMat S).real Z = 0 := by
    have h : (gaussMat S) Z = 0 := ae_iff.mp (ae_regular hS K)
    rw [measureReal_def, h, ENNReal.toReal_zero]
  have hH : (gaussMat S).real H ≤ C₁ * (48 / c₁ ^ 3) * Real.exp (-(c₁ / 2 * S)) := by
    refine (h1 S hS).trans ?_
    have h3 : (S : ℝ) ≤ S ^ 3 := le_self_pow₀ hs (by norm_num)
    calc _ = C₁ * (S * Real.exp (-(c₁ * S))) := by
          rw [neg_mul]
          ring
      _ ≤ C₁ * (S ^ 3 * Real.exp (-(c₁ * S))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le) hC₁.le
      _ ≤ C₁ * (48 / c₁ ^ 3 * Real.exp (-(c₁ / 2 * S))) :=
          mul_le_mul_of_nonneg_left (MomentBound.cube_exp hc₁ (by linarith)) hC₁.le
      _ = _ := by ring
  have hN : (gaussMat S).real N ≤ C₂ * Real.exp (-(c₂ * S)) := (bad_prob hS hK).trans (h2 S hS)
  have hrate {v : ℝ} (hv : min (c₁ / 2) c₂ ≤ v) :
      Real.exp (-(v * S)) ≤ Real.exp (-(min (c₁ / 2) c₂ * S)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hv (by linarith)))
  calc
    _ ≤ (gaussMat S).real ((H ∪ N) ∪ Z) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ (gaussMat S).real H + (gaussMat S).real N + (gaussMat S).real Z :=
      (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
    _ ≤ C₁ * (48 / c₁ ^ 3) * Real.exp (-(c₁ / 2 * S)) + C₂ * Real.exp (-(c₂ * S)) := by
      rw [hZ0, add_zero]
      exact add_le_add hH hN
    _ ≤ C₁ * (48 / c₁ ^ 3) * Real.exp (-(min (c₁ / 2) c₂ * S)) + C₂ * Real.exp (-(min (c₁ / 2) c₂ * S)) :=
      add_le_add (mul_le_mul_of_nonneg_left (hrate (min_le_left _ _)) (by positivity))
        (mul_le_mul_of_nonneg_left (hrate (min_le_right _ _)) hC₂.le)
    _ = _ := by ring

/-- The range of `K` in `main` is not empty, and for one species and `K = 1` some matrix has exactly one solution while another one
does not. -/
theorem main_nonvacuous : ∃ K : ℝ, 0 < K ∧ K < √2 ∧ (∃ G : Fin 1 → Fin 1 → ℝ, ∃! x, IsSol K (Matrix.of G) x) ∧
    ∃ G : Fin 1 → Fin 1 → ℝ, ¬ ∃! x, IsSol K (Matrix.of G) x := by
  have hm (g : ℝ) (x : Fin 1 → ℝ) (i : Fin 1) : (Matrix.of (fun _ _ : Fin 1 => g) *ᵥ x) i = g * x 0 := by
    simp [mulVec, dotProduct]
  refine ⟨1, one_pos, Real.lt_sqrt_of_sq_lt (by norm_num), ⟨fun _ _ => 0, fun _ => 1, ?_, ?_⟩, fun _ _ => 1, ?_⟩
  · intro i
    rw [hm]
    norm_num
  · intro x hx
    funext i
    have h := hx i
    rw [hm] at h
    rw [h]
    norm_num
  · rintro ⟨x, hx, -⟩
    have h := hx 0
    rw [hm] at h
    have := le_max_right 0 (1 + 1 * (1 * x 0))
    linarith

end

end LVUnique
