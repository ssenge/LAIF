import Mathlib

/-!
# Gaussian summability over a lattice with linearly independent basis
-/

open Real

namespace U11M3

/-- One-dimensional Gaussian sums over `ℤ` converge. -/
lemma summable_gauss_int (a : ℝ) (ha : 0 < a) :
    Summable (fun z : ℤ => Real.exp (-a * (z : ℝ) ^ 2)) := by
  have hn : Summable (fun n : ℕ => Real.exp (-a * ((n : ℤ) : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le)
      (fun n => ?_) ((summable_geometric_of_lt_one (Real.exp_pos (-a)).le
        (by simpa using Real.exp_lt_exp.mpr (show -a < 0 by linarith)) : Summable fun n : ℕ => (Real.exp (-a)) ^ n))
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h
        nlinarith
    nlinarith
  refine Summable.of_nat_of_neg hn ?_
  refine hn.congr (fun n => ?_)
  simp

/-- A product of summable nonnegative functions is summable over `Fin r → ℤ`. -/
lemma summable_pi_prod (g : ℤ → ℝ) (hg0 : ∀ z, 0 ≤ g z) (hg : Summable g) :
    ∀ r : ℕ, Summable (fun z : Fin r → ℤ => ∏ i, g (z i)) := by
  intro r
  induction r with
  | zero => exact (hasSum_fintype _).summable
  | succ r ih =>
    have h := hg.mul_of_nonneg ih hg0 (fun z => Finset.prod_nonneg (fun i _ => hg0 _))
    rw [← (Fin.consEquiv (fun _ : Fin (r + 1) => ℤ)).summable_iff]
    refine h.congr (fun p => ?_)
    simp [Fin.consEquiv, Fin.prod_univ_succ]


/-- The lattice point `∑ z_i b_i`. -/
noncomputable def pt {n r : ℕ} (b : Fin r → EuclideanSpace ℝ (Fin n)) (z : Fin r → ℤ) :
    EuclideanSpace ℝ (Fin n) := ∑ i, (z i : ℝ) • b i

/-- Comparison of the norm of a lattice point with the coefficient norm. -/
lemma exists_norm_ge {n r : ℕ} (b : Fin r → EuclideanSpace ℝ (Fin n))
    (hb : LinearIndependent ℝ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : Fin r → ℤ, ∀ i, (z i : ℝ) ^ 2 ≤ K * ‖pt b z‖ ^ 2 := by
  let T : (Fin r → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := Fintype.linearCombination ℝ b
  have hker : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro g hg
    have := Fintype.linearIndependent_iff.mp hb g (by simpa [T, Fintype.linearCombination_apply] using hg)
    ext i; exact this i
  obtain ⟨K, hK0, hK⟩ := T.exists_antilipschitzWith hker
  refine ⟨(K : ℝ) ^ 2, by positivity, fun z i => ?_⟩
  have h1 := hK.le_mul_dist (fun j => (z j : ℝ)) 0
  have hz : T (fun j => (z j : ℝ)) = pt b z := by
    simp [T, Fintype.linearCombination_apply, pt]
  simp only [map_zero, dist_zero_right, hz] at h1
  have h2 : |(z i : ℝ)| ≤ ‖(fun j => (z j : ℝ))‖ := by
    have := norm_le_pi_norm (fun j => (z j : ℝ)) i
    simpa using this
  have h3 : |(z i : ℝ)| ≤ K * ‖pt b z‖ := h2.trans h1
  calc (z i : ℝ) ^ 2 = |(z i : ℝ)| ^ 2 := (sq_abs _).symm
    _ ≤ (K * ‖pt b z‖) ^ 2 := by gcongr
    _ = (K : ℝ) ^ 2 * ‖pt b z‖ ^ 2 := by ring

/-- Gaussian summability over the coefficient vectors of a lattice basis. -/
lemma summable_gauss_pt {n r : ℕ} (b : Fin r → EuclideanSpace ℝ (Fin n))
    (hb : LinearIndependent ℝ b) (a : ℝ) (ha : 0 < a) :
    Summable (fun z : Fin r → ℤ => Real.exp (-a * ‖pt b z‖ ^ 2)) := by
  obtain ⟨K, hK, hKz⟩ := exists_norm_ge b hb
  have hc : 0 < a / (((r : ℝ) + 1) * K) := by positivity
  refine Summable.of_nonneg_of_le (fun z => (Real.exp_pos _).le) (fun z => ?_)
    (summable_pi_prod _ (fun z => (Real.exp_pos _).le) (summable_gauss_int _ hc) r)
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have hs : ∑ i, (z i : ℝ) ^ 2 ≤ ((r : ℝ) + 1) * K * ‖pt b z‖ ^ 2 := by
    calc ∑ i, (z i : ℝ) ^ 2 ≤ ∑ _i : Fin r, K * ‖pt b z‖ ^ 2 := Finset.sum_le_sum (fun i _ => hKz z i)
      _ = r * (K * ‖pt b z‖ ^ 2) := by simp
      _ ≤ ((r : ℝ) + 1) * K * ‖pt b z‖ ^ 2 := by
        have : 0 ≤ K * ‖pt b z‖ ^ 2 := by positivity
        nlinarith
  have : ∑ i, -(a / (((r : ℝ) + 1) * K)) * (z i : ℝ) ^ 2 =
      -(a / (((r : ℝ) + 1) * K)) * ∑ i, (z i : ℝ) ^ 2 := by rw [Finset.mul_sum]
  rw [this]
  have h2 : a / (((r : ℝ) + 1) * K) * ∑ i, (z i : ℝ) ^ 2 ≤ a * ‖pt b z‖ ^ 2 := by
    calc _ ≤ a / (((r : ℝ) + 1) * K) * (((r : ℝ) + 1) * K * ‖pt b z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hs hc.le
      _ = a * ‖pt b z‖ ^ 2 := by field_simp
  linarith

end U11M3
