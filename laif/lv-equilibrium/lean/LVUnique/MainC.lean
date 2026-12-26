import LVUnique.MainB

/-!
# The number of solutions with a negative determinant

The sum of the first moments over all supports is exponentially small in the number of species.
-/

namespace LVUnique

open Matrix MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

noncomputable section

namespace MomentBound

/-- A cubic factor is absorbed by half of an exponential rate. -/
lemma cube_exp {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) :
    s ^ 3 * Real.exp (-(c * s)) ≤ 48 / c ^ 3 * Real.exp (-(c / 2 * s)) := by
  have h := Real.pow_div_factorial_le_exp (x := c / 2 * s) (by positivity) 3
  have hf : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hf] at h
  have h1 : s ^ 3 ≤ 48 / c ^ 3 * Real.exp (c / 2 * s) := by
    calc s ^ 3 = 48 / c ^ 3 * ((c / 2 * s) ^ 3 / 6) := by
          field_simp
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  calc _ ≤ 48 / c ^ 3 * Real.exp (c / 2 * s) * Real.exp (-(c * s)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = _ := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-- For a single species the integral `psi` vanishes. -/
lemma psi_one {S : ℕ} {K : ℝ} {w : (Fin 1 → ℝ) → ℝ≥0∞} {b : Fin 1 → ℝ} (hb : 0 < b 0) : psi K S w b = 0 := by
  have h : psi K S w b = ∫⁻ x in {x : Fin 1 → ℝ | ∀ i, 0 < x i}, 0 :=
    setLIntegral_congr_fun MomentProof.pos_meas fun x hx => by
      simp only [condDet_one (hx 0) hb, mul_zero]
  rw [h, lintegral_zero]

/-- The bound of `psi` for every number of species between one and `S`. -/
lemma psi_bound {K : ℝ} (hK : 0 < K) (hK2 : K < √2) :
    ∃ C > 0, ∃ c > 0, ∃ δ > 0, ∀ k S : ℕ, 0 < k → k ≤ S → ∀ b : Fin k → ℝ, (∀ i, b i ∈ Icc 1 (1 + δ)) →
      psi K S (outWeight K S) b ≤ ENNReal.ofReal (C * S ^ 2 * Real.exp (-(c * S)) / S.choose k) := by
  obtain ⟨C, hC, c, hc, δ, hδ, h⟩ := support_bound hK hK2
  refine ⟨C, hC, c, hc, δ, hδ, fun k S hk0 hk b hb => ?_⟩
  rcases k with _ | _ | n
  · exact absurd hk0 (lt_irrefl _)
  · rw [psi_one (one_pos.trans_le (hb 0).1)]
    exact zero_le
  · have hch : (0 : ℝ) < S.choose (n + 2) := by exact_mod_cast Nat.choose_pos hk
    have hs : (1 : ℝ) ≤ S := by exact_mod_cast (show 1 ≤ S by omega)
    have hroot : √((n : ℝ) + 2) ≤ S := by
      have h1 : (n : ℝ) + 2 ≤ S := by exact_mod_cast hk
      refine Real.sqrt_le_iff.mpr ⟨by linarith, h1.trans ?_⟩
      nlinarith
    rw [ENNReal.ofReal_div_of_pos hch, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hch).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    refine (h n S hk b hb).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le))
    calc C * S * √((n : ℝ) + 2) ≤ C * S * S := mul_le_mul_of_nonneg_left hroot (by positivity)
      _ = _ := by ring

end MomentBound

open MomentBound in
/-- The sum over all supports of the first moments of the solutions with a negative determinant is exponentially small. -/
theorem neg_moment {K : ℝ} (hK : 0 < K) (hK2 : K < √2) :
    ∃ C > 0, ∃ c > 0, ∀ S : ℕ, 0 < S →
      ∑ A ∈ (Finset.univ : Finset (Finset (Fin S))).filter Finset.Nonempty,
        ∫ G, Set.indicator {G | (subM K A G).det < 0 ∧ ∀ i, 0 < xA K A G i}
          (fun G => Phi (-(√S / (K * √(∑ i, xA K A G i ^ 2)))) ^ (S - A.card)) G ∂(gaussMat S) ≤
        C * Real.exp (-(c * S)) := by
  obtain ⟨C, hC, c, hc, δ, hδ, h⟩ := psi_bound hK hK2
  refine ⟨2 * C * (48 / c ^ 3), by positivity, c / 2, by positivity, fun S hS => ?_⟩
  have hs : (1 : ℝ) ≤ S := by exact_mod_cast hS
  let B : ℝ := C * S ^ 2 * Real.exp (-(c * S))
  have hB : 0 ≤ B := by
    simp only [B]
    positivity
  have hcard (A : Finset (Fin S)) : A.card ≤ S := by simpa using Finset.card_le_univ A
  calc
    _ ≤ ∑ A ∈ (Finset.univ : Finset (Finset (Fin S))).filter Finset.Nonempty, B / S.choose A.card := by
      refine Finset.sum_le_sum fun A hA => ?_
      have hA : A.Nonempty := (Finset.mem_filter.mp hA).2
      exact first_moment_support hS hK hδ A hA (div_nonneg hB (Nat.cast_nonneg _))
        (h A.card S (Finset.card_pos.mpr hA) (hcard A))
    _ ≤ ∑ A ∈ (Finset.univ : Finset (Fin S)).powerset, B / S.choose A.card := by
      rw [Finset.powerset_univ]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun A _ _ =>
        div_nonneg hB (Nat.cast_nonneg _)
    _ = ∑ k ∈ Finset.range (S + 1), B := by
      rw [Finset.sum_powerset_apply_card (fun k => B / S.choose k), Finset.card_univ, Fintype.card_fin]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hch : (0 : ℝ) < S.choose k := by
        exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      rw [nsmul_eq_mul]
      field_simp
    _ = (S + 1) * B := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
    _ ≤ (2 * S) * B := mul_le_mul_of_nonneg_right (by linarith) hB
    _ = 2 * C * ((S : ℝ) ^ 3 * Real.exp (-(c * S))) := by
      simp only [B]
      ring
    _ ≤ 2 * C * (48 / c ^ 3 * Real.exp (-(c / 2 * S))) :=
      mul_le_mul_of_nonneg_left (cube_exp hc (by linarith)) (by positivity)
    _ = _ := by ring

end

end LVUnique
