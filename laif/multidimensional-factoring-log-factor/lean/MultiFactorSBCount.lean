import Mathlib
import MultiFactorSBProb
namespace MultiFactor

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

lemma subOrd_pos {N n : ℕ} (c : Fin n → (ZMod N)ˣ) [NeZero N] : 0 < subOrd c := by
  unfold subOrd; exact Nat.card_pos

lemma inv_rpow_le (d : ℕ) (hd : 1 ≤ d) : (d : ℝ) ^ (-(d : ℝ)) ≤ 1 / d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [rpow_neg_nat' _ hd0 d, one_div]
  apply inv_anti₀ hd0
  calc (d : ℝ) = (d : ℝ) ^ 1 := (pow_one _).symm
    _ ≤ (d : ℝ) ^ d := pow_le_pow_right₀ (by exact_mod_cast hd) hd

/-- Lattice point count in the cube is close to the expected value. -/
lemma count_close (hL37 : Lemma37) (C : ℝ) (hC0 : 0 ≤ C) (h38 : Lemma38At C)
    (N d r M H : ℕ) [NeZero N] (b : Fin d → ℕ) (x : Fin r → (ZMod N)ˣ)
    (hb : ∀ i, IsUnit ((b i : ℕ) : ZMod N)) (hd : 1 ≤ d) (hM : 1 ≤ M)
    (hH : (d : ℝ) * Real.exp (31 * ((d + r : ℕ) : ℝ)) ≤ H)
    (hZ : Zsum N d H b ≤ (d : ℝ) ^ (-(d : ℝ)) * (2 * (H : ℝ) + 1) ^ d) :
    |(cubeCount (relLat fun i => (cU b x i) ^ M) H : ℝ) -
        (2 * (H : ℝ) + 1) ^ (d + r) / (subOrd fun i => (cU b x i) ^ M : ℕ)| ≤
      (2 * C / d) * ((2 * (H : ℝ) + 1) ^ (d + r) / (subOrd fun i => (cU b x i) ^ M : ℕ)) := by
  set m : ℕ := subOrd fun i => (cU b x i) ^ M with hm
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hn1 : 1 ≤ d + r := by omega
  have hmpos : (0 : ℝ) < m := by exact_mod_cast subOrd_pos _
  have hexp : (1 : ℝ) ≤ Real.exp (31 * ((d + r : ℕ) : ℝ)) := Real.one_le_exp (by positivity)
  have hdH : Real.exp (31 * ((d + r : ℕ) : ℝ)) ≤ H := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hH1 : 1 ≤ H := by
    have : (1 : ℝ) ≤ H := hexp.trans hdH
    exact_mod_cast this
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH1
  obtain ⟨E₁, E₂, hE₁, hE₂, hEq⟩ := h38 N (d + r) M H hn1 hM hdH (cU b x)
  have h37 := hL37 N (d + r) M H hn1 hM hH1 (cU b x)
  set P : ℝ := (2 * (H : ℝ) + 1) ^ (d + r) with hP
  have hPpos : 0 < P := by positivity
  have hGpos : 0 < (Ghat N M).card := by
    have := subOrd_le_card_Ghat N M (cU b x)
    have h2 : 0 < m := by exact_mod_cast hmpos
    omega
  have hmG : (m : ℝ) ≤ (Ghat N M).card := by exact_mod_cast subOrd_le_card_Ghat N M (cU b x)
  -- complex identity
  have hcomplex : ((cubeCount (relLat fun i => (cU b x i) ^ M) H : ℕ) : ℂ) - ((P / m : ℝ) : ℂ) =
      E₁ * ((P / m : ℝ) : ℂ) + E₂ := by
    rw [h37, hEq]
    push_cast [hP]
    ring
  have hnorm : |(cubeCount (relLat fun i => (cU b x i) ^ M) H : ℝ) - P / m| ≤
      ‖E₁‖ * (P / m) + ‖E₂‖ := by
    have : ((((cubeCount (relLat fun i => (cU b x i) ^ M) H : ℕ) : ℝ) - P / m : ℝ) : ℂ) =
        E₁ * ((P / m : ℝ) : ℂ) + E₂ := by
      rw [← hcomplex]; push_cast; ring
    rw [← Real.norm_eq_abs, ← Complex.norm_real, this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  -- bound on E₁
  have hfrac : Real.exp (31 * ((d + r : ℕ) : ℝ)) / H ≤ 1 / d := by
    rw [div_le_div_iff₀ hH0 hd0]; nlinarith
  have hE1 : ‖E₁‖ ≤ C / d := by
    calc ‖E₁‖ ≤ C * (Real.exp (31 * ((d + r : ℕ) : ℝ)) / H) := hE₁
      _ ≤ C * (1 / d) := by gcongr
      _ = C / d := by ring
  -- bound on the sum of |F|
  have hsum : ∑ χ ∈ (Ghat N M).filter (fun χ => Real.exp (10 * ((d + r : ℕ) : ℝ)) ≤ (orderOf χ : ℝ)),
      ‖FU χ H (cU b x)‖ ≤ (2 * (H : ℝ) + 1) ^ r * Zsum N d H b := by
    calc _ ≤ ∑ χ ∈ (Ghat N M).filter (fun χ => Real.exp (10 * ((d + r : ℕ) : ℝ)) ≤ (orderOf χ : ℝ)),
          (2 * (H : ℝ) + 1) ^ r * ‖Fchar χ H d b‖ :=
          Finset.sum_le_sum fun χ _ => norm_FU_le χ H b x hb
      _ ≤ ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N =>
            Real.exp (10 * (d : ℝ)) ≤ (orderOf χ : ℝ)), (2 * (H : ℝ) + 1) ^ r * ‖Fchar χ H d b‖ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro χ hχ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ ⊢
          refine le_trans (Real.exp_le_exp.mpr ?_) hχ.2
          have : (d : ℝ) ≤ ((d + r : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]
          linarith
      _ = _ := by rw [Zsum, Finset.mul_sum]
  have hE2 : ‖E₂‖ ≤ C / d * (P / m) := by
    have hq : (d : ℝ) ^ (-(d : ℝ)) ≤ 1 / d := inv_rpow_le d hd
    have h1 : (2 * (H : ℝ) + 1) ^ r * Zsum N d H b ≤ (1 / d) * P := by
      calc _ ≤ (2 * (H : ℝ) + 1) ^ r * ((d : ℝ) ^ (-(d : ℝ)) * (2 * (H : ℝ) + 1) ^ d) := by gcongr
        _ ≤ (2 * (H : ℝ) + 1) ^ r * ((1 / d) * (2 * (H : ℝ) + 1) ^ d) := by gcongr
        _ = (1 / d) * P := by rw [hP, pow_add]; ring
    have hinv : ((Ghat N M).card : ℝ)⁻¹ ≤ (m : ℝ)⁻¹ := inv_anti₀ hmpos hmG
    calc ‖E₂‖ ≤ C * (((Ghat N M).card : ℝ)⁻¹ * ∑ χ ∈ (Ghat N M).filter
            (fun χ => Real.exp (10 * ((d + r : ℕ) : ℝ)) ≤ (orderOf χ : ℝ)), ‖FU χ H (cU b x)‖) := hE₂
      _ ≤ C * ((m : ℝ)⁻¹ * ((1 / d) * P)) := by
          gcongr
          exact hsum.trans h1
      _ = C / d * (P / m) := by field_simp
  calc _ ≤ ‖E₁‖ * (P / m) + ‖E₂‖ := hnorm
    _ ≤ C / d * (P / m) + C / d * (P / m) := by gcongr
    _ = _ := by ring

end MultiFactor
