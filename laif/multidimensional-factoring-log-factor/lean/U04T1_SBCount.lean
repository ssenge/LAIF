import Mathlib
import U04T1_Perp
import U04T1_Geom
import MultiFactorSBProb
import MultiFactorSBCount
namespace U04T1

open Finset MultiFactor
open scoped Classical

set_option linter.unusedSectionVars false

lemma exp_le_one_add_two_mul {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) : Real.exp y ≤ 1 + 2 * y := by
  have h := Real.add_one_le_exp (-y)
  have hpos : 0 < Real.exp y := Real.exp_pos y
  have e : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
  have hy : 0 < 1 - y := by linarith
  have : Real.exp y * (1 - y) ≤ 1 := by
    calc Real.exp y * (1 - y) ≤ Real.exp y * Real.exp (-y) :=
          mul_le_mul_of_nonneg_left (by linarith) hpos.le
      _ = 1 := e
  nlinarith

lemma pow_one_add_le {u : ℝ} (hu : 0 ≤ u) (s : ℕ) (hsu : (s : ℝ) * u ≤ 1 / 2) :
    (1 + u) ^ s - 1 ≤ 2 * s * u := by
  have h1 : (1 + u) ^ s ≤ Real.exp ((s : ℝ) * u) := by
    calc (1 + u) ^ s ≤ (Real.exp u) ^ s := by
          apply pow_le_pow_left₀ (by linarith); linarith [Real.add_one_le_exp u]
      _ = _ := by rw [← Real.exp_nat_mul]
  have := exp_le_one_add_two_mul (mul_nonneg (Nat.cast_nonneg s) hu) hsu
  linarith

/-- The `B` part is at most one sixth of the main term. -/
lemma Bpart_small (p q T s : ℝ) (hp : 0 ≤ p) (hq : 0 < q) (hT : 0 ≤ T) (hs : 0 ≤ s) (sn : ℕ)
    (hsn : (sn : ℝ) = s) (hqs : 12 * s * T ^ 3 ≤ q) :
    p * ((q + T ^ 3) ^ sn - q ^ sn) ≤ p * q ^ sn / 6 := by
  have hu : 0 ≤ T ^ 3 / q := by positivity
  have hsu : (sn : ℝ) * (T ^ 3 / q) ≤ 1 / 12 := by
    rw [hsn, ← mul_div_assoc, div_le_iff₀ hq]; nlinarith
  have h := pow_one_add_le hu sn (by linarith)
  have e : (q + T ^ 3) ^ sn = q ^ sn * (1 + T ^ 3 / q) ^ sn := by
    rw [← mul_pow]; congr 1; field_simp
  have hqs' : 0 < q ^ sn := by positivity
  have : (q + T ^ 3) ^ sn - q ^ sn ≤ q ^ sn / 6 := by
    rw [e]
    have : 2 * (sn : ℝ) * (T ^ 3 / q) ≤ 1 / 6 := by linarith
    nlinarith
  calc _ ≤ p * (q ^ sn / 6) := mul_le_mul_of_nonneg_left this hp
    _ = _ := by ring

/-- Two sided estimate of the lattice point count in a cube, on the event that the character
sums of large order are small. -/
theorem two_sided {N d r : ℕ} [NeZero N] (hd : 6 ≤ d) (b : Fin d → ℕ)
    (hb : ∀ i, IsUnit ((b i : ℕ) : ZMod N)) (x : Fin r → (ZMod N)ˣ) (H : ℕ)
    (hH : 6 * (d + r) * (⌈Real.exp (10 * (d : ℝ))⌉₊) ^ 3 ≤ H)
    (hZ : Zsum N d H b ≤ (d : ℝ) ^ (-(d : ℝ)) * (2 * (H : ℝ) + 1) ^ d) :
    |(N.totient : ℝ) * (cubeCount (relLat (cU b x)) H : ℝ) -
        (perp (cU b x)).card * (2 * (H : ℝ) + 1) ^ (d + r)| ≤
      (1 / 3) * ((perp (cU b x)).card * (2 * (H : ℝ) + 1) ^ (d + r)) := by
  set c := cU b x with hc
  set T := ⌈Real.exp (10 * (d : ℝ))⌉₊ with hT
  have hTge : Real.exp (10 * (d : ℝ)) ≤ T := Nat.le_ceil _
  have hdr : (6 : ℝ) ≤ d := by exact_mod_cast hd
  have hT2 : 2 ≤ T := by
    have h1 := Real.add_one_le_exp (10 * (d : ℝ))
    have : (2 : ℝ) ≤ T := by linarith
    exact_mod_cast this
  set p := (perp c).card with hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast perp_card_pos c
  set q : ℝ := 2 * (H : ℝ) + 1 with hq
  have hq0 : 0 < q := by positivity
  have hφ : (N.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos N)).ne'
  have hcount : (((N.totient : ℝ) * (cubeCount (relLat c) H : ℝ) : ℝ) : ℂ) =
      ∑ χ : DirichletCharacter ℂ N, FU χ H c := by
    have := count_eq c H
    push_cast
    rw [this]; field_simp
  set Bs := Finset.univ.filter (fun χ : DirichletCharacter ℂ N =>
    χ ∉ perp c ∧ ¬ Real.exp (10 * (d : ℝ)) ≤ (orderOf χ : ℝ)) with hBs
  set Cs := Finset.univ.filter (fun χ : DirichletCharacter ℂ N =>
    χ ∉ perp c ∧ Real.exp (10 * (d : ℝ)) ≤ (orderOf χ : ℝ)) with hCs
  have hsplit : ∑ χ : DirichletCharacter ℂ N, FU χ H c =
      ∑ χ ∈ perp c, FU χ H c + ∑ χ ∈ Bs, FU χ H c + ∑ χ ∈ Cs, FU χ H c := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun χ => χ ∈ perp c) (fun χ => FU χ H c)]
    have e1 : Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ ∈ perp c) = perp c := by
      ext χ; simp
    rw [e1, add_assoc]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun χ : DirichletCharacter ℂ N => ¬ χ ∈ perp c))
      (fun χ => ¬ Real.exp (10 * (d : ℝ)) ≤ (orderOf χ : ℝ)) (fun χ => FU χ H c)]
    simp only [hBs, hCs, Finset.filter_filter, not_not]
  have hperp : ∑ χ ∈ perp c, FU χ H c = (p : ℂ) * (((2 * H + 1 : ℕ) : ℂ) ^ (d + r)) := by
    rw [Finset.sum_congr rfl (fun χ hχ => FU_perp c H hχ), Finset.sum_const, nsmul_eq_mul]
  -- B part
  have hB : ∑ χ ∈ Bs, ‖FU χ H c‖ ≤ p * q ^ (d + r) / 6 := by
    have hsub : Bs ⊆ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ ∉ perp c ∧ orderOf χ < T) := by
      intro χ hχ
      simp only [hBs, mem_filter, mem_univ, true_and] at hχ ⊢
      refine ⟨hχ.1, ?_⟩
      have : (orderOf χ : ℝ) < T := lt_of_lt_of_le (not_le.mp hχ.2) hTge
      exact_mod_cast this
    have h1 := Bpart c H T hT2
    calc ∑ χ ∈ Bs, ‖FU χ H c‖ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
      _ ≤ p * (((2 * H + 1 : ℕ) + (T : ℝ) ^ 3) ^ (d + r) - ((2 * H + 1 : ℕ) : ℝ) ^ (d + r)) := h1
      _ ≤ p * q ^ (d + r) / 6 := by
          have hqe : ((2 * H + 1 : ℕ) : ℝ) = q := by rw [hq]; push_cast; ring
          rw [hqe]
          apply Bpart_small p q T (d + r : ℕ) (Nat.cast_nonneg _) hq0 (Nat.cast_nonneg _)
            (Nat.cast_nonneg _) (d + r) rfl
          have : (6 * (d + r : ℕ) * (T : ℝ) ^ 3 : ℝ) ≤ H := by exact_mod_cast hH
          rw [hq]; push_cast at this ⊢; nlinarith
  -- C part
  have hC : ∑ χ ∈ Cs, ‖FU χ H c‖ ≤ p * q ^ (d + r) / 6 := by
    have hZ' : ∑ χ ∈ Cs, ‖Fchar χ H d b‖ ≤ Zsum N d H b := by
      unfold Zsum
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro χ hχ
        simp only [hCs, mem_filter, mem_univ, true_and] at hχ ⊢
        exact hχ.2
      · intros; exact norm_nonneg _
    have hd1 : 1 ≤ d := by omega
    have hdd : (d : ℝ) ^ (-(d : ℝ)) ≤ 1 / 6 := by
      refine (inv_rpow_le d hd1).trans ?_
      exact one_div_le_one_div_of_le (by norm_num) hdr
    calc ∑ χ ∈ Cs, ‖FU χ H c‖ ≤ ∑ χ ∈ Cs, q ^ r * ‖Fchar χ H d b‖ :=
          Finset.sum_le_sum fun χ _ => norm_FU_le χ H b x hb
      _ = q ^ r * ∑ χ ∈ Cs, ‖Fchar χ H d b‖ := by rw [Finset.mul_sum]
      _ ≤ q ^ r * ((d : ℝ) ^ (-(d : ℝ)) * q ^ d) := by
          apply mul_le_mul_of_nonneg_left (hZ'.trans hZ) (by positivity)
      _ ≤ q ^ r * ((1 / 6) * q ^ d) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right hdd (by positivity)
      _ = q ^ (d + r) / 6 := by ring
      _ ≤ p * q ^ (d + r) / 6 := by
          have : 0 ≤ q ^ (d + r) := by positivity
          nlinarith
  -- conclusion
  have hmain : ((((N.totient : ℝ) * (cubeCount (relLat c) H : ℝ) - p * q ^ (d + r) : ℝ)) : ℂ) =
      ∑ χ ∈ Bs, FU χ H c + ∑ χ ∈ Cs, FU χ H c := by
    push_cast
    have h1 := hcount
    push_cast at h1
    rw [h1, hsplit, hperp]
    have : (((2 * H + 1 : ℕ) : ℂ)) = 2 * (H : ℂ) + 1 := by push_cast; ring
    have hqc : ((q : ℝ) : ℂ) = 2 * (H : ℂ) + 1 := by rw [hq]; push_cast; ring
    rw [this, hqc]; ring
  have habs : |(N.totient : ℝ) * (cubeCount (relLat c) H : ℝ) - p * q ^ (d + r)| =
      ‖∑ χ ∈ Bs, FU χ H c + ∑ χ ∈ Cs, FU χ H c‖ := by
    rw [← hmain, Complex.norm_real, Real.norm_eq_abs]
  rw [habs]
  calc _ ≤ ‖∑ χ ∈ Bs, FU χ H c‖ + ‖∑ χ ∈ Cs, FU χ H c‖ := norm_add_le _ _
    _ ≤ ∑ χ ∈ Bs, ‖FU χ H c‖ + ∑ χ ∈ Cs, ‖FU χ H c‖ :=
        add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
    _ ≤ (1 / 3) * (p * q ^ (d + r)) := by linarith

end U04T1
