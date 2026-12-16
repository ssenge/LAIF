import Mathlib
import MultiFactorSBStep
namespace MultiFactor

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

lemma avgR_sum {ι κ : Type*} (S : Finset ι) (J : Finset κ) (f : κ → ι → ℝ) :
    avgR S (fun b => ∑ j ∈ J, f j b) = ∑ j ∈ J, avgR S (f j) := by
  unfold avgR
  rw [Finset.sum_comm, Finset.mul_sum]

/-- Cauchy-Schwarz for averages. -/
lemma avgR_mul_le {ι : Type*} (S : Finset ι) (f g : ι → ℝ) :
    avgR S (fun b => f b * g b) ≤
      Real.sqrt (avgR S (fun b => f b ^ 2)) * Real.sqrt (avgR S (fun b => g b ^ 2)) := by
  unfold avgR
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  have hs : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have h := Finset.sum_mul_sq_le_sq_mul_sq S f g
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  have : ((S.card : ℝ)⁻¹ * ∑ i ∈ S, f i * g i) ^ 2 =
      (S.card : ℝ)⁻¹ ^ 2 * (∑ i ∈ S, f i * g i) ^ 2 := by ring
  rw [this]
  calc _ ≤ (S.card : ℝ)⁻¹ ^ 2 * ((∑ i ∈ S, f i ^ 2) * ∑ i ∈ S, g i ^ 2) := by gcongr
    _ = _ := by ring

/-- L² triangle inequality for averages. -/
lemma avgR_sum_sq_le {ι κ : Type*} (S : Finset ι) (J : Finset κ) (a : κ → ι → ℝ) :
    avgR S (fun b => (∑ j ∈ J, a j b) ^ 2) ≤
      (∑ j ∈ J, Real.sqrt (avgR S (fun b => a j b ^ 2))) ^ 2 := by
  have e : ∀ b, (∑ j ∈ J, a j b) ^ 2 = ∑ j ∈ J, ∑ k ∈ J, a j b * a k b := by
    intro b; rw [sq, Finset.sum_mul_sum]
  simp_rw [e]
  rw [avgR_sum]
  simp_rw [avgR_sum]
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  exact avgR_mul_le S (a j) (a k)

/-- Chebyshev for the uniform distribution on `S`. -/
lemma chebyshev_card {ι : Type*} (S : Finset ι) (Z : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    ((S.filter (fun b => t < Z b)).card : ℝ) * t ^ 2 ≤ (S.card : ℝ) * avgR S (fun b => Z b ^ 2) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  have hs : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  unfold avgR
  rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  calc ((S.filter (fun b => t < Z b)).card : ℝ) * t ^ 2
      = ∑ _b ∈ S.filter (fun b => t < Z b), t ^ 2 := by simp
    _ ≤ ∑ b ∈ S.filter (fun b => t < Z b), Z b ^ 2 := by
        refine Finset.sum_le_sum fun b hb => ?_
        have := (Finset.mem_filter.mp hb).2
        nlinarith
    _ ≤ ∑ b ∈ S, Z b ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => sq_nonneg _)

/-- The sum over characters of large order of `|F_{χ,H}(b)|`. -/
noncomputable def Zsum (N d H : ℕ) (b : Fin d → ℕ) : ℝ :=
  ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N =>
      Real.exp (10 * (d : ℝ)) ≤ (orderOf χ : ℝ)), ‖Fchar χ H d b‖

lemma rpow_neg_nat' (x : ℝ) (hx : 0 < x) (k : ℕ) : x ^ (-(k : ℝ)) = (x ^ k)⁻¹ := by
  rw [Real.rpow_neg hx.le, Real.rpow_natCast]

/-- [1, (24)]: second moment bound, L² triangle inequality and Chebyshev. -/
lemma bad_count (N d H : ℕ) [NeZero N] (S : Finset (Fin d → ℕ)) (hd : 1 ≤ d) (hH : 1 ≤ H)
    (hmom : ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N =>
          Real.exp (10 * (d : ℝ)) ≤ (orderOf χ : ℝ)),
        Real.sqrt (avgR S (fun b => ‖Fchar χ H d b‖ ^ 2)) ≤
          (d : ℝ) ^ (-(2 * (d : ℝ))) * (H : ℝ) ^ d) :
    ((S.filter (fun b => (d : ℝ) ^ (-(d : ℝ)) * (2 * (H : ℝ) + 1) ^ d < Zsum N d H b)).card : ℝ) ≤
      (S.card : ℝ) * (d : ℝ) ^ (-(2 * (d : ℝ))) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  have hs : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  have e1 : (d : ℝ) ^ (-(d : ℝ)) = ((d : ℝ) ^ d)⁻¹ := rpow_neg_nat' _ hd0 d
  have e2 : (d : ℝ) ^ (-(2 * (d : ℝ))) = ((d : ℝ) ^ (2 * d))⁻¹ := by
    have := rpow_neg_nat' _ hd0 (2 * d)
    push_cast at this; exact this
  set q : ℝ := ((d : ℝ) ^ d)⁻¹ with hq
  have hqpos : 0 < q := by positivity
  have hq2 : (d : ℝ) ^ (-(2 * (d : ℝ))) = q ^ 2 := by
    rw [e2, hq, pow_mul', inv_pow]
  set t : ℝ := q * (2 * (H : ℝ) + 1) ^ d with ht
  have htpos : 0 < t := by positivity
  have hm := avgR_sum_sq_le S (Finset.univ.filter (fun χ : DirichletCharacter ℂ N =>
          Real.exp (10 * (d : ℝ)) ≤ (orderOf χ : ℝ))) (fun χ b => ‖Fchar χ H d b‖)
  have hZ : avgR S (fun b => Zsum N d H b ^ 2) ≤ (q ^ 2 * (H : ℝ) ^ d) ^ 2 := by
    refine hm.trans ?_
    rw [← hq2]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) hmom 2
  have hc := chebyshev_card S (fun b => Zsum N d H b) htpos
  have hH' : (H : ℝ) ^ d ≤ (2 * (H : ℝ) + 1) ^ d := by
    gcongr
    linarith
  have key : ((S.filter (fun b => t < Zsum N d H b)).card : ℝ) * t ^ 2 ≤
      (S.card : ℝ) * (q ^ 2 * (H : ℝ) ^ d) ^ 2 :=
    hc.trans (by gcongr)
  have hbase : (0 : ℝ) < (2 * (H : ℝ) + 1) ^ d := by positivity
  rw [e1, hq2]
  have t2 : t ^ 2 = q ^ 2 * ((2 * (H : ℝ) + 1) ^ d) ^ 2 := by rw [ht]; ring
  have h3 : (q ^ 2 * (H : ℝ) ^ d) ^ 2 ≤ q ^ 2 * (q ^ 2 * ((2 * (H : ℝ) + 1) ^ d) ^ 2) := by
    have : ((H : ℝ) ^ d) ^ 2 ≤ ((2 * (H : ℝ) + 1) ^ d) ^ 2 := by gcongr
    have e : (q ^ 2 * (H : ℝ) ^ d) ^ 2 = q ^ 2 * (q ^ 2 * ((H : ℝ) ^ d) ^ 2) := by ring
    rw [e]
    gcongr
  have key2 : ((S.filter (fun b => t < Zsum N d H b)).card : ℝ) * (q ^ 2 * ((2 * (H : ℝ) + 1) ^ d) ^ 2)
      ≤ (S.card : ℝ) * q ^ 2 * (q ^ 2 * ((2 * (H : ℝ) + 1) ^ d) ^ 2) := by
    rw [t2] at key
    calc _ ≤ _ := key
      _ ≤ (S.card : ℝ) * (q ^ 2 * (q ^ 2 * ((2 * (H : ℝ) + 1) ^ d) ^ 2)) := by gcongr
      _ = _ := by ring
  have hpos : 0 < q ^ 2 * ((2 * (H : ℝ) + 1) ^ d) ^ 2 := by positivity
  exact le_of_mul_le_mul_right key2 hpos

end MultiFactor
