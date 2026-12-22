import PermBarrier.Sphere

/-!
# Moments of coordinates on the sphere
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace PermBarrier

variable {d : ℕ}

lemma integral_const_one [NeZero d] : ∫ _x, (1:ℝ) ∂(sphereLaw d) = 1 := by simp

lemma integral_co_sq [NeZero d] (j : Fin d) : ∫ x, (co j x) ^ 2 ∂(sphereLaw d) = 1 / d := by
  have h1 : ∫ x, ∑ i, (co i x) ^ 2 ∂(sphereLaw d) = 1 := by
    simp_rw [sum_sq_co]; simp
  have h1' : ∑ i, ∫ x, (co i x) ^ 2 ∂(sphereLaw d) = 1 := by
    rw [← MeasureTheory.integral_finsetSum (μ := sphereLaw d) Finset.univ
      (f := fun i (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) => (co i x) ^ 2)
      (fun i _ => integrable_of_continuous ((co_continuous i).pow 2))]
    exact h1
  clear h1
  rename_i _
  have h1 := h1'
  have : ∀ i, ∫ x, (co i x) ^ 2 ∂(sphereLaw d) = ∫ x, (co j x) ^ 2 ∂(sphereLaw d) :=
    fun i => integral_co_comm i j (fun t => t ^ 2)
  simp_rw [this] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have hd : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  field_simp
  linarith

lemma inner_pair (j l : Fin d) (s : ℝ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    inner ℝ ((√2)⁻¹ • (EuclideanSpace.single j (1:ℝ) + s • EuclideanSpace.single l (1:ℝ)))
      (x : EuclideanSpace ℝ (Fin d)) = (√2)⁻¹ * (co j x + s * co l x) := by
  simp [inner_add_left, inner_smul_left, EuclideanSpace.inner_single_left, co]
  ring

lemma norm_pair {j l : Fin d} (hjl : j ≠ l) (s : ℝ) (hs : s ^ 2 = 1) :
    ‖(√2)⁻¹ • (EuclideanSpace.single j (1:ℝ) + s • EuclideanSpace.single l (1:ℝ))‖ = 1 := by
  have h2 : ‖EuclideanSpace.single j (1:ℝ) + s • EuclideanSpace.single l (1:ℝ)‖ ^ 2 = 2 := by
    rw [norm_add_sq_real]
    simp [inner_smul_right, EuclideanSpace.inner_single_left, hjl, norm_smul, mul_pow, hs]
    norm_num
  have h3 : ‖EuclideanSpace.single j (1:ℝ) + s • EuclideanSpace.single l (1:ℝ)‖ = √2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), h2]
  rw [norm_smul, h3]
  have : (0:ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  simp [abs_of_pos this]

lemma integral_co_pow4_pair [NeZero d] {j l : Fin d} (hjl : j ≠ l) :
    ∫ x, (co j x) ^ 2 * (co l x) ^ 2 ∂(sphereLaw d) = (∫ x, (co j x) ^ 4 ∂(sphereLaw d)) / 3 := by
  have hp := integral_proj _ (norm_pair hjl 1 (by norm_num)) j (fun t => t ^ 4)
  have hq := integral_proj _ (norm_pair hjl (-1) (by norm_num)) j (fun t => t ^ 4)
  simp_rw [inner_pair] at hp hq
  have h2 : ((√2)⁻¹) ^ 4 = (1:ℝ) / 4 := by
    have : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [inv_pow, show (4:ℕ) = 2 * 2 from rfl, pow_mul, this]; norm_num
  have e1 : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ((√2)⁻¹ * (co j x + 1 * co l x)) ^ 4 = (co j x + co l x) ^ 4 / 4 := by
    intro x; rw [mul_pow, h2]; ring
  have e2 : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ((√2)⁻¹ * (co j x + (-1) * co l x)) ^ 4 = (co j x - co l x) ^ 4 / 4 := by
    intro x; rw [mul_pow, h2]; ring
  simp_rw [e1] at hp
  simp_rw [e2] at hq
  have hl : ∫ x, (co l x) ^ 4 ∂(sphereLaw d) = ∫ x, (co j x) ^ 4 ∂(sphereLaw d) :=
    integral_co_comm l j (fun t => t ^ 4)
  have hcj := co_continuous j
  have hcl := co_continuous l
  have key : ∫ x, ((co j x + co l x) ^ 4 / 4 + (co j x - co l x) ^ 4 / 4) ∂(sphereLaw d)
      = 2 * ∫ x, (co j x) ^ 4 ∂(sphereLaw d) := by
    rw [integral_add (integrable_of_continuous (by fun_prop)) (integrable_of_continuous (by fun_prop)),
      hp, hq]; ring
  have key2 : ∫ x, ((co j x + co l x) ^ 4 / 4 + (co j x - co l x) ^ 4 / 4) ∂(sphereLaw d)
      = (∫ x, (co j x) ^ 4 ∂(sphereLaw d) + ∫ x, (co l x) ^ 4 ∂(sphereLaw d)) / 2
        + 3 * ∫ x, (co j x) ^ 2 * (co l x) ^ 2 ∂(sphereLaw d) := by
    have : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (co j x + co l x) ^ 4 / 4 + (co j x - co l x) ^ 4 / 4
        = ((co j x) ^ 4 + (co l x) ^ 4) / 2 + 3 * ((co j x) ^ 2 * (co l x) ^ 2) := by
      intro x; ring
    simp_rw [this]
    rw [integral_add, integral_const_mul, integral_div, integral_add]
    · exact integrable_of_continuous (by fun_prop)
    · exact integrable_of_continuous (by fun_prop)
    · exact (integrable_of_continuous (by fun_prop : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => ((co j x) ^ 4 + (co l x) ^ 4) / 2))
    · exact (integrable_of_continuous (by fun_prop : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => 3 * ((co j x) ^ 2 * (co l x) ^ 2)))
  rw [hl] at key2
  linarith


lemma integral_sum' [NeZero d] {ι : Type*} (s : Finset ι)
    (f : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) (hf : ∀ i, Continuous (f i)) :
    ∫ x, ∑ i ∈ s, f i x ∂(sphereLaw d) = ∑ i ∈ s, ∫ x, f i x ∂(sphereLaw d) :=
  MeasureTheory.integral_finsetSum s (fun i _ => integrable_of_continuous (hf i))

lemma integral_co_pow4 [NeZero d] (j : Fin d) :
    ∫ x, (co j x) ^ 4 ∂(sphereLaw d) = 3 / (d * (d + 2)) := by
  set A := ∫ x, (co j x) ^ 4 ∂(sphereLaw d) with hA
  have hP : ∀ i k : Fin d, ∫ x, (co i x) ^ 2 * (co k x) ^ 2 ∂(sphereLaw d)
      = A / 3 + if i = k then 2 * A / 3 else 0 := by
    intro i k
    by_cases h : i = k
    · subst h
      have : ∫ x, (co i x) ^ 2 * (co i x) ^ 2 ∂(sphereLaw d) = A := by
        rw [hA]
        have := integral_co_comm i j (fun t => t ^ 4)
        rw [← this]; congr 1; ext x; ring
      rw [this]; simp; ring
    · rw [integral_co_pow4_pair h]
      have := integral_co_comm i j (fun t => t ^ 4)
      rw [this]; simp [h, hA]
  have h1 : ∫ x, (∑ i, (co i x) ^ 2) ^ 2 ∂(sphereLaw d) = 1 := by
    simp_rw [sum_sq_co]; simp
  have e : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (∑ i, (co i x) ^ 2) ^ 2 = ∑ i, ∑ k, (co i x) ^ 2 * (co k x) ^ 2 := by
    intro x; rw [sq, Finset.sum_mul_sum]
  simp_rw [e] at h1
  rw [integral_sum' Finset.univ (fun i x => ∑ k, (co i x) ^ 2 * (co k x) ^ 2)
    (fun i => by
      have := co_continuous i
      exact continuous_finsetSum _ (fun k _ => by have := co_continuous k; fun_prop))] at h1
  have h2 : ∀ i : Fin d, ∫ x, ∑ k, (co i x) ^ 2 * (co k x) ^ 2 ∂(sphereLaw d)
      = ∑ k, (A / 3 + if i = k then 2 * A / 3 else 0) := by
    intro i
    rw [integral_sum' Finset.univ (fun k x => (co i x) ^ 2 * (co k x) ^ 2)
      (fun k => by have := co_continuous i; have := co_continuous k; fun_prop)]
    exact Finset.sum_congr rfl (fun k _ => hP i k)
  simp_rw [h2] at h1
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, nsmul_eq_mul] at h1
  have hd : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  field_simp
  nlinarith


lemma abs_ge_poly (s a : ℝ) (hs : 0 < s) :
    s * a ^ 2 - (4 / 27) * s ^ 3 * a ^ 4 ≤ |a| := by
  have h : ∀ y : ℝ, 0 ≤ y → y ^ 2 - (4 / 27) * y ^ 4 ≤ y := by
    intro y hy
    nlinarith [mul_nonneg hy (mul_nonneg (sq_nonneg (y - 3/2)) (by linarith : (0:ℝ) ≤ y + 3))]
  have := h (s * |a|) (by positivity)
  have e1 : (s * |a|) ^ 2 = s ^ 2 * a ^ 2 := by rw [mul_pow, sq_abs]
  have e2 : (s * |a|) ^ 4 = s ^ 4 * a ^ 4 := by
    rw [mul_pow]; congr 1
    rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
  rw [e1, e2] at this
  have h3 : s * (s * a ^ 2 - (4 / 27) * s ^ 3 * a ^ 4) ≤ s * |a| := by nlinarith
  exact le_of_mul_le_mul_left h3 hs

lemma integral_abs_ge [NeZero d] (j : Fin d) :
    5 / (9 * √(d:ℝ)) ≤ ∫ x, |co j x| ∂(sphereLaw d) := by
  have hd : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  set s := √(d:ℝ) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hd
  have hs2 : s ^ 2 = d := Real.sq_sqrt hd.le
  have hc := co_continuous j
  have h1 : ∫ x, (s * (co j x) ^ 2 - (4 / 27) * s ^ 3 * (co j x) ^ 4) ∂(sphereLaw d)
      ≤ ∫ x, |co j x| ∂(sphereLaw d) :=
    integral_mono (integrable_of_continuous (by fun_prop)) (integrable_of_continuous (by fun_prop))
      (fun x => abs_ge_poly s (co j x) hs0)
  have h2 : ∫ x, (s * (co j x) ^ 2 - (4 / 27) * s ^ 3 * (co j x) ^ 4) ∂(sphereLaw d)
      = s * (1 / d) - (4 / 27) * s ^ 3 * (3 / (d * (d + 2))) := by
    rw [integral_sub (integrable_of_continuous (by fun_prop)) (integrable_of_continuous (by fun_prop)),
      integral_const_mul, integral_const_mul, integral_co_sq j, integral_co_pow4 j]
  rw [h2] at h1
  refine le_trans ?_ h1
  have hs3 : s ^ 3 = s * d := by rw [pow_succ, hs2]; ring
  rw [hs3, ← hs2]
  have : 0 < s ^ 2 + 2 := by positivity
  rw [div_le_iff₀ (by positivity)]
  field_simp
  nlinarith [sq_nonneg s, mul_pos hs0 hs0]

end PermBarrier
