import Mathlib
import SigregVar.DoubleSum
import SigregVar.GaussKernel
import SigregVar.QuadKernel
import SigregVar.Directions
import SigregVar.Scale

/-!
# Minibatch SIGReg: variance of the sliced statistic and the preferred scale

* `gauss_expand_all`: `2 (1 - 1/N) C(r) + V(r)/N` differs from `(4π/27) r²` by at most `K₀ r⁴` on `[-1, 1]`.
* `var_S_gauss`: the variance of the sliced statistic over uniform directions, integral weight.
* `var_S_quad`: the same for a weighted sum over knots.
* `argmin_expand`: every minimizer of `N D + B` over `[1/2, ∞)` is `1 - 2/N + O(1/N²)`.
* `inner_density`: for `K ≥ 2` the density of `a · a'` is proportional to `(1 - r²)^{(K-3)/2}`.
-/

open MeasureTheory ProbabilityTheory Real Matrix Set

namespace SigregVar

open SigregDim LejepaDyn

/-! ### Uniform expansion of the covariance -/

lemma abs_Cform_le {r : ℝ} (hr : |r| ≤ 1) : |Cform r| ≤ 8 * π := by
  have h2 : r ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ (abs_nonneg r) hr 2
    rwa [sq_abs, one_pow] at this
  have a1 : (√(9 - 4 * r ^ 2))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_sqrt.2 (by linarith))
  have a2 : (√(9 / 2 - r ^ 2 / 2))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_sqrt.2 (by linarith))
  have a0 : 0 ≤ (√(9 - 4 * r ^ 2))⁻¹ := by positivity
  have a3 : 0 ≤ (√(9 / 2 - r ^ 2 / 2))⁻¹ := by positivity
  have s2 : √2 ≤ 2 := (sqrt_le_left (by norm_num)).2 (by norm_num)
  have s0 : 0 ≤ √2 := sqrt_nonneg _
  have p : 0 ≤ √2 * (√(9 / 2 - r ^ 2 / 2))⁻¹ := mul_nonneg s0 a3
  have q : √2 * (√(9 / 2 - r ^ 2 / 2))⁻¹ ≤ 2 := by
    simpa using mul_le_mul s2 a2 a3 (by norm_num : (0 : ℝ) ≤ 2)
  have key : |(√(9 - 4 * r ^ 2))⁻¹ - √2 * (√(9 / 2 - r ^ 2 / 2))⁻¹ + 1 / 3| ≤ 4 :=
    abs_le.2 ⟨by linarith, by linarith⟩
  unfold Cform
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π)]
  nlinarith [mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 2 * π)]

lemma abs_Vform_le {r : ℝ} (hr : |r| ≤ 1) : |Vform r| ≤ 8 * π := by
  have h2 : r ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ (abs_nonneg r) hr 2
    rwa [sq_abs, one_pow] at this
  have a1 : (√(9 / 4 - r ^ 2 / 4))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_sqrt.2 (by linarith))
  have a0 : 0 ≤ (√(9 / 4 - r ^ 2 / 4))⁻¹ := by positivity
  have key : |(√(9 / 4 - r ^ 2 / 4))⁻¹ - 2 / 3| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
  unfold Vform
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * π)]
  nlinarith [mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 4 * π)]

/-- **Uniform expansion.** One constant `K₀` serves every batch size and every correlation in `[-1, 1]`. -/
theorem gauss_expand_all : ∃ K0 : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ r : ℝ, |r| ≤ 1 →
    |2 * (1 - 1 / (N : ℝ)) * Cform r + Vform r / N - 4 * π / 27 * r ^ 2| ≤ K0 * r ^ 4 := by
  refine ⟨448 * π, fun N hN r hr => ?_⟩
  have e : 4 * π / 27 * r ^ 2 = 4 * π * r ^ 2 / 27 := by ring
  rw [e]
  have hr4 : 0 ≤ r ^ 4 := by positivity
  rcases le_or_gt |r| (1 / 2) with h | h
  · refine (cov_form_expand hN h).trans ?_
    exact mul_le_mul_of_nonneg_right (by nlinarith [pi_gt_three]) hr4
  · have h4 : 1 / 16 ≤ r ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) h.le 4
      rw [show |r| ^ 4 = r ^ 4 by rw [← abs_pow, abs_of_nonneg hr4]] at this
      norm_num at this ⊢
      linarith
    have h2 : r ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (abs_nonneg r) hr 2
      rwa [sq_abs, one_pow] at this
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have i0 : 0 ≤ 1 / (N : ℝ) := by positivity
    have i1 : 1 / (N : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact hN1
    have c : |2 * (1 - 1 / (N : ℝ)) * Cform r| ≤ 16 * π := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * (1 - 1 / (N : ℝ)))]
      have := mul_le_mul (by linarith : 2 * (1 - 1 / (N : ℝ)) ≤ 2) (abs_Cform_le hr) (abs_nonneg _)
        (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    have v : |Vform r / N| ≤ 8 * π := by
      rw [abs_div, Nat.abs_cast]
      exact (div_le_self (abs_nonneg _) hN1).trans (abs_Vform_le hr)
    have q : |4 * π * r ^ 2 / 27| ≤ 4 * π := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith [pi_pos, sq_nonneg r]
    have t1 := abs_sub (2 * (1 - 1 / (N : ℝ)) * Cform r + Vform r / N) (4 * π * r ^ 2 / 27)
    have t2 := abs_add_le (2 * (1 - 1 / (N : ℝ)) * Cform r) (Vform r / N)
    nlinarith [pi_pos, mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 448 * π)]

/-! ### The integral weight -/

/-- The sliced statistic `S = (1/M) Σ_m T(a_m · z)` with `T` the weighted integral statistic. -/
noncomputable def sGauss {K M N : ℕ} (ω : (Fin M → Fin K → ℝ) × (Fin N → Fin K → ℝ)) : ℝ :=
  (1 / (M : ℝ)) * ∑ m, cfStat (fun j => ω.1 m ⬝ᵥ ω.2 j)

/-- Law of `M` independent uniform directions and an independent batch of `N` standard normal vectors. -/
noncomputable abbrev slicedLaw (K M N : ℕ) : Measure ((Fin M → Fin K → ℝ) × (Fin N → Fin K → ℝ)) :=
  (Measure.pi fun _ : Fin M => uniformSphere K).prod (Measure.pi fun _ : Fin N => stdPi K)

lemma sGauss_eq_sliced {K M N : ℕ} (hN : 1 ≤ N) : (sGauss : _ → ℝ) = sliced (K := K) (M := M) (N := N) gker := by
  funext ω
  unfold sGauss sliced
  simp only [cfStat_eq_doubleSum hN]

lemma bdd_gker : ∃ B, ∀ x y, |gker x y| ≤ B := ⟨_, abs_gker_le⟩

lemma fH_gker (N : ℕ) {r : ℝ} (hr : |r| ≤ 1) :
    fH N gker r = 2 * (1 - 1 / (N : ℝ)) * Cform r + Vform r / N := by
  have h1 : cH gker r = Cform r := integral_gker_mul_gker hr
  have h2 : vH gker r = Vform r := cov_gker_diag hr
  rw [fH, h1, h2]

lemma Cform_one : Cform 1 = 2 * π * ((√5)⁻¹ - (√2)⁻¹ + 1 / 3) := by
  unfold Cform
  rw [show (9 : ℝ) - 4 * 1 ^ 2 = 5 by norm_num, show (9 : ℝ) / 2 - 1 ^ 2 / 2 = 2 ^ 2 by norm_num,
    sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have h : √2 * (2 : ℝ)⁻¹ = (√2)⁻¹ := by
    have h2 : √2 ≠ 0 := by positivity
    field_simp
    rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h]

lemma Vform_one : Vform 1 = 4 * π * ((√2)⁻¹ - 2 / 3) := by
  unfold Vform
  rw [show (9 : ℝ) / 4 - 1 ^ 2 / 4 = 2 by norm_num]

/-- **Variance of the sliced statistic.** For uniform directions independent of a standard normal batch,
`Var S = [2 (1 - 1/N) C₁ + V₁/N]/M + (1 - 1/M)(4π/27)/K` up to `3 K₀/(K (K + 2))`, where `K₀` is a constant of the
uniform expansion of the covariance of two slices. -/
theorem var_S_gauss : ∃ K0 : ℝ,
    (∀ N : ℕ, 1 ≤ N → ∀ r : ℝ, |r| ≤ 1 →
      |2 * (1 - 1 / (N : ℝ)) * Cform r + Vform r / N - 4 * π / 27 * r ^ 2| ≤ K0 * r ^ 4) ∧
    ∀ K M N : ℕ, 1 ≤ K → 1 ≤ M → 1 ≤ N →
      |Var[sGauss; slicedLaw K M N]
          - (2 * (1 - 1 / (N : ℝ)) * (2 * π * ((√5)⁻¹ - (√2)⁻¹ + 1 / 3))
              + (4 * π * ((√2)⁻¹ - 2 / 3)) / N) / M
          - (1 - 1 / (M : ℝ)) * (4 * π / 27) / K| ≤ 3 * K0 / ((K : ℝ) * (K + 2)) := by
  obtain ⟨K0, h0⟩ := gauss_expand_all
  refine ⟨K0, h0, fun K M N hK hM hN => ?_⟩
  have h := var_S_bound (K := K) (M := M) (N := N) hM hN (ν := uniformSphere K) (uniform_unit hK)
    (uniform_fourth_moments hK) measurable_gker bdd_gker gker_symm integral_gker (c := 4 * π / 27) (K0 := K0)
    (fun r hr => by
      have hr' : |r| ≤ 1 := abs_le.2 hr
      rw [fH_gker N hr']
      exact h0 N hN r hr')
  rw [fH_gker N (by norm_num : |(1 : ℝ)| ≤ 1), Cform_one, Vform_one, ← sGauss_eq_sliced hN] at h
  rw [mul_div_assoc (1 - 1 / (M : ℝ))]
  exact h

/-! ### Weighted sums over knots -/

/-- The sliced statistic with `T(x) = Σ_l w_l N |φ_N(t_l) - g(t_l)|²`. -/
noncomputable def sQuad {L K M N : ℕ} (t w : Fin L → ℝ) (ω : (Fin M → Fin K → ℝ) × (Fin N → Fin K → ℝ)) : ℝ :=
  (1 / (M : ℝ)) * ∑ m, ∑ l, w l * ((N : ℝ) *
    ‖(1 / (N : ℂ)) * ∑ j, Complex.exp (t l * ((ω.1 m ⬝ᵥ ω.2 j : ℝ) : ℂ) * Complex.I) - (gW (t l) : ℂ)‖ ^ 2)

/-- The covariance `F(r) = 2 (1 - 1/N) C(r) + V(r)/N` of two slices at correlation `r`. -/
noncomputable def quadF {L : ℕ} (t w : Fin L → ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  2 * (1 - 1 / (N : ℝ)) * quadC t w r + quadV t w r / N

lemma sQuad_eq_sliced {L K M N : ℕ} (t w : Fin L → ℝ) (hN : 1 ≤ N) :
    (sQuad t w : _ → ℝ) = sliced (K := K) (M := M) (N := N) (quadH t w) := by
  funext ω
  unfold sQuad sliced
  simp only [statistic_eq_doubleSum t w hN]

lemma fH_quad {L : ℕ} (t w : Fin L → ℝ) (N : ℕ) {r : ℝ} (hr : |r| ≤ 1) :
    fH N (quadH t w) r = quadF t w N r := by
  have h1 : cH (quadH t w) r = quadC t w r := integral_quadH_mul t w hr
  have h2 : vH (quadH t w) r = quadV t w r := covariance_quadH_diag t w hr
  rw [fH, quadF, h1, h2]

lemma ae_abs_dot_le {K : ℕ} (hK : 1 ≤ K) :
    ∀ᵐ a ∂uniformSphere K, ∀ᵐ a' ∂uniformSphere K, |a ⬝ᵥ a'| ≤ 1 := by
  filter_upwards [uniform_unit hK] with a ha
  filter_upwards [uniform_unit hK] with a' ha'
  have := sq_dot_le_one ha ha'
  exact abs_le_of_sq_le_sq (by simpa using this) zero_le_one

/-- **Variance of the sliced statistic over knots.** `Var S = F(1)/M + (1 - 1/M) E F(a · a')` exactly, and
`E F(a · a')` equals `2 S₂²/K` up to `K₁/(K (K + 2))` with `K₁` depending on the knots and weights only. -/
theorem var_S_quad {L : ℕ} (t w : Fin L → ℝ) : ∃ K1 : ℝ, ∀ K M N : ℕ, 1 ≤ K → 1 ≤ M → 1 ≤ N →
    Var[sQuad t w; slicedLaw K M N]
        = quadF t w N 1 / M
          + (1 - 1 / (M : ℝ)) * ∫ a, ∫ a', quadF t w N (a ⬝ᵥ a') ∂uniformSphere K ∂uniformSphere K ∧
      |(∫ a, ∫ a', quadF t w N (a ⬝ᵥ a') ∂uniformSphere K ∂uniformSphere K) - 2 * quadS2 t w ^ 2 / K|
        ≤ K1 / ((K : ℝ) * (K + 2)) := by
  obtain ⟨C, hC⟩ := quad_expansion t w
  refine ⟨18 * C, fun K M N hK hM hN => ?_⟩
  have hI : (∫ a, ∫ a', fH N (quadH t w) (a ⬝ᵥ a') ∂uniformSphere K ∂uniformSphere K)
      = ∫ a, ∫ a', quadF t w N (a ⬝ᵥ a') ∂uniformSphere K ∂uniformSphere K := by
    refine integral_congr_ae ?_
    filter_upwards [ae_abs_dot_le hK] with a ha
    refine integral_congr_ae ?_
    filter_upwards [ha] with a' ha'
    exact fH_quad t w N ha'
  have h1 : |(1 : ℝ)| ≤ 1 := by norm_num
  have exact_var : ∀ M' : ℕ, 1 ≤ M' → Var[sQuad t w; slicedLaw K M' N]
      = quadF t w N 1 / M'
        + (1 - 1 / (M' : ℝ)) * ∫ a, ∫ a', quadF t w N (a ⬝ᵥ a') ∂uniformSphere K ∂uniformSphere K := by
    intro M' hM'
    have h := var_S (K := K) (M := M') (N := N) hM' hN (ν := uniformSphere K) (uniform_unit hK)
      (measurable_quadH t w) (quadH_bounded t w) (quadH_symm t w) (quadH_degenerate t w)
    rw [fH_quad t w N h1, hI, ← sQuad_eq_sliced t w hN] at h
    exact h
  refine ⟨exact_var M hM, ?_⟩
  have hb := var_S_bound (K := K) (M := 2) (N := N) two_pos hN (ν := uniformSphere K) (uniform_unit hK)
    (uniform_fourth_moments hK) (measurable_quadH t w) (quadH_bounded t w) (quadH_symm t w)
    (quadH_degenerate t w) (c := 2 * quadS2 t w ^ 2) (K0 := 3 * C)
    (fun r hr => by
      have hr' : |r| ≤ 1 := abs_le.2 hr
      rw [fH_quad t w N hr']
      exact (hC r hr').2.2 N hN)
  rw [fH_quad t w N h1, ← sQuad_eq_sliced t w hN, exact_var 2 (by norm_num)] at hb
  set I := ∫ a, ∫ a', quadF t w N (a ⬝ᵥ a') ∂uniformSphere K ∂uniformSphere K
  have e : quadF t w N 1 / ((2 : ℕ) : ℝ) + (1 - 1 / ((2 : ℕ) : ℝ)) * I - quadF t w N 1 / ((2 : ℕ) : ℝ)
      - (1 - 1 / ((2 : ℕ) : ℝ)) * (2 * quadS2 t w ^ 2 / K) = (I - 2 * quadS2 t w ^ 2 / K) / 2 := by
    push_cast
    ring
  rw [e, abs_div, abs_two, div_le_iff₀ two_pos] at hb
  exact hb.trans (le_of_eq (by ring))

/-! ### The preferred scale -/

/-- Third derivative of `D`. -/
lemma hasDerivAt_epD'' {s : ℝ} (hs : 0 ≤ s) : HasDerivAt epD''
    (√(2 * π) * (-15 * (2 * s + 1) ^ (-(7 / 2 : ℝ)) + 15 / 4 * (s + 2) ^ (-(7 / 2 : ℝ)))) s := by
  have h1 := hasDerivAt_affine_rpow 2 1 (-(5 / 2)) s (by linarith)
  have h2 := hasDerivAt_affine_rpow 1 2 (-(5 / 2)) s (by linarith)
  have := ((h1.const_mul 3).sub (h2.const_mul (3 / 2))).const_mul √(2 * π)
  convert this using 1
  · funext x; simp [epD'', one_mul]
  · have e1 : (2 * s + 1) ^ (-(5 / 2 : ℝ) - 1) = (2 * s + 1) ^ (-(7 / 2 : ℝ)) := by norm_num
    have e2 : (1 * s + 2) ^ (-(5 / 2 : ℝ) - 1) = (s + 2) ^ (-(7 / 2 : ℝ)) := by norm_num
    rw [e1, e2]; ring

lemma epD''_lip {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : |epD'' x - epD'' y| ≤ 40 * |x - y| := by
  have bound : ∀ s : ℝ, 0 ≤ s →
      ‖√(2 * π) * (-15 * (2 * s + 1) ^ (-(7 / 2 : ℝ)) + 15 / 4 * (s + 2) ^ (-(7 / 2 : ℝ)))‖ ≤ 40 := by
    intro s hs
    obtain ⟨a0, a1⟩ := rpow_neg_mem (a := 2) (b := 1) (q := 7 / 2) (by norm_num) le_rfl (by norm_num) hs
    obtain ⟨b0, b1⟩ := rpow_neg_mem (a := 1) (b := 2) (q := 7 / 2) (by norm_num) (by norm_num)
      (by norm_num) hs
    simp only [one_mul] at b0 b1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg sqrt_two_pi_nonneg]
    have hin : |-15 * (2 * s + 1) ^ (-(7 / 2 : ℝ)) + 15 / 4 * (s + 2) ^ (-(7 / 2 : ℝ))| ≤ 15 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    exact (mul_le_mul sqrt_two_pi_le hin (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := epD'') (C := 40) (fun s hs => (hasDerivAt_epD'' hs).hasDerivWithinAt)
    (fun s hs => bound s hs) hy hx
  simpa [Real.norm_eq_abs] using this

/-- `D'(s) = D''(1) (s - 1)` up to `20 (s - 1)²` on `[0, ∞)`. -/
lemma epD'_taylor {s : ℝ} (hs : 0 ≤ s) : |epD' s - epD'' 1 * (s - 1)| ≤ 20 * (s - 1) ^ 2 := by
  have u := descent_of_lip (h := epD') (h' := epD'') (L := 40) (fun x hx => hasDerivAt_epD' hx)
    (fun a b ha hb => epD''_lip ha hb) (x := 1) (y := s) zero_le_one hs
  have l := descent_of_lip (h := fun x => -epD' x) (h' := fun x => -epD'' x) (L := 40)
    (fun x hx => (hasDerivAt_epD' hx).neg)
    (fun a b ha hb => by
      rw [neg_sub_neg, abs_sub_comm]
      exact epD''_lip ha hb) (x := 1) (y := s) zero_le_one hs
  rw [epD'_one_eq] at u l
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- `|B'(s) - B'(1)| ≤ 8 |s - 1|` on `[0, ∞)`. -/
lemma epB'_lip_one {s : ℝ} (hs : 0 ≤ s) : |epB' s - epB' 1| ≤ 8 * |s - 1| := by
  have hd : ∀ x : ℝ, 0 ≤ x → HasDerivAt epB' (√(2 * π) * (-3 * (2 * x + 1) ^ (-(5 / 2 : ℝ)))) x := by
    intro x hx
    have h1 := hasDerivAt_affine_rpow 2 1 (-(3 / 2)) x (by linarith)
    have := h1.const_mul √(2 * π)
    convert this using 1
    · funext y; simp [epB']
    · have e1 : (2 * x + 1) ^ (-(3 / 2 : ℝ) - 1) = (2 * x + 1) ^ (-(5 / 2 : ℝ)) := by norm_num
      rw [e1]; ring
  have bound : ∀ x : ℝ, 0 ≤ x → ‖√(2 * π) * (-3 * (2 * x + 1) ^ (-(5 / 2 : ℝ)))‖ ≤ 8 := by
    intro x hx
    obtain ⟨a0, a1⟩ := rpow_neg_mem (a := 2) (b := 1) (q := 5 / 2) (by norm_num) le_rfl (by norm_num) hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg sqrt_two_pi_nonneg]
    have hin : |-3 * (2 * x + 1) ^ (-(5 / 2 : ℝ))| ≤ 3 := abs_le.2 ⟨by linarith, by linarith⟩
    exact (mul_le_mul sqrt_two_pi_le hin (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := epB') (C := 8) (fun x hx => (hd x hx).hasDerivWithinAt) (fun x hx => bound x hx)
    (show (1 : ℝ) ∈ Ici 0 from zero_le_one' ℝ) (show s ∈ Ici (0 : ℝ) from hs)
  simpa [Real.norm_eq_abs] using this

/-- **The preferred scale.** Every minimizer of `N D + B` over `[1/2, ∞)` equals `1 - 2/N` up to `C/N²`. -/
theorem argmin_expand : ∃ C N0 : ℝ, ∀ N : ℝ, N0 ≤ N → ∀ s : ℝ, 1 / 2 ≤ s →
    (∀ x, 1 / 2 ≤ x → hN N s ≤ hN N x) → |s - (1 - 2 / N)| ≤ C / N ^ 2 := by
  refine ⟨352 / epD'' 1, 16, fun N hN16 s hs hmin => ?_⟩
  have hN0 : 0 < N := by linarith
  have hD := epD''_one_pos
  obtain ⟨h1, h2⟩ := argmin_mem (by linarith : (8 : ℝ) ≤ N) hs hmin
  have h4 : 4 / N ≤ 1 / 4 := by
    rw [div_le_iff₀ hN0]; linarith
  have hs2 : 1 / 2 < s := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hloc : IsLocalMin (LejepaDyn.hN N) s := by
    filter_upwards [Ioi_mem_nhds hs2] with x hx
    exact hmin x (le_of_lt hx)
  have h0 : N * epD' s + epB' s = 0 := hloc.hasDerivAt_eq_zero (hasDerivAt_hN N hs0)
  have hd : |s - 1| ≤ 4 / N := abs_le.2 ⟨by linarith, by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hN0.le]⟩
  have hd2 : (s - 1) ^ 2 ≤ (4 / N) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  have e1 := (epD'_taylor hs0).trans (mul_le_mul_of_nonneg_left hd2 (by norm_num : (0 : ℝ) ≤ 20))
  have e2 := (epB'_lip_one hs0).trans (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 8))
  rw [epB'_one_eq] at e2
  have key : epD'' 1 * N * (s - (1 - 2 / N))
      = -(N * (epD' s - epD'' 1 * (s - 1))) - (epB' s - 2 * epD'' 1) := by
    have : epD'' 1 * N * (s - (1 - 2 / N)) = epD'' 1 * N * (s - 1) + 2 * epD'' 1 := by
      field_simp
      ring
    rw [this]
    linear_combination h0
  have bnd : |epD'' 1 * N * (s - (1 - 2 / N))| ≤ 352 / N := by
    rw [key]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_pos hN0]
    have := mul_le_mul_of_nonneg_left e1 hN0.le
    have e : N * (20 * (4 / N) ^ 2) + 8 * (4 / N) = 352 / N := by
      field_simp
      ring
    linarith
  rw [abs_mul, abs_of_pos (mul_pos hD hN0)] at bnd
  rw [div_div, le_div_iff₀ (mul_pos hD (pow_pos hN0 2))]
  rw [le_div_iff₀ hN0] at bnd
  exact le_of_eq_of_le (by ring) bnd

/-! ### The law of the correlation of two uniform directions -/

/-- The standard normal law on `ℝ^m` has density `(2π)^{-m/2} e^{-|h|²/2}`. -/
lemma stdPi_eq_withDensity (m : ℕ) :
    stdPi m = volume.withDensity (fun h : Fin m → ℝ => ∏ i, gaussianPDF 0 1 (h i)) := by
  refine Measure.pi_eq fun s hs => ?_
  have hsm : MeasurableSet (univ.pi s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hsm, ← lintegral_indicator hsm]
  have e : (univ.pi s).indicator (fun h : Fin m → ℝ => ∏ i, gaussianPDF 0 1 (h i))
      = fun h => ∏ i, (s i).indicator (gaussianPDF 0 1) (h i) := by
    funext h
    by_cases hh : h ∈ univ.pi s
    · rw [indicator_of_mem hh]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hh i (mem_univ i)) _).symm
    · rw [indicator_of_notMem hh]
      simp only [mem_univ_pi, not_forall] at hh
      obtain ⟨i, hi⟩ := hh
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  have hi : ∀ i, Integrable ((s i).indicator (gaussianPDFReal 0 1)) :=
    fun i => (integrable_gaussianPDFReal 0 1).indicator (hs i)
  have h0 : ∀ i x, 0 ≤ (s i).indicator (gaussianPDFReal 0 1) x :=
    fun i x => indicator_nonneg (fun y _ => gaussianPDFReal_nonneg 0 1 y) x
  have e2 : ∀ h : Fin m → ℝ, ∏ i, (s i).indicator (gaussianPDF 0 1) (h i)
      = ENNReal.ofReal (∏ i, (s i).indicator (gaussianPDFReal 0 1) (h i)) := by
    intro h
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ => h0 i _]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hh : h i ∈ s i <;> simp [hh, gaussianPDF]
  have e3 : ∀ i, stdN (s i) = ENNReal.ofReal (∫ x, (s i).indicator (gaussianPDFReal 0 1) x) := by
    intro i
    rw [stdN, gaussianReal_apply_eq_integral 0 one_ne_zero, integral_indicator (hs i)]
  simp only [e2, e3]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (h0 i),
    ← integral_fintype_prod_volume_eq_prod, ofReal_integral_eq_lintegral_ofReal]
  · exact lintegral_congr fun h => (congrFun e h).trans (e2 h)
  · exact Integrable.fintype_prod hi
  · exact ae_of_all _ fun h => Finset.prod_nonneg fun i _ => h0 i _

/-- Radial integrals against the standard normal law on `ℝ^(n+1)`. -/
lemma integral_radial (n : ℕ) : ∃ A : ℝ, 0 < A ∧ ∀ φ : ℝ → ℝ,
    ∫ h, φ (√(h ⬝ᵥ h)) ∂stdPi (n + 1) = A * ∫ ρ in Ioi (0 : ℝ), ρ ^ n * (exp (-ρ ^ 2 / 2) * φ ρ) := by
  set E := EuclideanSpace ℝ (Fin (n + 1))
  set c : ℝ := (√(2 * π))⁻¹ ^ (n + 1) with hc
  refine ⟨c * (((n + 1 : ℕ) : ℝ) * volume.real (Metric.ball (0 : E) 1)), ?_, fun φ => ?_⟩
  · have h1 : 0 < volume.real (Metric.ball (0 : E) 1) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
    have h2 : 0 < c := by positivity
    positivity
  have hd : ∀ h : Fin (n + 1) → ℝ, (∏ i, gaussianPDF 0 1 (h i)).toReal = c * exp (-(h ⬝ᵥ h) / 2) := by
    intro h
    rw [ENNReal.toReal_prod]
    simp only [toReal_gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← exp_sum, Finset.card_univ, Fintype.card_fin]
    congr 2
    simp only [dotProduct, ← Finset.sum_neg_distrib, Finset.sum_div, sq]
  have hm : Measurable fun h : Fin (n + 1) → ℝ => ∏ i, gaussianPDF 0 1 (h i) :=
    Finset.measurable_prod _ fun i _ => (measurable_gaussianPDF 0 1).comp (measurable_pi_apply i)
  have htop : ∀ᵐ h : Fin (n + 1) → ℝ, (∏ i, gaussianPDF 0 1 (h i)) < ⊤ :=
    ae_of_all _ fun h => ENNReal.prod_lt_top fun i _ => gaussianPDF_lt_top
  rw [stdPi_eq_withDensity, integral_withDensity_eq_integral_toReal_smul hm htop]
  simp only [hd, smul_eq_mul]
  have hnorm : ∀ v : E, (WithLp.ofLp v) ⬝ᵥ (WithLp.ofLp v) = ‖v‖ ^ 2 := by
    intro v
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq]
  have h1 := (PiLp.volume_preserving_toLp (Fin (n + 1))).integral_comp
    (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).measurableEmbedding
    (fun v : E => c * exp (-‖v‖ ^ 2 / 2) * φ ‖v‖)
  have h2 : (∫ h : Fin (n + 1) → ℝ, c * exp (-(h ⬝ᵥ h) / 2) * φ (√(h ⬝ᵥ h)))
      = ∫ v : E, c * exp (-‖v‖ ^ 2 / 2) * φ ‖v‖ := by
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun h => ?_)
    have e := hnorm (WithLp.toLp 2 h)
    simp only at e ⊢
    rw [e, sqrt_sq (norm_nonneg _)]
  have h3 := integral_fun_norm_addHaar (E := E) volume (fun ρ => c * exp (-ρ ^ 2 / 2) * φ ρ)
  rw [h2, h3, finrank_euclideanSpace_fin]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
  have e : (∫ y in Ioi (0 : ℝ), y ^ n * (c * exp (-y ^ 2 / 2) * φ y))
      = c * ∫ ρ in Ioi (0 : ℝ), ρ ^ n * (exp (-ρ ^ 2 / 2) * φ ρ) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => by ring)
  rw [e]
  ring

/-- The substitution `r = cos θ`. -/
lemma integral_cos_subst (n : ℕ) (f : ℝ → ℝ) :
    ∫ θ in Ioo 0 π, sin θ ^ n * f (cos θ)
      = ∫ r in Ioo (-1 : ℝ) 1, (1 - r ^ 2) ^ (((n : ℝ) - 1) / 2) * f r := by
  have himg : cos '' Ioo 0 π = Ioo (-1 : ℝ) 1 := by
    ext r
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      have h := sin_pos_of_mem_Ioo hθ
      have := sin_sq_add_cos_sq θ
      have : cos θ ^ 2 < 1 := by nlinarith
      exact abs_lt.1 (abs_lt_of_sq_lt_sq (by simpa using this) zero_le_one)
    · intro hr
      exact ⟨arccos r, ⟨arccos_pos.2 hr.2, arccos_lt_pi.2 hr.1⟩, cos_arccos hr.1.le hr.2.le⟩
  have h := integral_image_eq_integral_abs_deriv_smul (s := Ioo 0 π) (f := cos) (f' := fun θ => -sin θ)
    measurableSet_Ioo (fun θ _ => (hasDerivAt_cos θ).hasDerivWithinAt)
    (injOn_cos.mono Ioo_subset_Icc_self) (fun r => (1 - r ^ 2) ^ (((n : ℝ) - 1) / 2) * f r)
  rw [himg] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hs := sin_pos_of_mem_Ioo hθ
  have e : 1 - cos θ ^ 2 = sin θ ^ (2 : ℝ) := by
    rw [rpow_two, sin_sq]
  simp only [smul_eq_mul, abs_neg, abs_of_pos hs]
  rw [e, ← rpow_mul hs.le, show (2 : ℝ) * (((n : ℝ) - 1) / 2) = (n : ℝ) - 1 by ring,
    ← mul_assoc]
  congr 1
  rw [← rpow_natCast (sin θ) n]
  conv_rhs => arg 1; rw [← rpow_one (sin θ)]
  rw [rpow_one, show (n : ℝ) = 1 + ((n : ℝ) - 1) by ring, rpow_add hs, rpow_one]
  ring_nf

/-- Law of the first coordinate of a normalised standard normal vector in dimension `n + 2`. -/
lemma integral_coord_uniform (n : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ f : ℝ → ℝ, Measurable f → (∀ r, |f r| ≤ 1) →
    ∫ a, f (a 0) ∂uniformSphere (n + 2)
      = c * ∫ r in Ioo (-1 : ℝ) 1, (1 - r ^ 2) ^ (((n : ℝ) - 1) / 2) * f r := by
  obtain ⟨A, hA, hrad⟩ := integral_radial n
  set J := ∫ R in Ioi (0 : ℝ), R ^ (n + 1) * exp (-R ^ 2 / 2) with hJ
  have hgi : Integrable (fun R : ℝ => R ^ (n + 1) * exp (-R ^ 2 / 2)) := by
    have := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := ((n + 1 : ℕ) : ℝ))
      (by exact_mod_cast (show (-1 : ℤ) < (n + 1 : ℕ) by omega))
    refine this.congr (ae_of_all _ fun R => ?_)
    simp only [rpow_natCast]
    congr 2
    ring
  have hJ0 : 0 < J := by
    rw [hJ, setIntegral_pos_iff_support_of_nonneg_ae]
    · refine lt_of_lt_of_le (b := volume (Ioi (0 : ℝ))) (by simp) (measure_mono fun R hR => ⟨?_, hR⟩)
      exact (mul_pos (pow_pos hR _) (exp_pos _)).ne'
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with R hR
      exact mul_nonneg (pow_nonneg (le_of_lt hR) _) (exp_pos _).le
    · exact hgi.integrableOn
  refine ⟨(√(2 * π))⁻¹ * A * J, by positivity, fun f hf hb => ?_⟩
  set F : ℝ × ℝ → ℝ := fun p => f (p.1 / √(p.1 * p.1 + p.2 * p.2)) with hF
  have hFm : Measurable F := hf.comp (by fun_prop)
  -- split off the first coordinate
  have step1 : ∫ a, f (a 0) ∂uniformSphere (n + 2)
      = ∫ x, ∫ h, f (x / √(x * x + h ⬝ᵥ h)) ∂stdPi (n + 1) ∂stdN := by
    rw [uniformSphere, integral_map measurable_normalise.aemeasurable
      (f := fun a : Fin (n + 2) → ℝ => f (a 0)) (hf.comp (measurable_pi_apply 0)).aestronglyMeasurable]
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) => stdN) 0
    set G : ℝ × (Fin (n + 1) → ℝ) → ℝ := fun q => f (q.1 / √(q.1 * q.1 + q.2 ⬝ᵥ q.2)) with hG
    have hGm : Measurable G := by
      refine hf.comp ?_
      unfold dotProduct
      fun_prop
    have h := hmp.integral_comp' G
    have e : (fun g : Fin (n + 2) → ℝ => f (normalise g 0))
        = fun g => G (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) 0 g) := by
      funext g
      have : g ⬝ᵥ g = g 0 * g 0 + (fun j => g (Fin.succ j)) ⬝ᵥ (fun j => g (Fin.succ j)) := by
        simp only [dotProduct]
        exact Fin.sum_univ_succ _
      simp only [normalise, hG, this]
      rfl
    rw [e]
    refine h.trans (integral_prod G ?_)
    exact Integrable.of_bound hGm.aestronglyMeasurable 1 (ae_of_all _ fun q => hb _)
  -- radial reduction in the other coordinates
  have step2 : ∀ x : ℝ, ∫ h, f (x / √(x * x + h ⬝ᵥ h)) ∂stdPi (n + 1)
      = A * ∫ ρ in Ioi (0 : ℝ), ρ ^ n * (exp (-ρ ^ 2 / 2) * F (x, ρ)) := by
    intro x
    rw [← hrad (fun ρ => F (x, ρ))]
    refine integral_congr_ae (ae_of_all _ fun h => ?_)
    have h0 : 0 ≤ h ⬝ᵥ h := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    simp only [hF, mul_self_sqrt h0]
  set G : ℝ × ℝ → ℝ := (univ ×ˢ Ioi (0 : ℝ)).indicator
    (fun p => exp (-p.1 ^ 2 / 2) * (p.2 ^ n * (exp (-p.2 ^ 2 / 2) * F p))) with hG
  have hGi : Integrable G (volume.prod volume) := by
    have g1 : Integrable (fun x : ℝ => exp (-x ^ 2 / 2)) := by
      refine (integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).congr (ae_of_all _ fun x => ?_)
      simp only
      congr 1
      ring
    have g2 : Integrable (fun x : ℝ => x ^ n * exp (-x ^ 2 / 2)) := by
      have := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := (n : ℝ))
        (by exact_mod_cast (show (-1 : ℤ) < (n : ℕ) by omega))
      refine this.congr (ae_of_all _ fun R => ?_)
      simp only [rpow_natCast]
      congr 2
      ring
    refine (g1.mul_prod g2.norm).mono' ?_ (ae_of_all _ fun p => ?_)
    · refine (Measurable.indicator ?_ (MeasurableSet.univ.prod measurableSet_Ioi)).aestronglyMeasurable
      exact (by fun_prop : Measurable fun p : ℝ × ℝ => exp (-p.1 ^ 2 / 2)).mul
        ((measurable_snd.pow_const n).mul
          ((by fun_prop : Measurable fun p : ℝ × ℝ => exp (-p.2 ^ 2 / 2)).mul hFm))
    · rw [hG]
      refine (norm_indicator_le_norm_self _ _).trans ?_
      have : ‖F p‖ ≤ 1 := hb _
      simp only [norm_mul, norm_of_nonneg (exp_pos _).le]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (exp_pos _).le
      exact mul_le_of_le_one_right (exp_pos _).le this
  have step3 : ∫ a, f (a 0) ∂uniformSphere (n + 2) = (√(2 * π))⁻¹ * A * ∫ p, G p := by
    rw [step1]
    simp only [step2]
    rw [stdN, integral_gaussianReal_eq_integral_smul one_ne_zero, Measure.volume_eq_prod,
      integral_prod G hGi, mul_assoc, ← integral_const_mul A, ← integral_const_mul (√(2 * π))⁻¹]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have e : (fun ρ => G (x, ρ)) = (Ioi (0 : ℝ)).indicator
        (fun ρ => exp (-x ^ 2 / 2) * (ρ ^ n * (exp (-ρ ^ 2 / 2) * F (x, ρ)))) := by
      funext ρ
      by_cases hρ : ρ ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hρ, hG, indicator_of_mem (mk_mem_prod (mem_univ x) hρ)]
      · rw [indicator_of_notMem hρ, hG, indicator_of_notMem (fun h => hρ (mem_prod.1 h).2)]
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
    rw [e, integral_indicator measurableSet_Ioi, integral_const_mul]
    ring
  -- polar coordinates
  have step4 : ∫ p, G p = J * ∫ θ in Ioo 0 π, sin θ ^ n * f (cos θ) := by
    rw [← integral_comp_polarCoord_symm G]
    have e : ∫ p in polarCoord.target, p.1 • G (polarCoord.symm p)
        = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo 0 π,
            (p.1 ^ (n + 1) * exp (-p.1 ^ 2 / 2)) * (sin p.2 ^ n * f (cos p.2)) := by
      have hsub : Ioi (0 : ℝ) ×ˢ Ioo 0 π ⊆ polarCoord.target := by
        rw [polarCoord_target]
        exact prod_mono le_rfl (Ioo_subset_Ioo (by linarith [pi_pos]) le_rfl)
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero polarCoord.open_target.measurableSet hsub]
      · refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
        obtain ⟨hR, hθ⟩ := mem_prod.1 hp
        have hR0 : 0 < p.1 := hR
        have hs := sin_pos_of_mem_Ioo hθ
        have hmem : (p.1 * cos p.2, p.1 * sin p.2) ∈ univ ×ˢ Ioi (0 : ℝ) :=
          mk_mem_prod (mem_univ _) (mul_pos hR0 hs)
        have hsq : p.1 * cos p.2 * (p.1 * cos p.2) + p.1 * sin p.2 * (p.1 * sin p.2) = p.1 ^ 2 := by
          linear_combination p.1 ^ 2 * sin_sq_add_cos_sq p.2
        have hFe : F (p.1 * cos p.2, p.1 * sin p.2) = f (cos p.2) := by
          simp only [hF, hsq, sqrt_sq hR0.le, mul_div_cancel_left₀ _ hR0.ne']
        have hex : exp (-(p.1 * cos p.2) ^ 2 / 2) * exp (-(p.1 * sin p.2) ^ 2 / 2)
            = exp (-p.1 ^ 2 / 2) := by
          rw [← exp_add]
          congr 1
          linear_combination (-(p.1 ^ 2) / 2) * sin_sq_add_cos_sq p.2
        simp only [polarCoord_symm_apply, smul_eq_mul, hG, indicator_of_mem hmem, hFe]
        rw [← hex]
        ring
      · intro p hp
        obtain ⟨ht, hn⟩ := hp
        rw [polarCoord_target] at ht
        obtain ⟨hR, hθ⟩ := mem_prod.1 ht
        have hR0 : 0 < p.1 := hR
        have hθ0 : p.2 ≤ 0 := by
          by_contra h
          push_neg at h
          exact hn (mk_mem_prod hR ⟨h, hθ.2⟩)
        have hs : sin p.2 ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le hθ0 hθ.1.le
        have hnm : (p.1 * cos p.2, p.1 * sin p.2) ∉ univ ×ˢ Ioi (0 : ℝ) := fun h =>
          absurd (mem_prod.1 h).2 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hR0.le hs))
        rw [polarCoord_symm_apply, hG, indicator_of_notMem hnm, smul_zero]
    rw [e, Measure.volume_eq_prod, setIntegral_prod_mul (fun R : ℝ => R ^ (n + 1) * exp (-R ^ 2 / 2))
      (fun θ : ℝ => sin θ ^ n * f (cos θ))]
  rw [step3, step4, integral_cos_subst]
  ring

/-- Two unit directions can be exchanged by an orthogonal matrix. -/
lemma exists_orthogonal {K : ℕ} {a e : Fin K → ℝ} (ha : a ⬝ᵥ a = 1) (he : e ⬝ᵥ e = 1) :
    ∃ O : Matrix (Fin K) (Fin K) ℝ, O * Oᵀ = 1 ∧ O *ᵥ a = e := by
  by_cases h : a = e
  · exact ⟨1, by simp, by simp [h]⟩
  set v := a - e with hv
  set d := v ⬝ᵥ v with hd
  have hd0 : d ≠ 0 := fun h0 => h (sub_eq_zero.1 (dotProduct_self_eq_zero.1 h0))
  set P := vecMulVec v v with hP
  have hPT : Pᵀ = P := transpose_vecMulVec v v
  have hPP : P * P = d • P := by
    rw [hP, vecMulVec_mul_vecMulVec, ← hd, vecMulVec_smul]
  refine ⟨1 - (2 / d) • P, ?_, ?_⟩
  · have hT : (1 - (2 / d) • P)ᵀ = 1 - (2 / d) • P := by
      rw [transpose_sub, transpose_one, transpose_smul, hPT]
    rw [hT, sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, smul_mul_smul_comm, hPP, smul_smul]
    have : 2 / d * (2 / d) * d = 2 / d + 2 / d := by
      field_simp
      ring
    rw [this, add_smul]
    abel
  · have hva : 2 * (v ⬝ᵥ a) = d := by
      have h1 : e ⬝ᵥ a = a ⬝ᵥ e := dotProduct_comm _ _
      rw [hd, hv]
      simp only [sub_dotProduct, dotProduct_sub, ha, he, h1]
      ring
    have hPa : P *ᵥ a = (v ⬝ᵥ a) • v := by
      rw [hP, vecMulVec_mulVec]
      simp
    rw [sub_mulVec, one_mulVec, smul_mulVec, hPa, smul_smul]
    have : 2 / d * (v ⬝ᵥ a) = 1 := by
      rw [div_mul_eq_mul_div, hva, div_self hd0]
    rw [this, one_smul, hv]
    abel

/-- **Law of the correlation.** For `K ≥ 2` and two independent uniform directions, `a · a'` has density
proportional to `(1 - r²)^{(K-3)/2}` on `[-1, 1]`. -/
theorem inner_density {K : ℕ} (hK : 2 ≤ K) : ∃ c : ℝ, 0 < c ∧
    ((uniformSphere K).prod (uniformSphere K)).map (fun p => p.1 ⬝ᵥ p.2)
      = volume.withDensity (fun r => ENNReal.ofReal
          ((Icc (-1 : ℝ) 1).indicator (fun r => c * (1 - r ^ 2) ^ (((K : ℝ) - 3) / 2)) r)) := by
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 2 := ⟨K - 2, by omega⟩
  obtain ⟨c, hc, h⟩ := integral_coord_uniform n
  have hexp : (((n + 2 : ℕ) : ℝ) - 3) / 2 = ((n : ℝ) - 1) / 2 := by push_cast; ring
  refine ⟨c, hc, ?_⟩
  rw [hexp]
  set w : ℝ → ℝ := fun r => (1 - r ^ 2) ^ (((n : ℝ) - 1) / 2) with hw
  set σ := uniformSphere (n + 2)
  have hdm : Measurable fun p : (Fin (n + 2) → ℝ) × (Fin (n + 2) → ℝ) => p.1 ⬝ᵥ p.2 := by
    unfold dotProduct
    fun_prop
  -- expectation of a bounded test function
  have key : ∀ f : ℝ → ℝ, Measurable f → (∀ r, |f r| ≤ 1) →
      ∫ p, f (p.1 ⬝ᵥ p.2) ∂(σ.prod σ) = c * ∫ r in Ioo (-1 : ℝ) 1, w r * f r := by
    intro f hf hb
    have hi : Integrable (fun p : (Fin (n + 2) → ℝ) × (Fin (n + 2) → ℝ) => f (p.1 ⬝ᵥ p.2)) (σ.prod σ) :=
      Integrable.of_bound (hf.comp hdm).aestronglyMeasurable 1 (ae_of_all _ fun p => hb _)
    rw [integral_prod _ hi]
    have e : ∀ᵐ a ∂σ, ∫ a', f (a ⬝ᵥ a') ∂σ = c * ∫ r in Ioo (-1 : ℝ) 1, w r * f r := by
      filter_upwards [uniform_unit (K := n + 2) (by omega)] with a ha
      obtain ⟨O, hO, hOa⟩ := exists_orthogonal (e := Pi.single 0 1) ha (by simp)
      have hrot : ∀ a' : Fin (n + 2) → ℝ, a ⬝ᵥ a' = (O *ᵥ a') 0 := by
        intro a'
        have h1 : (Pi.single 0 1 : Fin (n + 2) → ℝ) ⬝ᵥ (O *ᵥ a') = (O *ᵥ a') 0 := by simp
        have h2 : (Pi.single 0 1 : Fin (n + 2) → ℝ) ᵥ* O = a := by
          rw [← hOa, ← vecMul_transpose, vecMul_vecMul, mul_eq_one_comm.1 hO, vecMul_one]
        rw [← h1, dotProduct_mulVec, h2]
      simp only [hrot]
      rw [← h f hf hb]
      have := integral_map (μ := σ) (measurable_mulVec' O).aemeasurable (f := fun b => f (b 0))
        (hf.comp (measurable_pi_apply 0)).aestronglyMeasurable
      rw [uniform_map_orthogonal O hO] at this
      exact this.symm
    rw [integral_congr_ae e]
    simp
  have hone : (1 : ℝ) = c * ∫ r in Ioo (-1 : ℝ) 1, w r := by
    have := key (fun _ => 1) measurable_const (fun _ => by simp)
    simpa using this
  have hwi : IntegrableOn w (Ioo (-1 : ℝ) 1) := by
    by_contra hn
    rw [integral_undef hn, mul_zero] at hone
    exact one_ne_zero hone
  have hw0 : ∀ r ∈ Ioo (-1 : ℝ) 1, 0 ≤ w r := by
    intro r hr
    refine rpow_nonneg ?_ _
    nlinarith [hr.1, hr.2]
  ext s hs
  have hprob : IsProbabilityMeasure ((σ.prod σ).map (fun p => p.1 ⬝ᵥ p.2)) :=
    (Measure.isProbabilityMeasure_map_iff hdm.aemeasurable).2 inferInstance
  have lhs : ((σ.prod σ).map (fun p => p.1 ⬝ᵥ p.2)).real s = c * ∫ r in Ioo (-1 : ℝ) 1 ∩ s, w r := by
    rw [← integral_indicator_one hs, integral_map hdm.aemeasurable
      (f := s.indicator (1 : ℝ → ℝ)) (measurable_one.indicator hs).aestronglyMeasurable,
      key (s.indicator 1) (measurable_one.indicator hs) (fun r => by
        by_cases hr : r ∈ s <;> simp [hr])]
    rw [← setIntegral_indicator hs]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    by_cases hr : r ∈ s <;> simp [hr]
  have rhs : (volume.withDensity (fun r => ENNReal.ofReal
      ((Icc (-1 : ℝ) 1).indicator (fun r => c * w r) r))) s
      = ENNReal.ofReal (c * ∫ r in Ioo (-1 : ℝ) 1 ∩ s, w r) := by
    have e : (fun r => ENNReal.ofReal ((Icc (-1 : ℝ) 1).indicator (fun r => c * w r) r))
        = (Icc (-1 : ℝ) 1).indicator (fun r => ENNReal.ofReal (c * w r)) := by
      funext r
      by_cases hr : r ∈ Icc (-1 : ℝ) 1 <;> simp [hr]
    rw [withDensity_apply _ hs, e, setLIntegral_indicator measurableSet_Icc, inter_comm,
      setLIntegral_congr (ae_eq_set_inter (ae_eq_set.2 (by simp : volume (s \ s) = 0 ∧ volume (s \ s) = 0)) Ioo_ae_eq_Icc.symm), inter_comm,
      ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal]
    · exact (hwi.mono_set inter_subset_left).const_mul c
    · filter_upwards [self_mem_ae_restrict (measurableSet_Ioo.inter hs)] with r hr
      exact mul_nonneg hc.le (hw0 r hr.1)
  rw [rhs, ← lhs, ofReal_measureReal]

/-! ### Non-vacuity -/

lemma Cform_nonneg {r : ℝ} (hr : |r| ≤ 1) : 0 ≤ Cform r := by
  have h2 : r ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ (abs_nonneg r) hr 2
    rwa [sq_abs, one_pow] at this
  unfold Cform
  rw [sqrt_two_mul_inv]
  set a := √(9 - 4 * r ^ 2) with ha
  set b := √(9 - r ^ 2) with hb
  have ha0 : 0 < a := sqrt_pos.2 (by linarith)
  have hb0 : 0 < b := sqrt_pos.2 (by linarith)
  have ha2 : a ^ 2 = 9 - 4 * r ^ 2 := sq_sqrt (by linarith)
  have hb2 : b ^ 2 = 9 - r ^ 2 := sq_sqrt (by linarith)
  have ha3 : a ≤ 3 := by nlinarith [sq_nonneg r]
  have key : 6 * a ≤ (a + 3) * b := by
    have h12 : 12 * a ≤ (a + 3) ^ 2 := by nlinarith [sq_nonneg (a - 3)]
    have h27 : 12 * a ≤ 4 * b ^ 2 := by
      have : 4 * b ^ 2 = 27 + a ^ 2 := by rw [ha2, hb2]; ring
      rw [this]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 - a) (by linarith : (0 : ℝ) ≤ 9 - a)]
    have : (6 * a) ^ 2 ≤ ((a + 3) * b) ^ 2 := by
      have := mul_le_mul h12 h27 (by positivity) (sq_nonneg _)
      nlinarith
    exact le_of_sq_le_sq this (by positivity)
  have e : a⁻¹ - 2 * b⁻¹ + 1 / 3 = ((a + 3) * b - 6 * a) / (3 * a * b) := by
    field_simp
    ring
  rw [e]
  exact mul_nonneg (by positivity) (div_nonneg (by linarith) (by positivity))

lemma Vform_nonneg {r : ℝ} (hr : |r| ≤ 1) : 0 ≤ Vform r := by
  have h2 : r ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ (abs_nonneg r) hr 2
    rwa [sq_abs, one_pow] at this
  have h : √(9 / 4 - r ^ 2 / 4) ≤ 3 / 2 := (sqrt_le_left (by norm_num)).2 (by nlinarith [sq_nonneg r])
  have h0 : 0 < √(9 / 4 - r ^ 2 / 4) := sqrt_pos.2 (by linarith)
  have := inv_anti₀ h0 h
  unfold Vform
  refine mul_nonneg (by positivity) ?_
  norm_num at this ⊢
  linarith

/-- The constant of `gauss_expand_all` cannot be zero: at `r = 1`, `N = 1` the two sides differ. -/
theorem gauss_expand_content :
    2 * (1 - 1 / ((1 : ℕ) : ℝ)) * Cform 1 + Vform 1 / ((1 : ℕ) : ℝ) - 4 * π / 27 * 1 ^ 2 ≠ 0 := by
  have h : (19 : ℝ) / 27 < (√2)⁻¹ := inv_sqrt_gt (by norm_num) (by norm_num) (by norm_num)
  have : 0 < Vform 1 - 4 * π / 27 := by
    rw [Vform_one]
    nlinarith [mul_lt_mul_of_pos_left h (by positivity : (0 : ℝ) < 4 * π)]
  norm_num
  exact this.ne'

/-- The instance `K = M = N = 2` of `var_S_gauss`: the statistic has positive variance. -/
theorem var_S_gauss_content : 0 < Var[sGauss; slicedLaw 2 2 2] := by
  have h := var_S (K := 2) (M := 2) (N := 2) two_pos two_pos (ν := uniformSphere 2) (uniform_unit two_pos)
    measurable_gker bdd_gker gker_symm integral_gker
  rw [sGauss_eq_sliced (by norm_num : 1 ≤ 2), h]
  have hF : ∀ r : ℝ, |r| ≤ 1 → 0 ≤ fH 2 gker r := by
    intro r hr
    rw [fH_gker 2 hr]
    have := Cform_nonneg hr
    have := Vform_nonneg hr
    norm_num
    positivity
  have h1 : 0 < fH 2 gker 1 := by
    rw [fH_gker 2 (by norm_num : |(1 : ℝ)| ≤ 1), Cform_one, Vform_one]
    have := C_one_pos
    have := V_one_pos
    norm_num at *
    positivity
  have h2 : 0 ≤ ∫ a, ∫ a', fH 2 gker (a ⬝ᵥ a') ∂uniformSphere 2 ∂uniformSphere 2 := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_abs_dot_le (by norm_num : 1 ≤ 2)] with a ha
    refine integral_nonneg_of_ae ?_
    filter_upwards [ha] with a' ha'
    exact hF _ ha'
  have : (1 : ℝ) - 1 / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
  rw [this]
  positivity

/-- The instance `K = M = N = 2` of `var_S_quad` with one knot `t = 1` of weight `1`: positive variance. -/
theorem var_S_quad_content :
    0 < Var[sQuad (L := 1) (fun _ => 1) (fun _ => 1); slicedLaw 2 2 2] := by
  obtain ⟨K1, h⟩ := var_S_quad (L := 1) (fun _ => 1) (fun _ => 1)
  rw [(h 2 2 2 (by norm_num) (by norm_num) (by norm_num)).1]
  have hF : ∀ r : ℝ, 0 ≤ quadF (L := 1) (fun _ => 1) (fun _ => 1) 2 r := by
    intro r
    have hc : 0 ≤ quadC (L := 1) (fun _ => 1) (fun _ => 1) r := by
      unfold quadC
      simp only [Finset.univ_unique, Finset.sum_singleton]
      positivity
    have hv : 0 ≤ quadV (L := 1) (fun _ => 1) (fun _ => 1) r := by
      unfold quadV
      simp only [Finset.univ_unique, Finset.sum_singleton]
      have := one_le_cosh (1 * 1 * r)
      have : 0 ≤ cosh (1 * 1 * r) - 1 := by linarith
      positivity
    unfold quadF
    norm_num
    positivity
  have h1 : 0 < quadF (L := 1) (fun _ => 1) (fun _ => 1) 2 1 := by
    have hc := quad_content.1
    have hv := quad_content.2.1
    unfold quadF
    norm_num
    positivity
  have h2 : 0 ≤ ∫ a, ∫ a', quadF (L := 1) (fun _ => 1) (fun _ => 1) 2 (a ⬝ᵥ a')
      ∂uniformSphere 2 ∂uniformSphere 2 :=
    integral_nonneg fun a => integral_nonneg fun a' => hF _
  have : (1 : ℝ) - 1 / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
  rw [this]
  positivity

/-- The hypotheses of `argmin_expand` hold for arbitrarily large `N`: a minimizer exists for every `N ≥ 0`. -/
theorem argmin_expand_content (N0 : ℝ) :
    ∃ N s : ℝ, N0 ≤ N ∧ 1 / 2 ≤ s ∧ ∀ x, 1 / 2 ≤ x → hN N s ≤ hN N x := by
  obtain ⟨s, hs, h⟩ := argmin_exists (le_max_right N0 0)
  exact ⟨max N0 0, s, le_max_left _ _, hs, h⟩

/-- The hypothesis `2 ≤ K` of `inner_density` is needed: for `K = 1` one has `a · a' = ±1` almost surely, so the law
of `a · a'` has no density. -/
theorem inner_density_needs_two :
    ¬ ((uniformSphere 1).prod (uniformSphere 1)).map (fun p => p.1 ⬝ᵥ p.2) ≪ volume := by
  intro hac
  have hdm : Measurable fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) => p.1 ⬝ᵥ p.2 := by
    unfold dotProduct
    fun_prop
  have h0 := hac ((Set.toFinite ({1, -1} : Set ℝ)).measure_zero volume)
  rw [Measure.map_apply hdm (Set.toFinite _).measurableSet] at h0
  have h1 : ∀ᵐ p ∂(uniformSphere 1).prod (uniformSphere 1),
      p ∈ (fun p => p.1 ⬝ᵥ p.2) ⁻¹' ({1, -1} : Set ℝ) := by
    have u := uniform_unit (K := 1) one_pos
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae u, Measure.quasiMeasurePreserving_snd.ae u]
      with p ha hb
    have : (p.1 ⬝ᵥ p.2) ^ 2 = 1 := by
      simp only [dotProduct, Fin.sum_univ_one] at ha hb ⊢
      linear_combination (p.2 0 * p.2 0) * ha + hb
    exact sq_eq_one_iff.1 this
  have h2 : ∀ᵐ p ∂(uniformSphere 1).prod (uniformSphere 1),
      p ∉ (fun p => p.1 ⬝ᵥ p.2) ⁻¹' ({1, -1} : Set ℝ) := measure_eq_zero_iff_ae_notMem.1 h0
  obtain ⟨p, hp, hn⟩ := (h1.and h2).exists
  exact hn hp

end SigregVar
