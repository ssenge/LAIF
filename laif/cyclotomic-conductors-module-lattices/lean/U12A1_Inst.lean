import U12A1_Hyp
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Instances and failing cases of the named statements

Lattices with diagonal Gram matrix on `ℤ^n`: the lattice `ℤ` (`Z1`), `ℤ^5` (`Z5`) and `ℤ^2` with
`‖e₁‖ = 1`, `‖e₂‖ = 4` (`Z2d`).
-/

namespace U12A1

open CycA Module

/-- The lattice `ℤ^n` with the diagonal form `∑ w_i x_i y_i`. -/
abbrev wLat (n : ℕ) (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) : EucLat where
  Λ := Fin n → ℤ
  B := LinearMap.mk₂ ℤ (fun x y => ∑ i, (w i : ℚ) * (x i : ℚ) * (y i : ℚ))
    (by intro x x' y; simp only [Pi.add_apply, Int.cast_add, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring)
    (by intro c x y; simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, zsmul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring)
    (by intro x y y'; simp only [Pi.add_apply, Int.cast_add, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring)
    (by intro c x y; simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, zsmul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring)
  symm x y := by
    simp only [LinearMap.mk₂_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  pos x hx := by
    simp only [LinearMap.mk₂_apply]
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
      by_contra h; push_neg at h; exact hx (funext h)
    refine Finset.sum_pos' (fun i _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
    · have : (0 : ℚ) < w i := by exact_mod_cast hw i
      nlinarith [sq_nonneg (x i : ℚ)]
    · have : (0 : ℚ) < w j := by exact_mod_cast hw j
      have : (0 : ℚ) < (x j : ℚ) ^ 2 := by positivity
      nlinarith

theorem wLat_B (n w hw) (x y : Fin n → ℤ) :
    (wLat n w hw).B x y = ∑ i, (w i : ℚ) * (x i : ℚ) * (y i : ℚ) := rfl

/-- The lattice `ℤ`. -/
abbrev Z1 : EucLat := wLat 1 (fun _ => 1) (fun _ => one_pos)
/-- The lattice `ℤ^5`. -/
abbrev Z5 : EucLat := wLat 5 (fun _ => 1) (fun _ => one_pos)
/-- The lattice `ℤ^2` with the orthogonal basis `e₁, e₂` of norms `1, 4`. -/
abbrev Z2d : EucLat := wLat 2 ![1, 16] (by intro i; fin_cases i <;> simp)

/-- If all inner products are integers, every sublattice has `detSq ≥ 1`. -/
theorem one_le_detSq_of_integral (L : EucLat) (hL : ∀ x y, ∃ z : ℤ, L.B x y = z)
    (W : Submodule ℤ L.Λ) : 1 ≤ detSq L W := by
  choose z hz using hL
  set b0 := Module.finBasis ℤ W
  let Z : Matrix (Fin (Module.finrank ℤ W)) (Fin (Module.finrank ℤ W)) ℤ :=
    Matrix.of fun i j => z (b0 i : L.Λ) (b0 j : L.Λ)
  have hG : gramB L W b0 = Z.map (Int.castRingHom ℚ) := by
    ext i j
    simp [gramB, gramMat, Z, hz]
  have hli : LinearIndependent ℤ (fun i => ((b0 i : W) : L.Λ)) :=
    b0.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hne : (gramB L W b0).det ≠ 0 := (gramMat_posDef L _ hli).det_pos.ne'
  have hL' : detSq L W = |(((gramB L W b0).det : ℚ) : ℝ)| := by
    rw [detSq_eq L W b0]
    congr 1
    exact det_real_cast (gramB L W b0)
  have h1 : (Z.map (Int.castRingHom ℚ)).det = ((Z.det : ℤ) : ℚ) :=
    (RingHom.map_det (Int.castRingHom ℚ) Z).symm
  rw [hG, h1] at hne
  have hne' : Z.det ≠ 0 := by
    intro h; apply hne; simp [h]
  have h2 : (1 : ℝ) ≤ |((Z.det : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hne'
  rw [hL', hG, h1]
  simpa using h2

theorem wLat_integral (n w hw) (x y : (wLat n w hw).Λ) : ∃ z : ℤ, (wLat n w hw).B x y = z :=
  ⟨∑ i, (w i : ℤ) * x i * y i, by rw [wLat_B n w hw x y]; push_cast; rfl⟩

theorem one_le_nd_of_integral (L : EucLat) (hL : ∀ x y, ∃ z : ℤ, L.B x y = z)
    (W : Submodule ℤ L.Λ) : 1 ≤ nd L W :=
  Real.one_le_rpow (one_le_detSq_of_integral L hL W) (by positivity)

theorem detSq_wLat_top (n w hw) : detSq (wLat n w hw) ⊤ = ∏ i, (w i : ℝ) := by
  classical
  let bt : Basis (Fin n) ℤ (⊤ : Submodule ℤ (wLat n w hw).Λ) :=
    (Pi.basisFun ℤ (Fin n)).map Submodule.topEquiv.symm
  rw [detSq_eq _ ⊤ bt]
  have h : (Matrix.of fun i j => ((((wLat n w hw).B (bt i : (wLat n w hw).Λ)
      (bt j : (wLat n w hw).Λ)) : ℚ) : ℝ)) = Matrix.diagonal fun i => (w i : ℝ) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.diagonal_apply]
    have hi : (bt i : (wLat n w hw).Λ) = Pi.single i 1 := by
      simp [bt, Basis.map_apply]
    have hj : (bt j : (wLat n w hw).Λ) = Pi.single j 1 := by
      simp [bt, Basis.map_apply]
    rw [hi, hj, wLat_B]
    by_cases hij : i = j
    · subst hij
      simp [Pi.single_apply]
    · simp [hij, Pi.single_apply, Finset.sum_eq_zero, eq_comm]
  rw [h, Matrix.det_diagonal]
  exact abs_of_nonneg (Finset.prod_nonneg fun i _ => by positivity)

theorem rkL_wLat_top (n w hw) : rkL (wLat n w hw) ⊤ = n := by
  rw [rkL_top]
  show Module.finrank ℤ (Fin n → ℤ) = n
  simp

/-! ### Gaussian sums over `ℤ` -/

theorem summable_gauss (c : ℝ) (hc : 0 < c) : Summable fun n : ℤ => Real.exp (-c * (n : ℝ) ^ 2) := by
  have hr : Summable fun n : ℕ => Real.exp (-c) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (by have := Real.exp_lt_exp.mpr (show -c < 0 by linarith); simpa using this)
  have key : ∀ n : ℕ, Real.exp (-c * ((n : ℤ) : ℝ) ^ 2) ≤ Real.exp (-c) ^ n := by
    intro n
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    push_cast
    have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h
        nlinarith
    nlinarith
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · exact Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) key hr
  · refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_) hr
    have := key n
    simpa using this

/-- The Gaussian mass of a lattice with an isometric bijection onto `ℤ`. -/
theorem rho_eq_of_equiv (L : EucLat) (e : L.Λ ≃ ℤ) (he : ∀ x, ((L.B x x : ℚ) : ℝ) = ((e x : ℤ) : ℝ) ^ 2)
    (s : ℝ) (hs : 0 < s) :
    rho L s Set.univ = ENNReal.ofReal (∑' n : ℤ, Real.exp (-Real.pi * (1 / s ^ 2) * (n : ℝ) ^ 2)) := by
  unfold rho
  rw [tsum_univ (fun x : L.Λ => ENNReal.ofReal (Real.exp (-Real.pi * ((L.B x x : ℚ) : ℝ) / s ^ 2)))]
  have hfun : (fun x : L.Λ => ENNReal.ofReal (Real.exp (-Real.pi * ((L.B x x : ℚ) : ℝ) / s ^ 2))) =
      fun x => (fun n : ℤ => ENNReal.ofReal (Real.exp (-Real.pi * (1 / s ^ 2) * (n : ℝ) ^ 2))) (e x) := by
    funext x
    simp only [he]
    congr 2
    ring
  rw [hfun, e.tsum_eq (fun n : ℤ => ENNReal.ofReal (Real.exp (-Real.pi * (1 / s ^ 2) * (n : ℝ) ^ 2)))]
  have hsum := summable_gauss (Real.pi * (1 / s ^ 2)) (by positivity)
  rw [ENNReal.ofReal_tsum_of_nonneg (fun n => (Real.exp_pos _).le)]
  convert hsum using 2 with n
  ring_nf

/-! ### The dual of `ℤ` -/

theorem Z1_B (x y : Z1.Λ) : Z1.B x y = (x 0 : ℚ) * (y 0 : ℚ) := by
  rw [show Z1.B x y = (wLat 1 (fun _ => 1) (fun _ => one_pos)).B x y from rfl, wLat_B]
  simp

theorem dual_B_Z1 (f g : Z1.Λ →ₗ[ℤ] ℤ) :
    (dualLat Z1).B f g = ((f (Pi.single 0 1) : ℤ) : ℚ) * ((g (Pi.single 0 1) : ℤ) : ℚ) := by
  let b' : Basis (Fin 1) ℤ Z1.Λ := Pi.basisFun ℤ (Fin 1)
  have hG : gramMat Z1 b' = 1 := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst hi; subst hj
    simp [gramMat, b', Pi.single_apply]
  rw [dualLat_B_eq Z1 b' f g, hG, inv_one, Matrix.one_mulVec]
  simp [dotProduct, b']

/-- Coordinate of the dual of `ℤ`. -/
def eD : (Z1.Λ →ₗ[ℤ] ℤ) ≃ ℤ where
  toFun f := f (Pi.single 0 1)
  invFun n := n • (LinearMap.proj (0 : Fin 1) : (Fin 1 → ℤ) →ₗ[ℤ] ℤ)
  left_inv f := by
    refine LinearMap.ext fun x => ?_
    have hx : x = (x 0) • (Pi.single 0 1 : Z1.Λ) := by
      funext j
      have : j = 0 := Subsingleton.elim _ _
      subst this
      simp
    have h2 : f x = x 0 * f (Pi.single 0 1) := by
      conv_lhs => rw [hx]
      rw [map_zsmul]; rfl
    simp [h2, mul_comm]
  right_inv n := by simp

private def eD_dual : (dualLat Z1).Λ ≃ ℤ := eD

/-- Coordinate of `ℤ`. -/
def eZ : Z1.Λ ≃ ℤ := Equiv.funUnique (Fin 1) ℤ

theorem rho_Z1 (t : ℝ) (ht : 0 < t) :
    rho Z1 t Set.univ = ENNReal.ofReal (∑' n : ℤ, Real.exp (-Real.pi * (1 / t ^ 2) * (n : ℝ) ^ 2)) :=
  rho_eq_of_equiv Z1 eZ (fun x => by
    rw [Z1_B]; simp [eZ, sq]) t ht

theorem rho_dual_Z1 (t : ℝ) (ht : 0 < t) :
    rho (dualLat Z1) t Set.univ =
      ENNReal.ofReal (∑' n : ℤ, Real.exp (-Real.pi * (1 / t ^ 2) * (n : ℝ) ^ 2)) :=
  rho_eq_of_equiv (dualLat Z1) eD_dual (fun f => by
    have hf : (dualLat Z1).B f f = ((eD_dual f : ℤ) : ℚ) * ((eD_dual f : ℤ) : ℚ) :=
      dual_B_Z1 f f
    rw [hf, Rat.cast_mul, Rat.cast_intCast, sq]) t ht

theorem rho_Z1_poisson (s : ℝ) (hs : 0 < s) :
    rho Z1 s Set.univ = ENNReal.ofReal s * rho (dualLat Z1) (1 / s) Set.univ := by
  rw [rho_Z1 s hs, rho_dual_Z1 (1 / s) (by positivity),
    ← ENNReal.ofReal_mul hs.le]
  congr 1
  have ha : (0 : ℝ) < 1 / s ^ 2 := by positivity
  have h := Real.tsum_exp_neg_mul_int_sq ha
  rw [h]
  have h1 : ((1 : ℝ) / s ^ 2) ^ (1 / 2 : ℝ) = 1 / s := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div' _ (sq_nonneg s), Real.sqrt_one, Real.sqrt_sq hs.le]
  rw [h1]
  have h2 : ∀ n : ℤ, Real.exp (-Real.pi / (1 / s ^ 2) * (n : ℝ) ^ 2) =
      Real.exp (-Real.pi * (1 / (1 / s) ^ 2) * (n : ℝ) ^ 2) := by
    intro n; congr 2; field_simp
  simp_rw [h2]
  field_simp

theorem detSq_Z1_top : detSq Z1 ⊤ = 1 := by
  rw [detSq_wLat_top]; simp

theorem rkL_Z1_top : rkL Z1 ⊤ = 1 := rkL_wLat_top 1 _ _

theorem ofReal_inv_mul (s : ℝ) (hs : 0 < s) (x : ENNReal) :
    ENNReal.ofReal (s⁻¹) * (ENNReal.ofReal s * x) = x := by
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le), inv_mul_cancel₀ hs.ne',
    ENNReal.ofReal_one, one_mul]

theorem one_le_rho_dual_Z1 (t : ℝ) (ht : 0 < t) : 1 ≤ rho (dualLat Z1) t Set.univ := by
  rw [rho_dual_Z1 t ht]
  have hsum := summable_gauss (Real.pi * (1 / t ^ 2)) (by positivity)
  have h0 : (1 : ℝ) ≤ ∑' n : ℤ, Real.exp (-Real.pi * (1 / t ^ 2) * (n : ℝ) ^ 2) := by
    have := hsum.le_tsum 0 (fun n _ => (Real.exp_pos _).le)
    simpa using this
  calc (1 : ENNReal) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal h0

/-- Instance of `PoissonFacts` at the lattice `ℤ`, from the one-dimensional Poisson summation. -/
theorem poisson_Z1 : PoissonAt Z1 := by
  intro s hs
  have hP := rho_Z1_poisson s hs
  rw [rkL_Z1_top, detSq_Z1_top]
  simp only [pow_one, Real.sqrt_one, div_one]
  refine ⟨hP, ?_, fun s' hss' => ⟨rho_mono_s Z1 _ hs hss', ?_⟩⟩
  · rw [hP]
    calc ENNReal.ofReal s = ENNReal.ofReal s * 1 := (mul_one _).symm
      _ ≤ _ := by gcongr; exact one_le_rho_dual_Z1 _ (by positivity)
  · have hs' : 0 < s' := hs.trans_le hss'
    rw [rho_Z1_poisson s' hs', rho_Z1_poisson s hs, ofReal_inv_mul s' hs', ofReal_inv_mul s hs]
    exact rho_mono_s (dualLat Z1) _ (by positivity) (one_div_le_one_div_of_le hs hss')

/-- The Gaussian sum over `ℤ` is at most `1 + 2 r / (1 - r)` with `r = exp (-c)`. -/
theorem gauss_sum_le_geo (c : ℝ) (hc0 : 0 < c) :
    ∑' n : ℤ, Real.exp (-c * (n : ℝ) ^ 2) ≤
      1 + 2 * (Real.exp (-c) * (1 - Real.exp (-c))⁻¹) := by
  set r := Real.exp (-c) with hrdef
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    have := Real.exp_lt_exp.mpr (show -c < 0 by linarith)
    rw [Real.exp_zero] at this; exact this
  have hgeo : Summable fun n : ℕ => r ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr0.le hr1)
  have hgeo_sum : ∑' n : ℕ, r ^ (n + 1) = r * (1 - r)⁻¹ := by
    rw [show (fun n : ℕ => r ^ (n + 1)) = fun n => r * r ^ n from by funext n; ring]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1]
  have key : ∀ m : ℕ, Real.exp (-c * ((m + 1 : ℕ) : ℝ) ^ 2) ≤ r ^ (m + 1) := by
    intro m
    rw [hrdef, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    push_cast
    have hm : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    nlinarith [mul_nonneg hc0.le (show 0 ≤ ((m : ℝ) + 1) ^ 2 - ((m : ℝ) + 1) by nlinarith)]
  have keyneg : ∀ m : ℕ, Real.exp (-c * ((-((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) ^ 2) ≤ r ^ (m + 1) := by
    intro m
    have := key m
    push_cast at this ⊢
    calc Real.exp (-c * (-((m : ℝ) + 1)) ^ 2) = Real.exp (-c * ((m : ℝ) + 1) ^ 2) := by congr 2; ring
      _ ≤ _ := this
  have hp : Summable fun n : ℕ => Real.exp (-c * (((n + 1 : ℕ) : ℤ) : ℝ) ^ 2) :=
    Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => by simpa using key n) hgeo
  have hn : Summable fun n : ℕ => Real.exp (-c * ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) ^ 2) :=
    Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => keyneg n) hgeo
  have h := tsum_of_add_one_of_neg_add_one (f := fun n : ℤ => Real.exp (-c * (n : ℝ) ^ 2))
    (by simpa using hp) (by simpa using hn)
  rw [h]
  have e1 : ∑' n : ℕ, Real.exp (-c * (((n : ℤ) + 1 : ℤ) : ℝ) ^ 2) ≤ r * (1 - r)⁻¹ := by
    rw [← hgeo_sum]
    refine Summable.tsum_le_tsum (fun n => ?_) (by simpa using hp) hgeo
    simpa using key n
  have e2 : ∑' n : ℕ, Real.exp (-c * ((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 2) ≤ r * (1 - r)⁻¹ := by
    rw [← hgeo_sum]
    refine Summable.tsum_le_tsum (fun n => ?_) (by simpa using hn) hgeo
    simpa using keyneg n
  simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Real.exp_zero]
  linarith

/-- The Gaussian sum over `ℤ` with exponent at least `8`. -/
theorem gauss_sum_le (c : ℝ) (hc : 8 ≤ c) :
    ∑' n : ℤ, Real.exp (-c * (n : ℝ) ^ 2) ≤ 3 / 2 := by
  have hc0 : 0 < c := by linarith
  refine (gauss_sum_le_geo c hc0).trans ?_
  have hr : Real.exp (-c) ≤ 1 / 8 := by
    have h1 : (9 : ℝ) ≤ Real.exp c := by
      have := Real.add_one_le_exp c; linarith
    rw [Real.exp_neg]
    have : (0 : ℝ) < Real.exp c := Real.exp_pos _
    rw [inv_eq_one_div, div_le_div_iff₀ this (by norm_num)]
    linarith
  have hr0 : 0 < Real.exp (-c) := Real.exp_pos _
  have h1r : 0 < 1 - Real.exp (-c) := by linarith
  have : Real.exp (-c) * (1 - Real.exp (-c))⁻¹ ≤ 1 / 7 := by
    rw [← div_eq_mul_inv, div_le_iff₀ h1r]
    nlinarith
  linarith

theorem rho_Z1_small (s : ℝ) (hs : 0 < s) (hs20 : s ≤ 1 / 20) :
    rho Z1 s Set.univ ≤ ENNReal.ofReal 1.0001 := by
  rw [rho_Z1 s hs]
  refine ENNReal.ofReal_le_ofReal ?_
  have h400 : (400 : ℝ) ≤ 1 / s ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  set c := Real.pi * (1 / s ^ 2) with hc
  have hc1200 : (1200 : ℝ) ≤ c := by
    have := Real.pi_gt_three
    rw [hc]; nlinarith
  have hc0 : 0 < c := by linarith
  have := gauss_sum_le_geo c hc0
  have e : (fun n : ℤ => Real.exp (-Real.pi * (1 / s ^ 2) * (n : ℝ) ^ 2)) =
      fun n : ℤ => Real.exp (-c * (n : ℝ) ^ 2) := by
    funext n; rw [hc]; congr 1; ring
  rw [e]
  refine this.trans ?_
  have hq := Real.quadratic_le_exp_of_nonneg hc0.le
  have hexp : (40000 : ℝ) ≤ Real.exp c := by nlinarith
  have hr : Real.exp (-c) ≤ 1 / 40000 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hr0 : 0 < Real.exp (-c) := Real.exp_pos _
  have h1r : (1 / 2 : ℝ) ≤ 1 - Real.exp (-c) := by linarith
  have : Real.exp (-c) * (1 - Real.exp (-c))⁻¹ ≤ 2 * Real.exp (-c) := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    nlinarith
  norm_num
  linarith

theorem ndmin_Z1_le : ndmin Z1 ≤ 1 := by
  have h := ndmin_le_nd_top Z1
  unfold nd at h
  rw [detSq_Z1_top, rkL_Z1_top] at h
  simpa using h

/-- Instance of `ReverseMinkowski` at the lattice `ℤ`. -/
theorem revMinkowski_Z1 : ReverseMinkowskiAt Z1 := by
  intro _ lam hlam hle
  have hl1 : lam ≤ 1 := hle.trans ndmin_Z1_le
  rw [rkL_Z1_top]
  have hs : 0 < lam / (10 * (Real.log ((1 : ℕ) : ℝ) + 2)) := by simp; positivity
  have hs20 : lam / (10 * (Real.log ((1 : ℕ) : ℝ) + 2)) ≤ 1 / 20 := by
    simp; linarith
  refine (rho_Z1_small _ hs hs20).trans (ENNReal.ofReal_le_ofReal (by norm_num))

/-! ### The failing case of the reverse Minkowski bound -/

theorem exp_pi_lt : Real.exp Real.pi < 23.4 := by
  have h3 : Real.exp 3 < 20.0855370 := by
    have h1 := Real.exp_one_lt_d9
    have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc Real.exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 := by gcongr
      _ < 20.0855370 := by norm_num
  have h2 : Real.exp 0.1416 < 1.165 := by
    have := Real.exp_bound_div_one_sub_of_interval' (x := 0.1416) (by norm_num) (by norm_num)
    refine this.trans_le ?_
    norm_num
  calc Real.exp Real.pi ≤ Real.exp 3.1416 := Real.exp_le_exp.mpr Real.pi_lt_d4.le
    _ = Real.exp 3 * Real.exp 0.1416 := by rw [← Real.exp_add]; norm_num
    _ < 20.0855370 * 1.165 := by gcongr
    _ < 23.4 := by norm_num

theorem Z5_rho_one_gt : ENNReal.ofReal (3 / 2) < rho Z5 1 Set.univ := by
  classical
  unfold rho
  rw [tsum_univ (fun x : Z5.Λ => ENNReal.ofReal (Real.exp (-Real.pi * ((Z5.B x x : ℚ) : ℝ) / 1 ^ 2)))]
  let φ : (Fin 5 → Fin 3) → Z5.Λ := fun c i => ((c i : ℕ) : ℤ) - 1
  have hφ : Function.Injective φ := by
    intro c c' h
    funext i
    have := congrFun h i
    simp only [φ] at this
    apply Fin.ext
    have : ((c i : ℕ) : ℤ) = ((c' i : ℕ) : ℤ) := by linarith
    exact_mod_cast this
  refine lt_of_lt_of_le ?_ (ENNReal.sum_le_tsum (Finset.univ.image φ))
  rw [Finset.sum_image (fun a _ b _ h => hφ h)]
  have hB : ∀ c : Fin 5 → Fin 3, ((Z5.B (φ c) (φ c) : ℚ) : ℝ) = ∑ i, ((((c i : ℕ) : ℤ) - 1 : ℤ) : ℝ) ^ 2 := by
    intro c
    rw [show Z5.B (φ c) (φ c) = (wLat 5 (fun _ => 1) (fun _ => one_pos)).B (φ c) (φ c) from rfl, wLat_B]
    push_cast
    simp [φ, sq]
  have hterm : ∀ c : Fin 5 → Fin 3,
      ENNReal.ofReal (Real.exp (-Real.pi * ((Z5.B (φ c) (φ c) : ℚ) : ℝ) / 1 ^ 2)) =
      ENNReal.ofReal (∏ i, Real.exp (-Real.pi * ((((c i : ℕ) : ℤ) - 1 : ℤ) : ℝ) ^ 2)) := by
    intro c
    rw [hB, ← Real.exp_sum]
    congr 2
    simp [Finset.mul_sum]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le)]
  have hprod : ∑ c : Fin 5 → Fin 3, ∏ i, Real.exp (-Real.pi * ((((c i : ℕ) : ℤ) - 1 : ℤ) : ℝ) ^ 2)
      = (1 + 2 * Real.exp (-Real.pi)) ^ 5 := by
    have := Finset.prod_univ_sum (fun _ : Fin 5 => (Finset.univ : Finset (Fin 3)))
      (fun _ k => Real.exp (-Real.pi * ((((k : ℕ) : ℤ) - 1 : ℤ) : ℝ) ^ 2))
    rw [Fintype.piFinset_univ] at this
    rw [← this]
    simp [Fin.sum_univ_three, Finset.prod_const]
    ring_nf
  rw [hprod]
  refine ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨?_, by positivity⟩
  have hexp : (1 : ℝ) / 23.4 < Real.exp (-Real.pi) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (Real.exp_pos _) exp_pi_lt
  have h1 : (1 + 2 * (1 / 23.4 : ℝ)) ^ 5 < (1 + 2 * Real.exp (-Real.pi)) ^ 5 := by
    gcongr
  refine lt_trans ?_ h1
  norm_num

theorem one_le_ndmin_Z5 : 1 ≤ ndmin Z5 := by
  haveI : Nonempty {W : Submodule ℤ Z5.Λ // W ≠ ⊥} := ⟨⟨⊤, by
    intro h
    have : (Pi.single 0 1 : Z5.Λ) ∈ (⊥ : Submodule ℤ Z5.Λ) := h ▸ Submodule.mem_top
    have := (Submodule.mem_bot ℤ).mp this
    have := congrFun this 0
    simp at this⟩⟩
  exact le_ciInf fun W => one_le_nd_of_integral Z5 (wLat_integral 5 _ _) W.1

/-- Failing case of the reverse Minkowski bound without the division of the width by `t`:
the lattice `ℤ^5` has `ndmin ≥ 1`, but its Gaussian mass of width `1` exceeds `3/2`. -/
theorem revMinkowski_t_needed :
    1 ≤ ndmin Z5 ∧ ENNReal.ofReal (3 / 2) < rho Z5 1 Set.univ :=
  ⟨one_le_ndmin_Z5, Z5_rho_one_gt⟩

/-! ### Rank one sublattices and the lattice `ℤ^2` with norms `1` and `4` -/

/-- A basis of the sublattice spanned by one nonzero vector. -/
noncomputable def spanBasis (L : EucLat) (v : L.Λ) (hv : v ≠ 0) :
    Basis (Fin 1) ℤ (Submodule.span ℤ {v}) :=
  (Basis.singleton (Fin 1) ℤ).map (LinearEquiv.toSpanNonzeroSingleton ℤ L.Λ v hv)

theorem spanBasis_apply (L : EucLat) (v : L.Λ) (hv : v ≠ 0) (i : Fin 1) :
    ((spanBasis L v hv i : Submodule.span ℤ {v}) : L.Λ) = v := by
  simp [spanBasis, Basis.map_apply]

theorem rkL_span_single (L : EucLat) (v : L.Λ) (hv : v ≠ 0) : rkL L (Submodule.span ℤ {v}) = 1 := by
  unfold rkL
  rw [Module.finrank_eq_card_basis (spanBasis L v hv)]
  simp

theorem detSq_span_single (L : EucLat) (v : L.Λ) (hv : v ≠ 0) :
    detSq L (Submodule.span ℤ {v}) = ((L.B v v : ℚ) : ℝ) := by
  classical
  rw [detSq_eq L _ (spanBasis L v hv)]
  have hpos : (0 : ℝ) ≤ ((L.B v v : ℚ) : ℝ) := by exact_mod_cast (L.pos v hv).le
  simp only [spanBasis_apply, Matrix.det_unique, Matrix.of_apply]
  exact abs_of_nonneg hpos

theorem Z2d_B (x y : Z2d.Λ) : Z2d.B x y = (x 0 : ℚ) * (y 0 : ℚ) + 16 * (x 1 : ℚ) * (y 1 : ℚ) := by
  rw [show Z2d.B x y = (wLat 2 ![1, 16] (by intro i; fin_cases i <;> simp)).B x y from rfl, wLat_B]
  simp [Fin.sum_univ_two]

theorem Z2d_integral (x y : Z2d.Λ) : ∃ z : ℤ, Z2d.B x y = z := wLat_integral 2 _ _ x y

theorem detSq_Z2d_top : detSq Z2d ⊤ = 16 := by
  rw [detSq_wLat_top]; simp [Fin.prod_univ_two]

theorem rkL_Z2d_top : rkL Z2d ⊤ = 2 := rkL_wLat_top 2 _ _

/-- The vector `e₁`. -/
def e1 : Z2d.Λ := Pi.single 0 1
/-- The vector `e₂`. -/
def e2 : Z2d.Λ := Pi.single 1 1

theorem e1_ne : e1 ≠ 0 := by
  intro h
  have h' : (Pi.single 0 1 : Fin 2 → ℤ) = 0 := h
  have := congrFun h' 0
  simp at this
theorem e2_ne : e2 ≠ 0 := by
  intro h
  have h' : (Pi.single 1 1 : Fin 2 → ℤ) = 0 := h
  have := congrFun h' 1
  simp at this

/-- The sublattice `ℤ e₁`. -/
abbrev L1 : Submodule ℤ Z2d.Λ := Submodule.span ℤ {e1}

theorem mem_L1 (x : Z2d.Λ) : x ∈ L1 ↔ x 1 = 0 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; simp [e1]
  · intro h
    refine ⟨x 0, ?_⟩
    funext j
    fin_cases j
    · simp [e1]
    · simp [e1, h]

theorem detSq_L1 : detSq Z2d L1 = 1 := by
  rw [detSq_span_single Z2d e1 e1_ne, Z2d_B]; simp [e1]

theorem rkL_L1 : rkL Z2d L1 = 1 := rkL_span_single Z2d e1 e1_ne

theorem nd_L1 : nd Z2d L1 = 1 := by
  unfold nd; rw [detSq_L1]; simp

theorem L1_lt_top : L1 < ⊤ := by
  refine lt_of_le_of_ne le_top fun h => ?_
  have : (e2 : Z2d.Λ) ∈ L1 := h ▸ Submodule.mem_top
  have := (mem_L1 e2).mp this
  simp [e2] at this

theorem bot_lt_L1 : (⊥ : Submodule ℤ Z2d.Λ) < L1 := by
  refine lt_of_le_of_ne bot_le fun h => ?_
  have : e1 ∈ (⊥ : Submodule ℤ Z2d.Λ) := h ▸ Submodule.mem_span_singleton_self e1
  exact e1_ne ((Submodule.mem_bot ℤ).mp this)

/-- A sublattice strictly above `ℤ e₁` has rank `2`. -/
theorem rkL_of_gt_L1 (U : Submodule ℤ Z2d.Λ) (h : L1 < U) : rkL Z2d U = 2 := by
  obtain ⟨y, hyU, hyL⟩ : ∃ y ∈ U, y ∉ L1 := by
    by_contra hc
    have : U ≤ L1 := fun x hx => by_contra (fun hx' => hc ⟨x, hx, hx'⟩)
    exact absurd this (not_le_of_gt h)
  have hy1 : y 1 ≠ 0 := fun h0 => hyL ((mem_L1 y).mpr h0)
  have hli : LinearIndependent ℤ ![e1, y] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have hab' : a • e1 + b • y = (0 : Fin 2 → ℤ) := hab
    have h1 : b * y 1 = 0 := by simpa [e1] using congrFun hab' 1
    have hb : b = 0 := (mul_eq_zero.mp h1).resolve_right hy1
    subst hb
    have h0 : a = 0 := by simpa [e1] using congrFun hab' 0
    exact ⟨h0, rfl⟩
  have h2 : Module.finrank ℤ (Submodule.span ℤ (Set.range ![e1, y])) = 2 := by
    rw [finrank_span_eq_card hli]; simp
  have hle : Submodule.span ℤ (Set.range ![e1, y]) ≤ U := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact h.le (Submodule.mem_span_singleton_self e1)
    · exact hyU
  have h3 : 2 ≤ Module.finrank ℤ U := calc
    2 = Module.finrank ℤ (Submodule.span ℤ (Set.range ![e1, y])) := h2.symm
    _ ≤ Module.finrank ℤ U := Submodule.finrank_mono hle
  have h4 : Module.finrank ℤ U ≤ 2 := by
    have := Submodule.finrank_le U
    have h5 : Module.finrank ℤ Z2d.Λ = 2 := by
      show Module.finrank ℤ (Fin 2 → ℤ) = 2
      simp
    omega
  unfold rkL; omega

theorem detSq_ge_of_gt_L1 (U : Submodule ℤ Z2d.Λ) (h : L1 < U) : 16 ≤ detSq Z2d U := by
  have := detSq_le_of_le Z2d (le_top : U ≤ ⊤) (by rw [rkL_of_gt_L1 U h, rkL_Z2d_top])
  rwa [detSq_Z2d_top] at this

/-- The chain `0 < ℤ e₁ < ℤ^2` of `Z2d`. -/
noncomputable def C0 : Chain Z2d :=
  ⟨2, fun i => if i = 0 then ⊥ else if i = 1 then L1 else ⊤⟩

theorem C0_X0 : C0.X 0 = ⊥ := by simp [C0]
theorem C0_X1 : C0.X 1 = L1 := by simp [C0]
theorem C0_X2 : C0.X 2 = ⊤ := by simp [C0]
theorem C0_s : C0.s = 2 := rfl

theorem isPrim_bot_Z2d : IsPrim (⊥ : Submodule ℤ Z2d.Λ) := by
  rintro x ⟨n, hn, hx⟩
  have hx' : n • x = (0 : Fin 2 → ℤ) := (Submodule.mem_bot ℤ).mp hx
  rw [Submodule.mem_bot]
  funext j
  have := congrFun hx' j
  simp only [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero] at this
  exact (this.resolve_left hn.ne' : x j = 0)

theorem isPrim_L1 : IsPrim L1 := by
  rintro x ⟨n, hn, hx⟩
  rw [mem_L1] at hx ⊢
  have h2 : (n : ℤ) * x 1 = 0 := by simpa [nsmul_eq_mul] using hx
  exact (mul_eq_zero.mp h2).resolve_left (by exact_mod_cast hn.ne')

theorem isPrim_top {L : EucLat} : IsPrim (⊤ : Submodule ℤ L.Λ) := fun _ _ => Submodule.mem_top

theorem ndQ_bot_L1 : ndQ Z2d ⊥ L1 = 1 := by rw [ndQ_bot, nd_L1]

theorem ndQ_L1_top_gt : 1 < ndQ Z2d L1 ⊤ := by
  unfold ndQ
  rw [rkL_Z2d_top, rkL_L1, detSq_Z2d_top, detSq_L1]
  refine Real.one_lt_rpow (by norm_num) (by norm_num)

theorem ndQ_L1_top_le (U : Submodule ℤ Z2d.Λ) (h : L1 < U) : ndQ Z2d L1 ⊤ ≤ ndQ Z2d L1 U := by
  unfold ndQ
  rw [rkL_of_gt_L1 U h, rkL_Z2d_top, rkL_L1, detSq_Z2d_top, detSq_L1]
  refine Real.rpow_le_rpow (by norm_num) ?_ (by norm_num)
  have := detSq_ge_of_gt_L1 U h
  linarith

theorem isCanonChain_C0 : IsCanonChain Z2d C0 := by
  refine ⟨C0_X0, C0_X2, ?_, ?_⟩
  · intro i hi
    have hi2 : i = 0 ∨ i = 1 := by
      have : i < 2 := hi
      omega
    rcases hi2 with rfl | rfl
    · refine ⟨?_, ?_, ?_⟩
      · rw [C0_X0]; exact (show C0.X (0 + 1) = L1 from C0_X1) ▸ bot_lt_L1
      · rw [C0_X0]; exact isPrim_bot_Z2d
      · rw [C0_X0, show C0.X (0 + 1) = L1 from C0_X1]
        intro U _ _
        rw [ndQ_bot, ndQ_bot, nd_L1]
        exact one_le_nd_of_integral Z2d Z2d_integral U
    · refine ⟨?_, ?_, ?_⟩
      · rw [C0_X1, show C0.X (1 + 1) = ⊤ from C0_X2]; exact L1_lt_top
      · rw [C0_X1]; exact isPrim_L1
      · rw [C0_X1, show C0.X (1 + 1) = ⊤ from C0_X2]
        intro U hU _
        exact ndQ_L1_top_le U hU
  · intro i hi
    have : i = 0 := by
      have : i + 2 ≤ 2 := hi
      omega
    subst this
    show ndQ Z2d (C0.X 0) (C0.X 1) < ndQ Z2d (C0.X 1) (C0.X 2)
    rw [C0_X0, C0_X1, C0_X2, ndQ_bot_L1]
    exact ndQ_L1_top_gt

theorem ndmin_Z2d : ndmin Z2d = 1 := by
  refine le_antisymm ?_ ?_
  · have := ndmin_le_nd_of Z2d L1 (by
      intro h; exact bot_lt_L1.ne h.symm)
    rwa [nd_L1] at this
  · haveI : Nonempty {W : Submodule ℤ Z2d.Λ // W ≠ ⊥} := ⟨⟨L1, fun h => bot_lt_L1.ne h.symm⟩⟩
    exact le_ciInf fun W => one_le_nd_of_integral Z2d Z2d_integral W.1

/-- Instance of the canonical filtration statement at `ℤ^2` with the norms `1` and `4`:
the chain `0 < ℤ e₁ < ℤ^2` is canonical and `ndmin` is the normalized determinant of its first
quotient. -/
theorem canon_Z2diag :
    ∃ C : Chain Z2d, IsCanonChain Z2d C ∧ C.s = 2 ∧ C.X 1 = L1 ∧ ndmin Z2d = ndQ Z2d ⊥ (C.X 1) :=
  ⟨C0, isCanonChain_C0, rfl, C0_X1, by rw [C0_X1, ndQ_bot_L1, ndmin_Z2d]⟩

/-- Failing case: the chain `0 < ℤ^2` is not canonical for `Z2d`, since `ℤ^2` is not semistable. -/
theorem chain_not_canonical : ¬ IsCanonChain Z2d ⟨1, fun i => if i = 0 then ⊥ else ⊤⟩ := by
  rintro ⟨_, _, h3, _⟩
  have h := (h3 0 (by norm_num)).2.2 L1 (by
    show (⊥ : Submodule ℤ Z2d.Λ) < L1
    exact bot_lt_L1) le_top
  have h' : ndQ Z2d ⊥ ⊤ ≤ ndQ Z2d ⊥ L1 := h
  rw [ndQ_bot, ndQ_bot, nd_L1] at h'
  have hgt : 1 < nd Z2d ⊤ := by
    unfold nd
    rw [detSq_Z2d_top, rkL_Z2d_top]
    exact Real.one_lt_rpow (by norm_num) (by norm_num)
  linarith

/-! ### The sublattice `X^{≤ 3/2}` of `Z2d` -/

theorem Z2d_B_self (x : Z2d.Λ) :
    ((Z2d.B x x : ℚ) : ℝ) = (x 0 : ℝ) ^ 2 + 16 * (x 1 : ℝ) ^ 2 := by
  rw [Z2d_B]; push_cast; ring

theorem ndQ_L1_top_val : ndQ Z2d L1 ⊤ = 4 := by
  unfold ndQ
  rw [rkL_Z2d_top, rkL_L1, detSq_Z2d_top, detSq_L1]
  norm_num

theorem xleIdx_C0_ge (lam : ℝ) (h1 : 1 ≤ lam) : 1 ≤ XleIdx Z2d C0 lam ∧ XleIdx Z2d C0 lam ≤ 2 := by
  refine ⟨le_XleIdx Z2d C0 lam (by rw [C0_s]; decide) (Or.inr ?_), XleIdx_le Z2d C0 lam⟩
  show ndQ Z2d (C0.X 0) (C0.X 1) ≤ lam
  rw [C0_X0, C0_X1, ndQ_bot_L1]; exact h1

theorem xleIdx_C0 (lam : ℝ) (h1 : 1 ≤ lam) (h4 : lam < 4) : XleIdx Z2d C0 lam = 1 := by
  obtain ⟨hge, hle⟩ := xleIdx_C0_ge lam h1
  have hne : XleIdx Z2d C0 lam ≠ 2 := by
    intro h2
    rcases XleIdx_spec Z2d C0 lam with h0 | hspec
    · omega
    · rw [h2] at hspec
      have h' : ndQ Z2d (C0.X 1) (C0.X 2) ≤ lam := hspec
      rw [C0_X1, C0_X2, ndQ_L1_top_val] at h'
      linarith
  omega

theorem Xle_C0 (lam : ℝ) (h1 : 1 ≤ lam) (h4 : lam < 4) : Xle Z2d C0 lam = L1 := by
  unfold Xle; rw [xleIdx_C0 lam h1 h4, C0_X1]

theorem L1_le_Xle (lam : ℝ) (h1 : 1 ≤ lam) : L1 ≤ Xle Z2d C0 lam := by
  unfold Xle
  obtain ⟨h2, h3⟩ := xleIdx_C0_ge lam h1
  have : XleIdx Z2d C0 lam = 1 ∨ XleIdx Z2d C0 lam = 2 := by omega
  rcases this with h | h <;> rw [h]
  · rw [C0_X1]
  · rw [C0_X2]; exact le_top

theorem iso_L1_le (g : Z2d.Λ ≃ₗ[ℤ] Z2d.Λ) (hg : ∀ x y, Z2d.B (g x) (g y) = Z2d.B x y) :
    L1.map (g : Z2d.Λ →ₗ[ℤ] Z2d.Λ) ≤ L1 := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hz
  rw [mem_L1]
  have hv : ((Z2d.B (g e1) (g e1) : ℚ) : ℝ) = 1 := by
    rw [hg, Z2d_B_self]; simp [e1]
  rw [Z2d_B_self] at hv
  have hv1 : (g e1) 1 = 0 := by
    by_contra hne
    have h1 : (1 : ℤ) ≤ (g e1 1) ^ 2 := by
      have := Int.one_le_abs hne
      nlinarith [sq_abs ((g e1) 1)]
    have h2 : (1 : ℝ) ≤ ((g e1 1 : ℤ) : ℝ) ^ 2 := by exact_mod_cast h1
    nlinarith [sq_nonneg ((g e1 0 : ℤ) : ℝ)]
  have hmap : (g : Z2d.Λ →ₗ[ℤ] Z2d.Λ) (k • e1) = k • g e1 := map_zsmul _ _ _
  show ((g : Z2d.Λ →ₗ[ℤ] Z2d.Λ) (k • e1)) 1 = 0
  rw [hmap]
  show k * (g e1 1) = 0
  rw [hv1, mul_zero]

theorem iso_L1 (g : Z2d.Λ ≃ₗ[ℤ] Z2d.Λ) (hg : ∀ x y, Z2d.B (g x) (g y) = Z2d.B x y) :
    L1.map (g : Z2d.Λ →ₗ[ℤ] Z2d.Λ) = L1 := by
  refine le_antisymm (iso_L1_le g hg) ?_
  have hg' : ∀ x y, Z2d.B (g.symm x) (g.symm y) = Z2d.B x y := by
    intro x y
    have := hg (g.symm x) (g.symm y)
    simpa using this.symm
  intro x hx
  refine ⟨g.symm x, ?_, by simp⟩
  exact iso_L1_le g.symm hg' ⟨x, hx, rfl⟩

theorem detSq_ge_16_of_not_le (Y : Submodule ℤ Z2d.Λ) (hY : Y ≠ ⊥) (hnle : ¬ Y ≤ L1) :
    16 ≤ detSq Z2d Y ∧ rkL Z2d Y ≤ 2 := by
  obtain ⟨y, hyY, hyL⟩ : ∃ y ∈ Y, y ∉ L1 := by
    by_contra hc
    exact hnle (fun x hx => by_contra (fun hx' => hc ⟨x, hx, hx'⟩))
  have hy1 : y 1 ≠ 0 := fun h0 => hyL ((mem_L1 y).mpr h0)
  have hrk2 : rkL Z2d Y ≤ 2 := by
    have := Submodule.finrank_le Y
    have h5 : Module.finrank ℤ Z2d.Λ = 2 := by
      show Module.finrank ℤ (Fin 2 → ℤ) = 2
      simp
    unfold rkL; omega
  have hrk1 : 1 ≤ rkL Z2d Y := by
    refine Nat.one_le_iff_ne_zero.mpr fun h => hY ?_
    exact Submodule.finrank_eq_zero.mp h
  refine ⟨?_, hrk2⟩
  have hcases : rkL Z2d Y = 1 ∨ rkL Z2d Y = 2 := by omega
  rcases hcases with h | h
  · -- rank one
    classical
    have hb : Module.finrank ℤ Y = 1 := h
    let b := Module.finBasisOfFinrankEq ℤ Y hb
    rw [detSq_eq Z2d Y b]
    simp only [Matrix.det_unique, Matrix.of_apply, Fin.default_eq_zero]
    obtain ⟨c, hc⟩ : ∃ c : ℤ, y = c • (b 0 : Z2d.Λ) := by
      have := b.sum_repr ⟨y, hyY⟩
      refine ⟨b.repr ⟨y, hyY⟩ 0, ?_⟩
      have h2 := congrArg (fun z : Y => (z : Z2d.Λ)) this
      simpa [Fin.sum_univ_one] using h2.symm
    have hb1 : (b 0 : Z2d.Λ) 1 ≠ 0 := by
      intro h0
      apply hy1
      rw [hc]; simp [h0]
    have h1 : (1 : ℤ) ≤ ((b 0 : Z2d.Λ) 1) ^ 2 := by
      have := Int.one_le_abs hb1
      nlinarith [sq_abs ((b 0 : Z2d.Λ) 1)]
    have h2 : (1 : ℝ) ≤ (((b 0 : Z2d.Λ) 1 : ℤ) : ℝ) ^ 2 := by exact_mod_cast h1
    have hB : (16 : ℝ) ≤ ((Z2d.B (b 0 : Z2d.Λ) (b 0 : Z2d.Λ) : ℚ) : ℝ) := by
      rw [Z2d_B_self]
      nlinarith [sq_nonneg ((((b 0 : Z2d.Λ) 0 : ℤ) : ℝ))]
    rw [abs_of_nonneg (by linarith)]
    exact hB
  · have := detSq_le_of_le Z2d (le_top : Y ≤ ⊤) (by rw [h, rkL_Z2d_top])
    rwa [detSq_Z2d_top] at this

theorem two_le_nd_of_not_le (Y : Submodule ℤ Z2d.Λ) (hY : Y ≠ ⊥) (hnle : ¬ Y ≤ L1) : 2 ≤ nd Z2d Y := by
  obtain ⟨h16, hrk⟩ := detSq_ge_16_of_not_le Y hY hnle
  have hrk1 : 1 ≤ rkL Z2d Y := by
    refine Nat.one_le_iff_ne_zero.mpr fun h => hY ?_
    exact Submodule.finrank_eq_zero.mp h
  have e : (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hexp : (1 / 4 : ℝ) ≤ 1 / (2 * (rkL Z2d Y : ℝ)) := by
    have : (rkL Z2d Y : ℝ) ≤ 2 := by exact_mod_cast hrk
    have h0 : (0 : ℝ) < rkL Z2d Y := by exact_mod_cast hrk1
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  calc (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := e
    _ ≤ (16 : ℝ) ^ (1 / (2 * (rkL Z2d Y : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ ≤ detSq Z2d Y ^ (1 / (2 * (rkL Z2d Y : ℝ))) :=
        Real.rpow_le_rpow (by norm_num) h16 (by positivity)

/-- Instance of the properties of `X^{≤ lam}` at `Z2d`, `lam = 3/2`. -/
theorem cor112_Z2diag : Cor112At Z2d C0 (3 / 2) := by
  have hF : Xle Z2d C0 (3 / 2) = L1 := Xle_C0 _ (by norm_num) (by norm_num)
  rw [Cor112At, hF]
  refine ⟨isPrim_L1, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [mem_L1]
    rw [Z2d_B_self] at hx
    by_contra hne
    have h1 : (1 : ℤ) ≤ (x 1) ^ 2 := by
      have := Int.one_le_abs hne
      nlinarith [sq_abs (x 1)]
    have h2 : (1 : ℝ) ≤ ((x 1 : ℤ) : ℝ) ^ 2 := by exact_mod_cast h1
    nlinarith [sq_nonneg ((x 0 : ℤ) : ℝ)]
  · intro Y hY _ hnd
    by_contra hnle
    have := two_le_nd_of_not_le Y hY hnle
    linarith
  · rw [detSq_L1, rkL_L1]; norm_num
  · intro lam' hlam'
    exact L1_le_Xle lam' (by linarith)
  · intro g hg
    exact iso_L1 g hg

/-! ### Instance of `Lemma105` -/

/-- The orthogonal projection `ℤ^2 → ℤ` onto the first coordinate. -/
def projZ : Z2d.Λ →ₗ[ℤ] Z1.Λ := LinearMap.pi (fun _ : Fin 1 => LinearMap.proj (0 : Fin 2))

theorem projZ_apply (x : Z2d.Λ) (j : Fin 1) : projZ x j = x 0 := rfl

theorem ker_projZ : LinearMap.ker projZ = Submodule.span ℤ {e2} := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro h
    have h0 : x 0 = 0 := congrFun h 0
    refine ⟨x 1, ?_⟩
    funext j
    fin_cases j
    · show x 1 * (Pi.single 1 1 : Fin 2 → ℤ) 0 = x 0
      rw [h0]; simp
    · show x 1 * (Pi.single 1 1 : Fin 2 → ℤ) 1 = x 1
      simp
  · rintro ⟨a, rfl⟩
    funext j
    show a * (Pi.single 1 1 : Fin 2 → ℤ) 0 = 0
    simp

theorem range_projZ : LinearMap.range projZ = ⊤ := by
  refine top_unique fun y _ => ?_
  refine ⟨(y 0) • e1, ?_⟩
  funext j
  have : j = 0 := Subsingleton.elim _ _
  subst this
  show y 0 * (Pi.single 0 1 : Fin 2 → ℤ) 0 = y 0
  simp

/-- Instance of `Lemma105` (images): the projection `ℤ^2 → ℤ` of norm at most `1`. -/
theorem lemma105_instance :
    ∃ f : Z2d.Λ →ₗ[ℤ] Z1.Λ, (∀ x, Z1.B (f x) (f x) ≤ Z2d.B x x) ∧
      detSq Z1 (LinearMap.range f) ≤ detSq Z2d ⊤ / detSq Z2d (LinearMap.ker f) ∧
      detSq Z1 (LinearMap.range f) = detSq Z2d ⊤ / detSq Z2d (LinearMap.ker f) ∧
      IsPrim (LinearMap.ker f) := by
  refine ⟨projZ, ?_, ?_⟩
  · intro x
    rw [Z1_B, Z2d_B]
    have : ((projZ x 0 : ℤ) : ℚ) = (x 0 : ℚ) := rfl
    rw [this]
    nlinarith [sq_nonneg (x 1 : ℚ)]
  · have hr : detSq Z1 (LinearMap.range projZ) = 1 := by rw [range_projZ]; exact detSq_Z1_top
    have hk : detSq Z2d (LinearMap.ker projZ) = 16 := by
      rw [ker_projZ, detSq_span_single Z2d e2 e2_ne, Z2d_B]; simp [e2]
    have hp : IsPrim (LinearMap.ker projZ) := by
      rintro x ⟨n, hn, hx⟩
      rw [LinearMap.mem_ker] at hx ⊢
      have h0' : n • x 0 = 0 := congrFun hx 0
      have h0 : (n : ℤ) * x 0 = 0 := by simpa [nsmul_eq_mul] using h0'
      have hx0 : x 0 = 0 := (mul_eq_zero.mp h0).resolve_left (by exact_mod_cast hn.ne')
      funext j
      have : j = 0 := Subsingleton.elim _ _
      subst this
      exact hx0
    rw [hr, hk, detSq_Z2d_top]
    exact ⟨by norm_num, by norm_num, hp⟩

/-- Instance of `Lemma105` (index): a sublattice of `ℤ` of the same rank has a larger
determinant. -/
theorem lemma105_index_instance :
    ∃ W : Submodule ℤ Z1.Λ, rkL Z1 W = rkL Z1 ⊤ ∧ detSq Z1 ⊤ < detSq Z1 W := by
  have hv : (fun _ : Fin 1 => (2 : ℤ)) ≠ (0 : Z1.Λ) := by
    intro h
    have h' : (fun _ : Fin 1 => (2 : ℤ)) = (0 : Fin 1 → ℤ) := h
    have := congrFun h' 0
    norm_num at this
  refine ⟨Submodule.span ℤ {fun _ : Fin 1 => (2 : ℤ)}, ?_, ?_⟩
  · rw [rkL_span_single Z1 _ hv, rkL_Z1_top]
  · rw [detSq_span_single Z1 _ hv, detSq_Z1_top, Z1_B]; norm_num

/-! ### Uniqueness of the canonical chain of `Z2d` -/

theorem one_lt_nd_top : 1 < nd Z2d ⊤ := by
  unfold nd
  rw [detSq_Z2d_top, rkL_Z2d_top]
  exact Real.one_lt_rpow (by norm_num) (by norm_num)

theorem exists_span_of_rk_one (Y : Submodule ℤ Z2d.Λ) (h : rkL Z2d Y = 1) :
    ∃ v : Z2d.Λ, v ≠ 0 ∧ Y = Submodule.span ℤ {v} := by
  classical
  have hb : Module.finrank ℤ Y = 1 := h
  let b := Module.finBasisOfFinrankEq ℤ Y hb
  have hv : (b 0 : Z2d.Λ) ≠ 0 := fun h0 => b.ne_zero 0 (Subtype.ext h0)
  refine ⟨(b 0 : Z2d.Λ), hv, le_antisymm ?_ ?_⟩
  · intro y hy
    have := b.sum_repr ⟨y, hy⟩
    have h2 := congrArg (fun z : Y => (z : Z2d.Λ)) this
    simp only [Fin.sum_univ_one, Submodule.coe_smul] at h2
    rw [Submodule.mem_span_singleton]
    exact ⟨b.repr ⟨y, hy⟩ 0, h2⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact (b 0).2

theorem canon_Z2d_ranks (C : Chain Z2d) (hC : IsCanonChain Z2d C) :
    ∀ i ≤ C.s, i ≤ rkL Z2d (C.X i) := by
  intro i
  induction i with
  | zero => intro _; exact Nat.zero_le _
  | succ n ih =>
    intro hn
    have h1 := hC.2.2.1 n (by omega)
    have := rkL_lt_of_prim_lt Z2d h1.2.1 h1.1
    have := ih (by omega)
    omega

theorem canon_Z2d_unique (C : Chain Z2d) (hC : IsCanonChain Z2d C) :
    C.s = 2 ∧ C.X 0 = ⊥ ∧ C.X 1 = L1 ∧ C.X 2 = ⊤ := by
  have hs2 : C.s ≤ 2 := by
    have := canon_Z2d_ranks C hC C.s le_rfl
    rw [hC.2.1, rkL_Z2d_top] at this
    exact this
  have hs0 : C.s ≠ 0 := by
    intro h0
    have h1 := hC.1
    have h2 := hC.2.1
    rw [h0, h1] at h2
    exact (bot_lt_L1.trans L1_lt_top).ne h2
  have hs : C.s = 1 ∨ C.s = 2 := by omega
  rcases hs with hs | hs
  · exfalso
    have hX1 : C.X 1 = ⊤ := hs ▸ hC.2.1
    have hsem := (hC.2.2.1 0 (by omega)).2.2
    have h0 : C.X 0 = ⊥ := hC.1
    have h1 : SemistableQ Z2d ⊥ ⊤ := by
      have : SemistableQ Z2d (C.X 0) (C.X (0 + 1)) := hsem
      rwa [h0, show C.X (0 + 1) = ⊤ from hX1] at this
    have := h1 L1 bot_lt_L1 le_top
    rw [ndQ_bot, ndQ_bot, nd_L1] at this
    linarith [one_lt_nd_top]
  · have hX2 : C.X 2 = ⊤ := hs ▸ hC.2.1
    have hX0 : C.X 0 = ⊥ := hC.1
    have hrk : rkL Z2d (C.X 1) = 1 := by
      have a1 := canon_Z2d_ranks C hC 1 (by omega)
      have a2 := rkL_lt_of_prim_lt Z2d (hC.2.2.1 1 (by omega)).2.1 (hC.2.2.1 1 (by omega)).1
      have a3 : rkL Z2d (C.X (1 + 1)) = 2 := by
        show rkL Z2d (C.X 2) = 2
        rw [hX2, rkL_Z2d_top]
      omega
    obtain ⟨v, hv0, hv⟩ := exists_span_of_rk_one _ hrk
    have hlt := hC.2.2.2 0 (by omega)
    have hlt' : ndQ Z2d ⊥ (C.X 1) < ndQ Z2d (C.X 1) ⊤ := by
      have : ndQ Z2d (C.X 0) (C.X (0 + 1)) < ndQ Z2d (C.X (0 + 1)) (C.X (0 + 2)) := hlt
      rwa [hX0, show C.X (0 + 1) = C.X 1 from rfl, show C.X (0 + 2) = ⊤ from hX2] at this
    have hD : detSq Z2d (C.X 1) = ((Z2d.B v v : ℚ) : ℝ) := by rw [hv]; exact detSq_span_single Z2d v hv0
    have hDpos : (0 : ℝ) < ((Z2d.B v v : ℚ) : ℝ) := by exact_mod_cast Z2d.pos v hv0
    set D : ℝ := ((Z2d.B v v : ℚ) : ℝ) with hDdef
    have e1' : ndQ Z2d ⊥ (C.X 1) = Real.sqrt D := by
      rw [ndQ_bot]; unfold nd; rw [hD, hrk, Real.sqrt_eq_rpow]; norm_num
    have e2' : ndQ Z2d (C.X 1) ⊤ = Real.sqrt (16 / D) := by
      unfold ndQ; rw [hD, hrk, rkL_Z2d_top, detSq_Z2d_top, Real.sqrt_eq_rpow]; norm_num
    rw [e1', e2'] at hlt'
    have hD4 : D < 4 := by
      have := (Real.sqrt_lt_sqrt_iff hDpos.le).mp hlt'
      rw [lt_div_iff₀ hDpos] at this
      nlinarith
    have hDv : D = (v 0 : ℝ) ^ 2 + 16 * (v 1 : ℝ) ^ 2 := Z2d_B_self v
    have hv1 : v 1 = 0 := by
      by_contra hne
      have h1 : (1 : ℤ) ≤ (v 1) ^ 2 := by
        have := Int.one_le_abs hne
        nlinarith [sq_abs (v 1)]
      have h2 : (1 : ℝ) ≤ ((v 1 : ℤ) : ℝ) ^ 2 := by exact_mod_cast h1
      nlinarith [sq_nonneg ((v 0 : ℤ) : ℝ)]
    have hv0' : v 0 = 1 ∨ v 0 = -1 := by
      have hne : v 0 ≠ 0 := fun h0 => by
        have : v = (0 : Fin 2 → ℤ) := by funext j; fin_cases j <;> simp [h0, hv1]
        exact hv0 this
      have h3 : ((v 0 : ℤ) : ℝ) ^ 2 < 4 := by rw [hv1] at hDv; simp at hDv; linarith
      have h4 : (v 0) ^ 2 < 4 := by exact_mod_cast h3
      have h5 : -1 ≤ v 0 ∧ v 0 ≤ 1 := by constructor <;> nlinarith
      omega
    have hX1 : C.X 1 = L1 := by
      rw [hv]
      refine le_antisymm ?_ ?_
      · rw [Submodule.span_singleton_le_iff_mem, mem_L1]; exact hv1
      · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
        rcases hv0' with h | h
        · exact ⟨1, by funext j; fin_cases j <;> simp [e1, h, hv1]⟩
        · exact ⟨-1, by funext j; fin_cases j <;> simp [e1, h, hv1]⟩
    exact ⟨hs, hX0, hX1, hX2⟩

/-- Instance of `CanonSpec` at `ℤ^2` with the norms `1` and `4`: existence, uniqueness, invariance
under isometries and the value of `ndmin`. -/
theorem canonSpec_Z2d : CanonSpecAt Z2d := by
  refine ⟨⟨C0, isCanonChain_C0⟩, ?_, ?_, ?_⟩
  · intro C C' hC hC'
    obtain ⟨hs, h0, h1, h2⟩ := canon_Z2d_unique C hC
    obtain ⟨hs', h0', h1', h2'⟩ := canon_Z2d_unique C' hC'
    refine ⟨hs.trans hs'.symm, fun i hi => ?_⟩
    have hi2 : i ≤ 2 := hs ▸ hi
    interval_cases i
    · rw [h0, h0']
    · rw [h1, h1']
    · rw [h2, h2']
  · intro C hC g hg i hi
    obtain ⟨hs, h0, h1, h2⟩ := canon_Z2d_unique C hC
    have hi2 : i ≤ 2 := hs ▸ hi
    interval_cases i
    · rw [h0]; exact Submodule.map_bot _
    · rw [h1]; exact iso_L1 g hg
    · rw [h2, Submodule.map_top]
      exact LinearMap.range_eq_top.mpr g.surjective
  · intro C hC _
    obtain ⟨_, _, h1, _⟩ := canon_Z2d_unique C hC
    rw [h1, ndQ_bot_L1, ndmin_Z2d]

end U12A1
