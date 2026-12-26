import LVUnique.ShellA

/-!
# The first moment as an integral over a thin shell

The substitution `x = y / u`, averaged over the scale `u`, turns the integral `psi` over all positive `x` into an integral over `u` of
Gaussian integrals over a thin shell. The powers of `u` cancel.
-/

namespace LVUnique

open Matrix MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open Cslib.Probability (gaussProd gaussProd_eq gaussProd_nonneg)
open private Phi_deriv Phi_pos Phi_mono from LVUnique.Exponent

noncomputable section

namespace CondProof

variable {k S : ℕ} {K u δ : ℝ} {b y : Fin k → ℝ}

/-- The weight `1 / u` on the scales `u` for which `u x` has a length in the range of the shell. -/
def slice (K : ℝ) (S : ℕ) (u r : ℝ) : ℝ≥0∞ :=
  if Real.exp (-(1 / S)) * (√S / K) ≤ u * r ∧ u * r ≤ √S / K then ENNReal.ofReal u⁻¹ else 0

lemma slice_meas (K : ℝ) (S : ℕ) : Measurable fun p : ℝ × ℝ => slice K S p.1 p.2 := by
  have hm : Measurable fun p : ℝ × ℝ => p.1 * p.2 := by fun_prop
  unfold slice
  refine Measurable.ite ?_ measurable_fst.inv.ennreal_ofReal measurable_const
  exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)

lemma slice_mass (hS : 0 < S) (hK : 0 < K) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal S * ∫⁻ u in Ioi 0, slice K S u r = 1 := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hR : 0 < √S / K := by positivity
  let a := Real.exp (-(1 / S)) * (√S / K) / r
  let c := √S / K / r
  have ha : 0 < a := by positivity
  have hac : a ≤ c := div_le_div_of_nonneg_right
    (mul_le_of_le_one_left hR.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) hr.le
  have he : (fun u => slice K S u r) = (Icc a c).indicator fun u => ENNReal.ofReal u⁻¹ := by
    funext u
    have h : (Real.exp (-(1 / S)) * (√S / K) ≤ u * r ∧ u * r ≤ √S / K) ↔ u ∈ Icc a c :=
      and_congr (div_le_iff₀ hr).symm (le_div_iff₀ hr).symm
    by_cases hu : u ∈ Icc a c
    · rw [indicator_of_mem hu, slice, if_pos (h.mpr hu)]
    · rw [indicator_of_notMem hu, slice, if_neg (fun hn => hu (h.mp hn))]
  have hi : IntegrableOn (fun u : ℝ => u⁻¹) (Icc a c) :=
    (continuousOn_inv₀.mono fun u (hu : u ∈ Icc a c) => (ha.trans_le hu.1).ne').integrableOn_Icc
  have hq : c / a = Real.exp (1 / S) := by
    have e (R E : ℝ) (h1 : 0 < R) (h2 : 0 < E) : R / r / (E⁻¹ * R / r) = E := by field_simp
    simp only [a, c, Real.exp_neg]
    exact e _ _ hR (Real.exp_pos _)
  rw [he, setLIntegral_indicator measurableSet_Icc,
    inter_eq_left.mpr (fun u (hu : u ∈ Icc a c) => mem_Ioi.mpr (ha.trans_le hu.1)),
    ← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' measurableSet_Icc).mpr
      (Filter.Eventually.of_forall fun u hu => inv_nonneg.mpr (ha.trans_le hu.1).le)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hac, integral_inv_of_pos ha (ha.trans_le hac),
    hq, Real.log_exp, ← ENNReal.ofReal_mul hs.le, mul_one_div_cancel hs.ne', ENNReal.ofReal_one]

lemma shell_pos (hS : 0 < S) (hK : 0 < K) (hy : y ∈ shell K S k) : 0 < √(y ⬝ᵥ y) :=
  lt_of_lt_of_le (by have : (0 : ℝ) < S := by exact_mod_cast hS
                     positivity) hy.2.1

lemma scaled_dot (hu : 0 < u) (y : Fin k → ℝ) : √((u⁻¹ • y) ⬝ᵥ (u⁻¹ • y)) = √(y ⬝ᵥ y) / u := by
  have h : (u⁻¹ • y) ⬝ᵥ (u⁻¹ • y) = (√(y ⬝ᵥ y) / u) ^ 2 := by
    rw [div_pow, sqrt_dot_sq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    field_simp
  rw [h, Real.sqrt_sq (by positivity)]

lemma cosim_scale (hu : 0 < u) (y b : Fin k → ℝ) : cosim (u⁻¹ • y) b = cosim y b := by
  rw [cosim, scaled_dot hu, smul_dotProduct, smul_eq_mul, cosim,
    show √(y ⬝ᵥ y) / u * √(b ⬝ᵥ b) = u⁻¹ * (√(y ⬝ᵥ y) * √(b ⬝ᵥ b)) by ring, mul_div_mul_left _ _ (inv_ne_zero hu.ne')]

lemma ratio_pow (hS : 0 < S) (hk : k ≤ S) (hK : 0 < K) (hy : y ∈ shell K S k) :
    (√S / K / √(y ⬝ᵥ y)) ^ k ≤ Real.exp 1 := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hr := shell_pos hS hK hy
  have h1 : √S / K / √(y ⬝ᵥ y) ≤ Real.exp (1 / S) := by
    rw [div_le_iff₀ hr]
    have h := mul_le_mul_of_nonneg_left hy.2.1 (Real.exp_pos (1 / (S : ℝ))).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h
  calc _ ≤ Real.exp (1 / S) ^ k := pow_le_pow_left₀ (by positivity) h1 k
    _ = Real.exp (k * (1 / S)) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := by
      rw [Real.exp_le_exp, mul_one_div, div_le_one hs]
      exact_mod_cast hk

lemma sum_le (hk : k ≤ S) (hK : 0 < K) (hy : y ∈ shell K S k) : ∑ i, y i ≤ S / K := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have hk' : (k : ℝ) ≤ S := by exact_mod_cast hk
  have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin k))) (f := y)
  rw [Finset.card_univ, Fintype.card_fin] at h1
  have h2 : ∑ i, y i ^ 2 ≤ S / K ^ 2 := by simpa only [dotProduct, sq] using dot_le_shell hK hy
  calc _ ≤ (k : ℝ) * ∑ i, y i ^ 2 := h1
    _ ≤ S * (S / K ^ 2) := mul_le_mul hk' h2 (Finset.sum_nonneg fun i _ => sq_nonneg _) (Nat.cast_nonneg S)
    _ = _ := by ring

/-- The density of the value `b` at `y / u`, compared with the density of Gaussians with mean `u` at `y`. -/
lemma dens_bound (hS : 0 < S) (hk : k ≤ S) (hK : 0 < K) (hu : 0 < u) (hδ : 0 ≤ δ)
    (hb : ∀ i, b i ∈ Icc 1 (1 + δ)) (hy : y ∈ shell K S k) :
    gaussProd (u⁻¹ • y) (rowVar K S (u⁻¹ • y)) b ≤
      u ^ k * Real.exp 1 * Real.exp (δ * u * S / K) * gaussProd (fun _ => u) 1 y := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hr := shell_pos hS hK hy
  have hrat := ratio_pow hS hk hK hy
  have hsum := sum_le hk hK hy
  have hrR := hy.2.2
  have hd := scaled_dot hu y
  have hR : 0 < √S / K := by positivity
  have hR2 : (√S / K) ^ 2 = S / K ^ 2 := by rw [div_pow, Real.sq_sqrt hs.le]
  have hp := hy.1
  have hdot : (u⁻¹ • y) ⬝ᵥ (u⁻¹ • y) = (√(y ⬝ᵥ y) / u) ^ 2 := by rw [← hd, sqrt_dot_sq]
  obtain ⟨r, hrd⟩ : ∃ r, r = √(y ⬝ᵥ y) := ⟨_, rfl⟩
  obtain ⟨R, hRd⟩ : ∃ R, R = √S / K := ⟨_, rfl⟩
  rw [← hrd] at hr hdot
  rw [← hRd] at hR hR2
  rw [← hrd, ← hRd] at hrat hrR
  have hv : ((rowVar K S (u⁻¹ • y) : ℝ≥0) : ℝ) = (r / (u * R)) ^ 2 := by
    rw [rowVar, hdot, Real.coe_toNNReal _ (by positivity), div_pow r (u * R), mul_pow, hR2]
    field_simp
  let Q := ∑ i, (u * b i - y i) ^ 2
  have hQ : ∑ i, (b i - (u⁻¹ • y) i) ^ 2 = Q / u ^ 2 := by
    simp only [Q, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : u * b i - y i = u * (b i - u⁻¹ * y i) := by field_simp
    rw [Pi.smul_apply, smul_eq_mul, e, mul_pow, mul_div_cancel_left₀ _ (by positivity)]
  have hQ1 : ∑ i, (y i - u) ^ 2 - 2 * (δ * u) * ∑ i, y i ≤ Q := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : 0 ≤ b i - 1 := sub_nonneg.mpr (hb i).1
    have h2 : 0 ≤ 1 + δ - b i := sub_nonneg.mpr (hb i).2
    have h3 := mul_nonneg (mul_nonneg hu.le (hp i).le) h2
    have h4 := mul_nonneg (sq_nonneg u) h1
    have h5 := mul_nonneg (sq_nonneg u) (sq_nonneg (b i - 1))
    nlinarith
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hE : -(∑ i, (b i - (u⁻¹ • y) i) ^ 2) / (2 * (r / (u * R)) ^ 2) ≤
      δ * u * S / K + -(∑ i, (y i - u) ^ 2) / 2 := by
    have e : -(∑ i, (b i - (u⁻¹ • y) i) ^ 2) / (2 * (r / (u * R)) ^ 2) = -(Q * (R / r) ^ 2) / 2 := by
      rw [hQ]
      field_simp
    have h1 : 1 ≤ (R / r) ^ 2 := one_le_pow₀ ((one_le_div hr).mpr hrR)
    have h2 := le_mul_of_one_le_right hQ0 h1
    have h3 := mul_le_mul_of_nonneg_left hsum (mul_nonneg hδ hu.le)
    have h4 : δ * u * (S / K) = δ * u * S / K := by ring
    rw [e]
    linarith
  have hroot : (√(2 * Real.pi * (r / (u * R)) ^ 2))⁻¹ = (√(2 * Real.pi))⁻¹ * (u * (R / r)) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), mul_inv, inv_div, mul_div_assoc]
  rw [gaussProd_eq, gaussProd_eq, hv, hroot, Fintype.card_fin, NNReal.coe_one, mul_one, mul_one, mul_pow, mul_pow]
  calc _ ≤ (√(2 * Real.pi))⁻¹ ^ k * (u ^ k * Real.exp 1) *
        Real.exp (δ * u * S / K + -(∑ i, (y i - u) ^ 2) / 2) := by
        refine mul_le_mul ?_ (Real.exp_le_exp.mpr hE) (Real.exp_pos _).le (by positivity)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrat (by positivity)) (by positivity)
    _ = _ := by
        rw [Real.exp_add]
        ring

lemma length_bound (hS : 0 < S) (hk : k ≤ S) (hK : 0 < K) (hu : 0 < u) (hδ1 : δ ≤ 1)
    (hb : ∀ i, b i ∈ Icc 1 (1 + δ)) (hy : y ∈ shell K S k) :
    √(b ⬝ᵥ b) / (√(y ⬝ᵥ y) / u) ≤ 2 * Real.exp 1 * K * u := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hr := shell_pos hS hK hy
  have hbb : √(b ⬝ᵥ b) ≤ 2 * √S := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hs.le]
    have hk' : (k : ℝ) ≤ S := by exact_mod_cast hk
    calc b ⬝ᵥ b ≤ ∑ _i : Fin k, (4 : ℝ) := Finset.sum_le_sum fun i _ => by
          have h1 := (hb i).1
          have h2 : b i ≤ 2 := (hb i).2.trans (by linarith)
          nlinarith
      _ = 4 * (k : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ _ := by linarith
  have h1 : √S ≤ Real.exp 1 * K * √(y ⬝ᵥ y) := by
    have h2 : Real.exp (-1) ≤ Real.exp (-(1 / S)) := by
      rw [Real.exp_le_exp, neg_le_neg_iff, div_le_one hs]
      exact_mod_cast hS
    have h3 := (mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ √S / K)).trans hy.2.1
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ Real.exp 1 * K)
    have e : Real.exp 1 * K * (Real.exp (-1) * (√S / K)) = √S := by
      rw [Real.exp_neg]
      field_simp
    rwa [e] at h4
  rw [div_le_iff₀ (by positivity)]
  have e : 2 * Real.exp 1 * K * u * (√(y ⬝ᵥ y) / u) = 2 * (Real.exp 1 * K * √(y ⬝ᵥ y)) := by field_simp
  rw [e]
  linarith

lemma weight_bound (hS : 0 < S) (hK : 0 < K) (hu : 0 < u) (hy : y ∈ shell K S k) (l : ℕ) :
    Phi (-(√S / (K * √(∑ i, (u⁻¹ • y) i ^ 2)))) ^ l ≤ Phi (-u) ^ l := by
  have hr := shell_pos hS hK hy
  have e : ∑ i, (u⁻¹ • y) i ^ 2 = (u⁻¹ • y) ⬝ᵥ (u⁻¹ • y) := by simp only [dotProduct, sq]
  refine pow_le_pow_left₀ (Phi_pos _).le (Phi_mono.monotone (neg_le_neg ?_)) l
  rw [e, scaled_dot hu, le_div_iff₀ (by positivity)]
  have h := (le_div_iff₀ hK).mp hy.2.2
  calc _ = √(y ⬝ᵥ y) * K := by field_simp
    _ ≤ _ := h

/-- The real factors of the integrand after the substitution. -/
lemma real_bound (hS : 0 < S) (hk : k ≤ S) (hK : 0 < K) (hu : 0 < u) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hb : ∀ i, b i ∈ Icc 1 (1 + δ)) (hy : y ∈ shell K S k) :
    S * (u⁻¹ ^ k * (u⁻¹ * (Phi (-(√S / (K * √(∑ i, (u⁻¹ • y) i ^ 2)))) ^ (S - k) *
      (gaussProd (u⁻¹ • y) (rowVar K S (u⁻¹ • y)) b * (√(b ⬝ᵥ b) / √((u⁻¹ • y) ⬝ᵥ (u⁻¹ • y))))))) ≤
    2 * Real.exp 2 * K * S * Real.exp (δ * u * S / K) * Phi (-u) ^ (S - k) * gaussProd (fun _ => u) 1 y := by
  have h1 := dens_bound hS hk hK hu hδ hb hy
  have h2 := length_bound hS hk hK hu hδ1 hb hy
  have h3 := weight_bound hS hK hu hy (S - k)
  have hG : 0 ≤ gaussProd (fun _ => u) 1 y := gaussProd_nonneg _ _ _
  have hG' := gaussProd_nonneg (u⁻¹ • y) (rowVar K S (u⁻¹ • y)) b
  have hq : 0 ≤ √(b ⬝ᵥ b) / (√(y ⬝ᵥ y) / u) := by positivity
  rw [scaled_dot hu]
  have a1 := mul_le_mul h1 h2 hq (mul_nonneg (by positivity) hG)
  have a2 := mul_le_mul h3 a1 (mul_nonneg hG' hq) (pow_nonneg (Phi_pos _).le _)
  have a3 := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ S * (u⁻¹ ^ k * u⁻¹))
  refine le_trans (le_of_eq (by ring)) (a3.trans (le_of_eq ?_))
  have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e2, inv_pow]
  field_simp

end CondProof

open CondProof

/-- The integral `psi` with the weight of the absent species is at most an integral over scales `u` of Gaussian integrals over the
shell. -/
theorem psi_le_shell {n S : ℕ} (hS : 0 < S) (hk : n + 2 ≤ S) {K δ : ℝ} (hK : 0 < K) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {b : Fin (n + 2) → ℝ} (hb : ∀ i, b i ∈ Icc 1 (1 + δ)) :
    psi K S (outWeight K S) b ≤ ∫⁻ u in Ioi (0 : ℝ),
      ENNReal.ofReal (2 * Real.exp 2 * K * S * Real.exp (δ * u * S / K) * Phi (-u) ^ (S - (n + 2))) *
        ∫⁻ y in shell K S (n + 2), shellDens u y * negDet n S K (cosim y b) := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hbpos : 0 < b ⬝ᵥ b := SplitProof.dot_pos (by omega) fun i => one_pos.trans_le (hb i).1
  let g : (Fin (n + 2) → ℝ) → ℝ≥0∞ := fun x => outWeight K S x * (dens K S x b * condDet K S x b)
  have hg : Measurable g := by
    have h := (MomentProof.prod_meas (k := n + 2) K S).comp (measurable_prodMk_right (y := b))
    simp only [Function.comp_def] at h
    exact (MomentProof.outWeight_meas K S).mul h
  have hroot : Measurable fun x : Fin (n + 2) → ℝ => √(x ⬝ᵥ x) :=
    (SplitProof.meas_dot measurable_id measurable_id).sqrt
  have hF : Measurable fun p : (Fin (n + 2) → ℝ) × ℝ => slice K S p.2 √(p.1 ⬝ᵥ p.1) * g p.1 :=
    ((slice_meas K S).comp (measurable_snd.prodMk (hroot.comp measurable_fst))).mul (hg.comp measurable_fst)
  have hu1 (r : ℝ) : Measurable fun u : ℝ => slice K S u r :=
    (slice_meas K S).comp (measurable_id.prodMk measurable_const)
  have h1 : psi K S (outWeight K S) b = ∫⁻ x in {x : Fin (n + 2) → ℝ | ∀ i, 0 < x i},
      ENNReal.ofReal S * ∫⁻ u in Ioi (0 : ℝ), slice K S u √(x ⬝ᵥ x) * g x := by
    refine setLIntegral_congr_fun MomentProof.pos_meas fun x hx => ?_
    have hr : 0 < √(x ⬝ᵥ x) := Real.sqrt_pos.mpr (SplitProof.dot_pos (by omega) hx)
    change g x = ENNReal.ofReal S * ∫⁻ u in Ioi (0 : ℝ), slice K S u √(x ⬝ᵥ x) * g x
    rw [lintegral_mul_const _ (hu1 √(x ⬝ᵥ x)), ← mul_assoc, slice_mass hS hK hr, one_mul]
  rw [h1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_lintegral_swap (f := fun (x : Fin (n + 2) → ℝ) (u : ℝ) => slice K S u √(x ⬝ᵥ x) * g x) hF.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioi fun u hu => ?_
  have hu : 0 < u := hu
  let f : (Fin (n + 2) → ℝ) → ℝ≥0∞ :=
    {x | ∀ i, 0 < x i}.indicator fun x => slice K S u √(x ⬝ᵥ x) * g x
  have hf : Measurable f := (hF.comp (measurable_id.prodMk (measurable_const (a := u)))).indicator MomentProof.pos_meas
  let M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := u⁻¹ • 1
  have hM : M.det = u⁻¹ ^ (n + 2) := by
    change (u⁻¹ • (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)).det = _
    rw [det_smul, det_one, mul_one, Fintype.card_fin]
  have hM0 : 0 < u⁻¹ ^ (n + 2) := by positivity
  have hcov := MomentProof.lin_cov (M := M) (by rw [hM]; exact hM0.ne') 0 hf
  have hfy (y : Fin (n + 2) → ℝ) : f (M *ᵥ y + 0) =
      (shell K S (n + 2)).indicator (fun y => ENNReal.ofReal u⁻¹ * g (u⁻¹ • y)) y := by
    have e : M *ᵥ y + 0 = u⁻¹ • y := by
      change (u⁻¹ • (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)) *ᵥ y + 0 = _
      rw [add_zero, smul_mulVec, one_mulVec]
    have hp : (∀ i, 0 < (u⁻¹ • y) i) ↔ ∀ i, 0 < y i :=
      forall_congr' fun i => by
        rw [Pi.smul_apply, smul_eq_mul]
        exact mul_pos_iff_of_pos_left (inv_pos.mpr hu)
    have hl : u * √((u⁻¹ • y) ⬝ᵥ (u⁻¹ • y)) = √(y ⬝ᵥ y) := by
      rw [scaled_dot hu]
      field_simp
    rw [e]
    by_cases hy : ∀ i, 0 < y i
    · rw [show f (u⁻¹ • y) = slice K S u √((u⁻¹ • y) ⬝ᵥ (u⁻¹ • y)) * g (u⁻¹ • y) from
        indicator_of_mem (s := {x : Fin (n + 2) → ℝ | ∀ i, 0 < x i}) (hp.mpr hy) _, slice, hl]
      by_cases hr : Real.exp (-(1 / S)) * (√S / K) ≤ √(y ⬝ᵥ y) ∧ √(y ⬝ᵥ y) ≤ √S / K
      · rw [if_pos hr, indicator_of_mem (show y ∈ shell K S (n + 2) from ⟨hy, hr⟩)]
      · rw [if_neg hr, zero_mul, indicator_of_notMem (show y ∉ shell K S (n + 2) from fun h => hr h.2)]
    · rw [show f (u⁻¹ • y) = 0 from indicator_of_notMem (s := {x : Fin (n + 2) → ℝ | ∀ i, 0 < x i}) (fun h => hy (hp.mp h)) _,
        indicator_of_notMem (show y ∉ shell K S (n + 2) from fun h => hy h.1)]
  have h2 : ∫⁻ x in {x : Fin (n + 2) → ℝ | ∀ i, 0 < x i}, slice K S u √(x ⬝ᵥ x) * g x =
      ENNReal.ofReal (u⁻¹ ^ (n + 2)) * ∫⁻ y in shell K S (n + 2), ENNReal.ofReal u⁻¹ * g (u⁻¹ • y) := by
    rw [← lintegral_indicator MomentProof.pos_meas, ← lintegral_indicator shell_meas]
    change ∫⁻ x, f x = _
    rw [← hcov, hM, abs_of_pos hM0]
    simp only [hfy]
  rw [h2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' shell_meas fun y hy => ?_
  have hr := shell_pos hS hK hy
  have hx : 0 < (u⁻¹ • y) ⬝ᵥ (u⁻¹ • y) := Real.sqrt_pos.mp (by rw [scaled_dot hu]; positivity)
  have hPhi : 0 ≤ Phi (-(√S / (K * √(∑ i, (u⁻¹ • y) i ^ 2)))) ^ (S - (n + 2)) := pow_nonneg (Phi_pos _).le _
  have hG := gaussProd_nonneg (u⁻¹ • y) (rowVar K S (u⁻¹ • y)) b
  have hPhi' : 0 ≤ Phi (-u) ^ (S - (n + 2)) := pow_nonneg (Phi_pos _).le _
  have hC : 0 ≤ 2 * Real.exp 2 * K * S * Real.exp (δ * u * S / K) * Phi (-u) ^ (S - (n + 2)) :=
    mul_nonneg (by positivity) hPhi'
  have hreal := ENNReal.ofReal_le_ofReal (real_bound hS hk hK hu hδ hδ1 hb hy)
  rw [ENNReal.ofReal_mul hs.le, ENNReal.ofReal_mul hM0.le, ENNReal.ofReal_mul (inv_pos.mpr hu).le,
    ENNReal.ofReal_mul hPhi, ENNReal.ofReal_mul hG, ENNReal.ofReal_mul hC] at hreal
  have hd : dens K S (u⁻¹ • y) b = ENNReal.ofReal (gaussProd (u⁻¹ • y) (rowVar K S (u⁻¹ • y)) b) := by
    unfold dens
    rfl
  change ENNReal.ofReal S * (ENNReal.ofReal (u⁻¹ ^ (n + 2)) * (ENNReal.ofReal u⁻¹ *
    (outWeight K S (u⁻¹ • y) * (dens K S (u⁻¹ • y) b * condDet K S (u⁻¹ • y) b)))) ≤ _
  rw [condDet_eq hx hbpos, cosim_scale hu, hd, outWeight, shellDens]
  refine le_trans (le_of_eq ?_) ((mul_le_mul' hreal (le_refl (negDet n S K (cosim y b)))).trans (le_of_eq ?_))
  · simp only [mul_assoc]
  · simp only [mul_assoc]

end

end LVUnique
