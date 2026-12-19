import U02C7_Iface

/-!
# Exact phase-estimation kernel, Parseval identity, and overlap formula

Exact identities for the discrete Fourier amplitudes `amp ω M y` [8, Lemma 10 and Theorem 11]:

* `amp_sq`: `‖amp ω M y‖² = 1` when `sin(π (ω - y / M)) = 0`, and
  `sin²(M π (ω - y / M)) / (M² sin²(π (ω - y / M)))` otherwise.
* `amp_inner`: inner product `∑_{y < M} amp ω₁ M y · conj (amp ω₂ M y) = amp (ω₁ - ω₂) M 0`.
* `amp_parseval`: Parseval identity `∑_{y < M} ‖amp ω M y‖² = 1`.
* `amp_overlap_eq`: cross-branch overlap `∑_{y < M} amp ω M y · conj (amp (1 - ω) M y) = amp (2 ω) M 0`.
* `levelNone_eq_closed`: exact closed form
  `levelNone ε i = 1 / 2 + (amp (2 ω) (2^i) 0).re / 2 + (amp ω (2^i) 0).im ^ 2`.
-/

namespace U02C7

open Finset

/-- Algebraic identity `exp(2 x i) - 1 = 2 i exp(x i) sin x` for real `x`. -/
theorem exp_two_mul_I_sub_one (x : ℝ) :
    Complex.exp (2 * (x : ℂ) * Complex.I) - 1 =
      2 * Complex.I * Complex.exp ((x : ℂ) * Complex.I) * (Real.sin x : ℂ) := by
  have h2 : (2 * (x : ℂ) * Complex.I) = ((2 * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h2]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.exp_ofReal_mul_I_im, Complex.re_ofNat, Complex.im_ofNat,
      mul_zero, zero_mul, sub_zero, zero_sub, add_zero, zero_add, mul_one]
    have hcos := Real.cos_two_mul x
    have hsc := Real.sin_sq_add_cos_sq x
    nlinarith
  · simp only [Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, Complex.mul_im,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.exp_ofReal_mul_I_re, Complex.re_ofNat, Complex.im_ofNat]
    rw [Real.sin_two_mul]
    ring

/-- If `sin α ≠ 0`, then `exp(2 α i) ≠ 1`. -/
theorem exp_two_mul_I_ne_one {α : ℝ} (hsin : Real.sin α ≠ 0) :
    Complex.exp (2 * (α : ℂ) * Complex.I) ≠ 1 := by
  intro h
  rw [Complex.exp_eq_one_iff] at h
  rcases h with ⟨n, hn⟩
  have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  have hEq : (α : ℂ) = (((n : ℝ) * Real.pi : ℝ) : ℂ) := by
    apply mul_left_cancel₀ hI
    calc (2 * Complex.I) * (α : ℂ) = 2 * (α : ℂ) * Complex.I := by ring
      _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
      _ = (2 * Complex.I) * (((n : ℝ) * Real.pi : ℝ) : ℂ) := by push_cast; ring
  have hα : α = (n : ℝ) * Real.pi := Complex.ofReal_injective hEq
  exact hsin (by rw [hα, Real.sin_int_mul_pi])

/-- Exact Dirichlet kernel sum `∑_{j < M} exp(2 j α i) = exp((M - 1) α i) · sin(M α) / sin α`
whenever `sin α ≠ 0`. -/
theorem geom_exp_eq_of_sin_ne_zero {α : ℝ} (hsin : Real.sin α ≠ 0) (M : ℕ) :
    ∑ j ∈ Finset.range M, Complex.exp (2 * (j : ℂ) * (α : ℂ) * Complex.I) =
      Complex.exp ((((M : ℝ) - 1) * α : ℝ) * Complex.I) *
        ((Real.sin ((M : ℝ) * α) / Real.sin α : ℝ) : ℂ) := by
  have hsum :
      ∑ j ∈ Finset.range M, Complex.exp (2 * (j : ℂ) * (α : ℂ) * Complex.I) =
        ∑ j ∈ Finset.range M, Complex.exp (2 * (α : ℂ) * Complex.I) ^ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hsum, geom_sum_eq (exp_two_mul_I_ne_one hsin) M]
  have hpow : Complex.exp (2 * (α : ℂ) * Complex.I) ^ M =
      Complex.exp (2 * (((M : ℝ) * α : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hpow, exp_two_mul_I_sub_one ((M : ℝ) * α), exp_two_mul_I_sub_one α]
  have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  have hsinC : (Real.sin α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hexp : Complex.exp ((α : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hsub : Complex.exp ((((M : ℝ) - 1) * α : ℝ) * Complex.I) *
      Complex.exp ((α : ℂ) * Complex.I) =
      Complex.exp ((((M : ℝ) * α : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [div_eq_iff (mul_ne_zero (mul_ne_zero hI hexp) hsinC), Complex.ofReal_div]
  calc
    2 * Complex.I * Complex.exp ((((M : ℝ) * α : ℝ) : ℂ) * Complex.I) *
        (Real.sin ((M : ℝ) * α) : ℂ)
      = 2 * Complex.I * (Complex.exp ((((M : ℝ) - 1) * α : ℝ) * Complex.I) *
          Complex.exp ((α : ℂ) * Complex.I)) * (Real.sin ((M : ℝ) * α) : ℂ) := by
        rw [hsub]
    _ = Complex.exp ((((M : ℝ) - 1) * α : ℝ) * Complex.I) *
        ((Real.sin ((M : ℝ) * α) : ℂ) / (Real.sin α : ℂ)) *
        (2 * Complex.I * Complex.exp ((α : ℂ) * Complex.I) * (Real.sin α : ℂ)) := by
        field_simp [hsinC]

/-- Exact value of `amp ω M y` when `sin(π (ω - y / M)) ≠ 0`. -/
theorem amp_eq_of_sin_ne_zero (ω : ℝ) (M y : ℕ)
    (hsin : Real.sin (Real.pi * (ω - (y : ℝ) / M)) ≠ 0) :
    amp ω M y =
      Complex.exp ((((M : ℝ) - 1) * (Real.pi * (ω - (y : ℝ) / M)) : ℝ) * Complex.I) *
        ((Real.sin ((M : ℝ) * Real.pi * (ω - (y : ℝ) / M)) /
          ((M : ℝ) * Real.sin (Real.pi * (ω - (y : ℝ) / M))) : ℝ) : ℂ) := by
  unfold amp
  set δ : ℝ := ω - (y : ℝ) / M
  have harg :
      ∑ j ∈ Finset.range M,
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * ((ω : ℂ) - (y : ℂ) / (M : ℂ))) =
      ∑ j ∈ Finset.range M,
        Complex.exp (2 * (j : ℂ) * ((Real.pi * δ : ℝ) : ℂ) * Complex.I) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simp only [δ]
    push_cast
    ring
  rw [harg, geom_exp_eq_of_sin_ne_zero hsin M]
  have hmul : (M : ℝ) * (Real.pi * δ) = (M : ℝ) * Real.pi * δ := by ring
  rw [hmul]
  push_cast
  ring

/-- When `M > 0` and `sin(π (ω - y / M)) = 0` (i.e. `ω - y / M ∈ ℤ`), `amp ω M y = 1`. -/
theorem amp_eq_one_of_sin_eq_zero (ω : ℝ) {M : ℕ} (hM : 0 < M) (y : ℕ)
    (hsin : Real.sin (Real.pi * (ω - (y : ℝ) / M)) = 0) :
    amp ω M y = 1 := by
  unfold amp
  rcases Real.sin_eq_zero_iff.mp hsin with ⟨n, hn⟩
  have hδ : ω - (y : ℝ) / M = (n : ℝ) := by
    apply mul_left_cancel₀ Real.pi_ne_zero
    linarith
  have hsum :
      ∑ j ∈ Finset.range M,
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * ((ω : ℂ) - (y : ℂ) / (M : ℂ))) =
      ∑ _j ∈ Finset.range M, (1 : ℂ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hδC : ((ω : ℂ) - (y : ℂ) / (M : ℂ)) = (n : ℂ) := by
      have h1 : ((ω - (y : ℝ) / (M : ℝ) : ℝ) : ℂ) = ((n : ℝ) : ℂ) := congrArg Complex.ofReal hδ
      push_cast at h1
      exact h1
    rw [hδC]
    have hexp :
        2 * Real.pi * Complex.I * (j : ℂ) * (n : ℂ) =
          (((j : ℤ) * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
  exact one_div_mul_cancel hMC

/-- Squared modulus of `amp ω M y` in the non-integer case [8, Lemma 10 and Theorem 11]. -/
theorem amp_sq_of_sin_ne_zero (ω : ℝ) (M y : ℕ)
    (hsin : Real.sin (Real.pi * (ω - (y : ℝ) / M)) ≠ 0) :
    ‖amp ω M y‖ ^ 2 =
      Real.sin ((M : ℝ) * Real.pi * (ω - (y : ℝ) / M)) ^ 2 /
        ((M : ℝ) ^ 2 * Real.sin (Real.pi * (ω - (y : ℝ) / M)) ^ 2) := by
  rw [amp_eq_of_sin_ne_zero ω M y hsin, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, mul_pow]

/-- Squared modulus of `amp ω M y` in the integer case [8, Lemma 10]. -/
theorem amp_sq_of_sin_eq_zero (ω : ℝ) {M : ℕ} (hM : 0 < M) (y : ℕ)
    (hsin : Real.sin (Real.pi * (ω - (y : ℝ) / M)) = 0) :
    ‖amp ω M y‖ ^ 2 = 1 := by
  rw [amp_eq_one_of_sin_eq_zero ω hM y hsin]
  simp

/-- Exact Fejer-kernel law for `‖amp ω M y‖²` covering both the integer and non-integer cases
[8, Lemma 10 and Theorem 11]. -/
theorem amp_sq (ω : ℝ) {M : ℕ} (hM : 0 < M) (y : ℕ) :
    ‖amp ω M y‖ ^ 2 =
      if Real.sin (Real.pi * (ω - (y : ℝ) / M)) = 0 then 1
      else Real.sin ((M : ℝ) * Real.pi * (ω - (y : ℝ) / M)) ^ 2 /
        ((M : ℝ) ^ 2 * Real.sin (Real.pi * (ω - (y : ℝ) / M)) ^ 2) := by
  split_ifs with hsin
  · exact amp_sq_of_sin_eq_zero ω hM y hsin
  · exact amp_sq_of_sin_ne_zero ω M y hsin

/-- Real part of `amp ω M 0` when `sin(π ω) ≠ 0`. -/
theorem amp_zero_re (ω : ℝ) (M : ℕ) (hsin : Real.sin (Real.pi * ω) ≠ 0) :
    (amp ω M 0).re =
      Real.sin ((M : ℝ) * Real.pi * ω) * Real.cos (((M : ℝ) - 1) * Real.pi * ω) /
        ((M : ℝ) * Real.sin (Real.pi * ω)) := by
  have hsin0 : Real.sin (Real.pi * (ω - (0 : ℕ) / (M : ℝ))) ≠ 0 := by simpa using hsin
  rw [amp_eq_of_sin_ne_zero ω M 0 hsin0]
  simp only [Nat.cast_zero, zero_div, sub_zero, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hassoc : ((M : ℝ) - 1) * (Real.pi * ω) = ((M : ℝ) - 1) * Real.pi * ω := by ring
  rw [hassoc]
  ring

/-- Imaginary part of `amp ω M 0` when `sin(π ω) ≠ 0`. -/
theorem amp_zero_im (ω : ℝ) (M : ℕ) (hsin : Real.sin (Real.pi * ω) ≠ 0) :
    (amp ω M 0).im =
      Real.sin ((M : ℝ) * Real.pi * ω) * Real.sin (((M : ℝ) - 1) * Real.pi * ω) /
        ((M : ℝ) * Real.sin (Real.pi * ω)) := by
  have hsin0 : Real.sin (Real.pi * (ω - (0 : ℕ) / (M : ℝ))) ≠ 0 := by simpa using hsin
  rw [amp_eq_of_sin_ne_zero ω M 0 hsin0]
  simp only [Nat.cast_zero, zero_div, sub_zero, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  have hassoc : ((M : ℝ) - 1) * (Real.pi * ω) = ((M : ℝ) - 1) * Real.pi * ω := by ring
  rw [hassoc]
  ring

/-- Periodicity in the eigenphase at `y = 0`: `amp (ω - 1) M 0 = amp ω M 0`. -/
theorem amp_sub_one_zero (ω : ℝ) (M : ℕ) : amp (ω - 1) M 0 = amp ω M 0 := by
  unfold amp
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hexp :
      2 * Real.pi * Complex.I * (j : ℂ) * (((ω - 1 : ℝ) : ℂ) - (0 : ℕ) / (M : ℂ)) =
        2 * Real.pi * Complex.I * (j : ℂ) * ((ω : ℂ) - (0 : ℕ) / (M : ℂ)) +
          ((-(j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Conjugate symmetry at `y = 0`: `amp (1 - ω) M 0 = conj (amp ω M 0)`. -/
theorem amp_one_sub_zero (ω : ℝ) (M : ℕ) :
    amp (1 - ω) M 0 = starRingEnd ℂ (amp ω M 0) := by
  unfold amp
  rw [map_mul, map_div₀, map_one, map_natCast, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.exp_conj]
  have hconj :
      starRingEnd ℂ (2 * Real.pi * Complex.I * (j : ℂ) * ((ω : ℂ) - (0 : ℕ) / (M : ℂ))) =
        -2 * Real.pi * Complex.I * (j : ℂ) * (ω : ℂ) := by
    simp only [map_mul, map_ofNat, map_natCast,
      Complex.conj_ofReal, Complex.conj_I, Nat.cast_zero, zero_div, sub_zero]
    ring
  rw [hconj]
  have hexp :
      2 * Real.pi * Complex.I * (j : ℂ) * (((1 - ω : ℝ) : ℂ) - (0 : ℕ) / (M : ℂ)) =
        -2 * Real.pi * Complex.I * (j : ℂ) * (ω : ℂ) +
          ((j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Orthogonality of discrete Fourier exponentials on `Finset.range M`. -/
theorem dft_orthog {M j k : ℕ} (hM : 0 < M) (hj : j < M) (hk : k < M) :
    ∑ y ∈ Finset.range M,
      Complex.exp (-2 * Real.pi * Complex.I * ((j : ℂ) - (k : ℂ)) * (y : ℂ) / (M : ℂ)) =
      if j = k then (M : ℂ) else 0 := by
  split_ifs with hjk
  · subst hjk
    simp
  · set z : ℂ := Complex.exp (-2 * Real.pi * Complex.I * ((j : ℂ) - (k : ℂ)) / (M : ℂ))
    have hsum :
        ∑ y ∈ Finset.range M,
          Complex.exp (-2 * Real.pi * Complex.I * ((j : ℂ) - (k : ℂ)) * (y : ℂ) / (M : ℂ)) =
        ∑ y ∈ Finset.range M, z ^ y := by
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [z]
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    rw [hsum]
    have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hz_ne : z ≠ 1 := by
      intro hz
      rw [Complex.exp_eq_one_iff] at hz
      rcases hz with ⟨n, hn⟩
      have h1 : -2 * Real.pi * Complex.I * ((j : ℂ) - (k : ℂ)) =
          (n : ℂ) * (2 * Real.pi * Complex.I) * (M : ℂ) := by
        exact (div_eq_iff hMC).mp hn
      have h2 : (((k : ℤ) - (j : ℤ) : ℤ) : ℂ) = ((n * (M : ℤ) : ℤ) : ℂ) := by
        apply mul_left_cancel₀ h2piI
        calc (2 * Real.pi * Complex.I) * (((k : ℤ) - (j : ℤ) : ℤ) : ℂ)
            = -2 * Real.pi * Complex.I * ((j : ℂ) - (k : ℂ)) := by push_cast; ring
          _ = (n : ℂ) * (2 * Real.pi * Complex.I) * (M : ℂ) := h1
          _ = (2 * Real.pi * Complex.I) * ((n * (M : ℤ) : ℤ) : ℂ) := by push_cast; ring
      have h3 : (k : ℤ) - (j : ℤ) = n * (M : ℤ) := Int.cast_injective h2
      have hlt1 : -(M : ℤ) < (k : ℤ) - (j : ℤ) := by omega
      have hlt2 : (k : ℤ) - (j : ℤ) < (M : ℤ) := by omega
      have hn0 : n = 0 := by
        rcases lt_trichotomy n 0 with hn_neg | hn_zero | hn_pos
        · have : n * (M : ℤ) ≤ -(M : ℤ) := by nlinarith
          omega
        · exact hn_zero
        · have : (M : ℤ) ≤ n * (M : ℤ) := by nlinarith
          omega
      rw [hn0, zero_mul] at h3
      exact hjk (by omega)
    have hzM : z ^ M = 1 := by
      simp only [z]
      rw [← Complex.exp_nat_mul]
      have hexp :
          (M : ℂ) * (-2 * Real.pi * Complex.I * ((j : ℂ) - (k : ℂ)) / (M : ℂ)) =
            (((k : ℤ) - (j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [mul_div_cancel₀ _ hMC]
        push_cast
        ring
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hz_ne M, hzM, sub_self, zero_div]

/-- Inner product of two phase-estimation amplitude vectors:
`∑_{y < M} amp ω₁ M y · conj (amp ω₂ M y) = amp (ω₁ - ω₂) M 0`. -/
theorem amp_inner {M : ℕ} (hM : 0 < M) (ω₁ ω₂ : ℝ) :
    ∑ y ∈ Finset.range M, amp ω₁ M y * starRingEnd ℂ (amp ω₂ M y) = amp (ω₁ - ω₂) M 0 := by
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
  have hterm : ∀ y : ℕ,
      amp ω₁ M y * starRingEnd ℂ (amp ω₂ M y) =
        (1 / (M : ℂ) ^ 2) *
          ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
            Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) * (ω₁ : ℂ) - (k : ℂ) * (ω₂ : ℂ))) *
              Complex.exp (-2 * Real.pi * Complex.I * ((j : ℂ) - (k : ℂ)) * (y : ℂ) / (M : ℂ)) := by
    intro y
    unfold amp
    rw [map_mul, map_div₀, map_one, map_natCast, map_sum]
    have hconj : ∀ k : ℕ,
        starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((ω₂ : ℂ) - (y : ℂ) / (M : ℂ)))) =
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * ((ω₂ : ℂ) - (y : ℂ) / (M : ℂ))) := by
      intro k
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_sub, map_div₀, map_ofNat, map_natCast,
        Complex.conj_ofReal, Complex.conj_I]
      ring
    simp_rw [hconj]
    calc
      (1 / (M : ℂ) * ∑ j ∈ Finset.range M,
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * ((ω₁ : ℂ) - (y : ℂ) / (M : ℂ)))) *
        (1 / (M : ℂ) * ∑ k ∈ Finset.range M,
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * ((ω₂ : ℂ) - (y : ℂ) / (M : ℂ))))
        = (1 / (M : ℂ) ^ 2) *
          ((∑ j ∈ Finset.range M,
              Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * ((ω₁ : ℂ) - (y : ℂ) / (M : ℂ)))) *
           (∑ k ∈ Finset.range M,
              Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * ((ω₂ : ℂ) - (y : ℂ) / (M : ℂ))))) := by
            ring
      _ = (1 / (M : ℂ) ^ 2) *
          ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
            Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * ((ω₁ : ℂ) - (y : ℂ) / (M : ℂ))) *
              Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * ((ω₂ : ℂ) - (y : ℂ) / (M : ℂ))) := by
            rw [Finset.sum_mul_sum]
      _ = (1 / (M : ℂ) ^ 2) *
          ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
            Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) * (ω₁ : ℂ) - (k : ℂ) * (ω₂ : ℂ))) *
              Complex.exp (-2 * Real.pi * Complex.I * ((j : ℂ) - (k : ℂ)) * (y : ℂ) / (M : ℂ)) := by
            congr 1
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 1
            ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap :
      ∑ j ∈ Finset.range M, ∑ y ∈ Finset.range M, ∑ k ∈ Finset.range M,
        Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) * (ω₁ : ℂ) - (k : ℂ) * (ω₂ : ℂ))) *
          Complex.exp (-2 * Real.pi * Complex.I * ((j : ℂ) - (k : ℂ)) * (y : ℂ) / (M : ℂ)) =
      ∑ j ∈ Finset.range M,
        Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) * (ω₁ : ℂ) - (j : ℂ) * (ω₂ : ℂ))) * (M : ℂ) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_comm]
    have hinner :
        ∑ k ∈ Finset.range M, ∑ y ∈ Finset.range M,
          Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) * (ω₁ : ℂ) - (k : ℂ) * (ω₂ : ℂ))) *
            Complex.exp (-2 * Real.pi * Complex.I * ((j : ℂ) - (k : ℂ)) * (y : ℂ) / (M : ℂ)) =
        ∑ k ∈ Finset.range M,
          if j = k then
            Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) * (ω₁ : ℂ) - (k : ℂ) * (ω₂ : ℂ))) * (M : ℂ)
          else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [← Finset.mul_sum, dft_orthog hM (Finset.mem_range.mp hj) (Finset.mem_range.mp hk)]
      split_ifs <;> simp
    rw [hinner]
    simp [hj]
  rw [hswap, ← Finset.sum_mul]
  unfold amp
  have hcoeff : (1 / (M : ℂ) ^ 2) * (M : ℂ) = 1 / (M : ℂ) := by
    field_simp [hMC]
  calc
    (1 / (M : ℂ) ^ 2) *
      ((∑ j ∈ Finset.range M,
          Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) * (ω₁ : ℂ) - (j : ℂ) * (ω₂ : ℂ)))) *
        (M : ℂ))
      = ((1 / (M : ℂ) ^ 2) * (M : ℂ)) *
        ∑ j ∈ Finset.range M,
          Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) * (ω₁ : ℂ) - (j : ℂ) * (ω₂ : ℂ))) := by
        ring
    _ = (1 / (M : ℂ)) *
        ∑ j ∈ Finset.range M,
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (((ω₁ - ω₂ : ℝ) : ℂ) - (0 : ℕ) / (M : ℂ))) := by
        rw [hcoeff]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        push_cast
        ring

/-- Parseval identity for the discrete Fourier amplitudes: `∑_{y < M} ‖amp ω M y‖² = 1`. -/
theorem amp_parseval {M : ℕ} (hM : 0 < M) (ω : ℝ) :
    ∑ y ∈ Finset.range M, ‖amp ω M y‖ ^ 2 = 1 := by
  apply Complex.ofReal_injective
  push_cast
  have hterm : ∀ y : ℕ, ((‖amp ω M y‖ : ℂ) ^ 2) = amp ω M y * starRingEnd ℂ (amp ω M y) := by
    intro y
    exact (Complex.mul_conj' (amp ω M y)).symm
  simp_rw [hterm]
  rw [amp_inner hM ω ω, sub_self]
  exact amp_eq_one_of_sin_eq_zero 0 hM 0 (by simp)

/-- Cross-branch overlap identity:
`∑_{y < M} amp ω M y · conj (amp (1 - ω) M y) = amp (2 ω) M 0`. -/
theorem amp_overlap_eq {M : ℕ} (hM : 0 < M) (ω : ℝ) :
    ∑ y ∈ Finset.range M, amp ω M y * starRingEnd ℂ (amp (1 - ω) M y) = amp (2 * ω) M 0 := by
  rw [amp_inner hM ω (1 - ω)]
  have hsub : ω - (1 - ω) = 2 * ω - 1 := by ring
  rw [hsub, amp_sub_one_zero]

/-- Elementary complex norm-squared expansion `‖a - b‖² = ‖a‖² + ‖b‖² - 2 Re(a · conj b)`. -/
theorem norm_sub_sq_eq (a b : ℂ) :
    ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (a * starRingEnd ℂ b).re := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

/-- The `y = 0` term in the marked-probability sum equals `(amp ω M 0).im ^ 2`. -/
theorem zero_term_eq (ω : ℝ) (M : ℕ) :
    ‖amp ω M 0 - amp (1 - ω) M 0‖ ^ 2 / 4 = (amp ω M 0).im ^ 2 := by
  rw [amp_one_sub_zero, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Exact closed form for `levelFound ε i`:
`levelFound ε i = 1 / 2 - Re(amp (2 ω) (2^i) 0) / 2 - (Im(amp ω (2^i) 0))²`. -/
theorem levelFound_eq_closed (ε : ℝ) (i : ℕ) :
    let ω := Real.arcsin (Real.sqrt ε) / Real.pi
    levelFound ε i =
      1 / 2 - (amp (2 * ω) (2 ^ i) 0).re / 2 - (amp ω (2 ^ i) 0).im ^ 2 := by
  intro ω
  have hM : 0 < 2 ^ i := by positivity
  have h0mem : (0 : ℕ) ∈ Finset.range (2 ^ i) := Finset.mem_range.mpr hM
  have hfull :
      ∑ y ∈ Finset.range (2 ^ i), ‖amp ω (2 ^ i) y - amp (1 - ω) (2 ^ i) y‖ ^ 2 / 4 =
        1 / 2 - (amp (2 * ω) (2 ^ i) 0).re / 2 := by
    have hdiv :
        ∑ y ∈ Finset.range (2 ^ i), ‖amp ω (2 ^ i) y - amp (1 - ω) (2 ^ i) y‖ ^ 2 / 4 =
          (∑ y ∈ Finset.range (2 ^ i), ‖amp ω (2 ^ i) y - amp (1 - ω) (2 ^ i) y‖ ^ 2) / 4 := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul]
    rw [hdiv]
    simp_rw [norm_sub_sq_eq]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [amp_parseval hM ω, amp_parseval hM (1 - ω)]
    rw [← Complex.re_sum, amp_overlap_eq hM ω]
    ring
  have herase :
      ‖amp ω (2 ^ i) 0 - amp (1 - ω) (2 ^ i) 0‖ ^ 2 / 4 + levelFound ε i =
        ∑ y ∈ Finset.range (2 ^ i), ‖amp ω (2 ^ i) y - amp (1 - ω) (2 ^ i) y‖ ^ 2 / 4 :=
    Finset.add_sum_erase (Finset.range (2 ^ i))
      (fun y => ‖amp ω (2 ^ i) y - amp (1 - ω) (2 ^ i) y‖ ^ 2 / 4) h0mem
  rw [zero_term_eq, hfull] at herase
  linarith

/-- Exact closed form for `levelNone ε i`:
`levelNone ε i = 1 / 2 + Re(amp (2 ω) (2^i) 0) / 2 + (Im(amp ω (2^i) 0))²`. -/
theorem levelNone_eq_closed (ε : ℝ) (i : ℕ) :
    let ω := Real.arcsin (Real.sqrt ε) / Real.pi
    levelNone ε i =
      1 / 2 + (amp (2 * ω) (2 ^ i) 0).re / 2 + (amp ω (2 ^ i) 0).im ^ 2 := by
  intro ω
  rw [levelNone_eq_one_sub_levelFound, levelFound_eq_closed]
  ring

/-- Lower bound on `levelFound ε i` in terms of the overlap norm and `P0 = ‖amp ω (2^i) 0‖²`:
`levelFound ε i ≥ (2 - 2 ‖c‖ - 4 P0) / 4`. -/
theorem levelFound_ge_overlap_P0 (ε : ℝ) (i : ℕ) :
    let ω := Real.arcsin (Real.sqrt ε) / Real.pi
    let c := ∑ y ∈ Finset.range (2 ^ i), amp ω (2 ^ i) y * starRingEnd ℂ (amp (1 - ω) (2 ^ i) y)
    (2 - 2 * ‖c‖ - 4 * ‖amp ω (2 ^ i) 0‖ ^ 2) / 4 ≤ levelFound ε i := by
  intro ω c
  have hM : 0 < 2 ^ i := by positivity
  have hc : c = amp (2 * ω) (2 ^ i) 0 := amp_overlap_eq hM ω
  have hre : (amp (2 * ω) (2 ^ i) 0).re ≤ ‖c‖ := by
    rw [← hc]
    exact Complex.re_le_norm c
  have him : (amp ω (2 ^ i) 0).im ^ 2 ≤ ‖amp ω (2 ^ i) 0‖ ^ 2 := by
    have hsq := Complex.sq_norm_sub_sq_re (amp ω (2 ^ i) 0)
    nlinarith [sq_nonneg (amp ω (2 ^ i) 0).re]
  rw [levelFound_eq_closed]
  linarith

end U02C7
