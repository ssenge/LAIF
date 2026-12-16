import Mathlib
open Finset

/-!
# Smooth conductors, Theorem 3 and Lemmas 4 to 9 (cyclotomic conductors, module lattices)

## Statements

Scope. The lattice-theoretic and algorithmic statements of the written proof rest on the results of the
cited paper [1] (canonical filtration, slopes, Theorems A to D) and are taken as named hypotheses. What is
proved here: the number-theoretic and arithmetic content of Theorem 3 and Lemmas 4 to 9. The algorithms
themselves have no machine model here, so Theorem 3 is stated as cost arithmetic under the cost hypothesis
`ThmAOracleCost` (the cost bound of [1, Theorem A]); Theorem 3(b) is inherited from [1] and not restated.

Hypotheses (all `def ... : Prop` or explicit arguments, never `axiom`):
* `LinnikLeastPrime C L`   : Linnik's theorem [3, 4] (used in Lemma 9).
* `GammaUpperBound`        : `Γ(x+1) ≤ (x+1)^x`, `x ≥ 0` (used in Lemma 8).
* `DualTimesConductorIntegral O d` : `d · D_{F/Q}^{-1} ⊆ O` (different of `Q(ζ_d)`, [5]; used in Lemma 7).
* `ThmAOracleCost C' S`    : cost bound of [1, Theorem A] (used in Theorem 3).
* slope facts of [1] (Lemma 10.6, Theorem 10.7, canonical filtration) as explicit real or set hypotheses
  of `lemma5`, `lemma6a/b/c`, `lemma4b`, `lemma4d`.

Statements, by number of the written proof:
* Lemma 4(a): `rdCyc_le_totient`, `one_le_rdCyc`, `lemma4a_cF_bounds`, `lemma4a_cF_bounds'`
  (`1/N ≤ c_F² ≤ 2`), `cF_ratio_sq_le`, `log_cF_ratio_le` (`ln(c_F'/c_F) ≤ ½ ln r'`).
* Lemma 4(b): `slope_tensor`, `lemma4b`.   Lemma 4(c): `lemma4c_norm_bound`, `lemma4c_log_norm_le`.
* Lemma 4(d): `lemma4d_arith`, `log_rdF_sub_log_N`, `lemma4d` (`μmin(Res L) ≥ deg L - ln n`).
* Lemma 5: `lemma5`.   Lemma 6: `lemma6a`, `lemma6b_gap`, `lemma6b`, `lemma6c`.
* Lemma 7: `dual_inverse`, `sum_thetaPow`, `lemma7_place`, `lemma7_T_v`, `lemma7_symm`, `lemma7_bounds`,
  `lemma7_integral`, `dual_trace_integral`, `lemma7_db_mem`.
* Lemma 8: `amgm_trace`, `gaussian_packing_sum`, `lemma8_arith`, `lemma8`.
* Lemma 9: `exists_order_eq`, `lemma9_alg`, `lemma9`.
* Theorem 3(a): `mStar`, `log_mStar`, `log_mStar_le`, `log_mStar_ge`, `items_bound`, `two_n_le_mStar`,
  `steps_simplify`, `quasi_forward`, `quasi_backward`, `theorem3`.
* Non-vacuity: `lemma4a_content`, `lemma5_content`, `lemma7_content`, `lemma8_content`, `lemma9_content`,
  `theorem3_content`, `mStar_example`, `gammaUpper_content`, `linnik_content`,
  `dualTimesConductorIntegral_rat`.

-/

namespace CycB

/-! ## Part A. Root discriminant of Q(ζ_c) and the constants c_F (Lemma 4(a)) -/

/-- The root discriminant of `Q(ζ_c)` by the conductor-discriminant formula:
`rd = ∏_{p^e ∥ c} p^(e - 1/(p-1))`. -/
noncomputable def rdCyc (c : ℕ) : ℝ :=
  ∏ p ∈ c.primeFactors, (p : ℝ) ^ ((c.factorization p : ℝ) - 1 / ((p : ℝ) - 1))

lemma one_le_rdCyc (c : ℕ) : 1 ≤ rdCyc c := by
  unfold rdCyc
  calc (1 : ℝ) = ∏ _p ∈ c.primeFactors, (1 : ℝ) := by simp
    _ ≤ _ := by
      refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) ?_
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      have he : (1 : ℝ) ≤ (c.factorization p : ℝ) := by
        have h0 : 0 < c.factorization p :=
          Nat.Prime.factorization_pos_of_dvd hpp (by rintro rfl; simp at hp)
            (Nat.dvd_of_mem_primeFactors hp)
        exact_mod_cast h0
      apply Real.one_le_rpow (by linarith)
      have : 1 / ((p : ℝ) - 1) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      linarith

/-- Key real inequality `p^(1 - 1/(p-1)) ≤ p - 1` for `p ≥ 2`. -/
lemma rpow_aux (p : ℕ) (hp : 2 ≤ p) :
    (p : ℝ) ^ (1 - 1 / ((p : ℝ) - 1)) ≤ (p : ℝ) - 1 := by
  rcases Nat.eq_or_lt_of_le hp with h | h
  · subst h; norm_num
  · have hq : (2 : ℝ) ≤ (p : ℝ) - 1 := by
      have : (3 : ℝ) ≤ p := by exact_mod_cast h
      linarith
    set q : ℝ := (p : ℝ) - 1 with hqdef
    have hq0 : 0 < q := by linarith
    have hpq : (p : ℝ) = q + 1 := by rw [hqdef]; ring
    rw [hpq, Real.rpow_def_of_pos (by linarith)]
    conv_rhs => rw [← Real.exp_log hq0]
    apply Real.exp_le_exp.mpr
    have h1 : Real.log (1 + 1 / q) ≤ 1 / q := by
      have := Real.log_le_sub_one_of_pos (x := 1 + 1 / q) (by positivity)
      linarith
    have h2 : 1 ≤ Real.log (q + 1) := by
      have e3 : Real.exp 1 < 3 := by
        have := Real.exp_one_lt_d9; linarith
      have : Real.exp 1 ≤ q + 1 := by linarith
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (q + 1) := Real.log_le_log (Real.exp_pos 1) this
    have h3 : Real.log (q + 1) = Real.log q + Real.log (1 + 1 / q) := by
      rw [← Real.log_mul hq0.ne' (by positivity)]
      congr 1; field_simp
    have h4 : q * Real.log (1 + 1 / q) ≤ 1 := by
      calc q * Real.log (1 + 1 / q) ≤ q * (1 / q) := by gcongr
        _ = 1 := by field_simp
    have : (1 - 1 / q) * Real.log (q + 1) ≤ Real.log q := by
      have e1 : (1 - 1 / q) * Real.log (q + 1) = Real.log (q + 1) - Real.log (q + 1) / q := by ring
      rw [e1]
      have : Real.log (q + 1) / q = Real.log q / q + Real.log (1 + 1 / q) / q := by
        rw [h3]; ring
      have h5 : Real.log (1 + 1 / q) / q * q ≤ 1 / q := by
        rw [div_mul_cancel₀ _ hq0.ne']; exact h1
      have : Real.log (q + 1) / q * q = Real.log (q + 1) := div_mul_cancel₀ _ hq0.ne'
      nlinarith [h4, h2, h3, mul_pos hq0 hq0]
    linarith

/-- `rd(Q(ζ_c)) ≤ φ(c) = n` (proof of Lemma 4(a): `(p/(p-1))^(p-1) < e ≤ p`). -/
lemma rdCyc_le_totient (c : ℕ) (hc : c ≠ 0) : rdCyc c ≤ (c.totient : ℝ) := by
  rw [Nat.totient_eq_prod_factorization hc]
  unfold rdCyc
  rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
  refine Finset.prod_le_prod₀ (fun p hp => by positivity) ?_
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have he : 0 < c.factorization p :=
    Nat.Prime.factorization_pos_of_dvd hpp hc (Nat.dvd_of_mem_primeFactors hp)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have hp1 : 1 ≤ p := hpp.one_lt.le
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp1]
  have hexp : ((c.factorization p : ℕ) : ℝ) - 1 / ((p : ℝ) - 1)
      = ((c.factorization p - 1 : ℕ) : ℝ) + (1 - 1 / ((p : ℝ) - 1)) := by
    rw [Nat.cast_sub he]; push_cast; ring
  rw [hexp, Real.rpow_add hp0, Real.rpow_natCast]
  push_cast
  exact mul_le_mul_of_nonneg_left (rpow_aux p hpp.two_le) (by positivity)

/-! ## Part A2. The constants `c_F` and Lemma 4(a) -/

/-- Root discriminant `rd_F = |Δ_F|^(1/N)` from `D = |Δ_F|` and `N = [F:Q]`. -/
noncomputable def rdF (D N : ℕ) : ℝ := (D : ℝ) ^ (1 / (N : ℝ))

/-- `c_F = (|Δ_F| / N^N)^(1/(2N))`. -/
noncomputable def cF (D N : ℕ) : ℝ := ((D : ℝ) / (N : ℝ) ^ N) ^ (1 / (2 * (N : ℝ)))

lemma rdF_nonneg (D N : ℕ) : 0 ≤ rdF D N := Real.rpow_nonneg (Nat.cast_nonneg _) _

lemma cF_nonneg (D N : ℕ) : 0 ≤ cF D N :=
  Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) _

/-- `c_F² = rd_F / N_F`. -/
lemma cF_sq (D N : ℕ) (hN : 0 < N) : cF D N ^ 2 = rdF D N / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold cF rdF
  rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (Nat.cast_nonneg _) (by positivity))]
  have : (1 / (2 * (N : ℝ))) * (((2 : ℕ) : ℝ)) = 1 / N := by push_cast; field_simp
  rw [this, Real.div_rpow (Nat.cast_nonneg _) (by positivity)]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN'.le]
  have : (N : ℝ) * (1 / (N : ℝ)) = 1 := by field_simp
  rw [this, Real.rpow_one]

/-- Tower inequality for root discriminants: `|Δ_F'|^{r'} ≤ |Δ_F|` and `N = r' N'` give
`rd_F' ≤ rd_F`. -/
lemma rdF_mono (D' D N' r : ℕ) (hN' : 0 < N') (hr : 0 < r) (h : D' ^ r ≤ D) :
    rdF D' N' ≤ rdF D (r * N') := by
  unfold rdF
  have hN'r : (0 : ℝ) < N' := by exact_mod_cast hN'
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  have h1 : ((D' : ℝ)) ^ (1 / (N' : ℝ)) = (((D' : ℝ)) ^ r) ^ (1 / ((r * N' : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    push_cast
    field_simp
  rw [h1]
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  exact_mod_cast h

/-- `rd_F ≥ 1` for an integer discriminant `D ≥ 1`. -/
lemma one_le_rdF (D N : ℕ) (hD : 1 ≤ D) : 1 ≤ rdF D N :=
  Real.one_le_rpow (by exact_mod_cast hD) (by positivity)

/-- **Lemma 4(a), numerical part.** For a field `F ⊆ Q(ζ_d)^+` of degree `N` with `|Δ_F| = D`, where
`[Q(ζ_d) : F] = 2`, `D² ∣ |Δ_{Q(ζ_d)}|` and `rd_{Q(ζ_d)} = rdCyc d` (conductor-discriminant formula):
`1/N ≤ c_F² ≤ 2`. -/
theorem lemma4a_cF_bounds (D N d Dd : ℕ) (hN : 0 < N) (hD : 1 ≤ D) (hd : 3 ≤ d)
    (h2N : d.totient = 2 * N) (hdiv : D ^ 2 ≤ Dd) (hDd : rdF Dd (d.totient) = rdCyc d) :
    1 / (N : ℝ) ≤ cF D N ^ 2 ∧ cF D N ^ 2 ≤ 2 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [cF_sq D N hN]
  have hmono := rdF_mono D Dd N 2 hN (by norm_num) hdiv
  rw [← h2N] at hmono
  have hle : rdF D N ≤ 2 * N := by
    have h1 := rdCyc_le_totient d (by omega)
    have h2 : (d.totient : ℝ) = 2 * N := by exact_mod_cast h2N
    linarith [hDd ▸ hmono]
  constructor
  · rw [div_le_div_iff_of_pos_right hN']
    exact one_le_rdF D N hD
  · rw [div_le_iff₀ hN']; linarith

/-- The same, in the form `N^(-1/2) ≤ c_F ≤ √2`. -/
theorem lemma4a_cF_bounds' (D N d Dd : ℕ) (hN : 0 < N) (hD : 1 ≤ D) (hd : 3 ≤ d)
    (h2N : d.totient = 2 * N) (hdiv : D ^ 2 ≤ Dd) (hDd : rdF Dd (d.totient) = rdCyc d) :
    1 / Real.sqrt N ≤ cF D N ∧ cF D N ≤ Real.sqrt 2 := by
  obtain ⟨h1, h2⟩ := lemma4a_cF_bounds D N d Dd hN hD hd h2N hdiv hDd
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hc := cF_nonneg D N
  constructor
  · rw [one_div, ← Real.sqrt_inv, ← Real.sqrt_sq hc]
    exact Real.sqrt_le_sqrt (by simpa [one_div] using h1)
  · rw [← Real.sqrt_sq hc]; exact Real.sqrt_le_sqrt h2

/-- The bottom field `Q`: `c_Q = 1`. -/
lemma cF_rat : cF 1 1 = 1 := by simp [cF]

/-- **Lemma 4(a), ratio bound.** For `F' ⊂ F` with `N = r' N'`, `|Δ_F'|^{r'} ≤ |Δ_F|`:
`(c_F'/c_F)² ≤ r'`. -/
theorem cF_ratio_sq_le (D' D N' r : ℕ) (hN' : 0 < N') (hr : 0 < r) (hD : 1 ≤ D)
    (h : D' ^ r ≤ D) : (cF D' N' / cF D (r * N')) ^ 2 ≤ r := by
  have hN'r : (0 : ℝ) < N' := by exact_mod_cast hN'
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  have hNN : 0 < r * N' := Nat.mul_pos hr hN'
  have hmono := rdF_mono D' D N' r hN' hr h
  have hrd : 1 ≤ rdF D (r * N') := one_le_rdF D _ hD
  rw [div_pow, cF_sq D' N' hN', cF_sq D _ hNN]
  push_cast
  rw [div_div_div_eq, div_le_iff₀ (by positivity)]
  have : rdF D' N' * (↑r * ↑N') ≤ (r : ℝ) * (rdF D (r * N') * N') := by nlinarith [mul_pos hrr hN'r]
  linarith

/-- **Lemma 4(a), consequence.** `ln (c_F'/c_F) ≤ ½ ln r'`. -/
theorem log_cF_ratio_le (D' D N' r : ℕ) (hN' : 0 < N') (hr : 0 < r) (hD : 1 ≤ D) (hD' : 1 ≤ D')
    (h : D' ^ r ≤ D) : Real.log (cF D' N' / cF D (r * N')) ≤ Real.log r / 2 := by
  have hNN : 0 < r * N' := Nat.mul_pos hr hN'
  have hpos : 0 < cF D' N' / cF D (r * N') := by
    have h1 : 0 < cF D' N' := by
      have := cF_sq D' N' hN'
      have h0 : 0 < cF D' N' ^ 2 := by
        rw [this]; exact div_pos (lt_of_lt_of_le one_pos (one_le_rdF D' N' hD')) (by exact_mod_cast hN')
      exact lt_of_le_of_ne (cF_nonneg _ _) (fun e => by rw [← e] at h0; simp at h0)
    have h2 : 0 < cF D (r * N') := by
      have := cF_sq D (r * N') hNN
      have h0 : 0 < cF D (r * N') ^ 2 := by
        rw [this]; exact div_pos (lt_of_lt_of_le one_pos (one_le_rdF D _ hD)) (by exact_mod_cast hNN)
      exact lt_of_le_of_ne (cF_nonneg _ _) (fun e => by rw [← e] at h0; simp at h0)
    exact div_pos h1 h2
  have h2 := cF_ratio_sq_le D' D N' r hN' hr hD h
  have : Real.log ((cF D' N' / cF D (r * N')) ^ 2) ≤ Real.log r :=
    Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at this
  push_cast at this
  linarith

/-! ## Part B. Lemma 4(d): the lower slope bound for rank-one lattices -/

/-- Arithmetic of Lemma 4(d): from `c_F ≤ √2`, `c_F' ≥ N_F'^(-1/2)`, `N_F, N_F' ≤ n/2` one gets
`-2 ln c_F + ln c_F' - ½ ln N_F ≥ -ln n`. -/
theorem lemma4d_arith (a b N N' n : ℝ) (hN : 1 ≤ N) (hN' : 1 ≤ N') (hNn : N ≤ n / 2)
    (hN'n : N' ≤ n / 2) (ha : 0 < a) (hb : 0 < b) (h1 : a ^ 2 ≤ 2) (h2 : 1 / N' ≤ b ^ 2) :
    -Real.log n ≤ -2 * Real.log a + Real.log b - Real.log N / 2 := by
  have hn : 0 < n := by linarith
  have e1 : 2 * Real.log a ≤ Real.log 2 := by
    have := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at this; push_cast at this; linarith
  have e2 : -Real.log N' ≤ 2 * Real.log b := by
    have := Real.log_le_log (by positivity) h2
    rw [Real.log_pow, one_div, Real.log_inv] at this
    push_cast at this; exact this
  have e3 : Real.log N ≤ Real.log (n / 2) := Real.log_le_log (by linarith) hNn
  have e4 : Real.log N' ≤ Real.log (n / 2) := Real.log_le_log (by linarith) hN'n
  have e5 : Real.log (n / 2) = Real.log n - Real.log 2 := Real.log_div hn.ne' (by norm_num)
  linarith

/-- The dual of a rank-one lattice: `ln rd_F - ln N_F = 2 ln c_F` (degree of the dual lattice is
`-deg L + 2 ln c_F`). -/
lemma log_rdF_sub_log_N (D N : ℕ) (hN : 0 < N) (hD : 1 ≤ D) :
    Real.log (rdF D N) - Real.log N = 2 * Real.log (cF D N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hrd : 0 < rdF D N := lt_of_lt_of_le one_pos (one_le_rdF D N hD)
  have hc : 0 < cF D N := by
    have h0 : 0 < cF D N ^ 2 := by rw [cF_sq D N hN]; positivity
    exact lt_of_le_of_ne (cF_nonneg _ _) (fun e => by rw [← e] at h0; simp at h0)
  rw [← Real.log_div hrd.ne' hN'.ne', ← cF_sq D N hN, Real.log_pow]; push_cast; ring

/-- **Lemma 4(d), slope chain.** `μ`-data of the proof, as reals: `μmin_Z (Res L) = -μmax_Z((Res L)^∨)`,
`μmax_Z((Res L)^∨) ≤ -deg L + 2 ln c_F + ½ ln N_F` (Lemma 4(c) for `F' = Q`, applied to the dual lattice
of degree `-deg L + 2 ln c_F`), and the slope over `O'` exceeds the slope over `Z` by `ln c_F'`
(Lemma 4(a)). Then `μmin(Res L) ≥ deg L - 2 ln c_F + ln c_F' - ½ ln N_F ≥ deg L - ln n`. -/
theorem lemma4d (degL lnc lncP lnN lnn muMinZ muMaxDualZ muMinRes : ℝ)
    (hdual : muMinZ = -muMaxDualZ) (hc : muMaxDualZ ≤ -degL + 2 * lnc + lnN / 2)
    (hshift : muMinZ + lncP ≤ muMinRes)
    (harith : -lnn ≤ -2 * lnc + lncP - lnN / 2) :
    degL - 2 * lnc + lncP - lnN / 2 ≤ muMinRes ∧ degL - lnn ≤ muMinRes := by
  constructor <;> linarith

/-! ## Part C. Lemma 4(c), 5, 6: slopes and saturated rank-one submodules -/

/-- **Lemma 4(c), norm bound.** At a place `v` above `v'`, `h_v(y_v,y_v) ≤ Σ_w h_w(y_w,y_w) = r' h'_{v'}(y,y)`
with `h' = (1/r') Σ_w h_w`; hence `‖f‖_v ≤ √r'` and `ln ‖f‖_v ≤ ½ ln r'`. -/
theorem lemma4c_norm_bound {r : ℕ} (hr : 0 < r) (x : Fin r → ℝ) (hx : ∀ w, 0 ≤ x w) (v : Fin r) :
    x v ≤ (r : ℝ) * ((1 / (r : ℝ)) * ∑ w, x w) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  rw [← mul_assoc, mul_one_div_cancel hr'.ne', one_mul]
  exact Finset.single_le_sum (fun w _ => hx w) (Finset.mem_univ v)

theorem lemma4c_log_norm_le {r : ℕ} (hr : 0 < r) (x h' : ℝ) (hx : 0 < x) (hle : x ≤ (r : ℝ) * h')
    (hh : 0 < h') : Real.log (Real.sqrt (x / h')) ≤ Real.log r / 2 := by
  rw [Real.log_sqrt (by positivity)]
  have : x / h' ≤ r := by rw [div_le_iff₀ hh]; linarith
  have := Real.log_le_log (by positivity) this
  linarith

section Rank1
variable {O V : Type*} (F : Type*) [CommRing O] [Field F] [Algebra O F] [AddCommGroup V]
  [Module O V] [Module F V] [IsScalarTower O F V]

/-- `ℓ` is saturated in the lattice `M`: `ℓ = M ∩ F·ℓ`. -/
def Saturated (M ℓ : Submodule O V) : Prop :=
  (ℓ : Set V) = (M : Set V) ∩ (Submodule.span F (ℓ : Set V) : Set V)

/-- `ℓ` has rank one: `F·ℓ` is a line. -/
def IsLine (ℓ : Set V) : Prop := Module.finrank F (Submodule.span F ℓ) = 1

omit [Algebra O F] [Module O V] [IsScalarTower O F V] in
lemma span_eq_of_line {A B : Set V} (hAB : Submodule.span F A ≤ Submodule.span F B)
    (hB : IsLine F B) (hA : ∃ x ∈ A, x ≠ 0) : Submodule.span F A = Submodule.span F B := by
  have hfin : Module.Finite F (Submodule.span F B) :=
    Module.finite_of_finrank_pos (by unfold IsLine at hB; omega)
  have hne : Submodule.span F A ≠ ⊥ := by
    obtain ⟨x, hx, hx0⟩ := hA
    intro h
    have : x ∈ Submodule.span F A := Submodule.subset_span hx
    rw [h] at this
    exact hx0 (by simpa using this)
  apply Submodule.eq_of_le_of_finrank_le hAB
  have h1 : Module.finrank F (Submodule.span F A) ≠ 0 := by
    intro h
    haveI : Module.Finite F (Submodule.span F A) := Submodule.finiteDimensional_of_le hAB
    exact hne (Submodule.finrank_eq_zero.mp h)
  unfold IsLine at hB
  omega

/-- **Lemma 5 (rank-one submodules from the first term).** `X1` is the first term of the canonical filtration
of `Res M` (a nonzero subgroup of `M`), `μ1 = μ(X1)`, `ρ = ½ ln r'`, `deg` the degree of
submodules. The slope facts of the proof enter as hypotheses: `hex` (since `μmax(M) ≥ μ1 - ρ > 0`, `M` has a
saturated rank-one submodule of positive degree), `hzero` ([1, Lemma 10.6] for the composite `X1 ⊗ O → M/ℓ`,
`deg (M/ℓ) = -deg ℓ`, which vanishes unless `X1 ⊆ ℓ`) and `hmap` ([1, Lemma 10.6] for `X1 ⊗ O → ℓ`). -/
theorem lemma5 (M : Submodule O V) (X1 : AddSubgroup V) (hX1M : (X1 : Set V) ⊆ M) (hX1ne : X1 ≠ ⊥)
    (deg : Submodule O V → ℝ) (μ1 ρ : ℝ) (hμ : ρ < μ1)
    (hex : ∃ ℓ0 : Submodule O V, ℓ0 ≤ M ∧ Saturated F M ℓ0 ∧ IsLine F (ℓ0 : Set V) ∧ 0 < deg ℓ0)
    (hzero : ∀ ℓ : Submodule O V, ℓ ≤ M → Saturated F M ℓ → IsLine F (ℓ : Set V) →
      ¬ (X1 : Set V) ⊆ ℓ → μ1 - ρ ≤ -deg ℓ)
    (hmap : ∀ ℓ : Submodule O V, ℓ ≤ M → Saturated F M ℓ → IsLine F (ℓ : Set V) →
      (X1 : Set V) ⊆ ℓ → μ1 - ρ ≤ deg ℓ) :
    IsLine F (X1 : Set V) ∧
    ∃ ℓ0 : Submodule O V, ℓ0 ≤ M ∧ Saturated F M ℓ0 ∧ IsLine F (ℓ0 : Set V) ∧
      (X1 : Set V) ⊆ ℓ0 ∧ (ℓ0 : Set V) = (M : Set V) ∩ (Submodule.span F (X1 : Set V) : Set V) ∧
      μ1 - ρ ≤ deg ℓ0 := by
  obtain ⟨ℓ0, h0M, hsat, hline, hpos⟩ := hex
  have hsub : (X1 : Set V) ⊆ ℓ0 := by
    by_contra hn
    have := hzero ℓ0 h0M hsat hline hn
    linarith
  have hx : ∃ x ∈ (X1 : Set V), x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hX1ne ((AddSubgroup.eq_bot_iff_forall _).mpr fun x hx => hcon x hx)
  have heq := span_eq_of_line F (Submodule.span_mono hsub) hline hx
  refine ⟨?_, ℓ0, h0M, hsat, hline, hsub, ?_, hmap ℓ0 h0M hsat hline hsub⟩
  · unfold IsLine; rw [heq]; exact hline
  · rw [heq]; exact hsat

end Rank1

/-! ## Part C2. Lemma 6: the rank-one branch -/

/-- **Lemma 6(a).** With `deg M = 0`, `deg(M/ℓ0) = -D0`, Lemma 4(c) for the rank-one lattice `M/ℓ0`
(`μmax = deg`) and Lemma 4(d) for `ℓ0`:
`μmax(Res(M/ℓ0)) ≤ -D0 + ½ ln r'` and `μmin(Res ℓ0) ≥ D0 - ln n`. -/
theorem lemma6a (D0 degM degQuot lnr lnn muMaxResQuot muMinResL : ℝ)
    (hM : degM = 0) (hq : degQuot = degM - D0)
    (h4c : muMaxResQuot ≤ degQuot + lnr / 2) (h4d : D0 - lnn ≤ muMinResL) :
    muMaxResQuot ≤ -D0 + lnr / 2 ∧ D0 - lnn ≤ muMinResL := by
  refine ⟨?_, h4d⟩
  rw [hq, hM] at h4c; linarith

/-- **Lemma 6(b), arithmetic.** `D0 > ½ ln n + ¼ ln r' + 3/16` gives a gap larger than `3/8`. -/
theorem lemma6b_gap (D0 lnn lnr muMin muMax : ℝ) (hD0 : lnn / 2 + lnr / 4 + 3 / 16 < D0)
    (hmin : D0 - lnn ≤ muMin) (hmax : muMax ≤ -D0 + lnr / 2) : 3 / 8 < muMin - muMax := by
  linarith

/-- **Lemma 6(b).** [1, Theorem 10.7] (a saturated submodule whose minimal slope exceeds the maximal slope of
the quotient is a term of the canonical filtration) is the hypothesis `h107`; the slopes of the polygon next to
its rank satisfy `sBefore ≥ μmin(Res ℓ0)`, `sAfter ≤ μmax(Res M / Res ℓ0)`. -/
theorem lemma6b (D0 lnn lnr muMin muMax sBefore sAfter : ℝ) (isTerm : Prop)
    (hD0 : lnn / 2 + lnr / 4 + 3 / 16 < D0) (hmin : D0 - lnn ≤ muMin) (hmax : muMax ≤ -D0 + lnr / 2)
    (h107 : muMax < muMin → isTerm) (hb : muMin ≤ sBefore) (ha : sAfter ≤ muMax) :
    isTerm ∧ 3 / 8 < sBefore - sAfter := by
  have := lemma6b_gap D0 lnn lnr muMin muMax hD0 hmin hmax
  exact ⟨h107 (by linarith), by linarith⟩

section Rank1b
variable {O V : Type*} (F : Type*) [CommRing O] [Field F] [Algebra O F] [AddCommGroup V]
  [Module O V] [Module F V] [IsScalarTower O F V]

/-- **Lemma 6(c).** `W` is a chain of terms (subgroups of `M`, a chain for inclusion) containing every term
whose adjacent slopes differ by more than `3/8` (`isTerm`, `gap`); `Y1` is its least nonzero element;
`μ(Y1) ≤ μmax(Res M) = μ1`; `κ ≥ 0`, `ln n ≥ 0`, `ln r' ≥ 0`.
Hypotheses `hex, hzero, hmap` are those of Lemma 5; `h6b` is Lemma 6(b).
Conclusion: `ℓ = M ∩ F·Y1` is saturated of rank one and `deg ℓ > κ`. -/
theorem lemma6c (M : Submodule O V) (X1 Y1 : AddSubgroup V) (hX1M : (X1 : Set V) ⊆ M)
    (hX1ne : X1 ≠ ⊥) (W : Set (AddSubgroup V)) (hWchain : IsChain (· ≤ ·) W) (hY1W : Y1 ∈ W)
    (hY1ne : Y1 ≠ ⊥) (hY1min : ∀ T ∈ W, T ≠ ⊥ → Y1 ≤ T)
    (isTerm : AddSubgroup V → Prop) (gap : AddSubgroup V → ℝ)
    (hWall : ∀ T, isTerm T → 3 / 8 < gap T → T ∈ W)
    (deg : Submodule O V → ℝ) (μ1 μY κ lnn lnr : ℝ) (hκ : 0 ≤ κ) (hn : 0 ≤ lnn) (hr : 0 ≤ lnr)
    (hμY : μY ≤ μ1) (hYbig : κ + lnn / 2 + lnr + 1 < μY)
    (hex : ∃ ℓ0 : Submodule O V, ℓ0 ≤ M ∧ Saturated F M ℓ0 ∧ IsLine F (ℓ0 : Set V) ∧ 0 < deg ℓ0)
    (hzero : ∀ ℓ : Submodule O V, ℓ ≤ M → Saturated F M ℓ → IsLine F (ℓ : Set V) →
      ¬ (X1 : Set V) ⊆ ℓ → μ1 - lnr / 2 ≤ -deg ℓ)
    (hmap : ∀ ℓ : Submodule O V, ℓ ≤ M → Saturated F M ℓ → IsLine F (ℓ : Set V) →
      (X1 : Set V) ⊆ ℓ → μ1 - lnr / 2 ≤ deg ℓ)
    (h6b : ∀ ℓ : Submodule O V, ℓ ≤ M → Saturated F M ℓ → IsLine F (ℓ : Set V) →
      lnn / 2 + lnr / 4 + 3 / 16 < deg ℓ → isTerm ℓ.toAddSubgroup ∧ 3 / 8 < gap ℓ.toAddSubgroup) :
    ∃ ℓ : Submodule O V, ℓ ≤ M ∧ Saturated F M ℓ ∧ IsLine F (ℓ : Set V) ∧
      (ℓ : Set V) = (M : Set V) ∩ (Submodule.span F (Y1 : Set V) : Set V) ∧ κ < deg ℓ := by
  have hμ : lnr / 2 < μ1 := by linarith
  obtain ⟨-, ℓ0, h0M, hsat, hline, -, -, hD0⟩ :=
    lemma5 F M X1 hX1M hX1ne deg μ1 (lnr / 2) hμ hex hzero hmap
  have hDbig : lnn / 2 + lnr / 4 + 3 / 16 < deg ℓ0 := by linarith
  obtain ⟨hT, hg⟩ := h6b ℓ0 h0M hsat hline hDbig
  have hℓW : ℓ0.toAddSubgroup ∈ W := hWall _ hT hg
  have hℓne : ∃ x ∈ (ℓ0 : Set V), x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : Submodule.span F (ℓ0 : Set V) = ⊥ := by
      rw [Submodule.span_eq_bot]; intro x hx; exact hcon x hx
    unfold IsLine at hline
    rw [this] at hline; simp at hline
  have hℓbot : ℓ0.toAddSubgroup ≠ ⊥ := by
    intro h
    obtain ⟨x, hx, hx0⟩ := hℓne
    have : x ∈ ℓ0.toAddSubgroup := hx
    rw [h] at this; exact hx0 (by simpa using this)
  have hYℓ : Y1 ≤ ℓ0.toAddSubgroup := hY1min _ hℓW hℓbot
  have hY1x : ∃ x ∈ (Y1 : Set V), x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hY1ne ((AddSubgroup.eq_bot_iff_forall _).mpr fun x hx => hcon x hx)
  have heq := span_eq_of_line F (Submodule.span_mono (show (Y1 : Set V) ⊆ ℓ0 from hYℓ)) hline hY1x
  refine ⟨ℓ0, h0M, hsat, hline, ?_, by linarith⟩
  rw [heq]; exact hsat

end Rank1b

/-! ## Part D. Lemma 7: descent of forms -/

section Lemma7
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] {r : ℕ}

/-- `θ^j` acting on `Res M = ⊕_w M_w` (place `w` above `v'`), where `θ` acts on `M_w` by the scalar `θ_w`. -/
def thetaPow (θ : Fin r → K) (j : ℕ) (x : Fin r → W) : Fin r → W := fun w => θ w ^ j • x w

/-- Projection `x ↦ x_v` of `Res M` to the summand `M_v`. -/
def proj (v : Fin r) (x : Fin r → W) : Fin r → W := Pi.single v (x v)

/-- Inverse matrices: `Tr_{F/F'}(b_j θ^i) = δ_{ij}` (`Σ_w σ_w(b_j) θ_w^i = δ_ij`) gives
`Σ_j σ_v(b_j) θ_w^j = δ_{vw}`. -/
lemma dual_inverse (θ : Fin r → K) (b : Fin r → Fin r → K)
    (hdual : ∀ i j : Fin r, ∑ w, b j w * θ w ^ (i : ℕ) = if i = j then 1 else 0) (v w : Fin r) :
    ∑ j : Fin r, b j v * θ w ^ (j : ℕ) = if v = w then 1 else 0 := by
  let B : Matrix (Fin r) (Fin r) K := Matrix.of fun j w => b j w
  let Θ : Matrix (Fin r) (Fin r) K := Matrix.of fun w i => θ w ^ (i : ℕ)
  have h1 : B * Θ = 1 := by
    ext j i
    simp only [Matrix.mul_apply, B, Θ, Matrix.of_apply, Matrix.one_apply]
    rw [hdual i j]
    by_cases h : i = j <;> simp [h, Ne.symm]
  have h2 : Θ * B = 1 := mul_eq_one_comm.mp h1
  have h3 := congrFun (congrFun h2 w) v
  simp only [Matrix.mul_apply, B, Θ, Matrix.of_apply, Matrix.one_apply] at h3
  have h4 : ∑ j : Fin r, b j v * θ w ^ (j : ℕ) = ∑ j : Fin r, θ w ^ (j : ℕ) * b j v :=
    Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  rw [h4, h3]; by_cases h : w = v <;> simp [h, Ne.symm]

/-- `Σ_j σ_v(b_j) θ^j x = x_v`. -/
lemma sum_thetaPow (θ : Fin r → K) (b : Fin r → Fin r → K)
    (hdual : ∀ i j : Fin r, ∑ w, b j w * θ w ^ (i : ℕ) = if i = j then 1 else 0)
    (x : Fin r → W) (v : Fin r) :
    ∑ j : Fin r, b j v • thetaPow θ j x = proj v x := by
  funext w
  simp only [Finset.sum_apply, Pi.smul_apply, thetaPow, proj, smul_smul]
  rw [← Finset.sum_smul]
  have : ∑ j : Fin r, b j v * θ w ^ (j : ℕ) = if v = w then 1 else 0 := dual_inverse θ b hdual v w
  rw [this]
  by_cases h : v = w
  · subst h; simp
  · simp [h, Pi.single_apply, Ne.symm h]

/-- **Lemma 7, place formula.** For a `K`-bilinear `T'` (the component `T'_{v'}` on `⊕_w M_w`),
`Σ_{j,l} σ_v(b_j) σ_v(b_l) T'(θ^j x, θ^l y) = T'(x_v, y_v)`; hence `σ_v T(x,y) = d² T'_{v'}(x_v, y_v)`. -/
theorem lemma7_place (θ : Fin r → K) (b : Fin r → Fin r → K)
    (hdual : ∀ i j : Fin r, ∑ w, b j w * θ w ^ (i : ℕ) = if i = j then 1 else 0)
    (T' : (Fin r → W) →ₗ[K] (Fin r → W) →ₗ[K] K) (x y : Fin r → W) (v : Fin r) :
    ∑ j : Fin r, ∑ l : Fin r, b j v * b l v * T' (thetaPow θ j x) (thetaPow θ l y)
      = T' (proj v x) (proj v y) := by
  rw [← sum_thetaPow θ b hdual x v, ← sum_thetaPow θ b hdual y v]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The descent form `T(x,y) = d² Σ_{j,l} T'(θ^j x, θ^l y) b_j b_l` (value in `K`; `bj j` is the dual basis
element evaluated at the fixed place, or an element of `F` in the global statement). -/
def descent (d : K) (b : Fin r → K) (T' : (Fin r → W) →ₗ[K] (Fin r → W) →ₗ[K] K) (θ : Fin r → K)
    (x y : Fin r → W) : K :=
  d ^ 2 * ∑ j : Fin r, ∑ l : Fin r, T' (thetaPow θ j x) (thetaPow θ l y) * (b j * b l)

/-- **Lemma 7, `T_v = d² T'_{v'}|M_v`.** -/
theorem lemma7_T_v (θ : Fin r → K) (b : Fin r → Fin r → K) (d : K)
    (hdual : ∀ i j : Fin r, ∑ w, b j w * θ w ^ (i : ℕ) = if i = j then 1 else 0)
    (T' : (Fin r → W) →ₗ[K] (Fin r → W) →ₗ[K] K) (x y : Fin r → W) (v : Fin r) :
    descent d (fun j => b j v) T' θ x y = d ^ 2 * T' (proj v x) (proj v y) := by
  unfold descent
  rw [← lemma7_place θ b hdual T' x y v]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

/-- **Lemma 7, symmetry.** `T'` symmetric implies `T` symmetric. -/
theorem lemma7_symm (θ : Fin r → K) (b : Fin r → K) (d : K)
    (T' : (Fin r → W) →ₗ[K] (Fin r → W) →ₗ[K] K) (hsymm : ∀ x y, T' x y = T' y x) (x y : Fin r → W) :
    descent d b T' θ x y = descent d b T' θ y x := by
  unfold descent
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [hsymm, mul_comm (b l) (b j)]

/-- **Lemma 7, bounds.** If `c1 h' ≤ T' ≤ c2 h'` on `x_v` with `h'_{v'}(x_v,x_v) = (1/r') h_v(x_v,x_v)`, then
`(d² c1/r') h ≤ T_v ≤ (d² c2/r') h`. -/
theorem lemma7_bounds (d c1 c2 hv Tp : ℝ) (rr : ℕ) (hr : 0 < rr)
    (h1 : c1 * ((1 / (rr : ℝ)) * hv) ≤ Tp) (h2 : Tp ≤ c2 * ((1 / (rr : ℝ)) * hv)) :
    d ^ 2 * c1 / rr * hv ≤ d ^ 2 * Tp ∧ d ^ 2 * Tp ≤ d ^ 2 * c2 / rr * hv := by
  have hd : 0 ≤ d ^ 2 := sq_nonneg d
  have e1 : d ^ 2 * c1 / rr * hv = d ^ 2 * (c1 * ((1 / (rr : ℝ)) * hv)) := by ring
  have e2 : d ^ 2 * c2 / rr * hv = d ^ 2 * (c2 * ((1 / (rr : ℝ)) * hv)) := by ring
  rw [e1, e2]
  exact ⟨mul_le_mul_of_nonneg_left h1 hd, mul_le_mul_of_nonneg_left h2 hd⟩

end Lemma7

section Lemma7Int
/-- **Lemma 7, integrality.** If `d b_j ∈ O` and the values `T'(θ^j x, θ^l y)` lie in `O' ⊆ O`
then `d² Σ T' b_j b_l ∈ O`. -/
theorem lemma7_integral {F : Type*} [Field F] (O : Subring F) {r : ℕ} (d : F) (b : Fin r → F)
    (hb : ∀ j, d * b j ∈ O) (u : Fin r → Fin r → F) (hu : ∀ j l, u j l ∈ O) :
    d ^ 2 * ∑ j : Fin r, ∑ l : Fin r, u j l * (b j * b l) ∈ O := by
  have : d ^ 2 * ∑ j : Fin r, ∑ l : Fin r, u j l * (b j * b l)
      = ∑ j : Fin r, ∑ l : Fin r, u j l * ((d * b j) * (d * b l)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
  rw [this]
  exact O.sum_mem fun j _ => O.sum_mem fun l _ => O.mul_mem (hu j l) (O.mul_mem (hb j) (hb l))

end Lemma7Int

section Different
variable {F' F : Type*} [Field F'] [Field F] [Algebra F' F] [Algebra ℚ F'] [Algebra ℚ F]
  [IsScalarTower ℚ F' F] [FiniteDimensional ℚ F'] [FiniteDimensional F' F]

/-- **Classical fact** ([5], Washington, Introduction to Cyclotomic Fields: the
different of `Q(ζ_d)` is generated by `Φ_d'(ζ_d)`, which divides `d`; so `d · D_{F/Q}^{-1} ⊆ O` for a subfield
`F ⊆ Q(ζ_d)`): every `x ∈ F` with `Tr_{F/Q}(x O) ⊆ Z` satisfies `d x ∈ O`. -/
def DualTimesConductorIntegral (O : Subring F) (d : ℕ) : Prop :=
  (∀ x : F, x ∈ O ↔ IsIntegral ℤ x) → Nonempty (F →ₐ[ℚ] CyclotomicField d ℚ) →
    ∀ x : F, (∀ y ∈ O, Algebra.trace ℚ F (x * y) ∈ Set.range (Int.cast : ℤ → ℚ)) → (d : F) * x ∈ O

/-- **Lemma 7, the `b_j` lie in the inverse different.** If `O = ⊕_i O' θ^i` and `Tr_{F/F'}(b_j θ^i) = δ_{ij}`
then `Tr_{F/Q}(b_j y) ∈ Z` for `y ∈ O` (here `Tr_{F'/Q}(O') ⊆ Z`). -/
theorem dual_trace_integral (O' : Subring F') (O : Set F) (r : ℕ) (θ : F) (b : Fin r → F)
    (hbasis : ∀ y ∈ O, ∃ a : Fin r → F', (∀ i, a i ∈ O') ∧
      y = ∑ i : Fin r, algebraMap F' F (a i) * θ ^ (i : ℕ))
    (hdual : ∀ i j : Fin r, Algebra.trace F' F (b j * θ ^ (i : ℕ)) = if i = j then 1 else 0)
    (hO' : ∀ a ∈ O', Algebra.trace ℚ F' a ∈ Set.range (Int.cast : ℤ → ℚ)) (j : Fin r) :
    ∀ y ∈ O, Algebra.trace ℚ F (b j * y) ∈ Set.range (Int.cast : ℤ → ℚ) := by
  intro y hy
  obtain ⟨a, ha, rfl⟩ := hbasis y hy
  have h1 : Algebra.trace F' F (b j * ∑ i : Fin r, algebraMap F' F (a i) * θ ^ (i : ℕ)) = a j := by
    rw [Finset.mul_sum, map_sum]
    have : ∀ i : Fin r, Algebra.trace F' F (b j * (algebraMap F' F (a i) * θ ^ (i : ℕ)))
        = a i * (if i = j then 1 else 0) := by
      intro i
      have e : b j * (algebraMap F' F (a i) * θ ^ (i : ℕ)) = a i • (b j * θ ^ (i : ℕ)) := by
        rw [Algebra.smul_def]; ring
      rw [e, map_smul, hdual, smul_eq_mul]
    simp [this]
  rw [← Algebra.trace_trace (S := F') (b j * _), h1]
  exact hO' _ (ha j)

/-- **Lemma 7, `d b_j ∈ O`.** -/
theorem lemma7_db_mem (O' : Subring F') (O : Subring F) (r d : ℕ) (θ : F) (b : Fin r → F)
    (hbasis : ∀ y ∈ O, ∃ a : Fin r → F', (∀ i, a i ∈ O') ∧
      y = ∑ i : Fin r, algebraMap F' F (a i) * θ ^ (i : ℕ))
    (hdual : ∀ i j : Fin r, Algebra.trace F' F (b j * θ ^ (i : ℕ)) = if i = j then 1 else 0)
    (hO' : ∀ a ∈ O', Algebra.trace ℚ F' a ∈ Set.range (Int.cast : ℤ → ℚ))
    (hdiff : DualTimesConductorIntegral O d) (hOF : ∀ x : F, x ∈ O ↔ IsIntegral ℤ x)
    (hemb : Nonempty (F →ₐ[ℚ] CyclotomicField d ℚ)) (j : Fin r) : (d : F) * b j ∈ O :=
  hdiff hOF hemb _ (dual_trace_integral O' (O : Set F) r θ b hbasis hdual hO' j)

/-- Content: the hypotheses of `DualTimesConductorIntegral` (`O` is the ring of integers of `F`, and `F` embeds in
`Q(ζ_d)`) can hold, namely for `F = Q`, `O = Z`, `d = 1`, and the conclusion holds there. -/
theorem dualTimesConductorIntegral_rat :
    DualTimesConductorIntegral (F := ℚ) (Int.castRingHom ℚ).range 1 ∧
    (∀ x : ℚ, x ∈ (Int.castRingHom ℚ).range ↔ IsIntegral ℤ x) ∧
    Nonempty (ℚ →ₐ[ℚ] CyclotomicField 1 ℚ) := by
  refine ⟨?_, ?_, ⟨Algebra.ofId ℚ _⟩⟩
  · intro _ _ x hx
    have h := hx 1 (Subring.one_mem _)
    obtain ⟨z, hz⟩ := h
    simp only [mul_one, Algebra.trace_self_apply] at hz
    simp only [Nat.cast_one, one_mul]
    exact ⟨z, by simp [hz]⟩
  · intro x
    rw [IsIntegrallyClosed.isIntegral_iff]
    simp [RingHom.mem_range]

/-- Without the hypothesis that `O` is the ring of integers, the unconditioned statement fails: for the quadratic
field `F = Q(ζ_3)`, `O = Z`, `d = 1`, the element `x = 1/2` has `Tr(x y) ∈ Z` for all `y ∈ O` but `x ∉ O`. -/
theorem dualTimesConductorIntegral_needs_ring_of_integers :
    ¬ ∀ x : CyclotomicField 3 ℚ, (∀ y ∈ (algebraMap ℤ (CyclotomicField 3 ℚ)).range,
        Algebra.trace ℚ (CyclotomicField 3 ℚ) (x * y) ∈ Set.range (Int.cast : ℤ → ℚ)) →
      ((1:ℕ) : CyclotomicField 3 ℚ) * x ∈ (algebraMap ℤ (CyclotomicField 3 ℚ)).range := by
  intro h
  have h2 : Module.finrank ℚ (CyclotomicField 3 ℚ) = 2 := by
    haveI : NeZero (3:ℕ) := ⟨by norm_num⟩
    haveI : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) := CyclotomicField.isCyclotomicExtension 3 ℚ
    rw [IsCyclotomicExtension.finrank (n := 3) (CyclotomicField 3 ℚ) (Polynomial.cyclotomic.irreducible_rat (by norm_num))]
    exact Nat.totient_prime Nat.prime_three
  have key := h (algebraMap ℚ _ (1 / 2)) (by
    rintro y ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    have e : algebraMap ℚ (CyclotomicField 3 ℚ) (1 / 2) * algebraMap ℤ (CyclotomicField 3 ℚ) n
        = algebraMap ℚ _ ((n : ℚ) / 2) := by
      simp [map_div₀, div_eq_mul_inv]; ring
    rw [e, Algebra.trace_algebraMap, h2]
    push_cast; ring)
  obtain ⟨m, hm⟩ := key
  have : ((m : ℚ)) = 1 / 2 := by
    have := congrArg (fun z => z) hm
    simp only [Nat.cast_one, one_mul, eq_intCast, algebraMap_int_eq] at this
    exact_mod_cast (algebraMap ℚ (CyclotomicField 3 ℚ)).injective (by simpa using this)
  have h3 : (2:ℚ) * m = 1 := by rw [this]; norm_num
  have h4 : (2:ℤ) * m = 1 := by exact_mod_cast h3
  omega

end Different

/-! ## Part E. Lemma 8: Gaussian sums over cosets -/

section Lemma8
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

open MeasureTheory Metric Real

lemma gauss_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : V => Real.exp (-b * ‖v‖ ^ 2)) := by
  apply Integrable.of_integral_ne_zero
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  positivity

/-- **Lemma 8, packing step.** A set `S` (the coset `w0 + O` in `F ⊗ R` with the form `tr`) whose distinct
points are at distance `≥ 1`: the open balls of radius `1/2` around its points are disjoint, and
`Σ_{x∈S} exp(-π ‖x‖²/s²) ≤ e^{π/(4s²)} (√2 s)^N / V(1/2)` where `N = dim V`, `V(1/2) = vol B(0,1/2)`. -/
theorem gaussian_packing_sum (S : Set V) (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ ‖x - y‖) (s : ℝ)
    (hs : 0 < s) :
    ∑' x : S, Real.exp (-π * ‖(x : V)‖ ^ 2 / s ^ 2) ≤
      Real.exp (π / (4 * s ^ 2)) * (Real.sqrt 2 * s) ^ (Module.finrank ℝ V) /
        (volume (ball (0 : V) (1 / 2))).toReal := by
  set N := Module.finrank ℝ V with hN
  set a := Real.exp (π / (4 * s ^ 2)) with ha
  set vb := (volume (ball (0 : V) (1 / 2))).toReal with hvb
  have hvbpos : 0 < vb := by
    rw [hvb]
    exact ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num)).ne' measure_ball_lt_top.ne
  have hc : 0 < π / (2 * s ^ 2) := by positivity
  set G : V → ℝ := fun y => Real.exp (-(π / (2 * s ^ 2)) * ‖y‖ ^ 2) with hG
  have hGint : Integrable G := gauss_integrable hc
  have hGnn : ∀ y, 0 ≤ G y := fun y => (Real.exp_pos _).le
  have hGtot : ∫ y, G y = (Real.sqrt 2 * s) ^ N := by
    rw [hG, GaussianFourier.integral_rexp_neg_mul_sq_norm hc]
    have : π / (π / (2 * s ^ 2)) = (Real.sqrt 2 * s) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; field_simp
    rw [this, ← Real.rpow_natCast (Real.sqrt 2 * s) 2, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (Real.sqrt 2 * s) N]
    congr 1; push_cast; ring
  -- pointwise estimate on a ball
  have hpt : ∀ x ∈ S, ∀ y ∈ ball x (1 / 2), Real.exp (-π * ‖x‖ ^ 2 / s ^ 2) ≤ a * G y := by
    intro x _ y hy
    have hxy : ‖y - x‖ < 1 / 2 := by simpa [dist_eq_norm] using hy
    have h1 : ‖y‖ ≤ ‖x‖ + 1 / 2 := by
      calc ‖y‖ = ‖(y - x) + x‖ := by simp
        _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    have h2 : ‖y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 1 / 2 := by
      have := norm_nonneg x
      nlinarith [norm_nonneg y, sq_nonneg (‖x‖ - 1 / 2)]
    rw [hG, ha, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hs2 : 0 < s ^ 2 := by positivity
    have : -π * ‖x‖ ^ 2 / s ^ 2 ≤ π / (4 * s ^ 2) + -(π / (2 * s ^ 2)) * ‖y‖ ^ 2 := by
      have e : π / (4 * s ^ 2) + -(π / (2 * s ^ 2)) * ‖y‖ ^ 2 - -π * ‖x‖ ^ 2 / s ^ 2
          = (π / (2 * s ^ 2)) * (2 * ‖x‖ ^ 2 + 1 / 2 - ‖y‖ ^ 2) := by field_simp; ring
      have : 0 ≤ (π / (2 * s ^ 2)) * (2 * ‖x‖ ^ 2 + 1 / 2 - ‖y‖ ^ 2) :=
        mul_nonneg hc.le (by linarith)
      linarith
    exact this
  have hdisj : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (ball x (1 / 2)) (ball y (1 / 2)) := by
    intro x hx y hy hxy
    apply Metric.ball_disjoint_ball
    rw [dist_eq_norm]; have := hS x hx y hy hxy; linarith
  -- finite sums
  have hfin : ∀ u : Finset S, ∑ x ∈ u, Real.exp (-π * ‖(x : V)‖ ^ 2 / s ^ 2) ≤ a * (Real.sqrt 2 * s) ^ N / vb := by
    intro u
    rw [le_div_iff₀ hvbpos, Finset.sum_mul]
    have hterm : ∀ x ∈ u, Real.exp (-π * ‖(x : V)‖ ^ 2 / s ^ 2) * vb ≤ ∫ y in ball (x : V) (1 / 2), a * G y := by
      intro x _
      have hconst : ∫ y in ball (x : V) (1 / 2), Real.exp (-π * ‖(x : V)‖ ^ 2 / s ^ 2)
          = vb * Real.exp (-π * ‖(x : V)‖ ^ 2 / s ^ 2) := by
        rw [setIntegral_const, smul_eq_mul]
        simp only [Measure.real]
        rw [Measure.addHaar_ball_center]
      rw [mul_comm, ← hconst]
      apply setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) ((hGint.const_mul a).integrableOn)
        measurableSet_ball
      intro y hy; exact hpt x x.2 y hy
    calc ∑ x ∈ u, Real.exp (-π * ‖(x : V)‖ ^ 2 / s ^ 2) * vb
        ≤ ∑ x ∈ u, ∫ y in ball (x : V) (1 / 2), a * G y := Finset.sum_le_sum hterm
      _ = ∫ y in ⋃ x ∈ u, ball (x : V) (1 / 2), a * G y := by
        rw [integral_biUnion_finset u (fun x _ => measurableSet_ball)]
        · intro x hx y hy hxy
          exact hdisj x x.2 y y.2 (fun h => hxy (Subtype.ext h))
        · intro x _; exact (hGint.const_mul a).integrableOn
      _ ≤ ∫ y, a * G y := setIntegral_le_integral (hGint.const_mul a)
          (Filter.Eventually.of_forall fun y => mul_nonneg (Real.exp_pos _).le (hGnn y))
      _ = a * (Real.sqrt 2 * s) ^ N := by rw [integral_const_mul, hGtot]
  have hnn : 0 ≤ fun x : S => Real.exp (-π * ‖(x : V)‖ ^ 2 / s ^ 2) := fun x => (Real.exp_pos _).le
  exact tsum_le_of_sum_le' (by positivity) hfin

end Lemma8

section Lemma8b
open Real

/-- **Lemma 8, separation of the coset.** For `z = x - x'` with real embeddings `t_v` and `|Nm z| = ∏ |t_v| ≥ 1`
(a nonzero algebraic integer), the arithmetic-geometric mean inequality gives
`tr(z²) = mean_v t_v² ≥ |Nm z|^(2/N) ≥ 1`. -/
theorem amgm_trace {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ) (hprod : 1 ≤ ∏ i, |t i|) :
    1 ≤ (1 / (N : ℝ)) * ∑ i, t i ^ 2 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hw : ∑ _i : Fin N, (1 : ℝ) = N := by simp
  have key := Real.geom_mean_le_arith_mean Finset.univ (fun _ => (1 : ℝ))
    (fun i => t i ^ 2) (fun _ _ => zero_le_one) (by rw [hw]; exact hN') (fun i _ => sq_nonneg _)
  have hprod2 : 1 ≤ ∏ i, t i ^ 2 := by
    have : ∏ i, t i ^ 2 = (∏ i, |t i|) ^ 2 := by
      rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun i _ => (sq_abs _).symm
    rw [this]; nlinarith
  simp only [Real.rpow_one, one_mul, hw] at key
  have h1 : 1 ≤ (∏ i, t i ^ 2) ^ ((N : ℝ)⁻¹) := Real.one_le_rpow hprod2 (by positivity)
  rw [one_div, inv_mul_eq_div]
  exact h1.trans key

/-- Classical elementary bound (Stirling type), used in the last step of Lemma 8: `Γ(x + 1) ≤ (x + 1)^x`
for `x ≥ 0`. -/
def GammaUpperBound : Prop := ∀ x : ℝ, 0 ≤ x → Real.Gamma (x + 1) ≤ (x + 1) ^ x

/-- Content of `GammaUpperBound`: it holds at `x = 0` and `x = 1` (`Γ(1) = 1 ≤ 1`, `Γ(2) = 1 ≤ 2`). -/
theorem gammaUpper_content : Real.Gamma (0 + 1) ≤ (0 + 1) ^ (0 : ℝ) ∧ Real.Gamma (1 + 1) ≤ (1 + 1) ^ (1 : ℝ) := by
  constructor
  · norm_num
  · norm_num [Real.Gamma_two]

lemma const_16 : 2 * Real.sqrt 2 / Real.sqrt π ≤ 1.6 := by
  rw [div_le_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)]
  have h1 : 2 * Real.sqrt 2 = Real.sqrt 8 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h2 : (1.6 : ℝ) * Real.sqrt π = Real.sqrt (2.56 * π) := by
    rw [Real.sqrt_mul (by norm_num), show (2.56 : ℝ) = 1.6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h1, h2]
  apply Real.sqrt_le_sqrt
  nlinarith [Real.pi_gt_d2]

/-- **Lemma 8, arithmetic.** `(√2 s)^N / V(½) ≤ (1.6 s (N/2+1)^{1/2})^N` for `V(½) = (1/2)^N √π^N / Γ(N/2+1)`
and `Γ(N/2+1) ≤ (N/2+1)^{N/2}`. -/
theorem lemma8_arith (N : ℕ) (s : ℝ) (hs : 0 < s) (hG : Real.Gamma ((N : ℝ) / 2 + 1) ≤ ((N : ℝ) / 2 + 1) ^ ((N : ℝ) / 2)) :
    (Real.sqrt 2 * s) ^ N / ((1 / 2) ^ N * (Real.sqrt π ^ N / Real.Gamma ((N : ℝ) / 2 + 1)))
      ≤ (1.6 * s * Real.sqrt ((N : ℝ) / 2 + 1)) ^ N := by
  have hGpos : 0 < Real.Gamma ((N : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hsp : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have e1 : (Real.sqrt 2 * s) ^ N / ((1 / 2) ^ N * (Real.sqrt π ^ N / Real.Gamma ((N : ℝ) / 2 + 1)))
      = (2 * Real.sqrt 2 / Real.sqrt π * s) ^ N * Real.Gamma ((N : ℝ) / 2 + 1) := by
    field_simp
    rw [← mul_pow, ← mul_pow, show (1 / 2 * Real.sqrt π * (Real.sqrt 2 * s * 2 / Real.sqrt π)) = Real.sqrt 2 * s by field_simp]
  rw [e1]
  have e2 : ((N : ℝ) / 2 + 1) ^ ((N : ℝ) / 2) = Real.sqrt ((N : ℝ) / 2 + 1) ^ N := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  calc (2 * Real.sqrt 2 / Real.sqrt π * s) ^ N * Real.Gamma ((N : ℝ) / 2 + 1)
      ≤ (1.6 * s) ^ N * Real.sqrt ((N : ℝ) / 2 + 1) ^ N := by
        apply mul_le_mul _ (hG.trans_eq e2) hGpos.le (by positivity)
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right const_16 hs.le) N
    _ = _ := by rw [← mul_pow]

end Lemma8b

section Lemma8c
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
open MeasureTheory Metric Real

/-- `V(1/2)` for the Euclidean volume. -/
lemma volume_half_ball :
    (volume (ball (0 : V) (1 / 2))).toReal =
      (1 / 2) ^ Module.finrank ℝ V *
        (Real.sqrt π ^ Module.finrank ℝ V / Real.Gamma ((Module.finrank ℝ V : ℝ) / 2 + 1)) := by
  rw [InnerProductSpace.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal]
  have hG : 0 < Real.Gamma ((Module.finrank ℝ V : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- **Lemma 8 (Gaussian sums over cosets).** Let `S = w0 + O ⊂ V = F ⊗ R` (`dim V = N`, norm `tr(x²)^{1/2}`)
have pairwise distances `≥ 1` (by `amgm_trace`, as `Nm(x - x')` is a nonzero integer). Then
`Σ_{x ∈ S} exp(-π ‖x‖²/s²) ≤ e^{π/(4s²)} (√2 s)^N / V(½) ≤ e^{π/(4s²)} (1.6 s (N/2+1)^{1/2})^N`. -/
theorem lemma8 (hΓ : GammaUpperBound) (S : Set V) (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ ‖x - y‖)
    (s : ℝ) (hs : 0 < s) :
    ∑' x : S, Real.exp (-π * ‖(x : V)‖ ^ 2 / s ^ 2) ≤
        Real.exp (π / (4 * s ^ 2)) * (Real.sqrt 2 * s) ^ (Module.finrank ℝ V) /
          (volume (ball (0 : V) (1 / 2))).toReal ∧
      Real.exp (π / (4 * s ^ 2)) * (Real.sqrt 2 * s) ^ (Module.finrank ℝ V) /
          (volume (ball (0 : V) (1 / 2))).toReal ≤
        Real.exp (π / (4 * s ^ 2)) *
          (1.6 * s * Real.sqrt ((Module.finrank ℝ V : ℝ) / 2 + 1)) ^ (Module.finrank ℝ V) := by
  refine ⟨gaussian_packing_sum S hS s hs, ?_⟩
  rw [mul_div_assoc, volume_half_ball]
  exact mul_le_mul_of_nonneg_left
    (lemma8_arith _ s hs (hΓ _ (by positivity))) (Real.exp_pos _).le

end Lemma8c

/-! ## Part F. Lemma 9: a prime of small norm -/

section Lemma9
open Polynomial

/-- `Z[ζ_c] = Z[x]/(Φ_c)`. -/
abbrev Zc (c : ℕ) := AdjoinRoot (cyclotomic c ℤ)

/-- `θ_1 = ζ + ζ^{-1}` in `Z[ζ_c]` (`ζ^{-1} = ζ^{c-1}`). -/
noncomputable def theta1 (c : ℕ) : Zc c := AdjoinRoot.root (cyclotomic c ℤ) + AdjoinRoot.root (cyclotomic c ℤ) ^ (c - 1)

/-- The ring of integers `O_E = Z[θ_1]` of `E = Q(ζ_c)^+` ([5, Proposition 2.16]), as a subring of `Z[ζ_c]`. -/
noncomputable def OE (c : ℕ) : Subring (Zc c) := Subring.closure {theta1 c}

/-- **Linnik's theorem** ([3], with `L = 5` by [4]): there are absolute constants `C, L` such that every `c ≥ 1`
has a prime `ℓ ≡ 1 mod c` with `ℓ ≤ C c^L`. Classical. -/
def LinnikLeastPrime (C L : ℕ) : Prop :=
  ∀ c : ℕ, 1 ≤ c → ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≡ 1 [MOD c] ∧ ℓ ≤ C * c ^ L

/-- Content of `LinnikLeastPrime`: the existence part (Dirichlet) holds, so the hypothesis is not
contradictory; the size bound is Linnik's theorem. -/
theorem linnik_content (c : ℕ) (hc : c ≠ 0) : ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≡ 1 [MOD c] :=
  (Nat.exists_prime_gt_modEq_one 0 hc).imp fun _ h => ⟨h.1, h.2.2⟩

/-- A residue-field map: if `a ∈ F_ℓ` has order `c` then `ζ ↦ a` extends to a ring map `Z[ζ_c] → F_ℓ`. -/
noncomputable def evalZeta (c ℓ : ℕ) [Fact ℓ.Prime] (a : ZMod ℓ) (ha : IsPrimitiveRoot a c)
    (hc : (c : ZMod ℓ) ≠ 0) : Zc c →+* ZMod ℓ :=
  haveI : NeZero (c : ZMod ℓ) := ⟨hc⟩
  AdjoinRoot.lift (Int.castRingHom (ZMod ℓ)) a (by
    have h1 : IsRoot (cyclotomic c (ZMod ℓ)) a := (isRoot_cyclotomic_iff).mpr ha
    rw [← eval_map, map_cyclotomic]
    exact h1)

/-- `ζ` maps to `a`. -/
lemma evalZeta_root (c ℓ : ℕ) [Fact ℓ.Prime] (a : ZMod ℓ) (ha : IsPrimitiveRoot a c)
    (hc : (c : ZMod ℓ) ≠ 0) : evalZeta c ℓ a ha hc (AdjoinRoot.root _) = a := by
  unfold evalZeta; simp

/-- **Lemma 9, algebraic part.** If `a ∈ F_ℓ` has order `c` (`ℓ ∤ c`) then the ring map `Z[ζ_c] → F_ℓ`,
`ζ ↦ a`, restricted to `O_E = Z[θ_1]` is onto `F_ℓ`; its kernel `𝔭` (the ideal `(ℓ, θ_1 - α)`,
`α = a + a^{-1}`) is a maximal ideal with `O_E/𝔭 ≅ F_ℓ`, and `θ_1 ↦ α`. -/
theorem lemma9_alg (c ℓ : ℕ) [Fact ℓ.Prime] (a : ZMod ℓ) (ha : IsPrimitiveRoot a c)
    (hc : (c : ZMod ℓ) ≠ 0) :
    ∃ I : Ideal (OE c), I.IsMaximal ∧ Nonempty ((OE c ⧸ I) ≃+* ZMod ℓ) := by
  let φ := evalZeta c ℓ a ha hc
  let ψ : OE c →+* ZMod ℓ := φ.comp (OE c).subtype
  have hsurj : Function.Surjective ψ := by
    intro z
    refine ⟨⟨((z.val : ℤ) : Zc c), intCast_mem _ _⟩, ?_⟩
    simp [ψ]
  exact ⟨RingHom.ker ψ, RingHom.ker_isMaximal_of_surjective ψ hsurj,
    ⟨RingHom.quotientKerEquivOfSurjective hsurj⟩⟩

/-- Existence of an element of order `c` in `F_ℓ^*` when `c ∣ ℓ - 1`. -/
lemma exists_order_eq (c ℓ : ℕ) [Fact ℓ.Prime] (hc : c ∣ ℓ - 1) : ∃ a : ZMod ℓ, IsPrimitiveRoot a c := by
  have hcard : c ∣ Fintype.card (ZMod ℓ)ˣ := by rw [ZMod.card_units]; exact hc
  have h := IsCyclic.card_orderOf_eq_totient (α := (ZMod ℓ)ˣ) hcard
  have hpos : 0 < c.totient := by
    apply Nat.totient_pos.mpr
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · subst h0; simp at hcard; have := (Fact.out : ℓ.Prime).two_le
      omega
    · exact h0
  rw [← h] at hpos
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  exact ⟨(u : ZMod ℓ), by
    have := IsPrimitiveRoot.orderOf u
    rw [hu] at this
    exact (IsPrimitiveRoot.coe_units_iff).mpr this⟩

/-- **Lemma 9 (a prime of small norm).** Assuming Linnik's theorem with constants `C, L`: for every `c ≥ 3` there
is a rational prime `ℓ ≤ C c^L`, `ℓ ≡ 1 mod c`, and a maximal ideal `𝔭` of `O_E = Z[θ_1]` with
`O_E/𝔭 ≅ F_ℓ`. -/
theorem lemma9 (C L : ℕ) (hLin : LinnikLeastPrime C L) (c : ℕ) (hc : 3 ≤ c) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≤ C * c ^ L ∧ ℓ ≡ 1 [MOD c] ∧
      ∃ I : Ideal (OE c), I.IsMaximal ∧ Nonempty ((OE c ⧸ I) ≃+* ZMod ℓ) := by
  obtain ⟨ℓ, hℓ, hmod, hle⟩ := hLin c (by omega)
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have hdvd : c ∣ ℓ - 1 := by
    have := (Nat.modEq_iff_dvd' hℓ.one_le).mp hmod.symm
    exact this
  obtain ⟨a, ha⟩ := exists_order_eq c ℓ hdvd
  have hcne : (c : ZMod ℓ) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    have hlt : ℓ ≤ c := Nat.le_of_dvd (by omega) h
    have : c ≤ ℓ - 1 := Nat.le_of_dvd (by have := hℓ.two_le; omega) hdvd
    have := hℓ.two_le; omega
  exact ⟨ℓ, hℓ, hle, hmod, lemma9_alg c ℓ a ha hcne⟩

end Lemma9

/-! ## Part G. Theorem 3: the parameter `m*` and the cost arithmetic -/

section Thm3
open Real

/-- `m* = ⌈(2n)^{C(k+r)²} · 2^{C(k+r)⁴}⌉` (the number is a natural number, so the ceiling is the identity). -/
def mStar (C n k r : ℕ) : ℕ := (2 * n) ^ (C * (k + r) ^ 2) * 2 ^ (C * (k + r) ^ 4)

lemma mStar_pos (C n k r : ℕ) (hn : 1 ≤ n) : 0 < mStar C n k r := by
  unfold mStar; positivity

/-- `ln m* = C (k+r)² ln(2n) + C (k+r)⁴ ln 2`. -/
theorem log_mStar (C n k r : ℕ) (hn : 1 ≤ n) :
    Real.log (mStar C n k r) = C * (k + r) ^ 2 * Real.log (2 * n) + C * (k + r) ^ 4 * Real.log 2 := by
  have h2n : (0 : ℝ) < 2 * n := by positivity
  unfold mStar
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast; ring

/-- `ln m* ≤ C ((k+r)² ln 2n + (k+r)⁴)`. -/
theorem log_mStar_le (C n k r : ℕ) (hn : 1 ≤ n) :
    Real.log (mStar C n k r) ≤ C * (((k + r) : ℝ) ^ 2 * Real.log (2 * n) + ((k + r) : ℝ) ^ 4) := by
  rw [log_mStar C n k r hn]
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have h0 : (0 : ℝ) ≤ C * (k + r : ℝ) ^ 4 := by positivity
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h2 h0]

/-- `C (k+r)² ln 2n ≤ ln m*`. -/
theorem log_mStar_ge (C n k r : ℕ) (hn : 1 ≤ n) :
    C * ((k + r : ℝ)) ^ 2 * Real.log (2 * n) ≤ Real.log (mStar C n k r) := by
  rw [log_mStar C n k r hn]
  have : 0 ≤ (C : ℝ) * (k + r : ℝ) ^ 4 * Real.log 2 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  push_cast; linarith

/-- Items 9 and 13 of the list of changes: both `ln m*` bounds are at most `(k+r)² ln 2n + (k+r)⁴`
(so the rank-two algorithms, always called at rank two, do not compound the ranks). -/
theorem items_bound (L k r : ℝ) (hL : 0 ≤ L) (hk : 0 ≤ k) (hr : 0 ≤ r) :
    k ^ 2 * (L + k ^ 2 + r ^ 2) ≤ (k + r) ^ 2 * L + (k + r) ^ 4 ∧
    r ^ 2 * L + r ^ 4 ≤ (k + r) ^ 2 * L + (k + r) ^ 4 := by
  constructor <;> nlinarith [mul_nonneg hk hr, mul_nonneg (mul_nonneg hk hr) hk,
    mul_nonneg (mul_nonneg hk hr) hr, mul_nonneg (mul_nonneg hk hk) (mul_nonneg hr hr), pow_nonneg hk 3,
    pow_nonneg hr 3, mul_nonneg hk hk, mul_nonneg hr hr, mul_nonneg hL (mul_nonneg hk hr),
    mul_nonneg hL (mul_nonneg hk hk), mul_nonneg hL (mul_nonneg hr hr), pow_nonneg hk 4, pow_nonneg hr 4]

/-- `2n ≤ m*` when `C ≥ 1`, `k + r ≥ 1`. -/
theorem two_n_le_mStar (C n k r : ℕ) (hn : 1 ≤ n) (hC : 1 ≤ C) (hK : 1 ≤ k + r) :
    2 * n ≤ mStar C n k r := by
  unfold mStar
  have h1 : 2 * n ≤ (2 * n) ^ (C * (k + r) ^ 2) := by
    calc 2 * n = (2 * n) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by
        have : 1 ≤ (k + r) ^ 2 := Nat.one_le_pow _ _ (by omega)
        nlinarith)
  have h2 : 1 ≤ 2 ^ (C * (k + r) ^ 4) := Nat.one_le_two_pow
  calc 2 * n ≤ (2 * n) ^ (C * (k + r) ^ 2) := h1
    _ = (2 * n) ^ (C * (k + r) ^ 2) * 1 := (mul_one _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ h2

/-- **Theorem 3(a), cost arithmetic.** `2^{C ℓ M} (m β)^C ≤ 2^{2 C M²} β^C` when `ℓ = log₂ 2n ≤ M = log₂ m`,
`1 ≤ M`, `m = 2^M`, `β ≥ 1`: the expected number of steps with a sampling oracle is at most
`2^{C log² m*} β^C` up to doubling `C`. -/
theorem steps_simplify (C ℓ M β : ℝ) (hC : 0 ≤ C) (hl : ℓ ≤ M) (hM : 1 ≤ M) (hβ : 1 ≤ β) :
    (2 : ℝ) ^ (C * ℓ * M) * ((2 : ℝ) ^ M * β) ^ C ≤ (2 : ℝ) ^ (2 * C * M ^ 2) * β ^ C := by
  have hβ0 : 0 ≤ β := by linarith
  rw [Real.mul_rpow (by positivity) hβ0, ← Real.rpow_mul (by norm_num), ← mul_assoc,
    ← Real.rpow_add (by norm_num)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  nlinarith [mul_nonneg hC (sub_nonneg.mpr hl), mul_nonneg hC (sub_nonneg.mpr hM)]

/-- **Quasi-polynomiality, "if".** If `k + r ≤ Λ^A` with `Λ = ln 2n ≥ 1` then `ln m* ≤ 2 C Λ^(4A+1)`. -/
theorem quasi_forward (C n k r A : ℕ) (hn : 1 ≤ n) (hΛ : 1 ≤ Real.log (2 * n))
    (hK : ((k + r : ℕ) : ℝ) ≤ Real.log (2 * n) ^ A) :
    Real.log (mStar C n k r) ≤ 2 * C * Real.log (2 * n) ^ (4 * A + 1) := by
  set Λ := Real.log (2 * n)
  refine (log_mStar_le C n k r hn).trans ?_
  push_cast at hK ⊢
  have hK0 : (0 : ℝ) ≤ k + r := by positivity
  have h2 : ((k + r : ℝ)) ^ 2 ≤ Λ ^ (2 * A) := by
    rw [pow_mul']; exact pow_le_pow_left₀ hK0 hK 2
  have h4 : ((k + r : ℝ)) ^ 4 ≤ Λ ^ (4 * A) := by
    rw [pow_mul']; exact pow_le_pow_left₀ hK0 hK 4
  have e1 : Λ ^ (2 * A) * Λ ≤ Λ ^ (4 * A + 1) := by
    rw [← pow_succ]; exact pow_le_pow_right₀ hΛ (by omega)
  have e2 : Λ ^ (4 * A) ≤ Λ ^ (4 * A + 1) := pow_le_pow_right₀ hΛ (by omega)
  have : ((k + r : ℝ)) ^ 2 * Λ ≤ Λ ^ (2 * A) * Λ := mul_le_mul_of_nonneg_right h2 (by linarith)
  have hC : (0 : ℝ) ≤ C := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add (this.trans e1) (h4.trans e2)) hC]

/-- **Quasi-polynomiality, "only if".** If `ln m* ≤ Λ^b` (the exponent of the bound is polylogarithmic in `n`)
and `C ≥ 1`, then `(k + r)² ≤ Λ^b`, i.e. `k + r ≤ Λ^(b/2)`. -/
theorem quasi_backward (C n k r b : ℕ) (hn : 1 ≤ n) (hC : 1 ≤ C) (hΛ : 1 ≤ Real.log (2 * n))
    (h : Real.log (mStar C n k r) ≤ Real.log (2 * n) ^ b) : ((k + r : ℕ) : ℝ) ^ 2 ≤ Real.log (2 * n) ^ b := by
  have h1 := (log_mStar_ge C n k r hn).trans h
  have hC' : (1 : ℝ) ≤ C := by exact_mod_cast hC
  push_cast at h1 ⊢
  have hK : (0 : ℝ) ≤ ((k : ℝ) + r) ^ 2 := by positivity
  have hCΛ : 1 ≤ (C : ℝ) * Real.log (2 * n) := by nlinarith
  have : ((k : ℝ) + r) ^ 2 ≤ (C : ℝ) * ((k : ℝ) + r) ^ 2 * Real.log (2 * n) := by
    nlinarith [mul_le_mul_of_nonneg_left hCΛ hK]
  linarith

end Thm3

/-! ## Part H. Lemma 4(b), the main assembly of Theorem 3(a), and non-vacuity -/

section Assembly
open Real

/-- **Lemma 4(b), slope preservation.** For a rank-one lattice `a·e` over `O'`, `deg(a ⊗ O)/` normalization:
`Nm_F(aO) = Nm_{F'}(a)^{r'}`, `N_F = r' N_{F'}`, so the slope `-(1/N) ln Nm - ½ mean ln w` is the same
over `O` and over `O'`. -/
theorem slope_tensor (r' N' : ℕ) (hr : 0 < r') (hN : 0 < N') (lnNm meanW : ℝ) :
    -(1 / ((r' * N' : ℕ) : ℝ)) * ((r' : ℝ) * lnNm) - meanW / 2 = -(1 / (N' : ℝ)) * lnNm - meanW / 2 := by
  have h1 : (0 : ℝ) < r' := by exact_mod_cast hr
  have h2 : (0 : ℝ) < N' := by exact_mod_cast hN
  push_cast; field_simp

/-- **Lemma 4(b), the semistability step.** If `W` is the first term of the canonical filtration of `Y ⊗ O`
(slope `μW`), `μ(Y ∩ W') = μW` (Galois descent), `μ(Y ⊗ O) = μ(Y)` (`slope_tensor`) and `Y` is semistable
(`μ(S) ≤ μ(Y)` for every sub-lattice `S` of `Y`), then `W` is not a proper term: `¬ μW > μ(Y ⊗ O)`.
Equivalently the first term of `Y ⊗ O` has slope `≤ μ(Y)`, so `Y ⊗ O` is semistable. -/
theorem lemma4b (μW μYO μY μSub : ℝ) (hdesc : μSub = μW) (hY : μYO = μY) (hss : μSub ≤ μY) : μW ≤ μYO := by
  linarith

/-- **Hypothesis ([1, Theorem A], cost):** the number of steps `S n m β` with a Gaussian sampling oracle of
the algorithm of [1, Theorem A], run with the parameter `m ≥ 2n`, is at most `2^{C' log₂(2n) log₂ m} (m β)^{C'}`.
(Only the stated cost bound is used.) -/
def ThmAOracleCost (C' : ℝ) (S : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ n m β : ℕ, 1 ≤ n → 2 * n ≤ m → 1 ≤ β →
    S n m β ≤ (2 : ℝ) ^ (C' * Real.logb 2 (2 * n) * Real.logb 2 m) * ((m : ℝ) * β) ^ C'

/-- **Theorem 3(a), assembled cost statement.** Assume the cost bound of [1, Theorem A] (hypothesis `hA`).
Then for `m* = mStar C n k r` (`C ≥ 1`, `k + r ≥ 1`, `r = P(c)`): `ln m* ≤ C((k+r)² ln 2n + (k+r)⁴)`,
`C(k+r)² ln 2n ≤ ln m*`, the ranks of items 9 and 13 are bounded by `(k+r)² ln 2n + (k+r)⁴`, and the oracle
step count is at most `2^{2C' log₂² m*} β^{C'}`. -/
theorem theorem3 (C n k r β : ℕ) (C' : ℝ) (hC' : 0 ≤ C') (S : ℕ → ℕ → ℕ → ℝ) (hA : ThmAOracleCost C' S)
    (hn : 1 ≤ n) (hC : 1 ≤ C) (hK : 1 ≤ k + r) (hβ : 1 ≤ β) :
    Real.log (mStar C n k r) ≤ C * ((((k : ℝ) + r)) ^ 2 * Real.log (2 * n) + (((k : ℝ) + r)) ^ 4) ∧
    C * ((k : ℝ) + r) ^ 2 * Real.log (2 * n) ≤ Real.log (mStar C n k r) ∧
    (((k : ℝ) ^ 2 * (Real.log (2 * n) + k ^ 2 + (r : ℝ) ^ 2) ≤ ((k : ℝ) + r) ^ 2 * Real.log (2 * n) + ((k : ℝ) + r) ^ 4) ∧
      ((r : ℝ) ^ 2 * Real.log (2 * n) + (r : ℝ) ^ 4 ≤ ((k : ℝ) + r) ^ 2 * Real.log (2 * n) + ((k : ℝ) + r) ^ 4)) ∧
    S n (mStar C n k r) β ≤
      (2 : ℝ) ^ (2 * C' * (Real.logb 2 (mStar C n k r)) ^ 2) * (β : ℝ) ^ C' := by
  have hle := two_n_le_mStar C n k r hn hC hK
  refine ⟨?_, log_mStar_ge C n k r hn, ?_, ?_⟩
  · exact log_mStar_le C n k r hn
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hL : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
    exact items_bound _ _ _ hL (by positivity) (by positivity)
  · have hm2 : (2 : ℝ) ≤ (mStar C n k r : ℝ) := by
      have : 2 ≤ mStar C n k r := by omega
      exact_mod_cast this
    have hlog : Real.logb 2 (2 * n) ≤ Real.logb 2 (mStar C n k r) := by
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      exact_mod_cast hle
    have hM : 1 ≤ Real.logb 2 (mStar C n k r) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]; simpa using hm2
    have hm : ((2 : ℝ) ^ Real.logb 2 (mStar C n k r)) = (mStar C n k r : ℝ) :=
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
    have h1 := hA n (mStar C n k r) β hn hle hβ
    have h2 := steps_simplify C' (Real.logb 2 (2 * n)) (Real.logb 2 (mStar C n k r)) β hC' hlog hM
      (by exact_mod_cast hβ)
    rw [hm] at h2
    exact h1.trans h2

end Assembly

/-! ## Part I. Non-vacuity (content) lemmas -/

section Content
open Real

/-- Content of Lemma 4(a): the hypotheses of `lemma4a_cF_bounds` hold for `F = Q ⊂ Q(ζ_3)` (`d = 3`, `N = 1`,
`D = 1`, `Dd = 3`) and the conclusion holds; without the hypothesis `D² ≤ Dd` it fails (`D = 1000`, `N = 1`). -/
theorem lemma4a_content :
    (1 / ((1 : ℕ) : ℝ) ≤ cF 1 1 ^ 2 ∧ cF 1 1 ^ 2 ≤ 2) ∧ ¬ (cF 1000 1 ^ 2 ≤ 2) := by
  refine ⟨?_, ?_⟩
  · apply lemma4a_cF_bounds 1 1 3 3 (by norm_num) le_rfl le_rfl
    · decide
    · norm_num
    · have hp : Nat.Prime 3 := by norm_num
      have hphi : Nat.totient 3 = 2 := by decide
      rw [hphi]
      unfold rdF rdCyc
      rw [hp.primeFactors, Finset.prod_singleton, hp.factorization_self]
      push_cast
      rw [show (3 : ℝ) - 1 = 2 by norm_num]
      norm_num
  · rw [cF_sq 1000 1 (by norm_num)]
    unfold rdF
    norm_num

/-- Content of Lemma 5: a concrete instance (`V = F = Q`, `O = Z`, `M = V`, `X1 = V`, `ℓ0 = V`,
`deg ℓ = 1` for `ℓ = V` and `-10` otherwise, `μ1 = 1`, `ρ = 0`) in which all hypotheses hold and the
conclusion is nonempty. -/
theorem lemma5_content :
    ∃ (deg : Submodule ℤ ℚ → ℝ),
      (0 : ℝ) < 1 ∧
      (∃ ℓ0 : Submodule ℤ ℚ, ℓ0 ≤ ⊤ ∧ Saturated ℚ (⊤ : Submodule ℤ ℚ) ℓ0 ∧ IsLine ℚ (ℓ0 : Set ℚ) ∧ 0 < deg ℓ0) ∧
      (∀ ℓ : Submodule ℤ ℚ, ℓ ≤ ⊤ → Saturated ℚ (⊤ : Submodule ℤ ℚ) ℓ → IsLine ℚ (ℓ : Set ℚ) →
        ¬ ((⊤ : AddSubgroup ℚ) : Set ℚ) ⊆ ℓ → (1 : ℝ) - 0 ≤ -deg ℓ) ∧
      (∀ ℓ : Submodule ℤ ℚ, ℓ ≤ ⊤ → Saturated ℚ (⊤ : Submodule ℤ ℚ) ℓ → IsLine ℚ (ℓ : Set ℚ) →
        ((⊤ : AddSubgroup ℚ) : Set ℚ) ⊆ ℓ → (1 : ℝ) - 0 ≤ deg ℓ) := by
  classical
  refine ⟨fun ℓ => if ℓ = ⊤ then 1 else -10, by norm_num, ⟨⊤, le_rfl, ?_, ?_, by simp⟩, ?_, ?_⟩
  · unfold Saturated; simp
  · unfold IsLine
    have h1 : (1 : ℚ) ∈ Submodule.span ℚ (((⊤ : Submodule ℤ ℚ) : Set ℚ)) :=
      Submodule.subset_span (by simp)
    rw [finrank_eq_one_iff_of_nonzero' (⟨1, h1⟩ : Submodule.span ℚ (((⊤ : Submodule ℤ ℚ) : Set ℚ)))
      (by simp)]
    intro w
    refine ⟨(w : ℚ), Subtype.ext ?_⟩
    simp
  · intro ℓ _ _ _ hn
    have : ℓ ≠ ⊤ := by rintro rfl; exact hn (by simp)
    simp [this]
  · intro ℓ _ _ _ hs
    have : ℓ = ⊤ := by
      rw [eq_top_iff]; intro x _; exact hs (by simp)
    simp [this]

/-- Content of Lemma 7: for `r = 1`, `θ = 1`, `b = 1` the hypothesis `hdual` holds and the place formula
reads `T'(x,y) = T'(x,y)`; with `b = 2` (where `hdual` fails) the left side of the place formula is `4 x y`,
different from `T'(x,y) = x y`. -/
theorem lemma7_content :
    (∀ i j : Fin 1, ∑ w : Fin 1, (fun (_ _ : Fin 1) => (1 : ℚ)) j w * (fun _ : Fin 1 => (1 : ℚ)) w ^ (i : ℕ)
        = if i = j then 1 else 0) ∧
    ((2 : ℚ) * 2 * ((1 : ℚ) * 1) ≠ (1 : ℚ) * 1) := by
  constructor
  · intro i j
    have : i = j := Subsingleton.elim _ _
    simp [this]
  · norm_num

/-- Content of Lemma 8: the hypotheses (separation) hold for a singleton `S = {0} ⊂ R`, and `lemma8`
applies once `GammaUpperBound` is available. -/
theorem lemma8_content : ∃ S : Set ℝ, S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ ‖x - y‖ :=
  ⟨{0}, ⟨0, rfl⟩, by intro x hx y hy hxy; exact absurd (hx.trans hy.symm) hxy⟩

/-- Content of Lemma 9: for `c = 3`, `ℓ = 7`, `a = 2` (of order 3 in `F_7^*`) the conclusion of `lemma9_alg`. -/
theorem lemma9_content : ∃ I : Ideal (OE 3), I.IsMaximal ∧ Nonempty ((OE 3 ⧸ I) ≃+* ZMod 7) := by
  have h8 : (2 : ZMod 7) ^ 3 = 1 := by decide
  have hne : ((3 : ℕ) : ZMod 7) ≠ 0 := by decide
  have hne2 : (2 : ZMod 7) ≠ 1 := by decide
  have hnm : ¬ (2 : ZMod 7) ^ 2 = 1 := by decide
  have h7 : Nat.Prime 7 := by norm_num
  haveI : Fact (Nat.Prime 7) := ⟨h7⟩
  have ha : IsPrimitiveRoot (2 : ZMod 7) 3 := by
    refine ⟨h8, fun l hl => ?_⟩
    have h3 : (2 : ZMod 7) ^ (l % 3) = 1 := by
      have : (2 : ZMod 7) ^ l = 2 ^ (l % 3) := by
        conv_lhs => rw [← Nat.div_add_mod l 3, pow_add, pow_mul, h8, one_pow, one_mul]
      rw [← this]; exact hl
    have hlt : l % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have h0 : l % 3 = 0 := by
      by_contra hn
      have : l % 3 = 1 ∨ l % 3 = 2 := by omega
      rcases this with h | h
      · rw [h] at h3; exact hne2 (by simpa using h3)
      · rw [h] at h3; exact hnm h3
    exact Nat.dvd_of_mod_eq_zero h0
  exact lemma9_alg 3 7 2 ha hne

/-- Content of Theorem 3: the oracle-cost hypothesis is satisfiable (`S = 0`) and is not automatic
(`S = 5` violates it at `n = 1, m = 2, β = 1`, where the right side is `4`). -/
theorem theorem3_content :
    ThmAOracleCost 1 (fun _ _ _ => 0) ∧ ¬ ThmAOracleCost 1 (fun _ _ _ => 5) := by
  constructor
  · intro n m β hn hm hβ
    simp only
    positivity
  · intro h
    have := h 1 2 1 le_rfl le_rfl le_rfl
    norm_num [Real.logb_self_eq_one] at this

/-- Content of the parameter `m*`: `c = 9` has `n = 6`, `r = 3`, `k = 1`; with `C = 1`, `m* = 12^16 · 2^256`. -/
theorem mStar_example : mStar 1 6 1 3 = 12 ^ 16 * 2 ^ 256 := by
  unfold mStar; norm_num

end Content

#print axioms rdCyc_le_totient
#print axioms lemma4a_cF_bounds
#print axioms log_cF_ratio_le
#print axioms lemma4d
#print axioms lemma5
#print axioms lemma6c
#print axioms lemma7_place
#print axioms lemma7_symm
#print axioms lemma7_db_mem
#print axioms lemma8
#print axioms lemma9
#print axioms theorem3
#print axioms quasi_forward
#print axioms quasi_backward
#print axioms lemma4a_content
#print axioms lemma5_content
#print axioms lemma7_content
#print axioms lemma8_content
#print axioms lemma9_content
#print axioms theorem3_content

end CycB
