import Mathlib

/-!
# The memory of complex synapses at early times

A synapse has finitely many internal states with weights in `[-1, 1]`. Plasticity events arrive at rate `1`; each one is a
potentiation with probability `p` and a depression otherwise, and moves the state with the stochastic matrix `P` or
`D`. `snr t` is the memory curve divided by the square root of the number of synapses.

* `snr_le`: `snr t ≤ exp (-t)` whenever `1 / 2 ≤ exp (-t)`, `4 p² (1 - p) ≤ exp (-t)` and `4 p (1 - p)² ≤ exp (-t)`.
* `snr_le_of_balanced`: for `p = 1 / 2` this holds for `0 ≤ t ≤ log 2`, for every number of states.
* `snr_le_of_le`: for every `p` it holds for `0 ≤ t ≤ log (27 / 16)`.
* `snr_two`: the synapse with two states reaches `exp (-t)` for every `t`.
* `snr_three`, `exp_lt_snr_three`: a synapse with three states exceeds `exp (-t)` for `t > 11 / 16`.
-/

noncomputable section

namespace SynapseEnvelope

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A synapse with internal states `ι`. -/
structure Synapse (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- the probability that an event is a potentiation -/
  p : ℝ
  /-- the transition matrix of a potentiation -/
  P : Matrix ι ι ℝ
  /-- the transition matrix of a depression -/
  D : Matrix ι ι ℝ
  /-- the distribution of the state before the memory is stored -/
  π : ι → ℝ
  /-- the weights of the states -/
  w : ι → ℝ
  p_nonneg : 0 ≤ p
  p_le_one : p ≤ 1
  P_mem : P ∈ rowStochastic ℝ ι
  D_mem : D ∈ rowStochastic ℝ ι
  π_nonneg : ∀ i, 0 ≤ π i
  π_sum : ∑ i, π i = 1
  stationary : π ᵥ* (p • P + (1 - p) • D) = π
  abs_w_le : ∀ i, |w i| ≤ 1

namespace Synapse

variable (s : Synapse ι)

/-- The transition matrix of an event of unknown sign. -/
def T : Matrix ι ι ℝ := s.p • s.P + (1 - s.p) • s.D

/-- The memory curve at time `t`, divided by the square root of the number of synapses. -/
def snr (t : ℝ) : ℝ :=
  2 * s.p * (1 - s.p) * (s.π ⬝ᵥ (((s.P - s.D) * NormedSpace.exp (t • (s.T - 1))) *ᵥ s.w))

/-- The mean weight after a transition with the matrix `A`, as a linear map. -/
def val : Matrix ι ι ℝ →ₗ[ℝ] ℝ where
  toFun A := s.π ⬝ᵥ (A *ᵥ s.w)
  map_add' A B := by rw [add_mulVec, dotProduct_add]
  map_smul' c A := by rw [smul_mulVec, dotProduct_smul, RingHom.id_apply]

theorem val_apply (A : Matrix ι ι ℝ) : s.val A = s.π ⬝ᵥ (A *ᵥ s.w) := rfl

theorem T_mem : s.T ∈ rowStochastic ℝ ι := by
  rw [mem_rowStochastic_iff_sum]
  constructor
  · intro i j
    simp only [T, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg s.p_nonneg (nonneg_of_mem_rowStochastic s.P_mem))
      (mul_nonneg (sub_nonneg.2 s.p_le_one) (nonneg_of_mem_rowStochastic s.D_mem))
  · intro i
    simp only [T, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_row_of_mem_rowStochastic s.P_mem, sum_row_of_mem_rowStochastic s.D_mem]
    ring

theorem abs_val_le {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι) : |s.val A| ≤ 1 := by
  have h1 : ∀ i, |(A *ᵥ s.w) i| ≤ 1 := fun i => by
    calc |∑ j, A i j * s.w j| ≤ ∑ j, |A i j * s.w j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, A i j := Finset.sum_le_sum fun j _ => by
        rw [abs_mul, abs_of_nonneg (nonneg_of_mem_rowStochastic hA)]
        exact mul_le_of_le_one_right (nonneg_of_mem_rowStochastic hA) (s.abs_w_le j)
      _ = 1 := sum_row_of_mem_rowStochastic hA i
  calc |∑ i, s.π i * (A *ᵥ s.w) i| ≤ ∑ i, |s.π i * (A *ᵥ s.w) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, s.π i := Finset.sum_le_sum fun i _ => by
      rw [abs_mul, abs_of_nonneg (s.π_nonneg i)]
      exact mul_le_of_le_one_right (s.π_nonneg i) (h1 i)
    _ = 1 := s.π_sum

theorem val_pow_mul (j : ℕ) (A : Matrix ι ι ℝ) : s.val (s.T ^ j * A) = s.val A := by
  induction j generalizing A with
  | zero => rw [pow_zero, one_mul]
  | succ j ih =>
    rw [pow_succ, mul_assoc, ih, val_apply, val_apply, ← mulVec_mulVec, dotProduct_mulVec s.π, T, s.stationary]

/-- The covariance of the weight with the sign of the event `k` events ago. -/
def cov (k : ℕ) : ℝ := 2 * s.p * (1 - s.p) * s.val ((s.P - s.D) * s.T ^ k)

/-- The probability of `k` events in a time `t`. -/
def pois (t : ℝ) (k : ℕ) : ℝ := Real.exp (-t) * (t ^ k / k.factorial)

theorem hasSum_pois (t : ℝ) : HasSum (pois t) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) t).mul_left (Real.exp (-t))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  exact h

theorem pois_nonneg {t : ℝ} (ht : 0 ≤ t) (k : ℕ) : 0 ≤ pois t k := by
  unfold pois
  positivity

theorem pois_zero (t : ℝ) : pois t 0 = Real.exp (-t) := by simp [pois]

open scoped Matrix.Norms.Operator in
theorem hasSum_exp (t : ℝ) :
    HasSum (fun k => pois t k • s.T ^ k) (NormedSpace.exp (t • (s.T - 1))) := by
  have h1 : NormedSpace.exp (t • (s.T - 1)) = Real.exp (-t) • NormedSpace.exp (t • s.T) := by
    have h2 : t • (s.T - 1) = algebraMap ℝ (Matrix ι ι ℝ) (-t) + t • s.T := by
      rw [Algebra.algebraMap_eq_smul_one, smul_sub, neg_smul]
      abel
    have h3 : NormedSpace.exp (algebraMap ℝ (Matrix ι ι ℝ) (-t)) = algebraMap ℝ (Matrix ι ι ℝ) (Real.exp (-t)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.algebraMap_exp_comm (𝕂 := ℝ) (𝔸 := Matrix ι ι ℝ) (-t)).symm
    rw [h2, Matrix.exp_add_of_commute _ _ (Algebra.commute_algebraMap_left (-t) (t • s.T)), h3, ← Algebra.smul_def]
  rw [h1]
  have h3 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • s.T)).const_smul (Real.exp (-t))
  refine h3.congr_fun fun k => ?_
  rw [smul_pow, smul_smul, smul_smul, pois]
  congr 1
  ring

/-- The memory curve is the covariance with an event that is `k` events old with probability `pois t k`. -/
theorem hasSum_snr (t : ℝ) : HasSum (fun k => pois t k * s.cov k) (s.snr t) := by
  let φ : Matrix ι ι ℝ →ₗ[ℝ] ℝ := (2 * s.p * (1 - s.p)) • s.val ∘ₗ LinearMap.mulLeft ℝ (s.P - s.D)
  have hφ : ∀ A, φ A = 2 * s.p * (1 - s.p) * (s.π ⬝ᵥ (((s.P - s.D) * A) *ᵥ s.w)) := fun A => rfl
  have hc : Continuous φ := by
    have : (φ : Matrix ι ι ℝ → ℝ) = fun A => 2 * s.p * (1 - s.p) * (s.π ⬝ᵥ (((s.P - s.D) * A) *ᵥ s.w)) := rfl
    rw [this]
    fun_prop
  have h := (s.hasSum_exp t).map φ hc
  rw [hφ] at h
  refine h.congr_fun fun k => ?_
  rw [Function.comp_apply, map_smul, hφ, smul_eq_mul]
  rfl

/-- The newest event and one older event: the weight cannot follow both. -/
theorem pair_le {c : ℝ} (hc : 1 / 2 ≤ c) (h1 : 4 * s.p ^ 2 * (1 - s.p) ≤ c)
    (h2 : 4 * s.p * (1 - s.p) ^ 2 ≤ c) (j : ℕ) : c * s.cov 0 + (1 - c) * s.cov (j + 1) ≤ c := by
  have hR := pow_mem s.T_mem j
  have e1 := abs_le.1 (s.abs_val_le (mul_mem (mul_mem s.P_mem hR) s.P_mem))
  have e2 := s.abs_val_le (mul_mem (mul_mem s.P_mem hR) s.D_mem)
  have e3 := s.abs_val_le (mul_mem (mul_mem s.D_mem hR) s.P_mem)
  have e4 := abs_le.1 (s.abs_val_le (mul_mem (mul_mem s.D_mem hR) s.D_mem))
  set v1 := s.val (s.P * s.T ^ j * s.P)
  set v2 := s.val (s.P * s.T ^ j * s.D)
  set v3 := s.val (s.D * s.T ^ j * s.P)
  set v4 := s.val (s.D * s.T ^ j * s.D)
  have a0 : s.val ((s.P - s.D) * s.T ^ 0) = s.p * (v1 - v2) + (1 - s.p) * (v3 - v4) := by
    rw [pow_zero, mul_one, ← s.val_pow_mul (j + 1), pow_succ']
    nth_rewrite 1 [T]
    simp only [add_mul, mul_sub, smul_mul_assoc, map_add, map_sub, map_smul, smul_eq_mul, v1, v2, v3, v4]
    ring
  have ak : s.val ((s.P - s.D) * s.T ^ (j + 1)) = s.p * (v1 - v3) + (1 - s.p) * (v2 - v4) := by
    rw [pow_succ, ← mul_assoc]
    nth_rewrite 2 [T]
    simp only [mul_add, sub_mul, mul_smul_comm, map_add, map_sub, map_smul, smul_eq_mul, v1, v2, v3, v4]
  rw [cov, cov, a0, ak]
  have hp := s.p_nonneg
  have hq : 0 ≤ 1 - s.p := sub_nonneg.2 s.p_le_one
  generalize hqe : 1 - s.p = q at *
  generalize s.p = p at *
  have hpq : p + q = 1 := by linarith
  have h4 : 4 * (p * q) ≤ 1 := by nlinarith [sq_nonneg (p - q)]
  have h0 : 0 ≤ p * q := mul_nonneg hp hq
  have b1 : p * v1 ≤ p := mul_le_of_le_one_right hp e1.2
  have b4 : -(q * v4) ≤ q := by nlinarith [e4.1]
  have b2 : ((1 - c) * q - c * p) * v2 ≤ |(1 - c) * q - c * p| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) e2)
  have b3 : (c * q - (1 - c) * p) * v3 ≤ |c * q - (1 - c) * p| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) e3)
  have key : 2 * (p * q) * (p + q + |(1 - c) * q - c * p| + |c * q - (1 - c) * p|) ≤ c := by
    rcases abs_cases ((1 - c) * q - c * p) with ⟨h5, -⟩ | ⟨h5, -⟩ <;>
      rcases abs_cases (c * q - (1 - c) * p) with ⟨h6, -⟩ | ⟨h6, -⟩ <;> rw [h5, h6]
    · have : p + q + ((1 - c) * q - c * p) + (c * q - (1 - c) * p) = 2 * q := by ring
      rw [this]
      nlinarith
    · have : p + q + ((1 - c) * q - c * p) + -(c * q - (1 - c) * p) = 2 * (1 - c) := by
        linear_combination (2 - 2 * c) * hpq
      rw [this]
      nlinarith
    · have : p + q + -((1 - c) * q - c * p) + (c * q - (1 - c) * p) = 2 * c := by
        linear_combination (2 * c) * hpq
      rw [this]
      nlinarith
    · have : p + q + -((1 - c) * q - c * p) + -(c * q - (1 - c) * p) = 2 * p := by ring
      rw [this]
      nlinarith
  calc c * (2 * p * q * (p * (v1 - v2) + q * (v3 - v4))) + (1 - c) * (2 * p * q * (p * (v1 - v3) + q * (v2 - v4)))
      = 2 * (p * q) * (p * v1 + -(q * v4) + ((1 - c) * q - c * p) * v2 + (c * q - (1 - c) * p) * v3) := by ring
    _ ≤ 2 * (p * q) * (p + q + |(1 - c) * q - c * p| + |c * q - (1 - c) * p|) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ ≤ c := key

/-- **The bound at early times**, for every number of states. -/
theorem snr_le {t : ℝ} (ht : 0 ≤ t) (h0 : 1 / 2 ≤ Real.exp (-t))
    (h1 : 4 * s.p ^ 2 * (1 - s.p) ≤ Real.exp (-t)) (h2 : 4 * s.p * (1 - s.p) ^ 2 ≤ Real.exp (-t)) :
    s.snr t ≤ Real.exp (-t) := by
  have hpair := s.pair_le h0 h1 h2
  rcases ht.eq_or_lt with rfl | ht'
  · have h3 := (s.hasSum_snr 0).unique (hasSum_single 0 fun k hk => by simp [pois, hk])
    have h4 := hpair 0
    rw [h3, pois_zero]
    simpa using h4
  set c := Real.exp (-t) with hc
  have hlt : c < 1 := by
    rw [hc, Real.exp_lt_one_iff]
    linarith
  have hg := (((hasSum_pois t).mul_right (c - c * s.cov 0)).sub ((s.hasSum_snr t).mul_left (1 - c)))
  have h5 := le_hasSum hg 0 fun k hk => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have := mul_le_mul_of_nonneg_left (hpair j) (pois_nonneg ht (j + 1))
    simp only [Nat.succ_eq_add_one]
    nlinarith
  rw [pois_zero, ← hc] at h5
  have h6 : (1 - c) * s.snr t ≤ (1 - c) * c := by nlinarith
  exact le_of_mul_le_mul_left h6 (by linarith)

/-- **Balanced events**: no synapse exceeds `exp (-t)` up to `t = log 2`. -/
theorem snr_le_of_balanced (hp : s.p = 1 / 2) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ Real.log 2) :
    s.snr t ≤ Real.exp (-t) := by
  have h : 1 / 2 ≤ Real.exp (-t) := by
    rw [one_div, ← Real.exp_log (show (0 : ℝ) < 2 by norm_num), ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by linarith)
  refine s.snr_le ht h ?_ ?_ <;> rw [hp] <;> linarith

/-- **Any balance**: no synapse exceeds `exp (-t)` up to `t = log (27 / 16)`. -/
theorem snr_le_of_le {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ Real.log (27 / 16)) : s.snr t ≤ Real.exp (-t) := by
  have h : 16 / 27 ≤ Real.exp (-t) := by
    have h1 : (16 / 27 : ℝ) = Real.exp (-Real.log (27 / 16)) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    rw [h1]
    exact Real.exp_le_exp.2 (by linarith)
  have hp := s.p_nonneg
  have hq := s.p_le_one
  refine s.snr_le ht (by linarith) (le_trans ?_ h) (le_trans ?_ h)
  · nlinarith [mul_nonneg (sq_nonneg (s.p - 2 / 3)) (by linarith : (0 : ℝ) ≤ s.p + 1 / 3)]
  · nlinarith [mul_nonneg (sq_nonneg (s.p - 1 / 3)) (by linarith : (0 : ℝ) ≤ 4 / 3 - s.p)]

end Synapse

/-! ### Two examples -/

/-- The synapse with two states in which each event sets the weight to its sign. -/
def two : Synapse (Fin 2) where
  p := 1 / 2
  P := !![0, 1; 0, 1]
  D := !![1, 0; 1, 0]
  π := ![1 / 2, 1 / 2]
  w := ![-1, 1]
  p_nonneg := by norm_num
  p_le_one := by norm_num
  P_mem := by
    rw [mem_rowStochastic_iff_sum]
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> simp
    · intro i
      fin_cases i <;> simp [Fin.sum_univ_succ]
  D_mem := by
    rw [mem_rowStochastic_iff_sum]
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> simp
    · intro i
      fin_cases i <;> simp [Fin.sum_univ_succ]
  π_nonneg := by
    intro i
    fin_cases i <;> simp
  π_sum := by norm_num [Fin.sum_univ_succ]
  stationary := by
    ext i
    fin_cases i <;> norm_num [vecMul, dotProduct, Fin.sum_univ_succ]
  abs_w_le := by
    intro i
    fin_cases i <;> simp

/-- **The synapse with two states reaches the bound.** -/
theorem snr_two (t : ℝ) : two.snr t = Real.exp (-t) := by
  have h0 : two.cov 0 = 1 := by
    norm_num [Synapse.cov, Synapse.val_apply, two, mulVec, dotProduct, Fin.sum_univ_succ]
  have hz : (two.P - two.D) * two.T = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [two, Synapse.T, Matrix.mul_apply, Fin.sum_univ_succ]
  have h := (two.hasSum_snr t).unique (hasSum_single 0 fun k hk => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [Synapse.cov, Nat.succ_eq_add_one, pow_succ', ← mul_assoc (two.P - two.D), hz, zero_mul, map_zero, mul_zero, mul_zero])
  rw [h, Synapse.pois_zero, h0, mul_one]

/-- A synapse with three states whose weight is `1` if the last two events were potentiations; an event is a
potentiation with probability `2 / 3`. -/
def three : Synapse (Fin 3) where
  p := 2 / 3
  P := !![0, 1, 0; 0, 0, 1; 0, 0, 1]
  D := !![1, 0, 0; 1, 0, 0; 1, 0, 0]
  π := ![1 / 3, 2 / 9, 4 / 9]
  w := ![-1, -1, 1]
  p_nonneg := by norm_num
  p_le_one := by norm_num
  P_mem := by
    rw [mem_rowStochastic_iff_sum]
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> simp
    · intro i
      fin_cases i <;> simp [Fin.sum_univ_succ]
  D_mem := by
    rw [mem_rowStochastic_iff_sum]
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> simp
    · intro i
      fin_cases i <;> simp [Fin.sum_univ_succ]
  π_nonneg := by
    intro i
    fin_cases i <;> norm_num
  π_sum := by norm_num [Fin.sum_univ_succ]
  stationary := by
    ext i
    fin_cases i <;> norm_num [vecMul, dotProduct, Fin.sum_univ_succ]
  abs_w_le := by
    intro i
    fin_cases i <;> simp

theorem snr_three (t : ℝ) : three.snr t = 16 / 27 * (1 + t) * Real.exp (-t) := by
  have h0 : three.cov 0 = 16 / 27 := by
    norm_num [Synapse.cov, Synapse.val_apply, three, mulVec, dotProduct, Fin.sum_univ_succ]
  have h1 : three.cov 1 = 16 / 27 := by
    norm_num [Synapse.cov, Synapse.val_apply, Synapse.T, three, mulVec, dotProduct, Matrix.mul_apply,
      Fin.sum_univ_succ]
  have hz : (three.P - three.D) * three.T * three.T = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [three, Synapse.T, Matrix.mul_apply, Fin.sum_univ_succ]
  have h := (three.hasSum_snr t).unique (hasSum_sum_of_ne_finset_zero (s := Finset.range 2) fun k hk => by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by rw [Finset.mem_range] at hk; omega⟩
    rw [Synapse.cov, pow_succ', pow_succ', ← mul_assoc (three.P - three.D), ← mul_assoc ((three.P - three.D) * three.T), hz, zero_mul, map_zero, mul_zero, mul_zero])
  rw [h, Finset.sum_range_succ, Finset.sum_range_one, h0, h1]
  simp [Synapse.pois]
  ring

/-- For events that are not balanced the bound fails after `t = 11 / 16`. -/
theorem exp_lt_snr_three {t : ℝ} (ht : 11 / 16 < t) : Real.exp (-t) < three.snr t := by
  rw [snr_three]
  have := Real.exp_pos (-t)
  nlinarith

end SynapseEnvelope
