import U02W3_Qpe

/-!
# Main statements: the phase estimation circuit and its exact outcome amplitudes

* `qft_matrix`: the inverse quantum Fourier transform circuit computes the matrix
  `2^(-i/2) exp(-2 pi I j c / 2^i)` (little-endian numbers); the normalisation is the unitary one.
* `calls_qpe`, `length_qpe`: one phase estimation with `i` counter qubits costs `2^i - 1` calls to
  the system operator and `O(i^2)` gates.
* `qpe_eigen`: on an eigenvector the amplitude of outcome `y` is `levelAmp i omega y`.
* `qpe_prob_eigen`, `qpe_two_eigen`: outcome probabilities, also for two orthogonal eigenvectors.
-/

namespace U02W3

open Complex
open scoped Classical

variable {i : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

lemma sqrt_two_pow (i : ℕ) : Real.sqrt ((2 : ℝ) ^ i) = Real.sqrt 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

lemma rt_pow_eq (i : ℕ) : rt ^ i = ((1 / Real.sqrt ((2 : ℝ) ^ i) : ℝ) : ℂ) := by
  unfold rt
  rw [← Complex.ofReal_pow, sqrt_two_pow, one_div, inv_pow]

/-- Matrix of the inverse quantum Fourier transform: counter bit strings are the numbers
`j < 2^i` in little-endian bit order (qubit `t` has weight `2^t`), and
`run (invQft i) psi (c, s) = 2^(-i/2) * sum_j exp(-2 pi I j c / 2^i) * psi (j, s)`.
The factor is `1/sqrt(2^i)`, the unitary normalisation. -/
theorem qft_matrix (V : Matrix σ σ ℂ) (ψ : St i σ) (c : Fin i → Bool) (s : σ) :
    run V (invQft i) ψ (c, s) = ((1 / Real.sqrt ((2 : ℝ) ^ i) : ℝ) : ℂ) *
      ∑ j : Fin (2 ^ i), Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) *
        ((j.val : ℂ) * (cval c : ℂ) / 2 ^ i)) * ψ ((cEquiv i).symm j, s) := by
  rw [qft_matrix_sum, rt_pow_eq]
  congr 1
  rw [← Equiv.sum_comp (cEquiv i).symm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [kern_eq, cval_symm]

/-- With the factor `1 / 2^i` in place of `1 / sqrt (2^i)` the formula of `qft_matrix` fails
already for `i = 1`: the circuit is unitary. -/
theorem qft_matrix_unnormalised_false :
    ¬ ∀ (ψ : St 1 Unit) (c : Fin 1 → Bool),
      run (1 : Matrix Unit Unit ℂ) (invQft 1) ψ (c, ()) = (1 / (2 : ℂ) ^ 1) *
        ∑ j : Fin (2 ^ 1), Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) *
          ((j.val : ℂ) * (cval c : ℂ) / 2 ^ 1)) * ψ ((cEquiv 1).symm j, ()) := by
  intro h
  have h1 := h (fun _ => 1) (fun _ => false)
  rw [qft_matrix] at h1
  have hc : cval (fun _ : Fin 1 => false) = 0 := by
    have := cval_eq (fun _ : Fin 1 => false)
    simp [bn] at this
    exact_mod_cast this
  simp only [hc] at h1
  simp [Fin.sum_univ_two] at h1
  have h2 : (Real.sqrt 2 : ℝ) = 1 := by
    have h3 : ((Real.sqrt 2)⁻¹ * 2 : ℝ) = 1 := by
      have : (((Real.sqrt 2)⁻¹ * 2 : ℝ) : ℂ) = 1 := by push_cast; exact h1
      exact_mod_cast this
    have h4 : (0:ℝ) < Real.sqrt 2 := by positivity
    field_simp at h3
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

/-- Exact outcome amplitudes of the phase estimation circuit on an eigenvector `v` of the unitary
`V` with eigenvalue `exp(2 pi I omega)`, counter initially `|0^i>`: the amplitude at counter
outcome `y` (number `cval y`) and system index `s` is `levelAmp i omega (cval y) * v s`. -/
theorem qpe_eigen (V : Matrix σ σ ℂ) (_hV : V ∈ Matrix.unitaryGroup σ ℂ) (ω : ℝ) (v : σ → ℂ)
    (hv : V.mulVec v = Complex.exp (2 * Real.pi * Complex.I * ω) • v)
    (y : Fin i → Bool) (s : σ) :
    run V (qpe i) (tensor basis0 v) (y, s) = U02C10.levelAmp i ω (cval y) * v s :=
  qpe_amp V ω v hv y s

/-- The same amplitude indexed by outcome numbers `y < 2^i`. -/
theorem qpe_eigen_fin (V : Matrix σ σ ℂ) (_hV : V ∈ Matrix.unitaryGroup σ ℂ) (ω : ℝ)
    (v : σ → ℂ) (hv : V.mulVec v = Complex.exp (2 * Real.pi * Complex.I * ω) • v)
    (y : Fin (2 ^ i)) (s : σ) :
    run V (qpe i) (tensor basis0 v) ((cEquiv i).symm y, s) = U02C10.levelAmp i ω y.val * v s := by
  rw [qpe_amp V ω v hv, cval_symm]

/-- Parseval: the outcome amplitudes have total squared modulus one, so for a unit vector the
output state has total probability one. -/
theorem qpe_total_prob (V : Matrix σ σ ℂ) (_hV : V ∈ Matrix.unitaryGroup σ ℂ) (ω : ℝ)
    (v : σ → ℂ) (hv : V.mulVec v = Complex.exp (2 * Real.pi * Complex.I * ω) • v)
    (hn : nsq v = 1) :
    ∑ y ∈ Finset.range (2 ^ i), ‖U02C10.levelAmp i ω y‖ ^ 2 = 1 ∧
      outProb (run V (qpe i) (tensor basis0 v)) Finset.univ = 1 :=
  ⟨sum_levelAmp_sq i ω, by rw [qpe_prob_total V ω v hv, hn]⟩

/-- Probability of the counter outcome set `S`. -/
theorem qpe_prob_eigen (V : Matrix σ σ ℂ) (_hV : V ∈ Matrix.unitaryGroup σ ℂ) (ω : ℝ)
    (v : σ → ℂ) (hv : V.mulVec v = Complex.exp (2 * Real.pi * Complex.I * ω) • v)
    (S : Finset (Fin (2 ^ i))) :
    outProb (run V (qpe i) (tensor basis0 v)) S =
      ∑ y ∈ S, ‖U02C10.levelAmp i ω y‖ ^ 2 * nsq v :=
  qpe_prob V ω v hv S

/-- Two orthogonal unit eigenvectors with phases `omega_plus`, `omega_minus`: the outcome
probability of `S` is the sum of the two single-eigenvector probabilities weighted by `‖alpha‖^2`
and `‖beta‖^2`; the interference terms vanish. -/
theorem qpe_two_eigen (V : Matrix σ σ ℂ) (_hV : V ∈ Matrix.unitaryGroup σ ℂ) (ωp ωm : ℝ)
    (vp vm : σ → ℂ) (α β : ℂ)
    (hp : V.mulVec vp = Complex.exp (2 * Real.pi * Complex.I * ωp) • vp)
    (hm : V.mulVec vm = Complex.exp (2 * Real.pi * Complex.I * ωm) • vm)
    (np : nsq vp = 1) (nm : nsq vm = 1)
    (horth : ∑ s, vp s * (starRingEnd ℂ) (vm s) = 0) (S : Finset (Fin (2 ^ i))) :
    outProb (run V (qpe i) (tensor basis0 (fun s => α * vp s + β * vm s))) S =
      ∑ y ∈ S, (‖α‖ ^ 2 * ‖U02C10.levelAmp i ωp y‖ ^ 2 +
        ‖β‖ ^ 2 * ‖U02C10.levelAmp i ωm y‖ ^ 2) :=
  qpe_two V ωp ωm vp vm α β hp hm np nm horth S

/-! ### Non-vacuity -/

/-- The phase gate `diag(1, I)`. -/
def phaseGate : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, Complex.I]

/-- The Pauli `Z` gate. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The second basis vector. -/
def e1 : Fin 2 → ℂ := ![0, 1]

lemma phaseGate_unitary : phaseGate ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [phaseGate, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]

lemma pauliZ_unitary : pauliZ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]

lemma nsq_e1 : nsq e1 = 1 := by simp [nsq, e1, Fin.sum_univ_two]

lemma phaseGate_eigen : phaseGate.mulVec e1 =
    Complex.exp (2 * Real.pi * Complex.I * ((1 / 4 : ℝ) : ℂ)) • e1 := by
  have : (2 * (Real.pi : ℂ) * Complex.I * (((1 / 4 : ℝ)) : ℂ)) = (Real.pi / 2 : ℝ) * Complex.I := by
    push_cast; ring
  rw [this, show ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 by push_cast; ring,
    Complex.exp_pi_div_two_mul_I]
  ext a; fin_cases a <;> simp [phaseGate, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma pauliZ_eigen : pauliZ.mulVec e1 =
    Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) • e1 := by
  have : (2 * (Real.pi : ℂ) * Complex.I * (((1 / 2 : ℝ)) : ℂ)) = Real.pi * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_pi_mul_I]
  ext a; fin_cases a <;> simp [pauliZ, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The counter string `(1, 0)`, the number `1`. -/
def c1 : Fin 2 → Bool := ![true, false]

lemma cval_c1 : cval c1 = 1 := by
  have := cval_eq c1
  simp [bn, c1, Finset.sum_range_succ] at this
  exact_mod_cast this

lemma levelAmp_two_one : U02C10.levelAmp 2 (1 / 4) 1 = 1 := by
  unfold U02C10.levelAmp
  simp [Finset.sum_range_succ]
  try norm_num

lemma levelAmp_one_one : U02C10.levelAmp 1 (1 / 2) 1 = 1 := by
  unfold U02C10.levelAmp
  simp [Finset.sum_range_succ]
  try norm_num

/-- Two counter qubits, phase gate with eigenphase `1/4`: the amplitude at outcome number `1`
is `1`, and that outcome has probability `1`. -/
theorem nonvac_two :
    run phaseGate (qpe 2) (tensor basis0 e1) (c1, 1) = 1 ∧
      outProb (run phaseGate (qpe 2) (tensor basis0 e1)) {⟨1, by norm_num⟩} = 1 := by
  constructor
  · rw [qpe_eigen phaseGate phaseGate_unitary (1 / 4) e1 phaseGate_eigen, cval_c1,
      levelAmp_two_one]
    simp [e1]
  · rw [qpe_prob_eigen phaseGate phaseGate_unitary (1 / 4) e1 phaseGate_eigen]
    rw [Finset.sum_singleton]
    show ‖U02C10.levelAmp 2 (1 / 4) 1‖ ^ 2 * nsq e1 = 1
    rw [levelAmp_two_one, nsq_e1]; simp

/-- One counter qubit, Pauli `Z` with eigenphase `1/2`: outcome `1` has amplitude `1`. -/
theorem nonvac_one :
    run pauliZ (qpe 1) (tensor basis0 e1) (fun _ => true, 1) = 1 := by
  have hc : cval (fun _ : Fin 1 => true) = 1 := by
    have := cval_eq (fun _ : Fin 1 => true)
    simp [bn] at this
    exact_mod_cast this
  rw [qpe_eigen pauliZ pauliZ_unitary (1 / 2) e1 pauliZ_eigen, hc, levelAmp_one_one]
  simp [e1]

/-! ### Failing case: the swap layer cannot be omitted -/

/-- The circuit with the swap layer of the inverse transform left out. -/
noncomputable def qpeNoSwap (i : ℕ) : List (Instr i) := hLayer i i ++ powLayer i i ++ stages i i

lemma run_stages_basis (V : Matrix σ σ ℂ) (x : Fin i → Bool) (w : σ → ℂ) :
    run V (stages i i) (fun cs => if cs.1 = x then w cs.2 else 0) =
      fun cs => rt ^ i * ph (Phi x cs.1 i) * w cs.2 := by
  rw [← Psi_zero, run_stages V x w i le_rfl]
  funext ⟨c, s⟩
  have hs : Supp x c i := fun q hq => absurd q.2 (by omega)
  simp only [Psi, if_pos hs, one_mul]

lemma run_stages_sum (V : Matrix σ σ ℂ) (ψ : St i σ) (c : Fin i → Bool) (s : σ) :
    run V (stages i i) ψ (c, s) = rt ^ i * ∑ x : Fin i → Bool, ph (Phi x c i) * ψ (x, s) := by
  have hψ : ψ = ∑ x : Fin i → Bool, (fun cs : (Fin i → Bool) × σ =>
      if cs.1 = x then ψ (x, cs.2) else 0) := by
    funext ⟨c', s'⟩
    simp [Finset.sum_apply]
  conv_lhs => rw [hψ]
  rw [run_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have := congrFun (run_stages_basis V x (fun s => ψ (x, s))) (c, s)
  rw [this]; ring

lemma qpeNoSwap_amp (V : Matrix σ σ ℂ) (ω : ℝ) (v : σ → ℂ)
    (hv : V.mulVec v = Complex.exp (2 * Real.pi * Complex.I * ω) • v)
    (c : Fin i → Bool) (s : σ) :
    run V (qpeNoSwap i) (tensor basis0 v) (c, s) = rt ^ i * ∑ x : Fin i → Bool,
      ph (Phi x c i) * (rt ^ i * ph (-2 * ω * (cval x : ℝ)) * v s) := by
  unfold qpeNoSwap
  rw [run_append, run_append, run_hLayer V v i le_rfl, Hs_full ω v,
    run_powLayer V ω v hv i le_rfl, Lam_full, run_stages_sum]

lemma sum_fin2_bool (F : (Fin 2 → Bool) → ℂ) :
    ∑ x, F x = F ![false, false] + F ![false, true] + F ![true, false] + F ![true, true] := by
  rw [← Equiv.sum_comp (piFinTwoEquiv fun _ : Fin 2 => Bool).symm F]
  simp [Fintype.sum_prod_type, Fintype.sum_bool]
  ring

lemma ph_half : ph (1 / 2) = -Complex.I := by
  unfold ph
  have : -(Real.pi : ℂ) * Complex.I * (((1 / 2 : ℝ)) : ℂ) = -((Real.pi / 2 : ℂ) * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
  simp

lemma ph_neg_half : ph (-1 / 2) = Complex.I := by
  unfold ph
  have : -(Real.pi : ℂ) * Complex.I * (((-1 / 2 : ℝ)) : ℂ) = (Real.pi / 2 : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_pi_div_two_mul_I]

lemma ph_neg_one : ph (-1) = -1 := by
  unfold ph
  have : -(Real.pi : ℂ) * Complex.I * (((-1 : ℝ)) : ℂ) = (Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_pi_mul_I]

lemma Phi_two (x c : Fin 2 → Bool) :
    Phi x c 2 = bn c 0 * bn x 0 + bn c 0 * (bn x 1 / 2) + bn c 1 * bn x 1 := by
  unfold Phi
  simp [Finset.sum_range_succ, bn_ge x (show 2 ≤ 2 by norm_num), bn_ge x (show 2 ≤ 3 by norm_num)]

lemma cval_two (a b : Bool) :
    (cval ![a, b] : ℝ) = (if a then 1 else 0) + 2 * (if b then 1 else 0) := by
  rw [cval_eq]
  simp [Finset.sum_range_succ, bn]

/-- Without the swap layer the amplitude at outcome `1` for two counter qubits and eigenphase
`1/4` is `1/2` instead of `1`. -/
theorem noSwap_amp :
    run phaseGate (qpeNoSwap 2) (tensor basis0 e1) (c1, 1) = 1 / 2 := by
  rw [qpeNoSwap_amp phaseGate (1 / 4) e1 phaseGate_eigen, sum_fin2_bool]
  have h2 : rt ^ 2 = 1 / 2 := by rw [pow_two, rt_mul_rt]
  simp only [Phi_two, cval_two, h2]
  simp [bn, c1, e1]
  rw [show (-(2 * 4⁻¹ * 2) : ℝ) = -1 by norm_num, show (-(2 * 4⁻¹) : ℝ) = -1 / 2 by norm_num,
    show (-(2 * 4⁻¹ * (1 + 2)) : ℝ) = -3 / 2 by norm_num, show (1 + 2⁻¹ : ℝ) = 3 / 2 by norm_num,
    show (2⁻¹ : ℝ) = 1 / 2 by norm_num]
  have h32 : ph (3 / 2) * ph (-3 / 2) = 1 := by
    rw [← ph_add]; norm_num [ph_zero]
  rw [ph_zero, ph_one, ph_half, ph_neg_half, ph_neg_one]
  linear_combination (1 / 2 : ℂ) * h32

/-- Failing case: with the swap layer omitted, the outcome `1` has probability `1/4` instead of
the probability `1` of `nonvac_two`. -/
theorem noSwap_fails :
    ‖run phaseGate (qpeNoSwap 2) (tensor basis0 e1) (c1, 1)‖ ^ 2 ≠
      ‖run phaseGate (qpe 2) (tensor basis0 e1) (c1, 1)‖ ^ 2 := by
  rw [noSwap_amp, nonvac_two.1]
  norm_num

end U02W3
