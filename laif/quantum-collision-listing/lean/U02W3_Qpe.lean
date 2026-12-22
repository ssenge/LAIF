import U02W3_Qft
import U02C10_Iface

/-!
# Phase estimation on an eigenvector

The circuit `qpe i` started in the counter state `|0^i>` and an eigenvector `v` of the system
matrix with eigenvalue `exp(2 pi I omega)` produces at counter outcome `c` and system index `s`
the amplitude `levelAmp i omega (number of c) * v s`.
-/

namespace U02W3

open Complex
open scoped Classical

variable {i : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

/-- The counter basis state `|0^i>`. -/
def basis0 : (Fin i → Bool) → ℂ := fun c => if c = (fun _ => false) then 1 else 0

/-- Product state of a counter state and a system state. -/
def tensor (a : (Fin i → Bool) → ℂ) (v : σ → ℂ) : St i σ := fun cs => a cs.1 * v cs.2

/-- State after the first `k` Hadamards on `|0^i> ⊗ v`. -/
noncomputable def Hs (v : σ → ℂ) (k : ℕ) : St i σ := fun cs =>
  (if Supp (fun _ => false) cs.1 k then 1 else 0) * rt ^ k * v cs.2

lemma Hs_zero (v : σ → ℂ) : Hs v 0 = (tensor basis0 v : St i σ) := by
  funext ⟨c, s⟩
  simp only [Hs, tensor, basis0, pow_zero, mul_one]
  by_cases h : c = fun _ => false
  · subst h; simp [Supp]
  · have : ¬ Supp (fun _ => false) c 0 := fun H => h (funext fun q => H q (Nat.zero_le _))
    rw [if_neg this, if_neg h]

lemma run_hLayer (V : Matrix σ σ ℂ) (v : σ → ℂ) (k : ℕ) (hk : k ≤ i) :
    run V (hLayer i k) (tensor basis0 v) = Hs v k := by
  induction k with
  | zero => simpa [hLayer, run_nil] using (Hs_zero v).symm
  | succ k ih =>
    have hk' : k < i := hk
    unfold hLayer
    rw [dif_pos hk', run_append, ih (by omega), run_single]
    funext ⟨c, s⟩
    have e : ∀ b : Bool, Supp (fun _ : Fin i => false) (Function.update c ⟨k, hk'⟩ b) k ↔
        (b = false ∧ ∀ q : Fin i, k < q.val → c q = false) :=
      fun b => supp_update (fun _ => false) c ⟨k, hk'⟩ b
    simp only [stepFn, Hs, Fintype.sum_bool, e]
    by_cases hS : ∀ q : Fin i, k < q.val → c q = false
    · have hS' : Supp (fun _ => false) c (k + 1) := fun q hq => hS q (by omega)
      simp [hsign, hS', pow_succ]
      rw [if_pos hS]; ring
    · have hS' : ¬ Supp (fun _ => false) c (k + 1) := fun H => hS fun q hq => H q (by omega)
      simp [hS, hS']

/-- State after the first `k` controlled powers on an eigenvector with phase `omega`. -/
noncomputable def Lam (i : ℕ) (ω : ℝ) (v : σ → ℂ) (k : ℕ) : St i σ := fun cs =>
  rt ^ i * ph (-2 * ω * ∑ t ∈ Finset.range k, bn cs.1 t * 2 ^ t) * v cs.2

lemma Hs_full (ω : ℝ) (v : σ → ℂ) : Hs v i = Lam i ω v 0 := by
  funext ⟨c, s⟩
  have hS : Supp (fun _ => false) c i := fun q hq => absurd q.2 (by omega)
  simp [Hs, Lam, hS, ph_zero]

lemma matrix_pow_eigen (V : Matrix σ σ ℂ) (v : σ → ℂ) (lam : ℂ) (hv : V.mulVec v = lam • v)
    (n : ℕ) : (V ^ n).mulVec v = lam ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, ih, smul_smul, pow_succ]
    simp [mul_comm]

lemma run_powLayer (V : Matrix σ σ ℂ) (ω : ℝ) (v : σ → ℂ)
    (hv : V.mulVec v = Complex.exp (2 * Real.pi * Complex.I * ω) • v) (k : ℕ) (hk : k ≤ i) :
    run V (powLayer i k) (Lam i ω v 0) = Lam i ω v k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : k < i := hk
    unfold powLayer
    rw [dif_pos hk', run_append, ih (by omega), run_single]
    funext ⟨c, s⟩
    simp only [stepFn, Lam]
    have hpow := matrix_pow_eigen V v _ hv (2 ^ k)
    have hsum : ∀ A : ℂ, ∑ s', (V ^ 2 ^ k) s s' * (A * v s') =
        A * (Complex.exp (2 * Real.pi * Complex.I * ω) ^ 2 ^ k * v s) := by
      intro A
      have := congrFun hpow s
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
      rw [← this, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s' _ => by ring
    have hlam : Complex.exp (2 * Real.pi * Complex.I * ω) ^ 2 ^ k = ph (-2 * ω * 2 ^ k) := by
      rw [← Complex.exp_nat_mul]; unfold ph; congr 1; push_cast; ring
    have hb : bn c k = if c ⟨k, hk'⟩ then 1 else 0 := bn_fin c ⟨k, hk'⟩
    rw [Finset.sum_range_succ]
    by_cases hc : c ⟨k, hk'⟩ = true
    · simp only [hc, if_true]
      rw [hsum, hlam, hb, if_pos hc,
        show -2 * ω * (∑ t ∈ Finset.range k, bn c t * 2 ^ t + (1 : ℝ) * 2 ^ k) =
          -2 * ω * ∑ t ∈ Finset.range k, bn c t * 2 ^ t + (-2 * ω * 2 ^ k) by ring, ph_add]
      ring
    · simp only [hc, if_false]
      rw [hb, if_neg hc]; simp

lemma Lam_full (ω : ℝ) (v : σ → ℂ) :
    Lam i ω v i = fun cs => rt ^ i * ph (-2 * ω * (cval cs.1 : ℝ)) * v cs.2 := by
  funext ⟨c, s⟩
  simp only [Lam, cval_eq]

lemma sum_cval (F : ℕ → ℂ) :
    ∑ x : Fin i → Bool, F (cval x) = ∑ j ∈ Finset.range (2 ^ i), F j := by
  calc ∑ x : Fin i → Bool, F (cval x) = ∑ j : Fin (2 ^ i), F j.val :=
        Equiv.sum_comp (cEquiv i) (fun j : Fin (2 ^ i) => F j.val)
    _ = ∑ j ∈ Finset.range (2 ^ i), F j := Fin.sum_univ_eq_sum_range F _

lemma rt_pow_mul (i : ℕ) : rt ^ i * rt ^ i = 1 / (2 : ℂ) ^ i := by
  rw [← mul_pow, rt_mul_rt, one_div, one_div, inv_pow]

lemma term_eq (ω : ℝ) (j y : ℕ) :
    ph (2 * ((j : ℝ) * (y : ℝ) / 2 ^ i)) * ph (-2 * ω * (j : ℝ)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * ((ω : ℂ) - (y : ℂ) / (2 : ℂ) ^ i)) := by
  rw [← ph_add]; unfold ph; congr 1; push_cast; ring

/-- Amplitude of the phase estimation circuit on an eigenvector. -/
theorem qpe_amp (V : Matrix σ σ ℂ) (ω : ℝ) (v : σ → ℂ)
    (hv : V.mulVec v = Complex.exp (2 * Real.pi * Complex.I * ω) • v)
    (c : Fin i → Bool) (s : σ) :
    run V (qpe i) (tensor basis0 v) (c, s) = U02C10.levelAmp i ω (cval c) * v s := by
  unfold qpe
  rw [run_append, run_append, run_hLayer V v i le_rfl, Hs_full ω v,
    run_powLayer V ω v hv i le_rfl, Lam_full, qft_matrix_sum]
  have h1 : ∀ x : Fin i → Bool, kern x c * (rt ^ i * ph (-2 * ω * (cval x : ℝ)) * v s) =
      (rt ^ i * v s) * (ph (2 * ((cval x : ℝ) * (cval c : ℝ) / 2 ^ i)) *
        ph (-2 * ω * (cval x : ℝ))) := by
    intro x; unfold kern; ring
  simp only [h1]
  rw [← Finset.mul_sum, sum_cval (fun j => ph (2 * ((j : ℝ) * (cval c : ℝ) / 2 ^ i)) *
        ph (-2 * ω * (j : ℝ)))]
  unfold U02C10.levelAmp
  simp only [term_eq]
  rw [← mul_assoc, ← mul_assoc, rt_pow_mul]
  ring

/-! ### Normalisation and outcome probabilities -/

lemma geom_orth (N j k : ℕ) (hN : 0 < N) (hj : j < N) (hk : k < N) :
    ∑ y ∈ Finset.range N, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((j : ℂ) - k) * (-(y : ℂ) / N)) =
      if j = k then (N : ℂ) else 0 := by
  set r : ℂ := Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((j : ℂ) - k)) / N) with hr
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hterm : ∀ y : ℕ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((j : ℂ) - k) * (-(y : ℂ) / N)) = r ^ y := by
    intro y; rw [hr, ← Complex.exp_nat_mul]; congr 1; ring
  simp only [hterm]
  split_ifs with h
  · subst h; simp [hr]
  · have hrN : r ^ N = 1 := by
      rw [hr, ← Complex.exp_nat_mul]
      have : (N : ℂ) * (-(2 * (Real.pi : ℂ) * Complex.I * ((j : ℂ) - k)) / N) =
          (((k : ℤ) - j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp; push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    have hr1 : r ≠ 1 := by
      intro h1
      rw [hr, Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have h2 : (((k : ℤ) - j : ℤ) : ℂ) = ((n * N : ℤ) : ℂ) := by
        push_cast
        field_simp at hn
        linear_combination hn
      have h4 : ((k : ℤ) - j : ℤ) = n * N := by exact_mod_cast h2
      rcases lt_trichotomy n 0 with hn0 | hn0 | hn0
      · nlinarith [(by exact_mod_cast hN : (0:ℤ) < N)]
      · subst hn0; apply h; omega
      · nlinarith [(by exact_mod_cast hN : (0:ℤ) < N)]
    rw [geom_sum_eq hr1, hrN]; simp

noncomputable def LA (N : ℕ) (ω : ℝ) (y : ℕ) : ℂ :=
  (1 / (N : ℂ)) * ∑ j ∈ Finset.range N,
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * ((ω : ℂ) - (y : ℂ) / (N : ℂ)))

lemma conj_LA (N : ℕ) (ω : ℝ) (y : ℕ) : (starRingEnd ℂ) (LA N ω y) = (1 / (N : ℂ)) * ∑ k ∈ Finset.range N,
    Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((ω : ℂ) - (y : ℂ) / (N : ℂ)))) := by
  unfold LA
  rw [map_mul, map_sum]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_sub, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      map_natCast]
    ring

lemma sum_LA_sq (N : ℕ) (hN : 0 < N) (ω : ℝ) :
    ∑ y ∈ Finset.range N, ‖LA N ω y‖ ^ 2 = 1 := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  apply Complex.ofReal_injective
  have key : ∀ y : ℕ, (((‖LA N ω y‖ ^ 2 : ℝ)) : ℂ) = LA N ω y * (starRingEnd ℂ) (LA N ω y) := by
    intro y; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  have key' : ∀ y : ℕ, ((‖LA N ω y‖ : ℝ) : ℂ) ^ 2 = LA N ω y * (starRingEnd ℂ) (LA N ω y) := by
    intro y; rw [← key]; push_cast; rfl
  simp only [key', conj_LA]
  have h : ∀ y : ℕ, LA N ω y * ((1 / (N : ℂ)) * ∑ k ∈ Finset.range N,
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((ω : ℂ) - (y : ℂ) / (N : ℂ))))) =
      (1 / (N : ℂ)) ^ 2 * ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((j : ℂ) - k) * (ω : ℂ)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((j : ℂ) - k) * (-(y : ℂ) / N))) := by
    intro y
    unfold LA
    rw [mul_mul_mul_comm, Finset.sum_mul_sum, ← sq]
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring
  simp only [h]
  rw [← Finset.mul_sum]
  have h2 : ∑ y ∈ Finset.range N, ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
      (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((j : ℂ) - k) * (ω : ℂ)) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((j : ℂ) - k) * (-(y : ℂ) / N))) =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((j : ℂ) - k) * (ω : ℂ)) *
          ∑ y ∈ Finset.range N,
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((j : ℂ) - k) * (-(y : ℂ) / N)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
  rw [h2]
  have h3 : ∀ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((j : ℂ) - k) * (ω : ℂ)) *
        ∑ y ∈ Finset.range N,
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((j : ℂ) - k) * (-(y : ℂ) / N)) = N := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [Finset.sum_eq_single j]
    · rw [geom_orth N j j hN hj' hj']; simp
    · intro k hk hkj
      rw [geom_orth N j k hN hj' (Finset.mem_range.mp hk), if_neg (Ne.symm hkj)]; simp
    · intro h; exact absurd hj h
  rw [Finset.sum_congr rfl h3]
  simp
  field_simp

lemma levelAmp_eq (ω : ℝ) (y : ℕ) : U02C10.levelAmp i ω y = LA (2 ^ i) ω y := by
  unfold U02C10.levelAmp LA; push_cast; rfl

/-- The outcome amplitudes of phase estimation have total squared modulus one. -/
theorem sum_levelAmp_sq (i : ℕ) (ω : ℝ) :
    ∑ y ∈ Finset.range (2 ^ i), ‖U02C10.levelAmp i ω y‖ ^ 2 = 1 := by
  simp only [levelAmp_eq]
  exact sum_LA_sq (2 ^ i) (by positivity) ω

lemma cval_symm (y : Fin (2 ^ i)) : cval ((cEquiv i).symm y) = y.val := by
  simp [cval]

/-- Squared norm of a system vector. -/
noncomputable def nsq (v : σ → ℂ) : ℝ := ∑ s, ‖v s‖ ^ 2

/-- Probability that the counter reads an outcome in `S` (outcomes are numbers below `2^i`). -/
noncomputable def outProb (ψ : St i σ) (S : Finset (Fin (2 ^ i))) : ℝ :=
  ∑ y ∈ S, ∑ s, ‖ψ ((cEquiv i).symm y, s)‖ ^ 2

/-- Probability of an outcome set for an eigenvector input. -/
theorem qpe_prob (V : Matrix σ σ ℂ) (ω : ℝ) (v : σ → ℂ)
    (hv : V.mulVec v = Complex.exp (2 * Real.pi * Complex.I * ω) • v) (S : Finset (Fin (2 ^ i))) :
    outProb (run V (qpe i) (tensor basis0 v)) S =
      ∑ y ∈ S, ‖U02C10.levelAmp i ω y‖ ^ 2 * nsq v := by
  unfold outProb
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [qpe_amp V ω v hv, cval_symm, norm_mul, mul_pow, nsq, Finset.mul_sum]

/-- The total outcome probability is the squared norm of the system vector. -/
theorem qpe_prob_total (V : Matrix σ σ ℂ) (ω : ℝ) (v : σ → ℂ)
    (hv : V.mulVec v = Complex.exp (2 * Real.pi * Complex.I * ω) • v) :
    outProb (run V (qpe i) (tensor basis0 v)) Finset.univ = nsq v := by
  rw [qpe_prob V ω v hv, ← Finset.sum_mul]
  have := sum_levelAmp_sq i ω
  rw [← Fin.sum_univ_eq_sum_range (fun y => ‖U02C10.levelAmp i ω y‖ ^ 2)] at this
  rw [this, one_mul]

lemma sum_sq_two (A B : ℂ) (p q : σ → ℂ) (hp : nsq p = 1) (hq : nsq q = 1)
    (horth : ∑ s, p s * (starRingEnd ℂ) (q s) = 0) :
    ∑ s, ‖A * p s + B * q s‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  have h1 : ∀ s, ‖A * p s + B * q s‖ ^ 2 =
      ‖A‖ ^ 2 * ‖p s‖ ^ 2 + ‖B‖ ^ 2 * ‖q s‖ ^ 2 +
        2 * ((A * (starRingEnd ℂ) B) * (p s * (starRingEnd ℂ) (q s))).re := by
    intro s
    rw [Complex.sq_norm, Complex.normSq_add, ← Complex.sq_norm, ← Complex.sq_norm]
    simp only [norm_mul, mul_pow, map_mul]
    congr 2
    ring
  simp only [h1, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum, horth]
  have hp' : ∑ s, ‖p s‖ ^ 2 = 1 := hp
  have hq' : ∑ s, ‖q s‖ ^ 2 = 1 := hq
  rw [hp', hq']; simp

/-- Two orthogonal unit eigenvectors: the interference terms vanish. -/
theorem qpe_two (V : Matrix σ σ ℂ) (ωp ωm : ℝ) (vp vm : σ → ℂ) (α β : ℂ)
    (hp : V.mulVec vp = Complex.exp (2 * Real.pi * Complex.I * ωp) • vp)
    (hm : V.mulVec vm = Complex.exp (2 * Real.pi * Complex.I * ωm) • vm)
    (np : nsq vp = 1) (nm : nsq vm = 1)
    (horth : ∑ s, vp s * (starRingEnd ℂ) (vm s) = 0) (S : Finset (Fin (2 ^ i))) :
    outProb (run V (qpe i) (tensor basis0 (fun s => α * vp s + β * vm s))) S =
      ∑ y ∈ S, (‖α‖ ^ 2 * ‖U02C10.levelAmp i ωp y‖ ^ 2 +
        ‖β‖ ^ 2 * ‖U02C10.levelAmp i ωm y‖ ^ 2) := by
  have hsplit : (tensor basis0 (fun s => α * vp s + β * vm s) : St i σ) =
      α • tensor basis0 vp + β • tensor basis0 vm := by
    funext ⟨c, s⟩; simp only [tensor, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  unfold outProb
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hsplit, run_add, run_smul, run_smul]
  have : ∀ s, ‖(α • run V (qpe i) (tensor basis0 vp) + β • run V (qpe i) (tensor basis0 vm))
      ((cEquiv i).symm y, s)‖ ^ 2 = ‖(α * U02C10.levelAmp i ωp y) * vp s +
        (β * U02C10.levelAmp i ωm y) * vm s‖ ^ 2 := by
    intro s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, qpe_amp V ωp vp hp,
      qpe_amp V ωm vm hm, cval_symm]
    ring_nf
  simp only [this]
  rw [sum_sq_two _ _ vp vm np nm horth]
  simp only [norm_mul, mul_pow]

end U02W3
