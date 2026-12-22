import PalinTest.Basic
import QueryModel

/-!
# The one-query Fourier sample

The registers are `i : ZMod n`, a bit `b` and a value register over `Option α`, initially `none`. The query
exchanges `none` and `some (f i b)` in the value register. Then the Fourier transform of `ZMod n` is applied to
`i` and the bit is measured in the `X` or the `Y` basis, chosen uniformly at random. The law of the outcome is
given by the squared amplitudes (Born rule).
-/

namespace PalinTest

open Finset QueryModel Complex
open scoped ENNReal ComplexConjugate

variable {n : ℕ} [NeZero n] {α : Type} [Fintype α] [DecidableEq α]

local notation "ψ" => (ZMod.stdAddChar : AddChar (ZMod n) ℂ)

/-- Uniform superposition over `(i, b)` with empty value register. -/
noncomputable def psi0 (_i : ZMod n) (_b : Bool) (z : Option α) : ℂ :=
  if z = none then ((Real.sqrt (2 * n))⁻¹ : ℝ) else 0

/-- The state after one query to `f`: the value register goes through the transposition of `none` and
`some (f i b)`. -/
noncomputable def psi1 (f : ZMod n → Bool → α) (i : ZMod n) (b : Bool) (z : Option α) : ℂ :=
  psi0 i b (Equiv.swap none (some (f i b)) z)

/-- The four measurement directions: `j = 0, 2` are the `X` basis, `j = 1, 3` the `Y` basis. -/
noncomputable def phase (j : Fin 4) : ℂ := I ^ (j : ℕ)

/-- Amplitude of the outcome: Fourier transform `|i⟩ ↦ n^{-1/2} Σ_k ψ(k i) |k⟩` on the index and overlap of
the bit with `(|0⟩ + φ |1⟩)/√2`. -/
noncomputable def amp (f : ZMod n → Bool → α) (k : ZMod n) (j : Fin 4) (z : Option α) : ℂ :=
  ((Real.sqrt n)⁻¹ : ℝ) * ∑ i, ψ (k * i) *
    (((Real.sqrt 2)⁻¹ : ℝ) * (psi1 f i false z + conj (phase j) * psi1 f i true z))

/-- Born rule; the basis (`X` or `Y`) is chosen with probability `1/2`. -/
noncomputable def bornProb (f : ZMod n → Bool → α) (o : ZMod n × Fin 4) : ℝ :=
  2⁻¹ * ∑ z : Option α, normSq (amp f o.1 o.2 z)

/-- Fourier coefficient of the level set `{i : f i b = v}`. -/
noncomputable def coef (f : ZMod n → Bool → α) (b : Bool) (v : α) (k : ZMod n) : ℂ :=
  ∑ i, if f i b = v then ψ (k * i) else 0

lemma psi1_none (f : ZMod n → Bool → α) (i : ZMod n) (b : Bool) : psi1 f i b none = 0 := by
  simp [psi1, psi0, Equiv.swap_apply_left]

lemma psi1_some (f : ZMod n → Bool → α) (i : ZMod n) (b : Bool) (v : α) :
    psi1 f i b (some v) = if f i b = v then ((Real.sqrt (2 * n))⁻¹ : ℝ) else 0 := by
  unfold psi1 psi0
  by_cases h : f i b = v
  · subst h; simp
  · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using Ne.symm h)]; simp [h]

lemma amp_none (f : ZMod n → Bool → α) (k : ZMod n) (j : Fin 4) : amp f k j none = 0 := by
  simp [amp, psi1_none]

lemma amp_some (f : ZMod n → Bool → α) (k : ZMod n) (j : Fin 4) (v : α) :
    amp f k j (some v) = ((2 * n : ℝ)⁻¹ : ℝ) * (coef f false v k + conj (phase j) * coef f true v k) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne n))
  have hc : (Real.sqrt n)⁻¹ * (Real.sqrt 2)⁻¹ * (Real.sqrt (2 * n))⁻¹ = (2 * n : ℝ)⁻¹ := by
    rw [← mul_inv, ← mul_inv, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    have h1 := Real.mul_self_sqrt (show (0:ℝ) ≤ n from hn.le)
    have h2 := Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    linear_combination (Real.sqrt 2 * Real.sqrt 2) * h1 + (n : ℝ) * h2
  rw [← hc]
  unfold amp coef
  simp only [psi1_some, Complex.ofReal_mul]
  rw [mul_sum (s := univ) (a := conj (phase j)), ← sum_add_distrib, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp <;> ring

lemma bornProb_eq (f : ZMod n → Bool → α) (k : ZMod n) (j : Fin 4) :
    bornProb f (k, j) = (8 * (n : ℝ) ^ 2)⁻¹ *
      ∑ v : α, normSq (coef f false v k + conj (phase j) * coef f true v k) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  unfold bornProb
  rw [Fintype.sum_option]
  simp only [amp_none, amp_some, map_zero, zero_add, normSq_mul, normSq_ofReal]
  rw [← mul_sum]
  field_simp
  ring

lemma sum_phase_normSq (a b : ℂ) :
    ∑ j : Fin 4, ((normSq (a + conj (phase j) * b) : ℝ) : ℂ) = 4 * (a * conj a + b * conj b) := by
  simp only [Fin.sum_univ_four, phase, ← mul_conj, map_add, map_mul, starRingEnd_self_apply, map_pow, map_neg, conj_I, neg_neg,
    Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl]
  have h3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  have h6 : I ^ 6 = -1 := by rw [show (6:ℕ) = 2 * 3 by rfl, pow_mul, I_sq]; ring
  have h9 : I ^ 9 = I := by rw [pow_succ, show (8:ℕ) = 2 * 4 by rfl, pow_mul, I_sq]; ring
  ring_nf
  simp only [I_sq, I_pow_four, h3, h6, h9]
  ring

lemma sum_phase_phase_normSq (a b : ℂ) :
    ∑ j : Fin 4, phase j * ((normSq (a + conj (phase j) * b) : ℝ) : ℂ) = 4 * (b * conj a) := by
  simp only [Fin.sum_univ_four, phase, ← mul_conj, map_add, map_mul, starRingEnd_self_apply, map_pow, map_neg, conj_I, neg_neg,
    Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl]
  have h3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  have h6 : I ^ 6 = -1 := by rw [show (6:ℕ) = 2 * 3 by rfl, pow_mul, I_sq]; ring
  have h9 : I ^ 9 = I := by rw [pow_succ, show (8:ℕ) = 2 * 4 by rfl, pow_mul, I_sq]; ring
  ring_nf
  simp only [I_sq, I_pow_four, h3, h6, h9]
  ring

lemma conj_psi (t : ZMod n) : conj (ψ t) = ψ (-t) := (AddChar.map_neg_eq_conj ψ t).symm

lemma conj_coef (f : ZMod n → Bool → α) (b : Bool) (v : α) (k : ZMod n) :
    conj (coef f b v k) = ∑ i, if f i b = v then ψ (-(k * i)) else 0 := by
  unfold coef
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [conj_psi]

/-- Autocorrelation `Pr_a[x a = x (a + d)]`. -/
noncomputable def R (x : ZMod n → α) (d : ZMod n) : ℝ :=
  (univ.filter fun a => x a = x (a + d)).card / n

lemma parseval_autocorr (f : ZMod n → Bool → α) (b : Bool) (d : ZMod n) :
    ∑ v : α, ∑ k : ZMod n, coef f b v k * conj (coef f b v k) * ψ (k * d) =
      (n : ℂ) ^ 2 * R (fun i => f i b) d := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  have h := fourier_autocorr (fun i => f i b) d
  simp only [conj_coef]
  unfold coef
  rw [h]
  unfold R
  push_cast
  field_simp

lemma R_zero (x : ZMod n → α) : R x 0 = 1 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  simp [R, ZMod.card, hn]

lemma parseval_total (f : ZMod n → Bool → α) (b : Bool) :
    ∑ v : α, ∑ k : ZMod n, coef f b v k * conj (coef f b v k) = (n : ℂ) ^ 2 := by
  have h := parseval_autocorr f b 0
  simpa [R_zero] using h

/-- Expectation of `g(k) h(j)` under the Born rule. -/
lemma born_expect (f : ZMod n → Bool → α) (g : ZMod n → ℂ) (h : Fin 4 → ℂ) :
    ∑ o : ZMod n × Fin 4, (bornProb f o : ℂ) * (g o.1 * h o.2) =
      (8 * (n : ℂ) ^ 2)⁻¹ * ∑ v : α, ∑ k : ZMod n, g k *
        ∑ j : Fin 4, h j * ((normSq (coef f false v k + conj (phase j) * coef f true v k) : ℝ) : ℂ) := by
  rw [Fintype.sum_prod_type]
  rw [sum_comm (s := (univ : Finset α)), mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [bornProb_eq]
  push_cast
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun j _ => ?_
  ring

lemma sum_bornProb (f : ZMod n → Bool → α) : ∑ o, bornProb f o = 1 := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  have h := born_expect f (fun _ => 1) (fun _ => 1)
  simp only [one_mul, mul_one, sum_phase_normSq] at h
  simp only [← mul_sum, sum_add_distrib, parseval_total] at h
  have : ((∑ o, bornProb f o : ℝ) : ℂ) = 1 := by
    push_cast; rw [h]; field_simp; ring
  exact_mod_cast this

lemma bornProb_nonneg (f : ZMod n → Bool → α) (o : ZMod n × Fin 4) : 0 ≤ bornProb f o :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ => normSq_nonneg _)

/-- Outcome law `(k, j)` of one quantum sample; the recorded value is `Z = 2 · phase j`. -/
noncomputable def sampleLaw (f : ZMod n → Bool → α) : PMF (ZMod n × Fin 4) :=
  PMF.ofFintype (fun o => ENNReal.ofReal (bornProb f o)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun o _ => bornProb_nonneg f o, sum_bornProb, ENNReal.ofReal_one])

/-- The two halves of the coset state differ by the phase of the hidden reflection or shift `c`. -/
def Hidden (f : ZMod n → Bool → α) (c : ZMod n) : Prop :=
  ∀ v k, coef f true v k = ψ (-(k * c)) * coef f false v k

lemma psi_mul_neg (t : ZMod n) : ψ t * ψ (-t) = 1 := by
  rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

lemma normSq_coef_eq (f : ZMod n → Bool → α) (c : ZMod n) (hf : Hidden f c) (v : α) (k : ZMod n) :
    coef f true v k * conj (coef f true v k) = coef f false v k * conj (coef f false v k) := by
  rw [hf v k, map_mul, conj_psi, neg_neg]
  linear_combination (coef f false v k * conj (coef f false v k)) * psi_mul_neg (-(k * c))
    + 0 * psi_mul_neg (k * c) + (coef f false v k * conj (coef f false v k)) * (by rw [neg_neg]; ring :
      ψ (-(k * c)) * ψ (k * c) - ψ (-(k * c)) * ψ (- -(k * c)) = 0)

/-- The `k` marginal has characteristic function given by the autocorrelation. -/
lemma sample_char (f : ZMod n → Bool → α) (c : ZMod n) (hf : Hidden f c) (d : ZMod n) :
    ∑ o, (bornProb f o : ℂ) * ψ (o.1 * d) = R (fun i => f i false) d := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  have h := born_expect f (fun k => ψ (k * d)) (fun _ => 1)
  simp only [one_mul, mul_one, sum_phase_normSq, normSq_coef_eq f c hf] at h
  rw [h]
  have : ∀ v : α, ∀ k : ZMod n, ψ (k * d) * (4 * (coef f false v k * conj (coef f false v k) +
      coef f false v k * conj (coef f false v k))) =
      8 * (coef f false v k * conj (coef f false v k) * ψ (k * d)) := fun v k => by ring
  simp only [this, ← mul_sum]
  rw [parseval_autocorr]
  field_simp

/-- Conditioned on `k`, the mean of `Z` is `ψ (-(k c))`. -/
lemma sample_phase (f : ZMod n → Bool → α) (c : ZMod n) (hf : Hidden f c) (g : ZMod n → ℂ) :
    ∑ o, (bornProb f o : ℂ) * (g o.1 * (2 * phase o.2)) = ∑ o, (bornProb f o : ℂ) * (g o.1 * ψ (-(o.1 * c))) := by
  have h1 := born_expect f g (fun j => 2 * phase j)
  have h2 := born_expect f (fun k => g k * ψ (-(k * c))) (fun _ => 1)
  simp only [mul_one, one_mul] at h2
  rw [h1, h2]
  congr 1
  refine sum_congr rfl fun v _ => sum_congr rfl fun k _ => ?_
  simp only [mul_assoc, ← mul_sum, sum_phase_phase_normSq, sum_phase_normSq, normSq_coef_eq f c hf]
  rw [hf v k]
  ring

end PalinTest
