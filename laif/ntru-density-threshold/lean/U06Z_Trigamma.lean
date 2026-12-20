import Mathlib

open scoped Real
open Complex Filter Topology

namespace NtruThreshold.U06Z

/-- Digamma is complex differentiable at every point of the open right half plane. -/
lemma differentiableAt_digamma {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ digamma s := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hD : DifferentiableOn ℂ Gamma {z : ℂ | 0 < z.re} := fun z hz =>
    (differentiableAt_Gamma z (fun m h => by
      have := congrArg Complex.re h
      simp at this; have hz' : 0 < z.re := hz; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])).differentiableWithinAt
  have hD' := hD.deriv hU
  have h1 : DifferentiableAt ℂ (deriv Gamma) s := hD'.differentiableAt (hU.mem_nhds hs)
  have h2 : DifferentiableAt ℂ Gamma s := hD.differentiableAt (hU.mem_nhds hs)
  have hne : Gamma s ≠ 0 := Gamma_ne_zero (fun m h => by
    have := congrArg Complex.re h
    simp at this; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
  have : digamma = fun z => deriv Gamma z / Gamma z := by
    funext z; rw [digamma_def, logDeriv_apply]
  rw [this]
  exact h1.div h2 hne

/-- Trigamma as the derivative of digamma. -/
noncomputable def trigamma (s : ℂ) : ℂ := deriv digamma s

lemma hasDerivAt_digamma {s : ℂ} (hs : 0 < s.re) : HasDerivAt digamma (trigamma s) s :=
  (differentiableAt_digamma hs).hasDerivAt


lemma half_re : (1/2 : ℂ).re = 1/2 := by simp

/-- The cotangent term has derivative `-π²` at `1/2`. -/
lemma hasDerivAt_cot_half :
    HasDerivAt (fun s : ℂ => (π : ℂ) * cot (π * s)) (-(π : ℂ) ^ 2) (1/2) := by
  have hcot : (fun s : ℂ => (π : ℂ) * cot (π * s)) = fun s => (π : ℂ) * (cos (π * s) / sin (π * s)) := by
    funext s; rw [Complex.cot_eq_cos_div_sin]
  rw [hcot]
  have h1 : HasDerivAt (fun s : ℂ => (π : ℂ) * s) (π : ℂ) (1/2) := by
    simpa using (hasDerivAt_id (1/2 : ℂ)).const_mul (π : ℂ)
  have hc := h1.ccos
  have hs := h1.csin
  have hsin : sin ((π : ℂ) * (1/2)) = 1 := by
    rw [show (π : ℂ) * (1/2) = π / 2 by ring, Complex.sin_pi_div_two]
  have hcos : cos ((π : ℂ) * (1/2)) = 0 := by
    rw [show (π : ℂ) * (1/2) = π / 2 by ring, Complex.cos_pi_div_two]
  have hd := (hc.div hs (by rw [hsin]; norm_num)).const_mul (π : ℂ)
  convert hd using 1
  rw [hsin, hcos]; simp; ring

/-- `ψ'(1/2) = π²/2`, from the reflection formula. -/
lemma trigamma_half : trigamma (1/2) = (π : ℂ) ^ 2 / 2 := by
  have hre : (0:ℝ) < (1/2 : ℂ).re := by simp
  have hev : (fun s : ℂ => digamma (1 - s)) =ᶠ[𝓝 (1/2 : ℂ)] fun s => digamma s + π * cot (π * s) := by
    have hopen : IsOpen {z : ℂ | 0 < z.re ∧ z.re < 1} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    filter_upwards [hopen.mem_nhds (show (1/2:ℂ) ∈ {z : ℂ | 0 < z.re ∧ z.re < 1} by simp; norm_num)]
      with s hs
    apply digamma_one_sub
    intro n h
    have := congrArg Complex.re h
    simp at this
    obtain ⟨h0, h1⟩ := hs
    have : (n:ℝ) < 1 := by linarith
    have : (0:ℝ) < n := by linarith
    have h1' : n < 1 := by exact_mod_cast ‹(n:ℝ) < 1›
    have h0' : 0 < n := by exact_mod_cast ‹(0:ℝ) < n›
    omega
  have hL : HasDerivAt (fun s : ℂ => digamma (1 - s)) (-trigamma (1/2)) (1/2) := by
    have := (hasDerivAt_digamma (s := 1 - 1/2) (by simp; norm_num))
    have h2 := this.comp (1/2 : ℂ) ((hasDerivAt_id (1/2:ℂ)).const_sub 1)
    have e : (1:ℂ) - 1/2 = 1/2 := by norm_num
    rw [e] at h2
    have : -trigamma (1/2) = trigamma (1/2) * -1 := by ring
    rw [this]; exact h2
  have hR := (hasDerivAt_digamma hre).add hasDerivAt_cot_half
  have hR' : HasDerivAt (fun s : ℂ => digamma s + π * cot (π * s)) (trigamma (1/2) + -(π:ℂ)^2) (1/2) := hR
  have hL' := (hev.hasDerivAt_iff).mp hL
  have := hL'.unique hR'
  linear_combination (-1/2 : ℂ) * this


lemma re_ne_neg_nat {s : ℂ} (hs : 0 < s.re) (m : ℕ) : s ≠ -(m:ℂ) := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]

/-- `ψ'(1) = π²/6`, from the duplication formula and `ψ'(1/2) = π²/2`. -/
lemma trigamma_one : trigamma 1 = (π : ℂ) ^ 2 / 6 := by
  have hev : (fun s : ℂ => digamma (2 * s)) =ᶠ[𝓝 (1/2 : ℂ)]
      fun s => (1/2) * (digamma s + digamma (s + 1/2)) + log 2 := by
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show (1/2:ℂ) ∈ {z : ℂ | 0 < z.re} by simp)] with s hs
    apply digamma_two_mul
    intro m
    have h2 : 0 < (2 * s).re := by simp; exact hs
    exact re_ne_neg_nat h2 m
  have e1 : (2:ℂ) * (1/2) = 1 := by norm_num
  have e2 : (1/2:ℂ) + 1/2 = 1 := by norm_num
  have hg : HasDerivAt (fun s : ℂ => 2 * s) 2 (1/2) := by
    simpa using (hasDerivAt_id (1/2:ℂ)).const_mul 2
  have hL : HasDerivAt (fun s : ℂ => digamma (2 * s)) (trigamma 1 * 2) (1/2) := by
    have h0 : HasDerivAt digamma (trigamma 1) (2 * (1/2)) := by
      rw [e1]; exact hasDerivAt_digamma (by simp)
    exact h0.comp (1/2 : ℂ) hg
  have hA := hasDerivAt_digamma (s := 1/2) (by simp)
  have hg2 : HasDerivAt (fun s : ℂ => s + 1/2) 1 (1/2) := by
    simpa using (hasDerivAt_id (1/2:ℂ)).add_const (1/2:ℂ)
  have hB : HasDerivAt (fun s : ℂ => digamma (s + 1/2)) (trigamma 1 * 1) (1/2) := by
    have h0 : HasDerivAt digamma (trigamma 1) ((fun s : ℂ => s + 1/2) (1/2)) := by
      show HasDerivAt digamma (trigamma 1) (1/2 + 1/2)
      rw [e2]; exact hasDerivAt_digamma (by simp)
    have h3 := HasDerivAt.comp (h := fun s : ℂ => s + 1/2) (1/2 : ℂ) h0 hg2
    exact h3
  have hR := ((hA.add hB).const_mul (1/2:ℂ)).add_const (log 2)
  have hR' : HasDerivAt (fun s : ℂ => (1/2) * (digamma s + digamma (s + 1/2)) + log 2)
      ((1/2) * (trigamma (1/2) + trigamma 1 * 1)) (1/2) := hR
  have hL' := (hev.hasDerivAt_iff).mp hL
  have := hL'.unique hR'
  rw [trigamma_half] at this
  linear_combination (2/3 : ℂ) * this

/-- `ψ'(2) = ψ'(1) - 1`. -/
lemma trigamma_two : trigamma 2 = (π : ℂ) ^ 2 / 6 - 1 := by
  have hev : (fun s : ℂ => digamma (s + 1)) =ᶠ[𝓝 (1 : ℂ)] fun s => digamma s + s⁻¹ := by
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show (1:ℂ) ∈ {z : ℂ | 0 < z.re} by simp)] with s hs
    exact digamma_apply_add_one s (re_ne_neg_nat hs)
  have e : (1:ℂ) + 1 = 2 := by norm_num
  have hg : HasDerivAt (fun s : ℂ => s + 1) 1 1 := by
    simpa using (hasDerivAt_id (1:ℂ)).add_const (1:ℂ)
  have hL : HasDerivAt (fun s : ℂ => digamma (s + 1)) (trigamma 2 * 1) 1 := by
    have h0 : HasDerivAt digamma (trigamma 2) ((fun s : ℂ => s + 1) 1) := by
      show HasDerivAt digamma (trigamma 2) (1 + 1)
      rw [e]; exact hasDerivAt_digamma (by simp)
    have h3 := HasDerivAt.comp (h := fun s : ℂ => s + 1) (1 : ℂ) h0 hg
    exact h3
  have hA := hasDerivAt_digamma (s := 1) (by simp)
  have hI := hasDerivAt_inv (one_ne_zero : (1:ℂ) ≠ 0)
  have hR : HasDerivAt (fun s : ℂ => digamma s + s⁻¹) (trigamma 1 + -(1 ^ 2)⁻¹) 1 := hA.add hI
  have hL' := (hev.hasDerivAt_iff).mp hL
  have := hL'.unique hR
  rw [trigamma_one] at this
  linear_combination this

end NtruThreshold.U06Z
