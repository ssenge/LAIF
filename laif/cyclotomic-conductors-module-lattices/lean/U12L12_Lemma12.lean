import Mathlib
import CycC
import U12L12_RowSum

/-!
Lemma 12 (the power basis), for the cyclotomic field `K = Q(ζ_c)`, `n = φ(c)`.

* `gramC c`: the Gram matrix `((1/n) Tr(ζ^{i-j}))_{0 ≤ i, j < n}` of the power basis
  `1, ζ, ..., ζ^{n-1}`, with `Tr = Tr_{K/Q}`.
* `tauSq (gramC c)`: its largest eigenvalue `τ_c²` (supremum of the quadratic form on the unit sphere).
* `CycC.nu c`: `ν_c = (rd_K / n)^{1/2}` with `rd_K = |Δ_K|^{1/n}`.

Cited classical facts, taken as hypotheses:
* `CycC.DiscrFormula c`: `|Δ_K| = c^n ∏_{p | c} p^{-n/(p-1)}`.
* `RamanujanTrace c`: `Tr_{K/Q}(ζ^t) = μ(u) φ(c) / φ(u)` with `u = c / gcd(t, c)` (Ramanujan sum).
-/

open Finset
namespace U12L12

section Gram
variable (c : ℕ) [NeZero c]

instance instCyc : IsCyclotomicExtension {c} ℚ (CyclotomicField c ℚ) :=
  CyclotomicField.isCyclotomicExtension c ℚ

/-- The primitive `c`-th root of unity `ζ_c` in `Q(ζ_c)`. -/
noncomputable def zetaC : CyclotomicField c ℚ := IsCyclotomicExtension.zeta c ℚ (CyclotomicField c ℚ)

/-- Gram matrix `((1/n) Tr(ζ^{i-j}))` of the power basis, `n = φ(c)`. -/
noncomputable def gramC : Matrix (Fin c.totient) (Fin c.totient) ℝ :=
  fun i j => ((Algebra.trace ℚ (CyclotomicField c ℚ) (zetaC c ^ ((i : ℤ) - j)) : ℚ) : ℝ) / (c.totient : ℝ)

/-- `τ_c`: the square root of the largest eigenvalue of the Gram matrix of the power basis. -/
noncomputable def tauC : ℝ := Real.sqrt (CycC.tauSq (gramC c))

/-- Ramanujan sum for the trace: for every integer `t`, with `u = c / gcd(t, c)`,
`Tr_{Q(ζ_c)/Q}(ζ_c^t) = μ(u) φ(c) / φ(u)`. Classical. -/
def RamanujanTrace : Prop :=
  ∀ t : ℤ, Algebra.trace ℚ (CyclotomicField c ℚ) (zetaC c ^ t) =
    (ArithmeticFunction.moebius (uOf c t) : ℚ) * (c.totient : ℚ) / ((uOf c t).totient : ℚ)

omit [NeZero c] in
lemma uOf_neg (t : ℤ) : uOf c (-t) = uOf c t := by simp [uOf]

lemma uOf_pos (t : ℤ) : 0 < uOf c t :=
  Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne c)) (Nat.gcd_dvd_right _ _))
    (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne c)))

variable {c}

lemma gramC_abs (h : RamanujanTrace c) (i j : Fin c.totient) :
    |gramC c i j| = ramAbs c ((i : ℤ) - j) := by
  have hφ : (0:ℝ) < c.totient := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne c))
  have hu : (0:ℝ) < (uOf c ((i:ℤ) - j)).totient := by
    exact_mod_cast Nat.totient_pos.2 (uOf_pos c _)
  have hG : gramC c i j = ((ArithmeticFunction.moebius (uOf c ((i:ℤ) - j)) : ℤ) : ℝ) /
      ((uOf c ((i:ℤ) - j)).totient : ℝ) := by
    unfold gramC
    rw [h]
    push_cast
    field_simp
  rw [hG, abs_div, abs_of_pos hu]
  unfold ramAbs
  by_cases hs : Squarefree (uOf c ((i:ℤ) - j))
  · rw [if_pos hs, ArithmeticFunction.moebius_apply_of_squarefree hs]
    simp
  · rw [if_neg hs, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
    simp

lemma gramC_symm (h : RamanujanTrace c) (i j : Fin c.totient) : gramC c i j = gramC c j i := by
  unfold gramC
  have e : ((j : ℤ) - i) = -((i:ℤ) - j) := by ring
  rw [e, h, h, uOf_neg]

/-- The absolute row sums of the Gram matrix are at most `rowSumBound c`. -/
lemma gramC_rowsum (h : RamanujanTrace c) (i : Fin c.totient) :
    ∑ j, |gramC c i j| ≤ CycC.rowSumBound c := by
  simp_rw [gramC_abs h]
  exact rowsum_le c (Nat.pos_of_ne_zero (NeZero.ne c)) _ (Nat.totient_le c) i

/-- `τ_c² ≤ 3^{ω(c)+1}`. -/
theorem tauC_sq_le (h : RamanujanTrace c) :
    tauC c ^ 2 ≤ 3 ^ (CycC.omega c + 1) := by
  haveI : NeZero c.totient := ⟨(Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne c))).ne'⟩
  have h1 := CycC.lemma12_tauSq c (gramC c) (gramC_symm h) (gramC_rowsum h)
  unfold tauC
  by_cases h0 : 0 ≤ CycC.tauSq (gramC c)
  · rw [Real.sq_sqrt h0]; exact h1
  · rw [Real.sqrt_eq_zero_of_nonpos (not_le.1 h0).le]
    have : (0:ℝ) ≤ 3 ^ (CycC.omega c + 1) := by positivity
    simpa using this

/-- **Lemma 12 (the power basis).** For `c ≥ 3`, `n = φ(c)`, `ω(c)` the number of prime factors of `c`,
`τ_c² ≤ 3^{ω(c)+1}`, `ν_c^{-2} ≤ 1.25^{ω(c)}` and `τ_c/ν_c ≤ √3 · 2^{ω(c)}`, under the discriminant
formula and the Ramanujan sum for the trace. -/
theorem lemma12 (hc : 3 ≤ c) (hD : CycC.DiscrFormula c) (hR : RamanujanTrace c) :
    tauC c ^ 2 ≤ 3 ^ (CycC.omega c + 1) ∧
    (CycC.nu c)⁻¹ ^ 2 ≤ (5/4 : ℝ) ^ CycC.omega c ∧
    tauC c / CycC.nu c ≤ Real.sqrt 3 * 2 ^ CycC.omega c := by
  have h1 := tauC_sq_le hR
  have h2 : (CycC.nu c)⁻¹ ^ 2 ≤ (5/4 : ℝ) ^ CycC.omega c := by
    rw [CycC.nu_inv_sq c hD]; exact CycC.lemma12_nuInvSq_le c
  exact ⟨h1, h2, CycC.lemma12_ratio _ _ _ (Real.sqrt_nonneg _) (CycC.nu_pos c hD) h1 h2⟩

end Gram

end U12L12
