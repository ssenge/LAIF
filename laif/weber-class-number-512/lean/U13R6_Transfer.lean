import Row.Final

/-!
# Transfer of the Riemann hypothesis for the wide Hilbert class field

For a totally real number field `K`, every theorem of the form "if the Riemann hypothesis
holds for the Dedekind zeta function of the wide Hilbert class field of `K`, then `P K`"
yields `P K` outright, relative to the extended Riemann hypothesis for totally real fields,
the functional equation of the Dedekind zeta function and existence of the Hilbert class
field.
-/

open NumberField

namespace Weber512

/-- **Transfer principle.** Let `𝒦` be a class of totally real number fields and `P K` a
statement about `K`. If for every `K` in `𝒦` and every wide Hilbert class field `H` of `K`
the Riemann hypothesis for `ζ_H` implies `P K`, then `P K` holds for every `K` in `𝒦`. -/
theorem transfer_grh_hilbert
    (hERH : ERHTotallyReal) (hFE : DedekindFunctionalEquation)
    (hCFT : ∀ (K : Type) [Field K] [NumberField K] [IsTotallyReal K], HilbertClassFieldExists K)
    (cls : (K : Type) → [Field K] → [NumberField K] → Prop)
    (P : (K : Type) → [Field K] → [NumberField K] → Prop)
    (T : ∀ (K : Type) [Field K] [NumberField K] [IsTotallyReal K], cls K →
      ∀ (H : Type) [Field H] [NumberField H] [Algebra K H],
        IsWideHilbertClassField K H → GRH H → P K)
    (K : Type) [Field K] [NumberField K] [IsTotallyReal K] (hK : cls K) : P K := by
  obtain ⟨H, _, _, _, hH⟩ := hCFT K
  have : IsTotallyReal H := hH.1.2.2.2
  exact T K hK H hH (grh_of_erh hERH hFE H)

/-- Non-vacuity: with `𝒦` all fields and `P K` the statement `classNumber K = 1`, the
hypothesis `T` holds for `K = ℚ`, whose class number is one. -/
example : ∀ (H : Type) [Field H] [NumberField H] [Algebra ℚ H],
    IsWideHilbertClassField ℚ H → GRH H → classNumber ℚ = 1 :=
  fun _ _ _ _ _ _ => classNumber_rat

/-- The conclusion can fail when the hypothesis `T` is dropped: for `P K := (classNumber K = 2)`
the conclusion is false for `K = ℚ`. -/
example : ¬ (classNumber ℚ = 2) := by rw [classNumber_rat]; norm_num

/-! ### Discriminant bound -/

/-- Hypothesis (explicit discriminant bounds under the Riemann hypothesis, cited): for the
pair `(A, E)`, every totally real number field `M` for which the Riemann hypothesis holds for
`ζ_M` has `|d_M| > A^[M:ℚ] e^(-E)`. -/
def GRHDiscriminantBound (A E : ℝ) : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] [IsTotallyReal M], GRH M →
    A ^ Module.finrank ℚ M * Real.exp (-E) < |(discr M : ℝ)|

/-- Hypothesis (class field theory, cited): for the wide Hilbert class field `H` of `K`,
`[H : K] = h(K)` and `|d_H| = |d_K|^[H : K]` (unramified extension). -/
def HilbertClassFieldData (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (H : Type) [Field H] [NumberField H] [Algebra K H], IsWideHilbertClassField K H →
    Module.finrank K H = classNumber K ∧
      |(discr H : ℝ)| = |(discr K : ℝ)| ^ Module.finrank K H

/-- **Discriminant bound for the class number.** For a totally real field `K` of degree `n`
and a pair `(A, E)` with the discriminant bound above, `h (n log A - log |d_K|) < E`;
equivalently `h < E / (n (log A - log rd K))` when `rd K < A`. -/
theorem class_number_disc_bound
    (hERH : ERHTotallyReal) (hFE : DedekindFunctionalEquation)
    (A E : ℝ) (hA : 0 < A)
    (hB : GRHDiscriminantBound A E)
    (K : Type) [Field K] [NumberField K] [IsTotallyReal K]
    (hK : HilbertClassFieldExists K) (hD : HilbertClassFieldData K) :
    (classNumber K : ℝ) *
      ((Module.finrank ℚ K : ℝ) * Real.log A - Real.log |(discr K : ℝ)|) < E := by
  obtain ⟨H, _, _, _, hH⟩ := hK
  have hT : IsTotallyReal H := hH.1.2.2.2
  obtain ⟨hdeg, hdisc⟩ := hD H hH
  have hb := hB H (grh_of_erh hERH hFE H)
  rw [hdisc] at hb
  have hdK : (0 : ℝ) < |(discr K : ℝ)| := by
    have : (discr K : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero K
    positivity
  have hfr : Module.finrank ℚ H = Module.finrank K H * Module.finrank ℚ K := by
    rw [mul_comm]; exact (Module.finrank_mul_finrank ℚ K H).symm
  rw [hfr, hdeg] at hb
  have hl := Real.log_lt_log (by positivity) hb
  rw [Real.log_pow, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow,
    Real.log_exp] at hl
  push_cast at hl
  nlinarith

end Weber512
