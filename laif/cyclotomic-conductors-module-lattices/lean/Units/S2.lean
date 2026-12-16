import Mathlib
open Polynomial
instance cycExt (c : ℕ) [NeZero c] : IsCyclotomicExtension {c} ℚ (CyclotomicField c ℚ) :=
  CyclotomicField.isCyclotomicExtension c ℚ
example (c : ℕ) [NeZero c] : True := by
  have hζ := IsCyclotomicExtension.zeta_spec c ℚ (CyclotomicField c ℚ)
  have hcl := IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton hζ
  set_option pp.explicit true in
  trace_state
  trivial
