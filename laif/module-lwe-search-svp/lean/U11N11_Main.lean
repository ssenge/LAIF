import U11N11_Assemble

/-!
# Slot model from the experiment: logarithmic derivative and assembly

Entry point exporting:

* Interfaces (`U11N11_Iface`): `I_DerivF`, `I_EGE`, `I_KG`.
* Logarithmic derivative (`U11N11_LnF`): `hasDerivAt_lnF`, `lnF_deriv`, the constant-acceptance
  instance `lnF_deriv_nonvac`, and the sign-flip counterexamples `lnF_deriv_sign_flip_fails_at_zero`
  and `lnF_deriv_sign_flip_fails` on `exExpNonConst`.
* Assembly and bridge (`U11N11_Assemble`): `slotModel_of_experiment`, `slotModel_t`, `modelOfExp`,
  `tripleOfExp`, `tripleOfExp_Γ`, `tripleOfExp_F`, the agreement with `U11G.exModel 0 0`
  (`exExp_slotModel_agrees_exModel`), non-vacuity (`slotModel_of_experiment_nonvac`,
  `tripleOfExp_nonvac`), and the below-half acceptance failure (`triple_fails_below_half`).
-/
