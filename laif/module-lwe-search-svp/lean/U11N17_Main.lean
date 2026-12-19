import U11N17_Slot
import U11N17_NonVac

/-!
# Slot experiment interfaces: derivative, scalar compression, and offset adjoint identity

Entry point exporting:

* Interface discharges (`U11N17_Slot`): `I_DerivF_all`, `I_EGE_all`, the slot compatibility
  predicate `IpSlotCompat`, the conditional adjoint identity `I_KG_all`, and the assembled slot
  model `slotModel_of_exp`.
* Concrete instances and counterexamples (`U11N17_NonVac`): `I_DerivF_all_nonvac`,
  `I_EGE_all_nonvac`, `exExp_IpSlotCompat`, `exExp_I_KG`, `exExpKG_IpSlotCompat`,
  `I_KG_all_nonvac`, `slotModel_of_exp_nonvac`, `exExpBadIp_not_IpSlotCompat`,
  `exExpBadIp_not_I_KG`, `not_I_KG_all`, `asymOp_sa`, `asymOp_not_comm_Rex`, and
  `asymOp_EGE_fails`.
-/
