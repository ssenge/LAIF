import Mathlib
import U11AD_Slot
import U11AD_Dec
import U11AD_Lattice
import U11AD_Gamma
import U11AD_Prop209
import U11AD_NonVac
import U11AD_GammaNV

/-!
# Adapters between the formalizations of lattice smoothness, slot spaces, `Γ` and decodability

Collected statements:

* `smoothAt_to_smooth`, `smooth_eta` (smoothness forms);
* `esIso`, `frob_comp`, `moMAcc_toEsp`, `bound5d_toEsp`, `dich_toEsp` (slot spaces);
* `gam_eq_Gamma` (second-moment difference);
* `prop209b_of_slot`, `prop209b_of_h2` (bound on `Γ`);
* `dec_Q_iff_D`, `decodable_iff_dec` (decodability).
-/

namespace U11AD

/-- The two forms of the bound on `Γ` correspond, for matching data. -/
theorem prop209b_iff {n N : ℕ} (M : U11G.SlotModel n N)
    (seg : ℝ → U11H2.Triple (U11G.VS n) (U11G.ES n N)) (X' : Submodule ℤ (U11G.VS n))
    (hM : SegMatch M seg X') (m' : ℕ) (ε' : ℝ) :
    M.Prop209b (m' : ℝ) ε' ↔ U11H2.Prop209bSlot seg (U11G.hh N) m' ε' X' :=
  ⟨slot_to_prop209bSlot M seg X' hM, prop209b_of_slot M seg X' hM⟩

end U11AD
