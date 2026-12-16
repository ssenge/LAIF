import Mathlib
import CycA
import U12L22_Setup
import U12L22_Det
import U12L22_Ring

/-!
# Lemma 22: `M` is a finitely generated torsion-free `R`-module
-/

open Polynomial

namespace U12L22

noncomputable section

variable {L : CycA.EucLat} {c k : ℕ} [NeZero c]

instance (M : CycA.ModLat L c k) : Module.Finite ℤ (RMod M) := inferInstanceAs (Module.Finite ℤ L.Λ)

instance (M : CycA.ModLat L c k) : Module.Free ℤ (RMod M) := inferInstanceAs (Module.Free ℤ L.Λ)

instance (M : CycA.ModLat L c k) : Module.Finite (Rc c) (RMod M) :=
  Module.Finite.of_restrictScalars_finite ℤ (Rc c) (RMod M)

/-- `M` is a torsion-free `R`-module: a nonzero `r ∈ R` divides a nonzero integer. -/
instance (M : CycA.ModLat L c k) : Module.IsTorsionFree (Rc c) (RMod M) := by
  refine ⟨fun r hr => ?_⟩
  intro x y hxy
  have hr0 : r ≠ 0 := hr.ne_zero
  have hI : Ideal.span {r} ≠ ⊥ := by simpa using hr0
  have hN : (Ideal.absNorm (Ideal.span {r}) : Rc c) ∈ Ideal.span {r} := Ideal.absNorm_mem _
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hN
  have hN0 : Ideal.absNorm (Ideal.span {r}) ≠ 0 := by
    rwa [Ne, Ideal.absNorm_eq_zero_iff]
  have h1 : (Ideal.absNorm (Ideal.span {r}) : Rc c) • x = (Ideal.absNorm (Ideal.span {r}) : Rc c) • y := by
    rw [← hs, mul_comm, mul_smul, mul_smul]
    rw [smul_comm r s x, smul_comm r s y]
    exact congrArg (s • ·) hxy
  rw [natCast_smul_R, natCast_smul_R] at h1
  exact (smul_right_injective _ (by exact_mod_cast hN0 : ((Ideal.absNorm (Ideal.span {r}) : ℕ) : ℤ) ≠ 0)) h1

end

end U12L22
