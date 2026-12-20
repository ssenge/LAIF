import Mathlib
import LegCirc
import U08Q_Hyp

/-!
# Rank-labelling-free circuit theorem

For every finite field `F`, nontrivial multiplicative character `χ`, primitive additive character `ψ`,
polynomial `h` with `1 ≤ natDegree h < |F|` and every `D : F`, a rank labelling exists, and for it the
circuit state is normalised and outputs `D` with probability at least `(1 - d/q)² / d`.
-/

open Polynomial

namespace U08M2

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The circuit theorem without a labelling hypothesis: some rank labelling exists, and for it the final
state has norm one and the success probability is at least `(1 - d/q)² / d`. -/
theorem circuit_theorem1_exists (χ : MulChar F ℂ) (hχ : χ ≠ 1) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (h : F[X]) (hd : 1 ≤ h.natDegree) (hq : h.natDegree < Fintype.card F) (D : F) :
    ∃ r : F → Fin h.natDegree, LegCirc.RankLabelling h r ∧
      LegCirc.nrm (LegCirc.stateFinal χ ψ h r D) = 1 ∧
      (1 - (h.natDegree : ℝ) / Fintype.card F) ^ 2 / h.natDegree ≤
        ∑ j : Fin h.natDegree, Complex.normSq (LegCirc.stateFinal χ ψ h r D (D, ((j, false), false))) := by
  obtain ⟨r, hr⟩ := LegCirc.exists_rankLabelling h hd
  exact ⟨r, hr, LegCirc.stateFinal_nrm χ ψ hψ h r hr, LegCirc.circuit_theorem1 χ hχ ψ hψ h hd hq r hr D⟩

/-- The output probability is the same for every rank labelling. -/
theorem circuit_success_all_labellings (χ : MulChar F ℂ) (hχ : χ ≠ 1) (ψ : AddChar F ℂ)
    (hψ : ψ.IsPrimitive) (h : F[X]) (hd : 1 ≤ h.natDegree) (hq : h.natDegree < Fintype.card F)
    (D : F) :
    ∀ r : F → Fin h.natDegree, LegCirc.RankLabelling h r →
      ∑ j : Fin h.natDegree, Complex.normSq (LegCirc.stateFinal χ ψ h r D (D, ((j, false), false))) =
        LegF.successProb χ ψ h D :=
  fun r hr => LegCirc.circuit_success χ hχ ψ hψ h hd hq r hr D

/-- Failing case: over `ZMod 5` with `h = X^2`, the constant labelling is not a rank labelling. -/
theorem not_labelling_const_zero :
    ¬ LegCirc.RankLabelling (X ^ 2 : (ZMod 5)[X]) (fun _ => (0 : Fin 2)) := fun hr =>
  U08Q.const_zero_not_rankLabellingPrimitive ((U08Q.rankLabellingPrimitive_iff _ _).2 hr)

/-- Failing case: with the constant labelling the state does not have the claimed amplitude. -/
theorem state_fails :
    LegCirc.stateRank LegF.chi5 (X ^ 2 : (ZMod 5)[X]) (fun _ => (0 : Fin 2)) 0 (1, (0, false)) ≠
      if (1 : ZMod 5) ∈ LegF.rankSet (X ^ 2 : (ZMod 5)[X]) ((0 : Fin 2) : ℕ) then
        LegCirc.isq (ZMod 5) * LegF.chi5 (1 - 0) else 0 :=
  LegCirc.stateRank_fails_without_labelling

/-- Non-vacuity: over `ZMod 5`, `h = X^2`, `D = 0`, a labelling exists, the state is normalised and the
output probability is exactly `8/25`. -/
theorem content :
    ∃ (χ : MulChar (ZMod 5) ℂ) (ψ : AddChar (ZMod 5) ℂ) (h : (ZMod 5)[X])
      (r : ZMod 5 → Fin h.natDegree),
      χ ≠ 1 ∧ ψ.IsPrimitive ∧ 1 ≤ h.natDegree ∧ h.natDegree < Fintype.card (ZMod 5) ∧
      LegCirc.RankLabelling h r ∧ LegCirc.nrm (LegCirc.stateFinal χ ψ h r 0) = 1 ∧
      ∑ j : Fin h.natDegree,
        Complex.normSq (LegCirc.stateFinal χ ψ h r 0 (0, ((j, false), false))) = 8 / 25 :=
  LegCirc.circuit_content

end U08M2
