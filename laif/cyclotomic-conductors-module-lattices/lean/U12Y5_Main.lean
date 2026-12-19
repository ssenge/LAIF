import Mathlib
import U12Y5_Inst
import U12Y5_Oracle
import U12Y5_Run
import U12Y5_Spec

/-!
# Theorem 18 as a reduction relative to the filtration oracle

The statements of Theorems 10(a)-(d) and 11(a)-(c) at conductor `c`, in oracle form, enter as
argument predicates. For a prime conductor `p ≥ 5` they hold for every oracle with the
specification, `4 ∤ p`, and the constants of `p` are explicit.
-/

namespace U12Y5

/-- The oracle-form statements of Theorems 10(a)-(d) and 11(a)-(c) at conductor `c`, as predicates on
an oracle and a step bound. They are proved in the modules `U12A8_*` and `U12Y2_*` and taken as arguments here. -/
structure Thm1011Args (c : ℕ) where
  th10a : FiltOracle c → (ℕ → ℕ → ℕ) → Prop
  th10b : FiltOracle c → (ℕ → ℕ → ℕ) → Prop
  th10c : FiltOracle c → (ℕ → ℕ → ℕ) → Prop
  th10d : FiltOracle c → (ℕ → ℕ → ℕ) → Prop
  th11a : FiltOracle c → (ℕ → ℕ → ℕ) → Prop
  th11b : FiltOracle c → (ℕ → ℕ → ℕ) → Prop
  th11c : FiltOracle c → (ℕ → ℕ → ℕ) → Prop

/-- Theorems 10 and 11 at conductor `c` for the oracle `O` with step bound `T`. -/
def Thm1011 (c : ℕ) (P : Thm1011Args c) (O : FiltOracle c) (T : ℕ → ℕ → ℕ) : Prop :=
  P.th10a O T ∧ P.th10b O T ∧ P.th10c O T ∧ P.th10d O T ∧ P.th11a O T ∧ P.th11b O T ∧
    P.th11c O T

/-- **Theorem 18, oracle form.** If Theorems 10 and 11 at conductor `p` follow from the specification
of the filtration oracle, then they hold for every oracle with that specification; moreover `4 ∤ p`
and the constants of `p` hold. -/
theorem theorem18_transfer (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p) (P : Thm1011Args p)
    (hP : ∀ (O : FiltOracle p) (T : ℕ → ℕ → ℕ), O.Spec T → Thm1011 p P O T)
    (O : FiltOracle p) (T : ℕ → ℕ → ℕ) (hO : O.Spec T) :
    Thm1011 p P O T ∧ ¬ 4 ∣ p ∧ ConstantsP p :=
  ⟨hP O T hO, (p_not_dvd4 p h5).1, constants_p p h5⟩

end U12Y5
