import Mathlib
import U01LA_Walks

/-!
Extraction and cancellation for the labelled cycle sum with real coefficients.

The coefficient of `r ^ |Lb|` in the inclusion and exclusion polynomial of the walk weights is the
sum over labelled cycle covers with the path weights, and in characteristic two this sum equals
the sum over labelled single cycles through the special vertex.
-/

open Finset
open scoped Classical

namespace U01LA

variable {n : ℕ} [NeZero n]

/-- The coefficient ring has characteristic two. -/
instance instCharPRg : CharP (Rg n) 2 := inferInstance

/-- Extraction: the coefficient of `r ^ |Lb|` of the walk polynomial is the labelled cover sum. -/
theorem coeff_gy (G : SimpleGraph (Fin n)) (ℓ : Fin n → Fin n → ℕ) (S : Finset (Fin n)) :
    (U01C2.qpoly (gy G ℓ S)).coeff (Fintype.card (Lb n S)) = U01C2.lam (fy G ℓ S) :=
  U01C2.coeff_qpoly (gy_good G ℓ S)

/-- Cancellation: only the covers by a single cycle through the least vertex of `S` survive. -/
theorem lam_fy_ham (G : SimpleGraph (Fin n)) (ℓ : Fin n → Fin n → ℕ)
    (hℓ : ∀ u v, ℓ u v = ℓ v u) (S : Finset (Fin n)) (hS : S.Nonempty) :
    U01C2.lam (fy G ℓ S) = U01C2.lamHam (fy G ℓ S) ⟨S.min' hS, S.min'_mem hS⟩ := by
  apply U01C2.lam_eq_lamHam
  intro u v hu hv Z
  have hs : sOf S = S.min' hS := by unfold sOf; rw [dif_pos hS]
  refine fy_mirror G ℓ S u v Z hℓ ?_ ?_
  · rw [hs]; exact fun h => hu (Subtype.ext h)
  · rw [hs]; exact fun h => hv (Subtype.ext h)

end U01LA
