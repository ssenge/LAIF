import Mathlib
import LegHCore

/-! # row reduction on matrices over a finite field, as a counted program

Statement for `Matrix`: if `A` is an `N × d` matrix over a finite field with trivial kernel and `X` is any
`d × r` matrix, the program `elimProg N d r`, started on the array whose first `d` columns are `A` and whose
next `r` columns are `A X`, leaves `X` in the entries `(i, d + l)`, `i < d`, `l < r`.  The cost of the program is
at most `1 + d (N (5 + 4 (d + r)) + 1 + (d + r))` unit operations (`LegH.cost_elimProg`).  For `r = 1` this solves
a consistent linear system of full column rank; for `N = d` and `A X = 1` it computes the inverse of `A`.
-/

open Finset

namespace LegH

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The register array holding `[A | R]` in the registers `(a, b)`, `a < N`, and zero elsewhere. -/
def loadArr {N d r : ℕ} (A : Matrix (Fin N) (Fin d) F) (R : Matrix (Fin N) (Fin r) F) : Reg → F :=
  fun q => if h : q.1 < N ∧ q.2 < d then A ⟨q.1, h.1⟩ ⟨q.2, h.2⟩
    else if h : q.1 < N ∧ d ≤ q.2 ∧ q.2 < d + r then R ⟨q.1, h.1⟩ ⟨q.2 - d, by omega⟩ else 0

/-- Trivial kernel forces `d ≤ N`. -/
lemma le_of_mulVec_injective {N d : ℕ} (A : Matrix (Fin N) (Fin d) F)
    (hA : ∀ v : Fin d → F, A.mulVec v = 0 → v = 0) : d ≤ N := by
  have hinj : Function.Injective (Matrix.mulVecLin A) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv; exact hA v hv
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using this

/-- **The elimination program solves `A X = R`.**  If `A` has trivial kernel, then on the array `[A | A X]` the
program leaves `X` in the last `r` columns of the first `d` rows. -/
theorem elimProg_solves {N d r : ℕ} (A : Matrix (Fin N) (Fin d) F) (X : Matrix (Fin d) (Fin r) F)
    (hA : ∀ v : Fin d → F, A.mulVec v = 0 → v = 0) (i : Fin d) (l : Fin r) :
    run (elimProg N d r) (loadArr A (A * X)) (i, d + l) = X i l := by
  have hdN : d ≤ N := le_of_mulVec_injective A hA
  set M0 : ℕ → ℕ → F := fun a k => loadArr A (A * X) (a, k) with hM0
  set X' : ℕ → ℕ → F := fun k l => if h : k < d ∧ l < r then X ⟨k, h.1⟩ ⟨l, h.2⟩ else 0 with hX'
  have hag : Agree N (d + r) (loadArr A (A * X)) M0 := fun a b _ _ => rfl
  have h1 := elimProg_inv N d r hdN _ _ hag
  have hrank : ∀ v : ℕ → F, (∀ a < N, ∑ k ∈ range d, M0 a k * v k = 0) → ∀ k < d, v k = 0 := by
    intro v hv k hk
    have h0 : A.mulVec (fun j : Fin d => v j) = 0 := by
      ext a
      have := hv a a.2
      rw [← Fin.sum_univ_eq_sum_range (fun k => M0 a k * v k) d] at this
      simpa [Matrix.mulVec, dotProduct, hM0, loadArr] using this
    have := congrFun (hA _ h0) ⟨k, hk⟩
    simpa using this
  have hR : ∀ a < N, ∀ l < r, M0 a (d + l) = ∑ k ∈ range d, M0 a k * X' k l := by
    intro a ha l hl
    rw [← Fin.sum_univ_eq_sum_range (fun k => M0 a k * X' k l) d]
    simp only [hM0, hX', loadArr]
    simp [Matrix.mul_apply, ha, hl]
  have h2 := elimSem_correct N d r hdN M0 X' hrank hR i i.2 l l.2
  have h3 := h1 i (d + l) (by omega) (by omega)
  rw [h3, h2]
  simp [hX']

end LegH
