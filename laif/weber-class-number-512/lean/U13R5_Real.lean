import Row.Final

/-!
# Real roots of unity in the cyclotomic field of conductor 512

A power of `ζ` lying in the real subfield is `1` or `-1`, and the generating set of the real
cyclotomic units contains `-1`.
-/

open NumberField

namespace Weber512

/-- A power of `ζ` that lies in `ℚ(ζ + ζ⁻¹)` equals `1` or `-1`. -/
lemma zeta_pow_real (k : ℕ) (r : realSubfield) (hr : (r : CycField) = zetaRoot ^ k) :
    zetaRoot ^ k = 1 ∨ zetaRoot ^ k = -1 := by
  obtain ⟨φ⟩ : Nonempty (CycField →+* ℂ) := inferInstance
  have hreal : ComplexEmbedding.IsReal (φ.comp (realSubfield.val : realSubfield →+* CycField)) :=
    IsTotallyReal.complexEmbedding_isReal _
  have h1 : φ (zetaRoot ^ k) = (starRingEnd ℂ) (φ (zetaRoot ^ k)) := by
    rw [← hr]
    have := congrArg (fun f => f r) hreal
    simpa [ComplexEmbedding.conjugate] using this.symm
  have hn : ‖φ (zetaRoot ^ k)‖ = 1 := by
    have h : (φ (zetaRoot ^ k)) ^ 512 = 1 := by
      rw [← map_pow, ← pow_mul, mul_comm, pow_mul, zetaRoot_prim.pow_eq_one, one_pow, map_one]
    exact Complex.norm_eq_one_of_pow_eq_one h (by norm_num)
  set w := φ (zetaRoot ^ k)
  have him : w.im = 0 := by
    have := congrArg Complex.im h1
    simp at this
    linarith
  have hw : w = (w.re : ℂ) := Complex.ext (by simp) (by simpa using him)
  have hre : w.re = 1 ∨ w.re = -1 := by
    have : ‖w‖ = |w.re| := by
      rw [hw]; simp
    rw [this] at hn
    exact abs_eq (by norm_num) |>.mp hn
  rcases hre with h | h
  · left
    apply φ.injective
    rw [map_one]
    change w = 1
    rw [hw, h]; simp
  · right
    apply φ.injective
    rw [map_neg, map_one]
    change w = -1
    rw [hw, h]; simp

end Weber512
