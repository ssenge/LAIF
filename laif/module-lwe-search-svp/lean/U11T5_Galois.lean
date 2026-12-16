import Mathlib
import U11T5_Torus
/-! The Galois action on the torus is the substitution `X ↦ X^k`.

For `t` in `(ZMod c)ˣ`, the automorphism `sigmaNF c q t` of the cyclotomic ring modulo `q` sends
the class of `X` to the class of `X^k` with `k` the representative of `t⁻¹`. -/
open Polynomial MlweH

namespace U11T5

lemma slot_mul_val {q c : ℕ} [Fact q.Prime] [NeZero c] {ζ : ZMod q} (hζ : IsPrimitiveRoot ζ c)
    (t u : (ZMod c)ˣ) :
    slot ζ (t * u) = (slot ζ u) ^ ((t : ZMod c).val) := by
  unfold slot
  rw [← pow_mul, Units.val_mul, ZMod.val_mul, mul_comm]
  have h := pow_mod_orderOf ζ ((t : ZMod c).val * (u : ZMod c).val)
  rw [← hζ.eq_orderOf] at h
  rw [mul_comm] at h
  exact h

/-- The conjugated slot permutation sends the class of `X` to the class of `X^k`. -/
lemma galois_X {q c : ℕ} [Fact q.Prime] [NeZero c] {ζ : ZMod q} (hζ : IsPrimitiveRoot ζ c)
    (t : (ZMod c)ˣ) :
    σV t (evalSlots hζ (AdjoinRoot.mk _ X)) =
      evalSlots hζ (AdjoinRoot.mk _ (X ^ ((t⁻¹ : (ZMod c)ˣ) : ZMod c).val)) := by
  funext u
  rw [evalSlots_mk]
  simp only [σV, evalSlots_mk, eval_X, eval_pow]
  have := slot_mul_val hζ t⁻¹ u
  rw [this]

/-- In the split case, `σ_t` sends the class of `X` to the class of `X^k`, `k = (t⁻¹).val`. -/
theorem sigmaNF_X (c q : ℕ) (h : ∃ ζ : Fq q, IsPrimitiveRoot ζ (max c 1)) (t : Uc c) :
    sigmaNF c q t (AdjoinRoot.mk _ X) =
      AdjoinRoot.mk _ (X ^ ((t⁻¹ : Uc c) : ZMod (max c 1)).val) := by
  unfold sigmaNF
  rw [dif_pos h]
  apply (crt h.choose_spec).injective
  show (crt h.choose_spec) ((crt h.choose_spec).symm (MlweI.σEquiv t
    ((crt h.choose_spec) (AdjoinRoot.mk _ X)))) = _
  rw [AlgEquiv.apply_symm_apply]
  exact galois_X h.choose_spec t

end U11T5
