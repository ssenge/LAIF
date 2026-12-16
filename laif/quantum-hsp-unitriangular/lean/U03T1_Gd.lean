import Mathlib
import U03T1_Group

/-!
# The semidirect product `F_p⁴ ⋊ Z_p` attached to a direction

For `δ = (u, w)` the type `Gd p u w` is `F_p⁴ × F_p` with the product
`(v,k)(v',l) = (v + M_δ^k v', k + l)`. It is a group, and `Θ_δ(v,k) = κ(v) d^k` is an injective
group homomorphism to `U₄(F_p)` whose image is `F_δ` for the directions `(1,0)`, `(0,1)`, `(1,1)`.
-/

namespace UnitriHSP
variable {p : ℕ} [Fact p.Prime]

/-- The group `F_p⁴ ⋊_{M_δ} Z_p`. -/
@[ext] structure Gd (p : ℕ) [Fact p.Prime] (u w : ZMod p) where
  v : V p
  k : ZMod p

namespace Gd
variable {u w : ZMod p}

instance : Mul (Gd p u w) := ⟨fun x y => ⟨x.v + Mact u w x.k y.v, x.k + y.k⟩⟩
instance : One (Gd p u w) := ⟨⟨0, 0⟩⟩
instance : Inv (Gd p u w) := ⟨fun x => ⟨-Mact u w (-x.k) x.v, -x.k⟩⟩

theorem mul_def (x y : Gd p u w) : x * y = ⟨x.v + Mact u w x.k y.v, x.k + y.k⟩ := rfl

theorem Mact_neg (u w k : ZMod p) (v : V p) : Mact u w k (-v) = -Mact u w k v := by
  obtain ⟨z, b, c, a⟩ := v
  simp only [Mact, Prod.neg_mk, Prod.mk.injEq]
  refine ⟨trivial, ?_, ?_, ?_⟩ <;> ring

theorem one_v : (1 : Gd p u w).v = 0 := rfl
theorem one_k : (1 : Gd p u w).k = 0 := rfl
theorem mul_v (x y : Gd p u w) : (x * y).v = x.v + Mact u w x.k y.v := rfl
theorem mul_k (x y : Gd p u w) : (x * y).k = x.k + y.k := rfl
theorem inv_v (x : Gd p u w) : (x⁻¹).v = -Mact u w (-x.k) x.v := rfl
theorem inv_k (x : Gd p u w) : (x⁻¹).k = -x.k := rfl

theorem Mact_vec_zero (u w k : ZMod p) : Mact u w k 0 = 0 := by
  simp [Mact]

instance : Group (Gd p u w) where
  mul_assoc x y z := by
    apply Gd.ext
    · rw [mul_v, mul_v, mul_v, mul_v, mul_k, Mact_add, Mact_linear, add_assoc]
    · rw [mul_k, mul_k, mul_k, mul_k, add_assoc]
  one_mul x := by
    apply Gd.ext
    · rw [mul_v, one_v, one_k, Mact_zero, zero_add]
    · rw [mul_k, one_k, zero_add]
  mul_one x := by
    apply Gd.ext
    · rw [mul_v, one_v, Mact_vec_zero, add_zero]
    · rw [mul_k, one_k, add_zero]
  inv_mul_cancel x := by
    apply Gd.ext
    · rw [mul_v, inv_v, inv_k, one_v, neg_add_cancel]
    · rw [mul_k, inv_k, one_k, neg_add_cancel]

/-- `Θ_δ` as a group homomorphism. -/
def ThetaHom (u w : ZMod p) : Gd p u w →* U4 p where
  toFun x := Theta u w (x.v, x.k)
  map_one' := by
    ext <;> simp [Theta, mul, block, dstep, one_v, one_k] <;> rfl
  map_mul' x y := Theta_mul u w (x.v, x.k) (y.v, y.k)

theorem ThetaHom_apply (x : Gd p u w) : ThetaHom u w x = Theta u w (x.v, x.k) := rfl

theorem ThetaHom_injective (hδ : u ≠ 0 ∨ w ≠ 0) : Function.Injective (ThetaHom u w) := by
  intro x y h
  have := Theta_injective u w hδ h
  exact Gd.ext (congrArg Prod.fst this) (congrArg Prod.snd this)

/-- The image of `Θ_δ` is `F_δ` for the three directions. -/
theorem ThetaHom_range (hδ : (u = 1 ∧ w = 0) ∨ (u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 1)) (g : U4 p) :
    g ∈ Fsub (u, w) ↔ ∃ x : Gd p u w, ThetaHom u w x = g := by
  rw [Theta_range u w hδ]
  exact ⟨fun ⟨⟨v, k⟩, h⟩ => ⟨⟨v, k⟩, h⟩, fun ⟨x, h⟩ => ⟨(x.v, x.k), h⟩⟩

end Gd
end UnitriHSP
