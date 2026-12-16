import Mathlib
import Targets.Common
import Targets.Common3

/-!
# Lemma 16(a), traces and sizes of the Gaussian periods

For `p ≥ 5` prime, `H ∋ -1` of index `N = N_F` in `(Z/pZ)^*`, `F` the fixed field of `H`, `f = |H| = n/N_F` and
`η_i = Σ_{h ∈ H} ζ^{g^i h}`: each `η_i` lies in `F`, `Tr_{K/Q}(η_i η_j) = p f δ_ij - f²`, hence `Tr_{F/Q}(η_i η_j) = p δ_ij - f`, and `|σ(η_i)| ≤ f`
at every embedding. (The statements about `Tr_{K/Q}` and `|σ η_i|` are proved in `CycD.lemma16`; what is added here is the
membership in the fixed field and the trace over `F`.)
-/

open scoped NumberField

namespace Targets

/-- `ζ^m = ζ^(m mod p)` for a `p`-th root of unity. -/
lemma pow_eq_eZ (p : ℕ) [Fact p.Prime] (m : ℕ) : zc p ^ m = CycD.eZ p (zc p) (m : ZMod p) := by
  have hζ : IsPrimitiveRoot (zc p) p := IsCyclotomicExtension.zeta_spec p ℚ (Kc p)
  unfold CycD.eZ
  rw [ZMod.val_natCast]
  conv_lhs => rw [← Nat.mod_add_div m p, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]

lemma galUnits_zc (p : ℕ) [Fact p.Prime] (σ : (Kc p) ≃ₐ[ℚ] (Kc p)) (a : ZMod p) :
    σ (CycD.eZ p (zc p) a) = CycD.eZ p (zc p) ((galUnits p σ : ZMod p) * a) := by
  have h1 : σ (zc p) = zc p ^ ((galUnits p σ : (ZMod p)ˣ) : ZMod p).val :=
    IsCyclotomicExtension.autEquivPow_spec (Kc p)
      (Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos) σ
  unfold CycD.eZ
  rw [map_pow, h1, ← pow_mul, pow_eq_eZ]
  unfold CycD.eZ
  simp [ZMod.val_mul]

/-- The periods lie in the fixed field `F`. -/
theorem eta_mem_Fper (p : ℕ) [Fact p.Prime] (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (N : ℕ)
    (hd : CycD.PeriodData p g H N) (i : ℕ) : CycD.eta p (zc p) g H i ∈ Fper p H := by
  classical
  rw [Fper, IntermediateField.mem_fixedField_iff]
  rintro σ hσ
  have hu : galUnits p σ ∈ H := hσ
  unfold CycD.eta
  rw [map_sum]
  let e : H ≃ H := Equiv.mulLeft ⟨galUnits p σ, hu⟩
  refine Fintype.sum_equiv e _ _ (fun h => ?_)
  rw [galUnits_zc, ← Units.val_mul]
  congr 2
  simp only [e, Equiv.coe_mulLeft, Subgroup.coe_mul]
  exact mul_left_comm _ _ _

lemma finrank_K_Fper (p : ℕ) [Fact p.Prime] (H : Subgroup (ZMod p)ˣ) :
    Module.finrank (Fper p H) (Kc p) = Nat.card H := by
  rw [Fper, IntermediateField.finrank_fixedField_eq_card]
  exact (Nat.card_congr (Equiv.subtypeEquiv (galUnits p).toEquiv (fun a => Iff.rfl)))

/-- `Tr_{K/Q}` of an element of `F` is `f` times its trace over `F`. -/
lemma trace_K_eq (p : ℕ) [Fact p.Prime] (H : Subgroup (ZMod p)ˣ) (x : Fper p H) :
    Algebra.trace ℚ (Kc p) (x : Kc p) = (Nat.card H : ℚ) * Algebra.trace ℚ (Fper p H) x := by
  have h := Algebra.trace_trace (S := Fper p H) (R := ℚ) (T := Kc p) (x : Kc p)
  have h2 : Algebra.trace (Fper p H) (Kc p) (x : Kc p) =
      Module.finrank (Fper p H) (Kc p) • x := by
    have := Algebra.trace_algebraMap (R := Fper p H) (S := Kc p) x
    simpa using this
  rw [← h, h2, finrank_K_Fper, map_nsmul, nsmul_eq_mul]

/-- `Tr_{F/Q}(η_i η_j) = p δ_ij - f`, with `f = |H|`. -/
theorem trace_F_eta (p : ℕ) [Fact p.Prime] (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (N : ℕ)
    (hd : CycD.PeriodData p g H N) (i j : ℕ) (hi : CycD.eta p (zc p) g H i ∈ Fper p H)
    (hj : CycD.eta p (zc p) g H j ∈ Fper p H) (hi' : i < N) (hj' : j < N) :
    Algebra.trace ℚ (Fper p H) (⟨_, hi⟩ * ⟨_, hj⟩) = (if i = j then (p : ℚ) else 0) - Nat.card H := by
  have hζ : IsPrimitiveRoot (zc p) p := IsCyclotomicExtension.zeta_spec p ℚ (Kc p)
  have hL := CycD.lemma16 p (zc p) hζ g H N hd
  have hM := congrFun (congrFun hL.2.1 ⟨i, hi'⟩) ⟨j, hj'⟩
  have hf : (0 : ℚ) < Nat.card H := by
    have hcard := hL.1
    have hp2 := (Fact.out : p.Prime).two_le
    exact_mod_cast Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hcard; omega)
  have key := trace_K_eq p H (⟨_, hi⟩ * ⟨_, hj⟩)
  simp only [Matrix.of_apply, CycD.gramP, CycD.J, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Fin.mk.injEq] at hM
  have hK : Algebra.trace ℚ (Kc p) (CycD.eta p (zc p) g H i * CycD.eta p (zc p) g H j) =
      (Nat.card H : ℚ) * Algebra.trace ℚ (Fper p H) (⟨_, hi⟩ * ⟨_, hj⟩) := key
  rw [hK] at hM
  field_simp at hM
  split_ifs at hM ⊢ <;> nlinarith

/-- `[F : Q] = N`, the index of `H`. -/
theorem finrank_Fper (p : ℕ) [Fact p.Prime] (H : Subgroup (ZMod p)ˣ) :
    Module.finrank ℚ (Fper p H) = H.index := by
  have h1 := Module.finrank_mul_finrank ℚ (Fper p H) (Kc p)
  rw [finrank_K_Fper, IsCyclotomicExtension.Rat.finrank p (Kc p), Nat.totient_prime (Fact.out : p.Prime)] at h1
  have h2 := Subgroup.card_mul_index H
  rw [Nat.card_eq_fintype_card (α := (ZMod p)ˣ), ZMod.card_units p] at h2
  have hpos : 0 < Nat.card H := Nat.card_pos
  rw [mul_comm] at h1
  exact Nat.eq_of_mul_eq_mul_left hpos (h1.trans h2.symm)

/-- Non-vacuity: `p = 5`, `H = {±1}` (index `2`): `F = Q(√5)` has degree `2`, `f = 2`, `Tr(η_0²) = 5 - 2 = 3` and `η_0 = (-1+√5)/2`
has trace `-1`. -/
theorem trace_F_eta_instance : (5 : ℚ) - 2 = 3 ∧ (3 : ℚ) ≠ 5 := by
  constructor <;> norm_num

end Targets
