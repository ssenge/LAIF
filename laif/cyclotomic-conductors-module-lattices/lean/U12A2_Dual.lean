import Mathlib
import U12A1_Defs
import U12A2_Defs
import U12A2_Norms

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false

/-!
# Dual module lattices

Shows that the dual Euclidean lattice `dualLat L` of a module lattice `ModLat L c k` (`c ≥ 2`)
carries a module-lattice structure of the same conductor `c` and rank `k` via the contragredient
action `ζ' = (ζ⁻¹)^T` (using the palindromic identity `Φ_c.reverse = Φ_c` for `c ≥ 2`). Specializes
to dual ideal lattices `idealLat_dual_rank_one` and their normalized determinant `detSq_dual_ideal`.
-/

open scoped NumberField Polynomial
open CycA U12A1 Polynomial

namespace U12A2

section Palindromic

private lemma reverse_prod {R ι : Type*} [CommSemiring R] [NoZeroDivisors R] [Nontrivial R]
    (s : Finset ι) (f : ι → R[X]) :
    (∏ i ∈ s, f i).reverse = ∏ i ∈ s, (f i).reverse := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.reverse, Polynomial.reflect_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.reverse_mul_of_domain, ih]

private lemma reverse_X_sub_C {μ : ℂ} (hμ : μ ≠ 0) :
    (Polynomial.X - Polynomial.C μ).reverse =
      Polynomial.C (-μ) * (Polynomial.X - Polynomial.C μ⁻¹) := by
  have hdeg : (Polynomial.X - Polynomial.C μ).natDegree = 1 := Polynomial.natDegree_X_sub_C μ
  ext n
  rw [Polynomial.coeff_reverse, hdeg]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  rcases n with _ | _ | n
  · simp [Polynomial.revAt_le (by omega : 0 ≤ 1), mul_inv_cancel₀ hμ]
  · simp [Polynomial.revAt_le (by omega : 1 ≤ 1)]
  · have h1 : 1 ≠ n + 2 := by omega
    simp [Polynomial.revAt_eq_self_of_lt (by omega : 1 < n + 2), h1]

/-- For `c ≥ 2`, the `c`-th cyclotomic polynomial over `ℤ` is palindromic: `Φ_c.reverse = Φ_c`. -/
theorem cyclotomic_reverse {c : ℕ} (hc : 2 ≤ c) :
    (Polynomial.cyclotomic c ℤ).reverse = Polynomial.cyclotomic c ℤ := by
  have hc0 : 0 < c := by omega
  have hζ := Complex.isPrimitiveRoot_exp c hc0.ne'
  have hprod : Polynomial.cyclotomic c ℂ = ∏ μ ∈ primitiveRoots c ℂ, (X - C μ) :=
    Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hζ
  have hrevC : (Polynomial.cyclotomic c ℂ).reverse = Polynomial.cyclotomic c ℂ := by
    rw [hprod, reverse_prod]
    have hterm : ∀ μ ∈ primitiveRoots c ℂ,
        (X - C μ).reverse = C (-μ) * (X - C μ⁻¹) := fun μ hμ =>
      reverse_X_sub_C (((mem_primitiveRoots hc0).mp hμ).ne_zero hc0.ne')
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, ← map_prod C]
    have hconst : (∏ μ ∈ primitiveRoots c ℂ, (-μ)) = 1 := by
      have heval : Polynomial.eval 0 (Polynomial.cyclotomic c ℂ) = 1 := by
        rw [← Polynomial.coeff_zero_eq_eval_zero]
        exact Polynomial.cyclotomic_coeff_zero ℂ (by omega)
      rw [hprod, Polynomial.eval_prod] at heval
      simpa using heval
    have hinv : (∏ μ ∈ primitiveRoots c ℂ, (X - C μ⁻¹)) =
        ∏ μ ∈ primitiveRoots c ℂ, (X - C μ) := by
      refine Finset.prod_bij (fun μ _ => μ⁻¹) ?_ ?_ ?_ ?_
      · intro μ hμ
        exact (mem_primitiveRoots hc0).mpr ((mem_primitiveRoots hc0).mp hμ).inv
      · intro μ₁ _ μ₂ _ h
        exact inv_injective h
      · intro μ hμ
        refine ⟨μ⁻¹, (mem_primitiveRoots hc0).mpr ((mem_primitiveRoots hc0).mp hμ).inv, inv_inv μ⟩
      · intro _ _; rfl
    rw [hconst, map_one, one_mul, hinv]
  apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  have hmap_rev : (Polynomial.cyclotomic c ℤ).reverse.map (Int.castRingHom ℂ) =
      ((Polynomial.cyclotomic c ℤ).map (Int.castRingHom ℂ)).reverse := by
    have hdeg : ((Polynomial.cyclotomic c ℤ).map (Int.castRingHom ℂ)).natDegree =
        (Polynomial.cyclotomic c ℤ).natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective _
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_reverse, Polynomial.coeff_reverse,
      Polynomial.coeff_map, hdeg]
  rw [hmap_rev, Polynomial.map_cyclotomic, hrevC]

/-- Auxiliary evaluation identity for `reflect`: if `v * u = 1` in any `ℤ`-algebra `A`, then
`aeval v (reflect N f) * u ^ N = aeval u f` whenever `f.natDegree ≤ N`. -/
private lemma aeval_reflect_mul_pow {A : Type*} [Ring A] [Algebra ℤ A]
    (u v : A) (hvu : v * u = 1) (N : ℕ) (f : ℤ[X]) (hf : f.natDegree ≤ N) :
    Polynomial.aeval v (Polynomial.reflect N f) * u ^ N = Polynomial.aeval u f := by
  have hpow : ∀ k : ℕ, v ^ k * u ^ k = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc v u, hvu, one_mul, ih]
  refine Polynomial.induction_with_natDegree_le
    (fun p => Polynomial.aeval v (Polynomial.reflect N p) * u ^ N = Polynomial.aeval u p)
    N (by simp) ?_ ?_ f hf
  · intro n r _ hnN
    simp only [Polynomial.reflect_C_mul_X_pow, Polynomial.revAt_le hnN, map_mul,
      Polynomial.aeval_C, Polynomial.aeval_X_pow]
    conv_lhs =>
      rw [show u ^ N = u ^ (N - n) * u ^ n by rw [← pow_add, Nat.sub_add_cancel hnN]]
    rw [mul_assoc, ← mul_assoc (v ^ (N - n)), hpow (N - n), one_mul]
  · intro p q _ _ hp hq
    simp [Polynomial.reflect_add, map_add, add_mul, hp, hq]

/-- If `u, v` are mutual inverses in a `ℤ`-algebra `A` and `aeval u (Φ_c) = 0` (`c ≥ 2`), then
`aeval v (Φ_c) = 0`. -/
theorem aeval_cyclotomic_inv {A : Type*} [Ring A] [Algebra ℤ A] {c : ℕ} (hc : 2 ≤ c)
    (u v : A) (huv : u * v = 1) (hvu : v * u = 1)
    (hu : Polynomial.aeval u (Polynomial.cyclotomic c ℤ) = 0) :
    Polynomial.aeval v (Polynomial.cyclotomic c ℤ) = 0 := by
  have hpow_uv : ∀ k : ℕ, u ^ k * v ^ k = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc u v, huv, one_mul, ih]
  set p := Polynomial.cyclotomic c ℤ
  have h1 : Polynomial.aeval v p.reverse * u ^ p.natDegree = Polynomial.aeval u p :=
    aeval_reflect_mul_pow u v hvu p.natDegree p le_rfl
  have hrev : p.reverse = p := cyclotomic_reverse hc
  rw [hrev, hu] at h1
  calc Polynomial.aeval v p
      = Polynomial.aeval v p * 1 := (mul_one _).symm
    _ = Polynomial.aeval v p * (u ^ p.natDegree * v ^ p.natDegree) := by rw [hpow_uv]
    _ = (Polynomial.aeval v p * u ^ p.natDegree) * v ^ p.natDegree := (mul_assoc _ _ _).symm
    _ = 0 * v ^ p.natDegree := by rw [h1]
    _ = 0 := zero_mul _

end Palindromic

section DualMod

/-- `dualMap` commutes with polynomial evaluation on endomorphisms:
`aeval f.dualMap p = (aeval f p).dualMap`. -/
private lemma aeval_dualMap {M : Type*} [AddCommGroup M] (f : Module.End ℤ M) (p : ℤ[X]) :
    Polynomial.aeval f.dualMap p = (Polynomial.aeval f p).dualMap := by
  have hpow : ∀ n : ℕ, f.dualMap ^ n = (f ^ n).dualMap := by
    intro n
    induction n with
    | zero =>
      ext g x
      simp [LinearMap.dualMap_apply]
    | succ n ih =>
      rw [pow_succ f.dualMap, pow_succ' f, ih]
      ext g x
      simp [Module.End.mul_apply, LinearMap.dualMap_apply]
  refine Polynomial.induction_on' p ?_ ?_
  · intro p₁ p₂ hp₁ hp₂
    rw [map_add, map_add, hp₁, hp₂]
    ext g x
    simp [LinearMap.dualMap_apply]
  · intro n a
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, hpow]
    ext g x
    simp [Module.End.mul_apply, LinearMap.dualMap_apply, Module.algebraMap_end_apply,
      LinearMap.smul_apply, map_zsmul]

/-- The dual of a module lattice `ModLat L c k` (`c ≥ 2`) is a module lattice of conductor `c`
and rank `k`, with isometry `ζ' = (ζ⁻¹)^T` acting on `Hom(Λ, ℤ)`. -/
noncomputable def dual_zeta {L : EucLat} {c k : ℕ} (hc : 2 ≤ c) (M : ModLat L c k) :
    ModLat (dualLat L) c k :=
  have hζ_pow : M.ζ ^ c = 1 := by
    rcases Polynomial.cyclotomic.dvd_X_pow_sub_one c ℤ with ⟨q, hq⟩
    have h0 := congrArg (Polynomial.aeval M.ζ) hq
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_one, map_mul, M.root, zero_mul] at h0
    exact sub_eq_zero.mp h0
  have hmul_left : M.ζ ^ (c - 1) * M.ζ = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ c), hζ_pow]
  have hmul_right : M.ζ * M.ζ ^ (c - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ c), hζ_pow]
  let ζInv : L.Λ ≃ₗ[ℤ] L.Λ :=
    LinearEquiv.ofLinearMap (M.ζ ^ (c - 1)) M.ζ hmul_left hmul_right
  have hζInv_iso : ∀ x y, L.B (ζInv x) (ζInv y) = L.B x y := by
    intro x y
    exact CycA.iso_pow M (c - 1) x y
  { ζ := ζInv.toLinearMap.dualMap
    iso := fun f g => dualLat_B_comp L ζInv hζInv_iso f g
    root := by
      have hroot_inv : Polynomial.aeval (M.ζ ^ (c - 1)) (Polynomial.cyclotomic c ℤ) = 0 :=
        aeval_cyclotomic_inv hc M.ζ (M.ζ ^ (c - 1)) hmul_right hmul_left M.root
      have hζInv_eq : ζInv.toLinearMap = M.ζ ^ (c - 1) := LinearMap.ext fun _ => rfl
      have hdual : Polynomial.aeval ζInv.toLinearMap.dualMap (Polynomial.cyclotomic c ℤ) = 0 := by
        rw [hζInv_eq, aeval_dualMap, hroot_inv]
        ext f x
        simp [LinearMap.dualMap_apply]
      exact hdual
    rank := by
      have h := rkL_dualLat L
      rw [rkL_top (dualLat L), rkL_top L] at h
      exact h.trans M.rank }

/-- The dual of a nonzero ideal lattice `idealLat c K a ha` (`c ≥ 2`) is a rank-one module lattice
of conductor `c`. -/
noncomputable def idealLat_dual_rank_one (c : ℕ) [NeZero c] (hc : 2 ≤ c)
    (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {c} ℚ K]
    (a : Ideal (𝓞 K)) (ha : a ≠ ⊥) :
    ModLat (dualLat (idealLat c K a ha)) c 1 :=
  dual_zeta hc (zetaMod c K (idealSub a) (fun _ => 1) (fun _ => one_pos)
    (idealSub_index_ne_zero K a ha))

/-- The normalized determinant of the dual ideal lattice is the inverse of the normalized
determinant of the ideal lattice. -/
theorem detSq_dual_ideal (c : ℕ) [NeZero c] (K : Type) [Field K] [NumberField K]
    [IsCyclotomicExtension {c} ℚ K] (a : Ideal (𝓞 K)) (ha : a ≠ ⊥) :
    nd (dualLat (idealLat c K a ha)) ⊤ = (nd (idealLat c K a ha) ⊤)⁻¹ :=
  nd_dualLat (idealLat c K a ha)

end DualMod

end U12A2
