import Mathlib
import U12A1_Defs

/-!
# Primitive sublattices and ranks

For sublattices `X ≤ Y` of a finitely generated `ℤ`-module, equal rank means that `Y / X` is
torsion; hence a primitive sublattice of the same rank is the whole of `Y`. The saturation of a
sublattice is the least primitive sublattice containing it, and has the same rank.
-/

open U12A1

namespace U12Y2

section

variable {M : Type*} [AddCommGroup M] [Module.Finite ℤ M]

/-- Equal rank of `X ≤ Y` gives torsion in `Y / X`. -/
theorem exists_smul_mem_of_finrank_eq {X Y : Submodule ℤ M} (h : X ≤ Y)
    (hr : Module.finrank ℤ X = Module.finrank ℤ Y) :
    ∀ y ∈ Y, ∃ n : ℕ, 0 < n ∧ n • y ∈ X := by
  intro y hy
  let X' : Submodule ℤ Y := X.comap Y.subtype
  have h1 := Submodule.finrank_quotient_add_finrank X'
  have h2 : Module.finrank ℤ X' = Module.finrank ℤ X :=
    (Submodule.comapSubtypeEquivOfLe h).finrank_eq
  have h3 : Module.finrank ℤ (Y ⧸ X') = 0 := by omega
  have h4 := (Module.finrank_eq_zero_iff_isTorsion (R := ℤ) (M := Y ⧸ X')).mp h3
  obtain ⟨a, ha⟩ := @h4 (Submodule.Quotient.mk (⟨y, hy⟩ : Y))
  have ha0 : (a : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero a
  have hmem : (a : ℤ) • (⟨y, hy⟩ : Y) ∈ X' := by
    have := ha
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this
    exact this
  refine ⟨(a : ℤ).natAbs, Int.natAbs_pos.mpr ha0, ?_⟩
  have hx : (a : ℤ) • y ∈ X := hmem
  rcases Int.natAbs_eq (a : ℤ) with h5 | h5
  · rw [h5, natCast_zsmul] at hx
    exact hx
  · rw [h5, neg_smul, neg_mem_iff, natCast_zsmul] at hx
    exact hx

/-- A primitive sublattice of the same rank as a sublattice containing it is equal to it. -/
theorem eq_of_prim_finrank_eq {X Y : Submodule ℤ M} (hX : IsPrim X) (h : X ≤ Y)
    (hr : Module.finrank ℤ X = Module.finrank ℤ Y) : X = Y := by
  refine le_antisymm h fun y hy => ?_
  obtain ⟨n, hn, hmem⟩ := exists_smul_mem_of_finrank_eq h hr y hy
  exact hX y ⟨n, hn, hmem⟩

/-- A primitive sublattice strictly inside another has strictly smaller rank. -/
theorem finrank_lt_of_prim {X Y : Submodule ℤ M} (hX : IsPrim X) (h : X < Y) :
    Module.finrank ℤ X < Module.finrank ℤ Y := by
  refine lt_of_le_of_ne (Submodule.finrank_mono h.le) fun hr => h.ne (eq_of_prim_finrank_eq hX h.le hr)

/-- The saturation of a sublattice. -/
def sat (W : Submodule ℤ M) : Submodule ℤ M where
  carrier := {x | ∃ n : ℕ, 0 < n ∧ n • x ∈ W}
  zero_mem' := ⟨1, one_pos, by simp⟩
  add_mem' := by
    rintro x y ⟨n, hn, hx⟩ ⟨m, hm, hy⟩
    refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
    have e1 : (n * m) • x = m • (n • x) := by rw [mul_comm, mul_smul]
    have e2 : (n * m) • y = n • (m • y) := by rw [mul_smul]
    rw [smul_add, e1, e2]
    exact W.add_mem (nsmul_mem hx m) (nsmul_mem hy n)
  smul_mem' := by
    rintro r x ⟨n, hn, hx⟩
    refine ⟨n, hn, ?_⟩
    rw [smul_comm]
    exact W.smul_mem r hx

omit [Module.Finite ℤ M] in
theorem le_sat (W : Submodule ℤ M) : W ≤ sat W := fun x hx => ⟨1, one_pos, by simpa using hx⟩

theorem sat_prim (W : Submodule ℤ M) : IsPrim (sat W) := by
  rintro x ⟨n, hn, m, hm, h⟩
  exact ⟨m * n, Nat.mul_pos hm hn, by rw [mul_smul]; exact h⟩

/-- A sublattice of finite index in `Y` (every element of `Y` has a positive multiple in it)
has the rank of `Y`. -/
theorem finrank_eq_of_torsion {X Y : Submodule ℤ M} (h : X ≤ Y)
    (ht : ∀ y ∈ Y, ∃ n : ℕ, 0 < n ∧ n • y ∈ X) :
    Module.finrank ℤ X = Module.finrank ℤ Y := by
  let X' : Submodule ℤ Y := X.comap Y.subtype
  have h1 := Submodule.finrank_quotient_add_finrank X'
  have h2 : Module.finrank ℤ X' = Module.finrank ℤ X :=
    (Submodule.comapSubtypeEquivOfLe h).finrank_eq
  have htor : Module.IsTorsion ℤ (Y ⧸ X') := by
    intro q
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective X' q
    obtain ⟨n, hn, hmem⟩ := ht y hy
    refine ⟨⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn.ne')⟩, ?_⟩
    show (n : ℤ) • (Submodule.Quotient.mk (⟨y, hy⟩ : Y) : Y ⧸ X') = 0
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    show (n : ℤ) • y ∈ X
    rwa [natCast_zsmul]
  have h3 := htor.finrank_eq_zero
  omega

theorem finrank_sat (W : Submodule ℤ M) : Module.finrank ℤ W = Module.finrank ℤ (sat W) :=
  finrank_eq_of_torsion (le_sat W) fun _ hy => hy

end

end U12Y2
