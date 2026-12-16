import Mathlib
import CycA
/-!
# Lemma 19(c): module lattices along the cyclotomic subrings

If `(Y, ζ)` is a module lattice of conductor `c` and rank `k` and `d ∣ c`, then `(Y, ζ^(c/d))` is a
module lattice of conductor `d` and rank `k φ(c) / φ(d)`, on the same Euclidean lattice.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace U12L19

/-- `Φ_c` divides `Φ_d(X^(c/d))` in `Z[X]` for `d ∣ c`. -/
theorem cyclotomic_dvd_comp (c d : ℕ) (hc : 0 < c) (hd : d ∣ c) :
    cyclotomic c ℤ ∣ (cyclotomic d ℤ).comp (X ^ (c / d)) := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hc
  have hξ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / c)) c := by
    have := Complex.isPrimitiveRoot_exp c hc.ne'
    simpa using this
  set ξ := Complex.exp (2 * Real.pi * Complex.I / c)
  rw [cyclotomic_eq_minpoly hξ hc]
  apply minpoly.isIntegrallyClosed_dvd (hξ.isIntegral hc)
  have h1 : IsPrimitiveRoot (ξ ^ (c / d)) d := by
    have h := hξ.pow_of_dvd (p := c / d) (Nat.div_pos (Nat.le_of_dvd hc hd) hdpos).ne'
      (Nat.div_dvd_of_dvd hd)
    rwa [Nat.div_div_self hd hc.ne'] at h
  have h2 := h1.isRoot_cyclotomic hdpos
  simp only [aeval_def, eval₂_eq_eval_map, Polynomial.map_comp, Polynomial.map_pow, map_cyclotomic,
    Polynomial.map_X, eval_comp, eval_pow, eval_X]
  exact h2

/-- Lemma 19(c): `(Y, ζ^(c/d))` is a module lattice of conductor `d` and rank `k φ(c)/φ(d)`, with the
same Euclidean lattice. -/
noncomputable def subLat {L : CycA.EucLat} {c k : ℕ} (M : CycA.ModLat L c k) (hc : 0 < c) {d : ℕ}
    (hd : d ∣ c) : CycA.ModLat L d (k * (c.totient / d.totient)) where
  ζ := M.ζ ^ (c / d)
  iso := CycA.iso_pow M (c / d)
  root := by
    obtain ⟨q, hq⟩ := cyclotomic_dvd_comp c d hc hd
    have h := congrArg (fun p => aeval M.ζ p) hq
    simp only [map_mul, M.root, zero_mul] at h
    have : aeval M.ζ ((cyclotomic d ℤ).comp (X ^ (c / d))) = aeval (M.ζ ^ (c / d)) (cyclotomic d ℤ) := by
      rw [aeval_comp, map_pow, aeval_X]
    rw [← this]; exact h
  rank := by
    have hdv : d.totient ∣ c.totient := Nat.totient_dvd_of_dvd hd
    rw [M.rank, mul_assoc, Nat.div_mul_cancel hdv]

theorem subLat_ζ {L : CycA.EucLat} {c k : ℕ} (M : CycA.ModLat L c k) (hc : 0 < c) {d : ℕ}
    (hd : d ∣ c) : (subLat M hc hd).ζ = M.ζ ^ (c / d) := rfl

/-- A `ζ`-stable submodule (for instance a term of the canonical filtration, which is fixed by every
isometry) is stable under `ζ^(c/d)`. -/
theorem subLat_stable {L : CycA.EucLat} {c k : ℕ} (M : CycA.ModLat L c k) (hc : 0 < c) {d : ℕ}
    (hd : d ∣ c) (S : Submodule ℤ L.Λ) (hS : ∀ x ∈ S, M.ζ x ∈ S) :
    ∀ x ∈ S, (subLat M hc hd).ζ x ∈ S := by
  intro x hx
  rw [subLat_ζ]
  have : ∀ m : ℕ, ∀ x ∈ S, (M.ζ ^ m) x ∈ S := by
    intro m
    induction m with
    | zero => intro x hx; simpa using hx
    | succ m ih => intro x hx; rw [pow_succ, Module.End.mul_apply]; exact ih _ (hS _ hx)
  exact this _ x hx

end U12L19
