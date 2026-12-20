import Mathlib

namespace U01LA

open Polynomial

/-- Coefficient extraction by evaluation: over a finite field with a generator `g` of the
unit group, the coefficient of `X^j` of a polynomial of degree below `N` is a fixed linear
combination of its values at the distinct points `g^i`, `i < N`. -/
theorem coeff_interp {F : Type*} [Field F] [Fintype F] (g : Fˣ)
    (hg : orderOf g = Fintype.card F - 1) (N j : ℕ) (hN : N ≤ Fintype.card F - 1) :
    ∃ c : Fin N → F, ∀ p : Polynomial F, p.natDegree < N →
      p.coeff j = ∑ i, c i * p.eval ((g : F) ^ (i : ℕ)) := by
  classical
  let v : Fin N → F := fun i => (g : F) ^ (i : ℕ)
  have hinj : Function.Injective v := by
    intro a b hab
    have h1 : g ^ (a : ℕ) = g ^ (b : ℕ) := Units.ext (by simpa [v] using hab)
    have := pow_injOn_Iio_orderOf (x := g)
      (show (a : ℕ) ∈ Set.Iio (orderOf g) from by simp [hg]; omega)
      (show (b : ℕ) ∈ Set.Iio (orderOf g) from by simp [hg]; omega) h1
    exact Fin.ext this
  refine ⟨fun i => (Lagrange.basis Finset.univ v i).coeff j, fun p hp => ?_⟩
  have hdeg : p.degree < (Finset.univ : Finset (Fin N)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hp)
  have := Lagrange.eq_interpolate (s := Finset.univ) (v := v) (f := p)
    (hinj.injOn) hdeg
  conv_lhs => rw [this]
  simp [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff, coeff_C_mul, v, mul_comm]

end U01LA
