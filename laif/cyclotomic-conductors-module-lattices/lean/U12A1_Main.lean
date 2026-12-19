import U12A1_Inst

/-!
# Main results of the model of Euclidean lattices

* `rho_ge_of_poisson`: consequences of `PoissonFacts` for every lattice.
* `one_le_ndmin_of_integral`: an integral lattice has `ndmin ≥ 1`.
* `lemma105_index_theorem`: the (Index) part of `Lemma105` is a theorem.
* `named_statements_nonvacuous`: each named statement has a concrete instance.
* `named_statements_failing`: failing cases showing that the width division in
  `ReverseMinkowski` and the semistability condition in `CanonSpec` are needed.
-/

namespace U12A1

open CycA

/-- The lower bound `ρ_s(L) ≥ s^m / det L` and the monotonicity of the mass, from `PoissonFacts`. -/
theorem rho_ge_of_poisson (hP : PoissonFacts) (L : EucLat) (s : ℝ) (hs : 0 < s) :
    ENNReal.ofReal (s ^ rkL L ⊤ / Real.sqrt (detSq L ⊤)) ≤ rho L s Set.univ ∧
    ∀ s' : ℝ, s ≤ s' → rho L s Set.univ ≤ rho L s' Set.univ :=
  ⟨(hP L s hs).2.1, fun s' h => ((hP L s hs).2.2 s' h).1⟩

/-- An integral nonzero lattice has `ndmin ≥ 1`. -/
theorem one_le_ndmin_of_integral (L : EucLat) (hL : ∀ x y, ∃ z : ℤ, L.B x y = z)
    (hne : (⊥ : Submodule ℤ L.Λ) ≠ ⊤) : 1 ≤ ndmin L := by
  haveI : Nonempty {W : Submodule ℤ L.Λ // W ≠ ⊥} := ⟨⟨⊤, fun h => hne h.symm⟩⟩
  exact le_ciInf fun W => one_le_nd_of_integral L hL W.1

/-- The (Index) part of `Lemma105`. -/
theorem lemma105_index_theorem :
    ∀ (L : EucLat) (W W' : Submodule ℤ L.Λ), W ≤ W' → rkL L W = rkL L W' →
      detSq L W' ≤ detSq L W := lemma105_index

/-- Each named statement holds at a concrete lattice. -/
theorem named_statements_nonvacuous :
    PoissonAt Z1 ∧ ReverseMinkowskiAt Z1 ∧ CanonSpecAt Z2d ∧ Cor112At Z2d C0 (3 / 2) ∧
    (∃ f : Z2d.Λ →ₗ[ℤ] Z1.Λ, (∀ x, Z1.B (f x) (f x) ≤ Z2d.B x x) ∧
      detSq Z1 (LinearMap.range f) ≤ detSq Z2d ⊤ / detSq Z2d (LinearMap.ker f) ∧
      IsPrim (LinearMap.ker f)) ∧
    (∃ W : Submodule ℤ Z1.Λ, rkL Z1 W = rkL Z1 ⊤ ∧ detSq Z1 ⊤ < detSq Z1 W) := by
  refine ⟨poisson_Z1, revMinkowski_Z1, canonSpec_Z2d, cor112_Z2diag, ?_, lemma105_index_instance⟩
  obtain ⟨f, h1, h2, _, h4⟩ := lemma105_instance
  exact ⟨f, h1, h2, h4⟩

/-- Failing cases: without the division of the width by `t` the reverse Minkowski bound is false
for `ℤ^5`, and the chain `0 < ℤ^2` is not canonical for `ℤ^2` with the norms `1` and `4`. -/
theorem named_statements_failing :
    (1 ≤ ndmin Z5 ∧ ENNReal.ofReal (3 / 2) < rho Z5 1 Set.univ) ∧
    ¬ IsCanonChain Z2d ⟨1, fun i => if i = 0 then ⊥ else ⊤⟩ :=
  ⟨revMinkowski_t_needed, chain_not_canonical⟩

end U12A1
