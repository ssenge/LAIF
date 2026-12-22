import Mathlib

namespace U13W1

section Regroup
variable {F K : Type*} [Field F] [Field K] [Algebra F K] (g : K ≃ₐ[F] K)

lemma prod_range_double (x : K) (m : ℕ) :
    ∏ i ∈ Finset.range (2 * m), (g ^ i) x = ∏ i ∈ Finset.range m, (g ^ i) (x * (g ^ m) x) := by
  rw [two_mul, Finset.prod_range_add, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [map_mul, add_comm m i, pow_add]; rfl

/-- Iterated doubling product. -/
def chain (g : K ≃ₐ[F] K) : ℕ → K → K
  | 0, x => x
  | s + 1, x => chain g s (x * (g ^ (2 ^ s)) x)

lemma prod_pow_two (s : ℕ) : ∀ x : K, ∏ i ∈ Finset.range (2 ^ s), (g ^ i) x = chain g s x := by
  induction s with
  | zero => intro x; simp [chain]
  | succ s ih =>
    intro x
    rw [pow_succ, mul_comm, prod_range_double, ih]
    rfl


lemma prod_aut_eq_of_orderOf [Fintype (K ≃ₐ[F] K)] (hg : orderOf g = Fintype.card (K ≃ₐ[F] K))
    (x : K) :
    ∏ σ : K ≃ₐ[F] K, σ x = ∏ i ∈ Finset.range (Fintype.card (K ≃ₐ[F] K)), (g ^ i) x := by
  classical
  set n := Fintype.card (K ≃ₐ[F] K) with hn
  have hinj : Function.Injective (fun i : Fin n => g ^ (i : ℕ)) := by
    intro i j hij
    have := pow_injOn_Iio_orderOf (x := g) (by simpa [hg] using i.2) (by simpa [hg] using j.2) hij
    exact Fin.ext this
  have hbij : Function.Bijective (fun i : Fin n => g ^ (i : ℕ)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp [hn]⟩
  rw [← Fin.prod_univ_eq_prod_range (fun i => (g ^ i) x) n]
  exact (Fintype.prod_equiv (Equiv.ofBijective _ hbij) (fun i => (g ^ (i : ℕ)) x) (fun σ => σ x)
    (fun i => rfl)).symm

end Regroup
end U13W1
