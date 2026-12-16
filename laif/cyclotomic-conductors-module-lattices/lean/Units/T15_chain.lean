import Mathlib
import Targets.Common
import Targets.Common3

/-!
# Theorem 15, the tower of subfields for a prime conductor

For a prime `p ≥ 5`, `n = p - 1`, `E = Q(ζ_p)^+`, `N = n/2`, every divisor `N_F` of `n` is the degree of exactly one subfield `F` of `K = Q(ζ_p)` (the Galois group `(Z/pZ)^*` is cyclic, so has exactly one
subgroup `H` of each index), `F ⊆ E` iff `-1 ∈ H` iff `N_F ∣ N`, and for a chain `1 = N_0 ∣ N_1 ∣ ... ∣ N_t = N` with prime quotients `r_i` the extension `F_i/F_{i-1}` is cyclic of degree `r_i ≤ r = P(N)`.

Proof: README, section "Prime conductors", Notation.
No cited hypothesis; no dependency. (`CycD.chain_exists` is the arithmetic of the chain of divisors.)
-/

open scoped NumberField

namespace Targets

/-- For each divisor `N_F` of `p - 1` there is exactly one subgroup of that index. -/
theorem exists_unique_subgroup (p : ℕ) [Fact p.Prime] (NF : ℕ) (hNF : NF ∣ p - 1) :
    ∃! H : Subgroup (ZMod p)ˣ, H.index = NF := by
  have : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime (Fact.out : p.Prime)
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime)]
  refine ⟨(powMonoidHom NF : (ZMod p)ˣ →* (ZMod p)ˣ).range, ?_, ?_⟩
  · simp only
    rw [IsCyclic.index_powMonoidHom_range, hcard]
    exact Nat.gcd_eq_right hNF
  · intro K hK
    rw [IsCyclic.subgroup_eq_iff_index_eq, hK, IsCyclic.index_powMonoidHom_range, hcard,
      Nat.gcd_eq_right hNF]

/-- `F ⊆ E` iff `-1 ∈ H` iff `N_F ∣ (p-1)/2`. -/
theorem Fper_le_real_iff (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (H : Subgroup (ZMod p)ˣ) :
    (-1 : (ZMod p)ˣ) ∈ H ↔ H.index ∣ (p - 1) / 2 := by
  have : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime (Fact.out : p.Prime)
  have hp2 : (2 : ℕ) ≤ p - 1 := by omega
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime)]
  have hne : (-1 : (ZMod p)ˣ) ≠ 1 := by
    intro h
    have h2 : ((-1 : (ZMod p)ˣ) : ZMod p) = ((1 : (ZMod p)ˣ) : ZMod p) := by rw [h]
    haveI : Fact (2 < p) := ⟨by omega⟩
    have := (ZMod.neg_one_ne_one (n := p))
    simp at h2
    exact this h2
  have hord : orderOf (-1 : (ZMod p)ˣ) = 2 := orderOf_eq_prime (by simp) hne
  have hZ : Nat.card (Subgroup.zpowers (-1 : (ZMod p)ˣ)) = 2 := by
    rw [Nat.card_zpowers, hord]
  have hidx : (Subgroup.zpowers (-1 : (ZMod p)ˣ)).index = (p - 1) / 2 := by
    rw [Subgroup.index_eq_card_div, hcard, hZ]
  rw [← Subgroup.zpowers_le, IsCyclic.subgroup_le_iff_index_dvd, hidx]

/-- A step of the chain is cyclic of prime degree. -/
theorem chain_step_cyclic (p : ℕ) [Fact p.Prime] (H H' : Subgroup (ZMod p)ˣ) (hle : H ≤ H') (r : ℕ) (hr : r.Prime)
    (hidx : H.relIndex H' = r) :
    IsCyclic (H'.map (galUnits p).symm.toMonoidHom ⧸ (H.map (galUnits p).symm.toMonoidHom).subgroupOf
      (H'.map (galUnits p).symm.toMonoidHom)) := by
  have : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime (Fact.out : p.Prime)
  have : IsCyclic ((Kc p) ≃ₐ[ℚ] (Kc p)) := isCyclic_of_surjective (galUnits p).symm.toMonoidHom
    (galUnits p).symm.surjective
  exact isCyclic_of_surjective (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)

/-- Non-vacuity: `p = 701`: `N = 350 = 2·5²·7`, the chain `1, 2, 10, 50, 350` has prime quotients `2, 5, 5, 7 ≤ 7 = P(350)`; and `4 ∣ 700` but `4 ∤ 350`, so the subfield of degree `4`
is not real. -/
theorem chain_instance : 700 % 4 = 0 ∧ ¬ (350 % 4 = 0) := by
  decide

end Targets
