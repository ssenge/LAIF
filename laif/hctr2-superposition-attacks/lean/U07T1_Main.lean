import Mathlib
import HctrE
import U07T1_TwKD

/-!
# Theorem 1 for HCTR2 with a derived key, and the union bound over a pool of tweaks

`thm1_twkd`: for the derived-key variant with `m` key blocks, outside a bad set of fraction
below `2^-126` of the pairs (master key, ideal cipher), Simon's procedure on the inner HCTR2
function stopped at dimension `n = 128` outputs exactly the hidden subgroup, uses at most
`130 = n + 2` samples in expectation and yields the hash key; this holds for every inner tweak,
because the subgroup and the bad set do not depend on the tweak.

`union_pool`: a union bound for a pool of `Q` tweaks fixed in advance.
-/

open Finset

namespace U07T1

section Main
open SimonHCTR SimonHCTR.Simon HctrE
variable {K : Type*} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]

/-- **Theorem 1, HCTR2-TwKD.** -/
theorem thm1_twkd (hcard : Fintype.card K = 2 ^ 128) {m : ℕ} (hm : 1 ≤ m) (a : Fin m → K)
    (ha : Function.Injective a) :
    (open Classical in
      (univ.filter fun ω : (Fin m → K) × ((Fin m → K) → Equiv.Perm K) => BadD a ω).card *
        2 ^ 126 < Fintype.card ((Fin m → K) × ((Fin m → K) → Equiv.Perm K))) ∧
    ∀ ω : (Fin m → K) × ((Fin m → K) → Equiv.Perm K), ¬ BadD a ω →
      ∀ (w : K) (k : HCTR2Key K 1), (⇑(ω.2 (derive a ω.1 (ω.2 ω.1))) = k.E) →
      k.lam = lamPoly 1 w → Function.Injective (fun S => k.X S 0) →
      ∀ e : (K × (Fin 1 → K)) ≃+ Vec 256,
        (∀ (n : ℕ) (v : Fin n → Vec 256), (∀ i, simonProb (bitFn e (HctrC.gp k)) (v i) ≠ 0) →
          Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) = 128 →
          ∀ t, t ∈ perp (Submodule.span (ZMod 2) (Set.range v)) ↔ e.symm t ∈ S2 k) ∧
        Summable (HctrB.tailProb (bitFn e (HctrC.gp k)) 128) ∧
        HctrB.expectedSamples (bitFn e (HctrC.gp k)) 128 ≤ 130 ∧
        (∃ s ∈ S2 k, s.2 0 ≠ 0) ∧ (∀ s ∈ S2 k, s.2 0 ≠ 0 → w = s.1 / s.2 0) := by
  refine ⟨badD_small hcard hm a ha, ?_⟩
  intro ω hω w k hπ hlam hX e
  have hΔ : HctrC.deltaMax (ω.2 (derive a ω.1 (ω.2 ω.1))) < 2 * 128 := by
    by_contra h
    exact hω (Or.inr (not_lt.1 h))
  exact (HctrE.thm1_hctr2 hcard).2 _ w k hπ hlam hX hΔ e

end Main

section Union

/-- Union bound over a pool of tweaks fixed in advance: if for each tweak the bad set has a
fraction at most `2^-62`, then for a pool of at most `516` tweaks the union has fraction below
`2^-52`. -/
theorem union_pool {Ω T : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] (bad : T → Finset Ω)
    (pool : Finset T) (hpool : pool.card ≤ 516)
    (h : ∀ t ∈ pool, (bad t).card * 2 ^ 62 ≤ Fintype.card Ω) :
    (pool.biUnion bad).card * 2 ^ 52 < Fintype.card Ω := by
  have hΩ : 0 < Fintype.card Ω := Fintype.card_pos
  have h1 : (pool.biUnion bad).card * 2 ^ 62 ≤ pool.card * Fintype.card Ω := by
    calc (pool.biUnion bad).card * 2 ^ 62 ≤ (∑ t ∈ pool, (bad t).card) * 2 ^ 62 :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ t ∈ pool, (bad t).card * 2 ^ 62 := Finset.sum_mul _ _ _
      _ ≤ ∑ t ∈ pool, Fintype.card Ω := Finset.sum_le_sum h
      _ = pool.card * Fintype.card Ω := by rw [Finset.sum_const, smul_eq_mul]
  have h2 : (pool.biUnion bad).card * 2 ^ 52 * 2 ^ 10 ≤ 516 * Fintype.card Ω := by
    calc (pool.biUnion bad).card * 2 ^ 52 * 2 ^ 10 = (pool.biUnion bad).card * 2 ^ 62 := by
          rw [mul_assoc, ← pow_add]
      _ ≤ pool.card * Fintype.card Ω := h1
      _ ≤ 516 * Fintype.card Ω := Nat.mul_le_mul hpool le_rfl
  by_contra hge
  have := Nat.mul_le_mul_right (2 ^ 10) (not_lt.1 hge)
  have h3 : Fintype.card Ω * 2 ^ 10 ≤ 516 * Fintype.card Ω := this.trans h2
  have hc : 516 < (2 : ℕ) ^ 10 := by norm_num
  generalize (2 : ℕ) ^ 10 = c at *
  generalize Fintype.card Ω = N at *
  nlinarith

end Union

end U07T1
