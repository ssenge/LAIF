import Mathlib
import Targets.LatDefs
import CycB

/-!
# Unit T12_L9_search: Lemma 9, the deterministic search and its step count

Mathematics.  Under `CycB.LinnikLeastPrime C L`, search the integers `ℓ_j = 1 + j c`, `j = 1, 2, ...` in increasing order,
testing primality by trial division (at most `ℓ_j` divisions each); at the first prime `ℓ` find `a ∈ F_ℓ^*` of order `c` by
trying `a = 2, 3, ...` and computing `a^c` and the order by at most `c` multiplications modulo `ℓ`.  The first prime is
`ℓ = 1 + j c ≤ C c^L`, so `j ≤ C c^{L-1}`, and the total number of elementary steps is at most
`j ℓ + ℓ c ≤ 2 (C c^L)^2`, polynomial in `c`.  Proof: README, Lemma 9 ("found deterministically in time
polynomial in `c`": search the primes `ℓ ≡ 1 mod c` in increasing order, choose `a ∈ F_ℓ^*` of order `c`).
-/

open Targets

namespace Targets

/-- Number of elementary steps of the naive search: `j` candidates with `ℓ_j` trial divisions each, then `ℓ` candidates
`a` with `c` multiplications each (`ℓ = 1 + j c`). -/
def searchSteps (c j : ℕ) : ℕ := j * (1 + j * c) + (1 + j * c) * c

theorem lemma9_search (C L : ℕ) (hLin : CycB.LinnikLeastPrime C L) (c : ℕ) (hc : 3 ≤ c) :
    ∃ j : ℕ, 1 ≤ j ∧ (1 + j * c).Prime ∧ (∀ j', 1 ≤ j' → j' < j → ¬ (1 + j' * c).Prime) ∧
      1 + j * c ≤ C * c ^ L ∧ (∃ a : ZMod (1 + j * c), orderOf a = c) ∧ searchSteps c j ≤ 2 * (C * c ^ L) ^ 2 := by
  classical
  obtain ⟨ℓ, hℓ, hmod, hle⟩ := hLin c (by omega)
  have hdvd : c ∣ ℓ - 1 := (Nat.modEq_iff_dvd' hℓ.one_le).mp hmod.symm
  obtain ⟨m, hm⟩ := hdvd
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · have := hℓ.two_le; subst h; omega
    · exact h
  have hℓm : ℓ = 1 + m * c := by
    have := hℓ.two_le
    rw [mul_comm m c, ← hm]; omega
  have hex : ∃ j, 1 ≤ j ∧ (1 + j * c).Prime := ⟨m, hm1, hℓm ▸ hℓ⟩
  let j := Nat.find hex
  have hj : 1 ≤ j ∧ (1 + j * c).Prime := Nat.find_spec hex
  have hjm : j ≤ m := Nat.find_min' hex ⟨hm1, hℓm ▸ hℓ⟩
  have hlej : 1 + j * c ≤ C * c ^ L := by
    have : j * c ≤ m * c := Nat.mul_le_mul_right c hjm
    omega
  haveI : Fact (1 + j * c).Prime := ⟨hj.2⟩
  have hd : c ∣ (1 + j * c) - 1 := ⟨j, by rw [Nat.add_sub_cancel_left, mul_comm]⟩
  obtain ⟨a, ha⟩ := CycB.exists_order_eq c (1 + j * c) hd
  refine ⟨j, hj.1, hj.2, ?_, hlej, ⟨a, ha.eq_orderOf.symm⟩, ?_⟩
  · intro j' h1 h2 hp
    exact Nat.find_min hex h2 ⟨h1, hp⟩
  · have h1 : j ≤ 1 + j * c := by nlinarith
    have h2 : c ≤ 1 + j * c := by nlinarith [hj.1]
    have h3 : (1 + j * c) ^ 2 ≤ (C * c ^ L) ^ 2 := Nat.pow_le_pow_left hlej 2
    unfold searchSteps
    nlinarith [Nat.mul_le_mul h1 (le_refl (1 + j * c)), Nat.mul_le_mul (le_refl (1 + j * c)) h2]

/-- Non-vacuity: `c = 7` gives `j = 4`, `ℓ = 29`, the candidates `8, 15, 22` are composite, and
`searchSteps 7 4 = 4 * 29 + 29 * 7`. -/
theorem lemma9_search_content :
    (1 + 4 * 7).Prime ∧ (∀ j', 1 ≤ j' → j' < 4 → ¬ (1 + j' * 7).Prime) ∧ searchSteps 7 4 = 4 * 29 + 29 * 7 := by
  refine ⟨by norm_num, ?_, by norm_num [searchSteps]⟩
  intro j' h1 h2
  interval_cases j' <;> norm_num

end Targets
