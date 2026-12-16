import Mathlib
import Targets.Common
import Targets.Common3

/-!
# Lemma 19(b): the degrees of the steps of the chain

For `d_{i-1} = d_i/p_i` with `p_i` a prime dividing `d_i`: `[Q(ζ_{d_i}) : Q(ζ_{d_{i-1}})] = φ(d_i)/φ(d_{i-1})` is `p_i` if `p_i ∣ d_{i-1}` and `p_i - 1` otherwise; it is at most `P(c)`.
Here the fields are `Q(ζ^(c/d)) ⊆ Q(ζ_c)`, of degree `φ(d)` over `Q`.

Proof: README, Lemma 19(b) and its proof.
No cited hypothesis; no dependency.
-/

open scoped NumberField

namespace Targets

/-- `[Q(ζ^(c/d)) : Q] = φ(d)` for `d ∣ c`. -/
theorem finrank_adjoin_zeta_pow (c d : ℕ) [NeZero c] (hd : d ∣ c) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ {zc c ^ (c / d)}) = d.totient := by
  have hc : c ≠ 0 := NeZero.ne c
  have hd0 : d ≠ 0 := fun h => hc (by simpa [h] using hd)
  have hprim : IsPrimitiveRoot (zc c ^ (c / d)) d :=
    by
      have hq : c / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hc) hd)
        (Nat.pos_of_ne_zero hd0)).ne'
      have h := (IsCyclotomicExtension.zeta_spec c ℚ (Kc c)).pow_of_dvd hq (Nat.div_dvd_of_dvd hd)
      rwa [Nat.div_div_self hd hc] at h
  have hint : IsIntegral ℚ (zc c ^ (c / d)) :=
    (hprim.isIntegral (Nat.pos_of_ne_zero hd0)).tower_top
  rw [IntermediateField.adjoin.finrank hint]
  have : NeZero d := ⟨hd0⟩
  rw [← Polynomial.cyclotomic_eq_minpoly_rat hprim (Nat.pos_of_ne_zero hd0),
    Polynomial.natDegree_cyclotomic]


/-- The relative degree of a step of the chain. -/
theorem chain_step_degree (d p : ℕ) (hp : p.Prime) (hpd : p ∣ d) (hd : d ≠ 0) :
    (p ∣ d / p → d.totient / (d / p).totient = p ∧ (d / p).totient * p = d.totient) ∧
    (¬ p ∣ d / p → d.totient / (d / p).totient = p - 1 ∧ (d / p).totient * (p - 1) = d.totient) := by
  obtain ⟨m, rfl⟩ := hpd
  have hpos : 0 < p := hp.pos
  have hm : m ≠ 0 := fun h => hd (by simp [h])
  have hdiv : p * m / p = m := Nat.mul_div_cancel_left m hpos
  rw [hdiv]
  have hmpos : 0 < m.totient := Nat.totient_pos.2 (Nat.pos_of_ne_zero hm)
  constructor
  · intro h
    have e : (p * m).totient = p * m.totient := Nat.totient_mul_of_prime_of_dvd hp h
    rw [e]
    refine ⟨?_, by ring⟩
    exact Nat.mul_div_cancel p hmpos
  · intro h
    have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hp).2 h
    have e : (p * m).totient = (p - 1) * m.totient := by
      rw [Nat.totient_mul hcop, Nat.totient_prime hp]
    rw [e]
    refine ⟨Nat.mul_div_cancel _ hmpos, by ring⟩


/-- The relative degree is at most the largest prime factor of `c`. -/
theorem chain_step_le_bigP (c d p : ℕ) (hp : p.Prime) (hpd : p ∣ d) (hdc : d ∣ c) (hc : c ≠ 0) :
    d.totient / (d / p).totient ≤ c.primeFactors.sup id := by
  have hd0 : d ≠ 0 := fun h => hc (by simpa [h] using hdc)
  have h := chain_step_degree d p hp hpd hd0
  have hpc : p ∈ c.primeFactors :=
    Nat.mem_primeFactors.2 ⟨hp, hpd.trans hdc, hc⟩
  have hle : p ≤ c.primeFactors.sup id := Finset.le_sup (f := id) hpc
  by_cases h' : p ∣ d / p
  · rw [(h.1 h').1]; exact hle
  · rw [(h.2 h').1]; exact (Nat.sub_le p 1).trans hle


/-- Non-vacuity: `d = 12`, `p = 2`: `2 ∣ 6`, `φ(12)/φ(6) = 2`; `d = 6`, `p = 3`: `3 ∤ 2`, `φ(6)/φ(2) = 2 = 3 - 1`. -/
theorem chain_step_instance : Nat.totient 12 / Nat.totient 6 = 2 ∧ Nat.totient 6 / Nat.totient 2 = 2 := by
  decide

end Targets
