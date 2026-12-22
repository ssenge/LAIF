import U13M1_Main
import U13Y_Faithful

open NumberField Real MeasureTheory

noncomputable section
namespace Weber512

/-- Theorem D with the zero-location hypothesis for every totally real field taken directly. -/
theorem theoremD_grh
    (hG : ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k], GRH k)
    (hEF : GaussianExplicitFormula)
    (K : Type) [Field K] [NumberField K] [IsTotallyReal K]
    (hK : HilbertClassFieldExists K) (hD : HilbertClassFieldData K)
    (hsp : PrincipalSplitting K) (c : ℝ) (hc : 0 < c)
    (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p ∧ SplitsPrincipally K p)
    (hB : 0 < classDenom K c S) :
    (classNumber K : ℝ) < 2 * c * √π * exp (c ^ 2 / 16) /
      ((Module.finrank ℚ K : ℝ) * classDenom K c S) := by
  obtain ⟨H, _, _, _, hH⟩ := hK
  haveI : IsTotallyReal H := hH.1.2.2.2
  obtain ⟨Z, hZ, hz⟩ := hG H
  obtain ⟨hsum, he⟩ := hEF H Z hZ c hc
  have hzero : 0 ≤ stripSum c Z := by
    apply tsum_nonneg
    intro s
    exact mul_nonneg (Nat.cast_nonneg _) (gaussianTransform_line hc
      (hz s.val s.property.1 s.property.2.1 s.property.2.2)).le
  have hp := prime_sum_strict K H hH hsp c S (fun p h => (hs p h).2) hsum
  rw [wide_log_discr K H hH hD, gaussianTransform_pole hc] at he
  have hn : 0 < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  rw [lt_div_iff₀ (mul_pos hn hB), ← mul_assoc, mul_comm (classNumber K : ℝ),
    ← (hD H hH).1, ← Nat.cast_mul, Module.finrank_mul_finrank]
  unfold classDenom
  linarith only [he, hp, hzero]

/-- Corollary E with the zero-location hypothesis for every totally real field taken directly:
the class number of the real field of conductor 512 is less than 147. -/
theorem corollaryE_grh
    (hG : ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k], GRH k)
    (hEF : GaussianExplicitFormula)
    (hK : HilbertClassFieldExists realSubfield) (hD : HilbertClassFieldData realSubfield)
    (hsp : PrincipalSplitting realSubfield) (hd : Discriminant512) (hp : PrincipalPrimes512) :
    classNumber realSubfield < 147 := by
  have hb := denominator512_lower hd
  apply rounded_512 _ _ hb
  have hh := theoremD_grh hG hEF realSubfield hK hD hsp 8.7 (by norm_num)
    primes512 (fun p h => ⟨primes512_prime p h, hp p h⟩) (by linarith only [hb])
  rw [finrank_realSubfield, Nat.cast_ofNat] at hh
  exact hh

end Weber512
