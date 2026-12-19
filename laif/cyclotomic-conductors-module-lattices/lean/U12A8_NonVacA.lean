import Mathlib
import U12A8_Ten_a
import U12A8_Null

/-!
# Non-vacuity of Theorem 10 (a) on the explicit space
-/

open MeasureTheory NumberField RingOfIntegers U12L13 U12XT10

namespace U12A8

instance cyc31 : IsCyclotomicExtension {31} ℚ (CyclotomicField 31 ℚ) :=
  CyclotomicField.instIsCyclotomicExtensionSingletonNatSetOfCharZero 31 ℚ

instance cyc3 : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
  CyclotomicField.instIsCyclotomicExtensionSingletonNatSetOfCharZero 3 ℚ

/-- The Euclidean lattice with one point. -/
def trivEuc : CycA.EucLat where
  Λ := PUnit
  B := 0
  symm := fun _ _ => rfl
  pos := fun x hx => absurd (Subsingleton.elim x 0) hx
  free := inferInstance
  fin := inferInstance

section Triv

variable (c : ℕ) [NeZero c] (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {c} ℚ K]
variable (q : ℕ) [NeZero q] {d m : ℕ}

/-- The interface with the one point lattice. -/
def trivIface : LatIface K q d m where
  LatA := fun _ => trivEuc
  pt := fun _ _ => PUnit.unit
  nd := fun _ _ => 0
  ndmin := fun _ => 0

/-- The decoder that always returns the list with the single point. -/
def trivDec : ∀ A, (Fin m → 𝓞 K) → ℝ → DecOut ((trivIface K q (d := d) (m := m)).LatA A) :=
  fun _ _ _ => DecOut.list [PUnit.unit]

theorem trivClauses (ν ω : ℝ) : DecoderClauses K q (trivIface K q (d := d) (m := m)) ν ω (trivDec K q) := by
  intro A u ρ r _
  refine ⟨?_, ?_, ?_⟩
  · intro L hL p _
    have : L = [PUnit.unit] := by
      unfold trivDec at hL
      exact (DecOut.list.inj hL).symm
    subst this
    exact List.mem_singleton.2 rfl
  · intro D hD
    exact absurd hD (by unfold trivDec; intro h; cases h)
  · intro _
    exact ⟨[PUnit.unit], rfl, le_rfl⟩

end Triv

/-- Failing case: the lower bound for the modulus fails for `q = 2` and `d = m = 1`. -/
theorem theorem10a_needs_large_modulus (c : ℕ) [NeZero c] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {c} ℚ K] (ω : ℝ) (hω : 1 ≤ ω) :
    ¬ LargeModulus c K 2 (d := 1) (m := 1) ω := by
  intro h
  unfold LargeModulus at h
  have hθ : 1 ≤ thetaQ c K 2 := by
    unfold thetaQ
    refine Real.one_le_rpow ?_ (by positivity)
    have : 1 ≤ (divs (qI K 2)).card := by
      refine Finset.card_pos.2 ⟨qI K 2, ?_⟩
      rw [mem_divs_iff (qI_ne_bot K (by norm_num))]
    exact_mod_cast this
  have ht : 20 ≤ 10 * (Real.log (c.totient : ℝ) + 2) := by
    have : 0 ≤ Real.log (c.totient : ℝ) := Real.log_natCast_nonneg _
    linarith
  have h1 : (400 : ℝ) ≤ (10 * (Real.log (c.totient : ℝ) + 2)) ^ (1 + 1) := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 20) ht (1 + 1)
    norm_num at this ⊢
    linarith
  have h2 : (((2 : ℕ) : ℝ) / ω) ^ ((((1 * 1 : ℕ) : ℝ)) / (((1 + 1 : ℕ) : ℝ))) ≤ 2 := by
    have hω0 : 0 < ω := by linarith
    have : ((2 : ℕ) : ℝ) / ω ≤ 2 := by
      rw [div_le_iff₀ hω0]; push_cast; nlinarith
    calc _ ≤ (2 : ℝ) ^ ((((1 * 1 : ℕ) : ℝ)) / (((1 + 1 : ℕ) : ℝ))) :=
          Real.rpow_le_rpow (by positivity) this (by positivity)
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  nlinarith

/-- The first term of the failure bound exceeds one for `n = 2`: the theorem is empty there. -/
theorem bound_trivial_small_n (k w : ℕ) (hk : 2 ≤ k) (q η : ℝ) (hq : 2 ≤ q) (hη : 0 < η) (hη1 : η ≤ 1) :
    1 ≤ 7 * Real.exp (2 * w) * (3 / 2 : ℝ) ^ k * Real.log (2 * q) * Real.exp (-η / 5 * (2 : ℕ)) := by
  have h1 : (1 : ℝ) ≤ Real.exp (2 * w) := Real.one_le_exp (by positivity)
  have h2 : (9 / 4 : ℝ) ≤ (3 / 2 : ℝ) ^ k := by
    calc (9 / 4 : ℝ) = (3 / 2) ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hk
  have h3 : (1 : ℝ) ≤ Real.log (2 * q) := by
    have h4 : Real.log 4 ≤ Real.log (2 * q) := Real.log_le_log (by norm_num) (by linarith)
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    linarith
  have h5 : (3 / 5 : ℝ) ≤ Real.exp (-η / 5 * (2 : ℕ)) := by
    have := Real.add_one_le_exp (-η / 5 * (2 : ℕ))
    push_cast at this ⊢
    nlinarith
  have h6 : 0 ≤ Real.exp (-η / 5 * (2 : ℕ)) := (Real.exp_pos _).le
  have : (1 : ℝ) ≤ 7 * 1 * (9 / 4) * 1 * (3 / 5) := by norm_num
  refine this.trans ?_
  gcongr

theorem exp_one_pow_ge (n : ℕ) : (2.7182818283 : ℝ) ^ n ≤ Real.exp n := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le n

theorem nn_31 : nn 31 (CyclotomicField 31 ℚ) = 30 := by
  rw [nn_eq]; exact Nat.totient_prime (by norm_num)

/-- Arithmetic instance: `c = 31` (`n = 30`), `d = m = 1`, `q = 10^8 + 7` prime, `η = 1`, `B0 = 1`, `p0 = 0`,
`γ0 = 3`, `ν = τ = ω = 1`. The numeric hypotheses of Theorem 10 (a) hold together (the large modulus condition with
`θ_q ≤ 2`, the small ratio condition for an explicit `σe = α q`, `γ0 ν > 2`) and the failure bound is below one. -/
theorem theorem10a_arith_instance :
    ∃ q : ℕ, q.Prime ∧ ∃ _ : NeZero q, ∃ α σe : ℝ,
      2 ≤ (q : ℝ) ∧ 0 < σe ∧ 2 < 3 * (1 : ℝ) ∧ σe = α * q ∧
      α ≤ 1 * (q : ℝ) ^ (-((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) /
        ((2 : ℝ) ^ (1 : ℝ) * 3 * 1 * Real.sqrt (((2 * nn 31 (CyclotomicField 31 ℚ) : ℕ) : ℝ))) ∧
      LargeModulus 31 (CyclotomicField 31 ℚ) q (d := 1) (m := 1) 1 ∧
      0 ≤ 3 * Real.exp (2 * ((0 : ℕ) : ℝ)) * Real.log (2 * q) ∧
      ENNReal.ofReal (7 * Real.exp (2 * ((0 : ℕ) : ℝ)) * (3 / 2) ^ 2 * Real.log (2 * q) *
          Real.exp (-1 / 5 * (nn 31 (CyclotomicField 31 ℚ) : ℝ)))
        + ENNReal.ofReal (Real.exp (-(1 ^ 2 * (((2 * nn 31 (CyclotomicField 31 ℚ) : ℕ) : ℝ)) / 1 ^ 4)))
        + ENNReal.ofReal 0 < 1 := by
  have hp : (100000007 : ℕ).Prime := by norm_num
  haveI : NeZero (100000007 : ℕ) := ⟨hp.ne_zero⟩
  have hq : ((100000007 : ℕ) : ℝ) = 100000007 := by norm_num
  have hn : nn 31 (CyclotomicField 31 ℚ) = 30 := nn_31
  set α : ℝ := 1 * ((100000007 : ℕ) : ℝ) ^ (-((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) /
    ((2 : ℝ) ^ (1 : ℝ) * 3 * 1 * Real.sqrt (((2 * nn 31 (CyclotomicField 31 ℚ) : ℕ) : ℝ))) with hα
  have hαpos : 0 < α := by
    rw [hα, hn]; positivity
  have hlog : Real.log (2 * ((100000007 : ℕ) : ℝ)) ≤ 20 := by
    have hpos : (0 : ℝ) < 2 * ((100000007 : ℕ) : ℝ) := by positivity
    rw [Real.log_le_iff_le_exp hpos]
    have := exp_one_pow_ge 20
    refine le_trans ?_ this
    rw [hq]; norm_num
  have hlog0 : 0 ≤ Real.log (2 * ((100000007 : ℕ) : ℝ)) := Real.log_nonneg (by rw [hq]; norm_num)
  refine ⟨100000007, hp, inferInstance, α, α * ((100000007 : ℕ) : ℝ), by rw [hq]; norm_num,
    by positivity, by norm_num, rfl, le_rfl, ?_, ?_, ?_⟩
  · -- large modulus
    unfold LargeModulus
    have h2 := U12L13.thetaQ_le_two 31 (CyclotomicField 31 ℚ) 100000007 hp
    have hθ0 : 0 ≤ thetaQ 31 (CyclotomicField 31 ℚ) 100000007 := by
      unfold thetaQ; positivity
    have hl30 : Real.log ((Nat.totient 31 : ℕ) : ℝ) ≤ 4 := by
      rw [Nat.totient_prime (by norm_num)]
      have : ((31 - 1 : ℕ) : ℝ) = 30 := by norm_num
      rw [this, Real.log_le_iff_le_exp (by norm_num)]
      have := exp_one_pow_ge 4
      refine le_trans ?_ this
      norm_num
    have ht0 : 0 ≤ 10 * (Real.log ((Nat.totient 31 : ℕ) : ℝ) + 2) := by
      have : 0 ≤ Real.log ((Nat.totient 31 : ℕ) : ℝ) := Real.log_natCast_nonneg _
      linarith
    have hts : (10 * (Real.log ((Nat.totient 31 : ℕ) : ℝ) + 2)) ^ (1 + 1) ≤ 3600 := by
      have : 10 * (Real.log ((Nat.totient 31 : ℕ) : ℝ) + 2) ≤ 60 := by linarith
      have := pow_le_pow_left₀ ht0 this (1 + 1)
      norm_num at this ⊢; linarith
    have hsq : (7200 : ℝ) ≤ (((100000007 : ℕ) : ℝ) / 1) ^ ((((1 * 1 : ℕ) : ℝ)) / (((1 + 1 : ℕ) : ℝ))) := by
      have : ((((1 * 1 : ℕ) : ℝ)) / (((1 + 1 : ℕ) : ℝ))) = (1 / 2 : ℝ) := by norm_num
      rw [this, ← Real.sqrt_eq_rpow, div_one, hq]
      exact Real.le_sqrt_of_sq_le (by norm_num)
    calc thetaQ 31 (CyclotomicField 31 ℚ) 100000007 * (10 * (Real.log ((Nat.totient 31 : ℕ) : ℝ) + 2)) ^ (1 + 1)
        ≤ 2 * 3600 := mul_le_mul h2 hts (by positivity) (by norm_num)
      _ ≤ _ := by linarith
  · simp only [Nat.cast_zero, mul_zero, Real.exp_zero]; positivity
  · have e6 : (400 : ℝ) ≤ Real.exp 6 := by
      have := exp_one_pow_ge 6
      refine le_trans ?_ this
      norm_num
    have hm6 : Real.exp (-6) ≤ 1 / 400 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) e6
    have hm60 : Real.exp (-(1 ^ 2 * (((2 * nn 31 (CyclotomicField 31 ℚ) : ℕ) : ℝ)) / 1 ^ 4)) ≤ 1 / 400 := by
      rw [hn]
      refine le_trans (Real.exp_le_exp.2 (by norm_num : (-(1 ^ 2 * (((2 * 30 : ℕ) : ℝ)) / 1 ^ 4) : ℝ) ≤ -6)) hm6
    have ha : 7 * Real.exp (2 * ((0 : ℕ) : ℝ)) * (3 / 2) ^ 2 * Real.log (2 * ((100000007 : ℕ) : ℝ)) *
        Real.exp (-1 / 5 * (nn 31 (CyclotomicField 31 ℚ) : ℝ)) ≤ 7 * 1 * (9 / 4) * 20 * (1 / 400) := by
      rw [hn]
      have e1 : Real.exp (-1 / 5 * ((30 : ℕ) : ℝ)) ≤ 1 / 400 := by
        rw [show (-1 / 5 * ((30 : ℕ) : ℝ) : ℝ) = -6 by norm_num]; exact hm6
      simp only [Nat.cast_zero, mul_zero, Real.exp_zero]
      gcongr
      all_goals first | exact hlog | exact e1 | norm_num | positivity
    calc _ ≤ ENNReal.ofReal (7 * 1 * (9 / 4) * 20 * (1 / 400)) + ENNReal.ofReal (1 / 400) + ENNReal.ofReal 0 := by
          gcongr
      _ < 1 := by
          rw [ENNReal.ofReal_zero, add_zero, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
            ENNReal.ofReal_lt_one]
          norm_num

/-- The Rademacher law on `ℤ`. -/
noncomputable def rad : Measure ℤ := (2⁻¹ : ENNReal) • Measure.dirac 1 + (2⁻¹ : ENNReal) • Measure.dirac (-1)

instance rad_prob : IsProbabilityMeasure rad :=
  ⟨by simp [rad, ENNReal.inv_two_add_inv_two]⟩

theorem rad_null : rad {x : ℤ | x ∉ ({1, -1} : Set ℤ)} = 0 := by
  have h1 : (1 : ℤ) ∉ {x : ℤ | x ∉ ({1, -1} : Set ℤ)} := by simp
  have h2 : (-1 : ℤ) ∉ {x : ℤ | x ∉ ({1, -1} : Set ℤ)} := by simp
  simp [rad, Measure.dirac_apply', h1, h2]

/-- Samples with all coefficients in `{1, -1}`. -/
abbrev K3 := CyclotomicField 3 ℚ

theorem nn_3 : nn 3 K3 = 2 := by
  rw [nn_eq]; exact Nat.totient_prime (by norm_num)

/-- The law of the sample with Rademacher coefficients, `c = 3`, `q = 2`, `d = m = 1`. -/
noncomputable def mu3 : Measure (Omega 3 K3 2 1 1) :=
  mu 3 K3 2 1 1 (fun _ _ => rad) (fun _ _ => rad)

theorem mu3_null : mu3 {x | (∃ i j, x.2.1 i j ∈ {z : ℤ | z ∉ ({1, -1} : Set ℤ)}) ∨
    ∃ i j, x.2.2 i j ∈ {z : ℤ | z ∉ ({1, -1} : Set ℤ)}} = 0 :=
  mu_null_coords 3 K3 2 _ _ _ _ (fun _ _ => rad_null) (fun _ _ => rad_null)

theorem sq_pm_one (z : ℤ) (hz : z ∈ ({1, -1} : Set ℤ)) : ((z : ℤ) : ℝ) ^ 2 = 1 := by
  rcases hz with rfl | hz
  · norm_num
  · have : z = -1 := hz
    subst this; norm_num

theorem SX_good (x : Omega 3 K3 2 1 1) (h1 : ∀ i j, x.2.1 i j ∈ ({1, -1} : Set ℤ))
    (h2 : ∀ i j, x.2.2 i j ∈ ({1, -1} : Set ℤ)) :
    SXof 3 K3 2 1 x = ((2 * nn 3 K3 : ℕ) : ℝ) * 1 ^ 2 := by
  unfold SXof
  simp only [sq_pm_one _ (h1 _ _), sq_pm_one _ (h2 _ _), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, one_pow]
  push_cast
  simp
  ring

/-- Structure instance: `c = 3`, `q = 2`, `d = m = 1`, Rademacher coefficients. The law is a probability measure,
the failure event is measurable, the one point lattice with the decoder that always returns its point satisfies the
decoder clauses, and the four arguments (ring transfer bound, one-sided tail bound, coefficient bound, norm bound)
hold with explicit constants `η = 1`, `σe = B0 = ω = ν = 1`, `S = 0`, `p0 = 0`. -/
theorem theorem10a_structure_instance :
    IsProbabilityMeasure mu3 ∧
    (∀ ρ : ℝ, MeasurableSet (Fail 3 K3 2 (trivIface K3 2 (d := 1) (m := 1)) (trivDec K3 2) ρ)) ∧
    DecoderClauses K3 2 (trivIface K3 2 (d := 1) (m := 1)) 1 1 (trivDec K3 2) ∧
    RTP127 mu3 {x | (trivIface K3 2 (d := 1) (m := 1)).ndmin x.1 ≤ Real.exp (-1 / 5) * (1 * lamq 1 2 1 1 2)}
      2 (nn 3 K3) 1 0 ∧
    OneSidedTailP mu3 (SXof 3 K3 2 1) (((2 * nn 3 K3 : ℕ) : ℝ) * 1 ^ 2)
      (1 / Real.sqrt 2 * ((2 * nn 3 K3 : ℕ) : ℝ) * 1 ^ 2) (1 ^ 2 * 1 ^ 2) (2 * nn 3 K3) ∧
    CoefficientBoundP mu3 (E3of 3 K3 2 (d := 1) (m := 1) 1 1 1) 0 ∧
    NormBoundP 3 K3 2 (d := 1) (m := 1) 1 (Real.sqrt (nn 3 K3)) 1 1 := by
  refine ⟨mu_prob 3 K3 2 1 1 _ _, fun ρ => measurableSet_all 3 K3 2 _, trivClauses K3 2 1 1, ?_, ?_, ?_,
    normBound_gen 3 K3 2 1 1 1⟩
  · unfold RTP127
    haveI : IsProbabilityMeasure mu3 := mu_prob 3 K3 2 1 1 _ _
    have hset : {x : Omega 3 K3 2 1 1 | (trivIface K3 2 (d := 1) (m := 1)).ndmin x.1 ≤
        Real.exp (-1 / 5) * (1 * lamq 1 2 1 1 2)} = Set.univ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      have := lamq_pos 1 2 1 1 2 one_pos two_pos
      show (0 : ℝ) ≤ _
      positivity
    rw [hset, measure_univ, nn_3]
    refine ENNReal.one_le_ofReal.2 ?_
    have h := Real.add_one_le_exp (-2 / 5 : ℝ)
    have e : (-1 / 5 * ((2 : ℕ) : ℝ) : ℝ) = -2 / 5 := by norm_num
    rw [e]
    nlinarith
  · unfold OneSidedTailP
    refine (le_of_eq (measure_mono_null (t := {x | (∃ i j, x.2.1 i j ∈ {z : ℤ | z ∉ ({1, -1} : Set ℤ)}) ∨
      ∃ i j, x.2.2 i j ∈ {z : ℤ | z ∉ ({1, -1} : Set ℤ)}}) ?_ mu3_null)).trans zero_le
    intro x hx
    by_contra hn
    simp only [not_or, not_exists, Set.mem_setOf_eq, not_not] at hn
    obtain ⟨hn1, hn2⟩ := hn
    have := SX_good x hn1 hn2
    simp only [Set.mem_setOf_eq, this, sub_self] at hx
    have hpos : 0 < 1 / Real.sqrt 2 * ((2 * nn 3 K3 : ℕ) : ℝ) * 1 ^ 2 := by
      have : 0 < nn 3 K3 := by rw [nn_3]; norm_num
      positivity
    linarith
  · unfold CoefficientBoundP
    refine (le_of_eq (measure_mono_null (t := {x | (∃ i j, x.2.1 i j ∈ {z : ℤ | z ∉ ({1, -1} : Set ℤ)}) ∨
      ∃ i j, x.2.2 i j ∈ {z : ℤ | z ∉ ({1, -1} : Set ℤ)}}) ?_ mu3_null)).trans (by simp)
    intro x hx
    by_contra hn
    simp only [not_or, not_exists, Set.mem_setOf_eq, not_not] at hn
    obtain ⟨hn1, hn2⟩ := hn
    unfold E3of at hx
    simp only [Set.mem_setOf_eq] at hx
    rcases hx with ⟨i, j, h⟩ | ⟨i, j, h⟩
    · have := sq_pm_one _ (hn1 i j)
      have h2 : |((x.2.1 i j : ℤ) : ℝ)| = 1 := by
        have : |((x.2.1 i j : ℤ) : ℝ)| ^ 2 = 1 := by rw [sq_abs]; exact this
        nlinarith [abs_nonneg ((x.2.1 i j : ℤ) : ℝ)]
      simp only [one_mul, h2] at h; linarith
    · have := sq_pm_one _ (hn2 i j)
      have h2 : |((x.2.2 i j : ℤ) : ℝ)| = 1 := by
        have : |((x.2.2 i j : ℤ) : ℝ)| ^ 2 = 1 := by rw [sq_abs]; exact this
        nlinarith [abs_nonneg ((x.2.2 i j : ℤ) : ℝ)]
      simp only [h2] at h; linarith

end U12A8
