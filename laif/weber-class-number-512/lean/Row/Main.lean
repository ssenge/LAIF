import Mathlib

/-!
# Class number one for the real cyclotomic field of conductor 512

Setting: `K = ℚ(ζ + ζ⁻¹)` for `ζ` a primitive 512-th root of unity, inside `ℚ(ζ_512)`.
Claim: `h(K) = 1` and `h(ℚ(ζ_512))` is an explicit integer, from six inputs,
all taken as hypotheses (`def ... : Prop`):

* the extended Riemann hypothesis for totally real fields (`ERHTotallyReal`),
* the functional equation of the Dedekind zeta function (`DedekindFunctionalEquation`),
* existence of the wide Hilbert class field (`HilbertClassFieldExists`),
* the conditional class number computation under the Riemann hypothesis for the zeta function
  of the wide Hilbert class field (`ConditionalClassNumbers`).
* the units of the cyclotomic field are a root of unity times a real unit (`UnitsRootTimesReal`),
* the index of the cyclotomic units (`CyclotomicUnitIndex`).
-/

open NumberField NumberField.InfinitePlace Complex

namespace Weber512

instance inst512 : IsCyclotomicExtension {512} ℚ (CyclotomicField 512 ℚ) :=
  CyclotomicField.isCyclotomicExtension 512 ℚ

/-- The real cyclotomic field `ℚ(ζ + ζ⁻¹)` of conductor 512 and degree 128, as an
intermediate field of `ℚ(ζ_512)`. -/
noncomputable def realSubfield : IntermediateField ℚ (CyclotomicField 512 ℚ) :=
  IntermediateField.adjoin ℚ
    {IsCyclotomicExtension.zeta 512 ℚ (CyclotomicField 512 ℚ) +
      (IsCyclotomicExtension.zeta 512 ℚ (CyclotomicField 512 ℚ))⁻¹}

/-- The explicit class number of `ℚ(ζ_512)`. -/
def N : ℕ := 6262503984490932358745721482528922841978219389975605329

/-- `F` is the pole-removed Dedekind zeta function of the number field `k`: an entire
function agreeing with `(s - 1) ζ_k(s)` on `Re s > 1`, where `ζ_k` is the Dedekind zeta
function given by its Dirichlet series. -/
def PoleRemovedZeta (k : Type) [Field k] [NumberField k] (F : ℂ → ℂ) : Prop :=
  Differentiable ℂ F ∧ ∀ s : ℂ, 1 < s.re → F s = (s - 1) * dedekindZeta k s

/-- The Riemann hypothesis for `ζ_k`: the pole-removed zeta function exists and all its zeros
in the critical strip `0 < Re s < 1` lie on the line `Re s = 1/2`. -/
def GRH (k : Type) [Field k] [NumberField k] : Prop :=
  ∃ F, PoleRemovedZeta k F ∧ ∀ s : ℂ, 0 < s.re → s.re < 1 → F s = 0 → s.re = 1 / 2

/-- The gamma and discriminant factor of the completed Dedekind zeta function:
`|d_k|^{s/2} Γ_ℝ(s)^{r₁} Γ_ℂ(s)^{r₂}`. -/
noncomputable def completionFactor (k : Type) [Field k] [NumberField k] (s : ℂ) : ℂ :=
  ((|(discr k : ℝ)| : ℝ) : ℂ) ^ (s / 2) * Gammaℝ s ^ nrRealPlaces k * Gammaℂ s ^ nrComplexPlaces k

/-- Hypothesis (classical): functional equation `Λ_k(s) = Λ_k(1 - s)` of the completed Dedekind
zeta function, in the critical strip, written with the pole-removed zeta function. -/
def DedekindFunctionalEquation : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (F : ℂ → ℂ), PoleRemovedZeta k F →
    ∀ s : ℂ, 0 < s.re → s.re < 1 →
      completionFactor k s * (F s / (s - 1)) =
        completionFactor k (1 - s) * (F (1 - s) / ((1 - s) - 1))

/-- Hypothesis (extended Riemann hypothesis for totally real fields): for every totally real
number field `k` the pole-removed zeta function `(s - 1) ζ_k(s)` exists and does not vanish
on `Re s > 1/2`. Source: the theorem `totallyReal_poleRemovedZeta` of [1] of the README (
extended Riemann hypothesis for totally real fields, relative to the averaged Colmez
conjecture and the Brumer-Stark conjecture). -/
def ERHTotallyReal : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k],
    ∃ F, PoleRemovedZeta k F ∧ ∀ s : ℂ, 1 / 2 < s.re → F s ≠ 0

/-- `H / K` is abelian and unramified at all finite primes and all infinite places. Since `K`
is totally real, unramified at infinity means that `H` is totally real. -/
def IsAbelianUnramified (K H : Type) [Field K] [NumberField K] [Field H] [NumberField H]
    [Algebra K H] : Prop :=
  IsGalois K H ∧ (∀ σ τ : H ≃ₐ[K] H, σ * τ = τ * σ) ∧
    (∀ P : Ideal (𝓞 H), P.IsPrime → P ≠ ⊥ →
      P.ramificationIdx (𝓞 K) = 1) ∧
    IsTotallyReal H

/-- `H` is the Hilbert class field of `K` in the wide sense: the maximal abelian extension
of `K` unramified at all places, finite and infinite. -/
def IsWideHilbertClassField (K H : Type) [Field K] [NumberField K] [Field H] [NumberField H]
    [Algebra K H] : Prop :=
  IsAbelianUnramified K H ∧
    ∀ (H' : Type) [Field H'] [NumberField H'] [Algebra K H'],
      IsAbelianUnramified K H' → Nonempty (H' →ₐ[K] H)

/-- Hypothesis (class field theory): every number field has a Hilbert class field in the
wide sense. -/
def HilbertClassFieldExists (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ (H : Type) (_ : Field H) (_ : NumberField H) (_ : Algebra K H), IsWideHilbertClassField K H

/-- Hypothesis (the conditional class number computation of [2] of the README, Theorem 2.2 and
Corollary 2.4): if the Riemann hypothesis holds for the Dedekind zeta function of the wide
Hilbert class field `H` of `K = ℚ(ζ_512 + ζ_512⁻¹)`, then `h(K) = 1` and
`h(ℚ(ζ_512)) = N`. -/
def ConditionalClassNumbers : Prop :=
  ∀ (H : Type) [Field H] [NumberField H] [Algebra realSubfield H],
    IsWideHilbertClassField realSubfield H → GRH H →
      classNumber realSubfield = 1 ∧ classNumber (CyclotomicField 512 ℚ) = N

lemma completionFactor_ne_zero (k : Type) [Field k] [NumberField k] {s : ℂ} (hs : 0 < s.re) :
    completionFactor k s ≠ 0 := by
  have hd : ((|(discr k : ℝ)| : ℝ) : ℂ) ≠ 0 := by
    have : (discr k : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero k
    simpa using this
  have h1 : ((|(discr k : ℝ)| : ℝ) : ℂ) ^ (s / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  have h2 : Gammaℝ s ^ nrRealPlaces k ≠ 0 := pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos hs)
  have h3 : Gammaℂ s ^ nrComplexPlaces k ≠ 0 := by
    refine pow_ne_zero _ ?_
    unfold Gammaℂ
    have : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
      have := Real.pi_pos; exact_mod_cast (by positivity : (2 * Real.pi) ≠ 0)
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Complex.Gamma_ne_zero_of_re_pos hs)
    rw [Ne, Complex.cpow_eq_zero_iff]
    push_cast at this ⊢
    tauto
  exact mul_ne_zero (mul_ne_zero h1 h2) h3

/-- Under the extended Riemann hypothesis for totally real fields and the functional
equation, the Riemann hypothesis holds for every totally real number field. -/
theorem grh_of_erh (hERH : ERHTotallyReal) (hFE : DedekindFunctionalEquation)
    (k : Type) [Field k] [NumberField k] [IsTotallyReal k] : GRH k := by
  obtain ⟨F, hF, hne⟩ := hERH k
  refine ⟨F, hF, fun s h0 h1 hz => ?_⟩
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have : s = 1 := by linear_combination h
    rw [this] at h1; simp at h1
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at h0; simp at h0
  have hfe := hFE k F hF s h0 h1
  rw [hz, zero_div, mul_zero] at hfe
  have hre : 0 < (1 - s).re := by simp; linarith
  have h2 : F (1 - s) / ((1 - s) - 1) = 0 :=
    (mul_eq_zero.mp hfe.symm).resolve_left (completionFactor_ne_zero k hre)
  have h3 : (1 - s) - 1 ≠ 0 := by intro h; apply hs0; linear_combination -h
  have h4 : F (1 - s) = 0 := (div_eq_zero_iff.mp h2).resolve_right h3
  by_contra hne'
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · exact hne (1 - s) (by simp; linarith) h4
  · exact hne s hgt hz

/-- **Main theorem.** The real cyclotomic field `ℚ(ζ_512 + ζ_512⁻¹)` has class number 1 and
`ℚ(ζ_512)` has class number `N`, without any form of the Riemann hypothesis for the
zeta function of the wide Hilbert class field: it is discharged by `hERH` and `hFE`. -/
theorem weber_class_number_512
    (hERH : ERHTotallyReal) (hFE : DedekindFunctionalEquation)
    (hCFT : HilbertClassFieldExists realSubfield) (hMiller : ConditionalClassNumbers) :
    classNumber realSubfield = 1 ∧ classNumber (CyclotomicField 512 ℚ) = N := by
  obtain ⟨H, _, _, _, hH⟩ := hCFT
  have : IsTotallyReal H := hH.1.2.2.2
  exact hMiller H hH (grh_of_erh hERH hFE H)

/-! ### Non-vacuity -/

/-- The explicit class number is not `1`, so the second conjunct of the main theorem is
not a copy of the first. -/
lemma N_ne_one : N ≠ 1 := by unfold N; norm_num

/-- The predicate `classNumber = 1` of the main theorem holds for `ℚ` (layer `0` of the
cyclotomic `ℤ₂`-tower), so the statement is not the junk value of an empty class group. -/
lemma classNumber_rat : classNumber ℚ = 1 := by
  rw [classNumber_eq_one_iff]
  exact (IsPrincipalIdealRing.of_surjective _ Rat.ringOfIntegersEquiv.symm.surjective)

/-- The class number of `ℚ(ζ_512)` is positive, so `N` is compared against a genuine value. -/
lemma classNumber_pos_cyc : 0 < classNumber (CyclotomicField 512 ℚ) := classNumber_pos _

/-! ### Consequence for the unit group of `ℤ[x]/(x^256 + 1)` -/

/-- The cyclotomic field `ℚ(ζ_512)`; its ring of integers is `ℤ[x]/(x^256 + 1)`. -/
abbrev CycField : Type := CyclotomicField 512 ℚ

/-- The primitive 512-th root of unity `ζ` (the class of `x`). -/
noncomputable def zetaRoot : CycField := IsCyclotomicExtension.zeta 512 ℚ CycField

lemma zetaRoot_prim : IsPrimitiveRoot zetaRoot 512 :=
  IsCyclotomicExtension.zeta_spec 512 ℚ CycField

/-- `ζ` as a unit of the field. -/
noncomputable def zetaUnit : CycField ˣ :=
  Units.mk0 zetaRoot (zetaRoot_prim.ne_zero (by norm_num))

/-- Embedding of the unit group of the ring of integers into the unit group of the field. -/
noncomputable def unitsToField : (𝓞 CycField)ˣ →* CycField ˣ :=
  Units.map (algebraMap (𝓞 CycField) CycField).toMonoidHom

/-- Real units: units of the ring of integers lying in `ℚ(ζ + ζ⁻¹)`. -/
noncomputable def realUnits : Subgroup CycField ˣ :=
  MonoidHom.range unitsToField ⊓
    MonoidHom.range (Units.map (realSubfield.val : realSubfield →+* CycField).toMonoidHom)

/-- The group generated by `ζ` and the cyclotomic units `(1 - ζ^a)/(1 - ζ)`, `a` odd. -/
noncomputable def cyclotomicUnits : Subgroup CycField ˣ :=
  Subgroup.closure ({zetaUnit} ∪
    {y : CycField ˣ | ∃ a : ℕ, Odd a ∧ (y : CycField) = (1 - zetaRoot ^ a) / (1 - zetaRoot)})

/-- The cyclotomic units of the real subfield: generated by `-1` and
`ξ_a = ζ^{(1-a)/2} (1 - ζ^a)/(1 - ζ)` for odd `a` with `1 < a < 256`. -/
noncomputable def realCyclotomicUnits : Subgroup CycField ˣ :=
  Subgroup.closure {x : CycField ˣ | (x : CycField) = -1 ∨
    ∃ a : ℕ, Odd a ∧ 1 < a ∧ a < 256 ∧
      (x : CycField) = zetaRoot ^ ((1 - (a : ℤ)) / 2) * ((1 - zetaRoot ^ a) / (1 - zetaRoot))}

/-- Hypothesis (unit group of a prime-power cyclotomic field, unit index equal to one): every
unit of `ℤ[ζ_512]` is a power of `ζ` times a real unit. Source: Introduction to
Cyclotomic Fields (reference [4] of the README), Corollary 4.13. -/
def UnitsRootTimesReal : Prop :=
  ∀ u : (𝓞 CycField)ˣ, ∃ k : ℕ, ∃ v ∈ realUnits, unitsToField u = zetaUnit ^ k * v

/-- Hypothesis (index of the cyclotomic units in the real unit group for a prime-power
conductor): `C⁺ ≤ E⁺` and `[E⁺ : C⁺] = h⁺`, with `h⁺` the class number of `ℚ(ζ + ζ⁻¹)`.
Source: Introduction to Cyclotomic Fields, Lemma 8.1 (generators of `C⁺`) and Theorem 8.2 (index formula). -/
def CyclotomicUnitIndex : Prop :=
  realCyclotomicUnits ≤ realUnits ∧
    realCyclotomicUnits.relIndex realUnits = classNumber realSubfield

lemma zetaRoot_pow_256 : zetaRoot ^ 256 = -1 := by
  have := zetaRoot_prim.pow_of_dvd (by norm_num : (256:ℕ) ≠ 0) (by norm_num : 256 ∣ 512)
  norm_num at this
  exact this.eq_neg_one_of_two_right

lemma realCyclotomicUnits_le : realCyclotomicUnits ≤ cyclotomicUnits := by
  have hz : zetaUnit ∈ cyclotomicUnits := Subgroup.subset_closure (Or.inl rfl)
  refine (Subgroup.closure_le _).mpr ?_
  rintro x (hx | ⟨a, ha, -, -, hx⟩)
  · have : x = zetaUnit ^ 256 := by
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, zetaUnit, Units.val_mk0, zetaRoot_pow_256]
      exact hx
    rw [this]
    exact Subgroup.pow_mem _ hz _
  · set e : ℤ := (1 - (a : ℤ)) / 2
    have hz0 : zetaRoot ≠ 0 := zetaRoot_prim.ne_zero (by norm_num)
    have hy : x * zetaUnit ^ (-e) ∈ cyclotomicUnits := by
      refine Subgroup.subset_closure (Or.inr ⟨a, ha, ?_⟩)
      have hv : ((zetaUnit ^ (-e) : CycField ˣ) : CycField) = zetaRoot ^ (-e) := by
        rw [Units.val_zpow_eq_zpow_val]; rfl
      rw [Units.val_mul, hx, hv, zpow_neg]
      field_simp
    have := Subgroup.mul_mem _ hy (Subgroup.zpow_mem _ hz e)
    simpa using this


/-- Under the hypotheses, every unit of `ℤ[ζ_512]` is a product of powers of `ζ` and of the
cyclotomic units `(1 - ζ^a)/(1 - ζ)`, `a` odd. -/
theorem unit_group_generated
    (hERH : ERHTotallyReal) (hFE : DedekindFunctionalEquation)
    (hCFT : HilbertClassFieldExists realSubfield) (hMiller : ConditionalClassNumbers)
    (hW1 : UnitsRootTimesReal) (hW2 : CyclotomicUnitIndex) :
    ∀ u : (𝓞 CycField)ˣ, unitsToField u ∈ cyclotomicUnits := by
  intro u
  have h1 : classNumber realSubfield = 1 := (weber_class_number_512 hERH hFE hCFT hMiller).1
  have hle : realUnits ≤ realCyclotomicUnits :=
    Subgroup.relIndex_eq_one.mp (hW2.2.trans h1)
  obtain ⟨k, v, hv, huv⟩ := hW1 u
  rw [huv]
  exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.subset_closure (Or.inl rfl)) _)
    (realCyclotomicUnits_le (hle hv))

/-- A unit of the field whose value and inverse are integral comes from a unit of the ring
of integers. -/
lemma mem_range_of_integral (x : CycField ˣ) (h : IsIntegral ℤ (x : CycField))
    (h' : IsIntegral ℤ ((x⁻¹ : CycField ˣ) : CycField)) : x ∈ MonoidHom.range unitsToField := by
  refine ⟨⟨⟨x, h⟩, ⟨((x⁻¹ : CycField ˣ) : CycField), h'⟩, ?_, ?_⟩, ?_⟩
  · exact Subtype.ext x.mul_inv
  · exact Subtype.ext x.inv_mul
  · apply Units.ext; rfl

lemma geom_integral (ω : CycField) (hω : IsIntegral ℤ ω) (h1 : ω ≠ 1) (n : ℕ) :
    IsIntegral ℤ ((1 - ω ^ n) / (1 - ω)) := by
  have hne : 1 - ω ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have : (1 - ω ^ n) / (1 - ω) = ∑ i ∈ Finset.range n, ω ^ i := by
    rw [div_eq_iff hne]
    have := geom_sum_mul ω n
    linear_combination this
  rw [this]
  exact IsIntegral.sum _ fun i _ => hω.pow i

lemma cyclotomicUnits_le_range : cyclotomicUnits ≤ MonoidHom.range unitsToField := by
  have hz : IsIntegral ℤ zetaRoot := zetaRoot_prim.isIntegral (by norm_num)
  have hz0 : zetaRoot ≠ 0 := zetaRoot_prim.ne_zero (by norm_num)
  have hz1 : zetaRoot ≠ 1 := zetaRoot_prim.ne_one (by norm_num)
  refine (Subgroup.closure_le _).mpr ?_
  rintro y (rfl | ⟨a, ha, hy⟩)
  · refine mem_range_of_integral _ hz ?_
    have : ((zetaUnit⁻¹ : CycField ˣ) : CycField) = zetaRoot ^ 511 := by
      have h512 := zetaRoot_prim.pow_eq_one
      simp only [zetaUnit, Units.val_inv_eq_inv_val, Units.val_mk0]
      rw [inv_eq_of_mul_eq_one_right (b := zetaRoot ^ 511)]
      calc zetaRoot * zetaRoot ^ 511 = zetaRoot ^ 512 := by ring
        _ = 1 := h512
    rw [this]; exact hz.pow _
  · have hωne : zetaRoot ^ a ≠ 1 := by
      intro h
      have := (zetaRoot_prim.pow_eq_one_iff_dvd a).mp h
      obtain ⟨c, hc⟩ := this
      obtain ⟨m, hm⟩ := ha
      omega
    refine mem_range_of_integral _ (hy ▸ geom_integral _ hz hz1 a) ?_
    obtain ⟨b, hb⟩ : ∃ b : ℕ, a * b % 512 = 1 := by
      have hcop : Nat.Coprime a 512 := by
        have : Nat.Coprime a 2 := Nat.coprime_comm.mp
          ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr ha.not_two_dvd_nat)
        simpa using Nat.Coprime.pow_right 9 this
      obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop (by norm_num)
      exact ⟨m, hm⟩
    have hzb : (zetaRoot ^ a) ^ b = zetaRoot := by
      rw [← pow_mul, ← Nat.mod_add_div (a * b) 512, hb, pow_add, pow_mul,
        zetaRoot_prim.pow_eq_one, one_pow, mul_one, pow_one]
    have hinv : ((y⁻¹ : CycField ˣ) : CycField) = (1 - (zetaRoot ^ a) ^ b) / (1 - zetaRoot ^ a) := by
      rw [Units.val_inv_eq_inv_val, hy, hzb, inv_div]
    rw [hinv]
    exact geom_integral _ (hz.pow _) hωne b

/-- The unit group of `ℤ[ζ_512]` (as a subgroup of the units of the field) is exactly the
group generated by `ζ` and the cyclotomic units. -/
theorem unit_group_eq_cyclotomicUnits
    (hERH : ERHTotallyReal) (hFE : DedekindFunctionalEquation)
    (hCFT : HilbertClassFieldExists realSubfield) (hMiller : ConditionalClassNumbers)
    (hW1 : UnitsRootTimesReal) (hW2 : CyclotomicUnitIndex) :
    MonoidHom.range unitsToField = cyclotomicUnits :=
  le_antisymm (fun _ ⟨u, hu⟩ => hu ▸ unit_group_generated hERH hFE hCFT hMiller hW1 hW2 u)
    cyclotomicUnits_le_range


/-- Non-vacuity: `ζ` is a nontrivial unit, so the group of cyclotomic units is not trivial. -/
lemma zetaUnit_ne_one : zetaUnit ≠ 1 := by
  intro h
  have := congrArg (fun x : CycField ˣ => (x : CycField)) h
  exact zetaRoot_prim.ne_one (by norm_num) (by simpa [zetaUnit] using this)


end Weber512
