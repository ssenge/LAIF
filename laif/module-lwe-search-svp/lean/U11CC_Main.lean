import Mathlib
import U11K_Main
import MlweC
/-!
# Corollary 6 for every cyclotomic conductor: the transfer from spherical to box noise

For a conductor `c ≥ 3` and `N = φ(c)` the slots are the residues `g` modulo `c` with `g` coprime
to `c` and `2 g < c`; there are `N/2` of them and each carries two real coordinates.  A solver
that succeeds with probability at least `0.9 δ` on `m'` samples with spherical noise of rate `α`
succeeds with probability at least `0.89 δ` on `m'` samples whose slot rates `a_g` lie in
`[α, α (1 + ρ)^{1/2}]`, `ρ = δ / (50 (m' N)^{1/2})`, `m' = m + m''`.

Corollary 6 at the level of the solver world is `U11C6.cor6_number_field`; the transfer of
success probabilities from `U11K.cor4_divergence` to the box rates for all `c ≥ 3` is new here:

* `slotSet_card`: the slot set has `φ(c)/2` elements;
* `integral_le_add_sd`: for probability measures and a measurable success function with values in
  `[0, 1]` the success probabilities differ by at most the statistical distance;
* `corollary6`: from the divergence step for `N` real coordinates and `m'` samples and Pinsker's
  inequality, the success probability drops by at most `δ / 100`, with `m' ≤ 200000 m_1`,
  `ρ ≤ 1/50` and the rescaling of `α q` by the spherical factor.

Named hypotheses (arguments): the closed form of the divergence of centred Gaussians
(`U11K.GaussianKLFormula`) and Pinsker's inequality (`U11K.PinskerIneq`).  The one-round step
and the output predicate of Theorem 5 are those of `U11C6_Cor6`.  Cost model: no primitive costs.
-/
noncomputable section

open Real MeasureTheory ProbabilityTheory U11K

namespace U11CC

/-! ### Slots of the conductor `c` -/

/-- The slot indices: residues `g` modulo `c`, coprime to `c`, with `2 g < c`. -/
def slotSet (c : ℕ) : Finset ℕ :=
  (Finset.range c).filter fun g => Nat.Coprime g c ∧ 2 * g < c

theorem copr_sub {c g : ℕ} (hg : g ≤ c) (h : Nat.Coprime g c) : Nat.Coprime (c - g) c := by
  have h1 : Nat.Coprime (c - g) g := (Nat.coprime_sub_self_left hg).2 h.symm
  have e : c = (c - g) + g := by omega
  rw [e]; simpa [Nat.coprime_add_self_right, Nat.coprime_self_add_right] using h1

theorem pos_of_copr {c g : ℕ} (hc : 3 ≤ c) (h : Nat.Coprime g c) : 0 < g := by
  rcases Nat.eq_zero_or_pos g with h0 | h0
  · subst h0
    have : c = 1 := by simpa using h
    omega
  · exact h0

/-- The slots come in conjugate pairs `g, c - g`, so there are `φ(c)/2` of them for `c ≥ 3`. -/
theorem slotSet_card {c : ℕ} (hc : 3 ≤ c) : 2 * (slotSet c).card = Nat.totient c := by
  set A := (Finset.range c).filter fun g => Nat.Coprime g c with hA
  have hφ : A.card = Nat.totient c := by
    rw [Nat.totient, hA]
    congr 1
    exact Finset.filter_congr fun g _ => Nat.coprime_comm
  set S := A.filter fun g => 2 * g < c with hS
  set T := A.filter fun g => ¬ 2 * g < c with hT
  have hST : S.card + T.card = A.card := Finset.card_filter_add_card_filter_not _
  have hSeq : slotSet c = S := by
    ext g; simp [slotSet, hS, hA, and_assoc]
  have hbij : S.card = T.card := by
    refine Finset.card_bij (fun g _ => c - g) ?_ ?_ ?_
    · intro g hg
      simp only [hS, hA, Finset.mem_filter, Finset.mem_range] at hg
      obtain ⟨⟨hgc, hcop⟩, h2⟩ := hg
      have hg0 := pos_of_copr hc hcop
      simp only [hT, hA, Finset.mem_filter, Finset.mem_range]
      exact ⟨⟨by omega, copr_sub hgc.le hcop⟩, by omega⟩
    · intro g hg g' hg' h
      simp only [hS, hA, Finset.mem_filter, Finset.mem_range] at hg hg'
      omega
    · intro t ht
      simp only [hT, hA, Finset.mem_filter, Finset.mem_range] at ht
      obtain ⟨⟨htc, hcop⟩, h2⟩ := ht
      have ht0 := pos_of_copr hc hcop
      have h2' : 2 * t ≠ c := by
        intro h
        have hd : t ∣ c := ⟨2, by omega⟩
        have := Nat.Coprime.eq_one_of_dvd hcop hd
        omega
      refine ⟨c - t, ?_, by omega⟩
      simp only [hS, hA, Finset.mem_filter, Finset.mem_range]
      exact ⟨⟨by omega, copr_sub htc.le hcop⟩, by omega⟩
  rw [hSeq]; omega

/-! ### Success probabilities and statistical distance -/

variable {Ω : Type} [MeasurableSpace Ω]

/-- A success function with values in `[0,1]` has expectation under `μ` at most its expectation
under `ν` plus the statistical distance. -/
theorem integral_le_add_sd (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν + sd μ ν := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  have hint : ∀ ξ : Measure Ω, IsProbabilityMeasure ξ → Integrable f ξ := fun ξ _ =>
    Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact h1 x)
  have hsm := hs.measurableSet
  have hsc := hsm.compl
  have hμ := integral_add_compl hsm (hint μ inferInstance)
  have hν := integral_add_compl hsm (hint ν inferInstance)
  -- on s
  have hA : ∫ x in s, f x ∂μ ≤ ∫ x in s, f x ∂ν :=
    integral_mono_measure hs.le_on (Filter.Eventually.of_forall h0)
      (hint ν inferInstance).integrableOn
  -- on the complement, through 1 - f
  have hg0 : ∀ x, 0 ≤ 1 - f x := fun x => sub_nonneg.2 (h1 x)
  have hgi : ∀ ξ : Measure Ω, IsProbabilityMeasure ξ → Integrable (fun x => 1 - f x) ξ :=
    fun ξ hξ => (integrable_const (1 : ℝ)).sub (hint ξ hξ)
  have hB : ∫ x in sᶜ, (1 - f x) ∂ν ≤ ∫ x in sᶜ, (1 - f x) ∂μ :=
    integral_mono_measure hs.ge_on_compl (Filter.Eventually.of_forall hg0)
      (hgi μ inferInstance).integrableOn
  have hsub : ∀ ξ : Measure Ω, IsProbabilityMeasure ξ →
      ∫ x in sᶜ, (1 - f x) ∂ξ = ξ.real sᶜ - ∫ x in sᶜ, f x ∂ξ := by
    intro ξ hξ
    rw [integral_sub (integrable_const (1 : ℝ)).integrableOn (hint ξ hξ).integrableOn]
    simp [Measure.real]
  have hμ' := hsub μ inferInstance
  have hν' := hsub ν inferInstance
  have htv : sd μ ν = μ.real sᶜ - ν.real sᶜ := by
    have := hs.tvDist_eq
    have a1 := probReal_compl_eq_one_sub (μ := μ) hsm
    have a2 := probReal_compl_eq_one_sub (μ := ν) hsm
    unfold sd
    rw [this, a1, a2]; ring
  rw [htv]
  linarith

/-- Symmetric form: the difference of the success probabilities is at most the statistical
distance. -/
theorem integral_sub_le_sd (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ sd μ ν := by
  have a := integral_le_add_sd μ ν hf h0 h1
  have b := integral_le_add_sd ν μ hf h0 h1
  have : sd ν μ = sd μ ν := by unfold sd; rw [tvDist_comm]
  rw [this] at b
  rw [abs_le]; constructor <;> linarith

/-! ### The transfer -/

/-- **Corollary 6 (transfer step), every conductor `c ≥ 3`.**  Let `N = φ(c)`, let the slots be
the elements of `slotSet c`, each with two real coordinates, let `m' = m + m''` with
`m'' = ⌈32 e^{2π} ln(10/δ)⌉`, `δ ∈ (0,1]`, and let the slot rates `a_g` of the box noise lie in
`[α, α (1 + ρ)^{1/2}]`, `ρ = δ/(50 (m'N)^{1/2})`.  Then

* the divergence of the box noise law of `m'` samples from the spherical law of rate `α` is at most
  `m'N x²/2`, `x = 1 - 1/(1+ρ)`, and the statistical distance is at most `ρ (m'N)^{1/2}/2 = δ/100`;
* `ρ ≤ 1/50` and `m' ≤ 200000 m_1` with `m_1 = m + ln(2/δ)`;
* every measurable success function with values in `[0,1]` whose expectation under the spherical
  law is at least `0.9 δ` has expectation at least `0.89 δ` under the box law;
* the rate `α' = α / ((m_1 N)^{1/4} δ^{-1/2})` of Theorem 5 satisfies `C n^{1/2} κ ≤ α' q` as soon as
  `C n^{1/2} κ (m_1 N)^{1/4} δ^{-1/2} ≤ α q`.

The closed form of the divergence of centred Gaussians and Pinsker's inequality are the
hypotheses `hG` and `hP`. -/
theorem corollary6 {c m : ℕ} (hc : 3 ≤ c) (hm : 1 ≤ m) {δ α : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hα : 0 < α) (a : slotSet c → ℝ)
    (ha : ∀ g, α ≤ a g ∧
      a g ≤ α * √(1 + rho (((m + MlweC.mpp δ : ℕ) : ℝ) * (Nat.totient c : ℝ)) δ))
    (hP : PinskerIneq (noise (repeatRates (m + MlweC.mpp δ) (fun i : slotSet c × Fin 2 => a i.1)))
      (noise (fun _ : Fin (m + MlweC.mpp δ) × (slotSet c × Fin 2) => α)))
    (hG : GaussianKLFormula
      (repeatRates (m + MlweC.mpp δ) (fun i : slotSet c × Fin 2 => a i.1)) (fun _ => α)) :
    let m' := m + MlweC.mpp δ
    let Y : ℝ := (m' : ℝ) * (Nat.totient c : ℝ)
    Bounds Y δ (noise (repeatRates m' (fun i : slotSet c × Fin 2 => a i.1)))
      (noise (fun _ : Fin m' × (slotSet c × Fin 2) => α)) ∧
    (rho Y δ ≤ 1 / 50 ∧ (m' : ℝ) ≤ 200000 * (m + log (2 / δ))) ∧
    (∀ f : (Fin m' × (slotSet c × Fin 2) → ℝ) → ℝ, Measurable f → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
      0.9 * δ ≤ ∫ x, f x ∂(noise (fun _ : Fin m' × (slotSet c × Fin 2) => α)) →
      0.89 * δ ≤ ∫ x, f x ∂(noise (repeatRates m' (fun i : slotSet c × Fin 2 => a i.1)))) ∧
    (∀ (P : MlweC.Par) (X : ℝ), MlweC.Basic P → 1 ≤ P.N →
      X * MlweC.sph P ≤ P.α * P.q → X ≤ (MlweC.sphPar P).α * (MlweC.sphPar P).q) := by
  intro m' Y
  have hφ : Fintype.card (slotSet c × Fin 2) = Nat.totient c := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    have := slotSet_card hc
    omega
  have hm' : 1 ≤ m' := by omega
  have hN : 1 ≤ Nat.totient c := Nat.totient_pos.2 (by omega)
  have hB := cor4_divergence (ι := slotSet c × Fin 2) (m' := m') hm' hN hφ hδ hδ' hα
    (fun i => a i.1) (fun i => ha i.1) hP hG
  have hY : 1 ≤ Y :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm') (by exact_mod_cast hN)
  refine ⟨hB, ⟨(rho_range hY hδ hδ').2, MlweC.mprime_le hm hδ hδ'⟩, ?_, ?_⟩
  · intro f hf h0 h1 hs
    have h := integral_sub_le_sd (μ := noise (repeatRates m' (fun i : slotSet c × Fin 2 => a i.1)))
      (ν := noise (fun _ : Fin m' × (slotSet c × Fin 2) => α)) (f := f) hf h0 h1
    have hsd := hB.2.2.2.2
    have := (abs_le.1 (h.trans hsd)).1
    linarith
  · intro P X hb hN1 hX
    have hs := MlweC.sph_pos hb hN1
    rw [MlweC.sphPar_alpha_q]
    rw [le_div_iff₀ hs]
    exact hX

/-! ### Non-vacuity -/

/-- The conductor `c = 4` has `N = 2` and the single slot `g = 1`. -/
theorem slotSet_four : slotSet 4 = {1} := by decide

theorem totient_four : Nat.totient 4 = 2 := by decide

/-- For equal rates the closed form of the divergence and Pinsker's inequality hold: the two laws
coincide. -/
theorem gauss_self {ι : Type} [Fintype ι] (s : ι → ℝ) (hs : ∀ i, 0 < s i) :
    GaussianKLFormula s s := by
  haveI : ∀ i, IsProbabilityMeasure (normal (s i)) := fun i => by unfold normal; infer_instance
  constructor
  · intro i hi _
    have : s i ^ 2 / s i ^ 2 = 1 := div_self (by positivity)
    simp [coordKL, this, InformationTheory.klDiv_self]
  · simp [InformationTheory.klDiv_self]

theorem pinsker_self {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) : PinskerIneq μ μ := by
  intro _ _ _
  simp [sd]

theorem rate_ok : (1 : ℝ) ≤ 1 * √(1 + rho (((1 + MlweC.mpp 1 : ℕ) : ℝ) * (Nat.totient 4 : ℝ)) 1) := by
  have h : 0 ≤ rho (((1 + MlweC.mpp 1 : ℕ) : ℝ) * (Nat.totient 4 : ℝ)) 1 := by
    unfold rho; positivity
  rw [one_mul]
  exact Real.one_le_sqrt.mpr (by linarith)

/-- **Concrete instance** (`c = 4`, `N = 2`, `m = 1`, `δ = 1`, `α = 1`): all hypotheses of
`corollary6` hold together (box rates equal to the spherical rate), so its conclusion holds, and it
is a statement about `m' = 1 + m''` samples of two real coordinates. -/
theorem corollary6_instance :
    let m' := 1 + MlweC.mpp 1
    let Y : ℝ := (m' : ℝ) * (Nat.totient 4 : ℝ)
    Fintype.card (slotSet 4) = 1 ∧ Nat.totient 4 = 2 ∧
    Bounds Y 1 (noise (repeatRates m' (fun i : slotSet 4 × Fin 2 => (1 : ℝ))))
      (noise (fun _ : Fin m' × (slotSet 4 × Fin 2) => (1 : ℝ))) ∧
    (rho Y 1 ≤ 1 / 50 ∧ (m' : ℝ) ≤ 200000 * (1 + log (2 / 1))) := by
  intro m' Y
  have h := corollary6 (c := 4) (m := 1) (by norm_num) le_rfl (δ := 1) (α := 1) one_pos le_rfl
    one_pos (fun _ => 1)
    (fun _ => ⟨le_rfl, rate_ok⟩)
    (pinsker_self _) (gauss_self _ (fun _ => one_pos))
  obtain ⟨h1, h2, -, -⟩ := h
  refine ⟨by simp [slotSet_four], totient_four, h1, h2.1, ?_⟩
  have := h2.2
  push_cast at this ⊢
  linarith

/-- Dropping the bound on the slot rates: for the variance ratios `1/2` and `2`, which lie outside
`[1/(1+ρ), 1+ρ]` at `δ = 1`, `m' N = 4`, the per-coordinate divergence exceeds the bound
`x²/2` of the transfer. -/
theorem corollary6_fails_outside_rates :
    (1 : ℝ) / 2 < 1 / (1 + rho 4 1) ∧
    gap (rho 4 1) ^ 2 / 2 < coordKL (1 / 2) ∧
    1 + rho 4 1 < 2 ∧ gap (rho 4 1) ^ 2 / 2 < coordKL 2 :=
  cor4_divergence_fails

/-- The smallness `ρ ≤ 1/50` is automatic for `δ ≤ 1` and `m' N ≥ 1`, and fails for `δ > 1`:
with `m' N = 1` and `δ = 2`, `ρ = 1/25 > 1/50`, outside the range of the divergence estimate. -/
theorem rho_exceeds : rho 1 2 = 1 / 25 ∧ (1 : ℝ) / 50 < rho 1 2 := by
  have : rho 1 2 = 1 / 25 := by norm_num [rho]
  exact ⟨this, by rw [this]; norm_num⟩

/-- Without the hypothesis `α q ≥ C n^{1/2} κ (m_1 N)^{1/4} δ^{-1/2}` the rescaled condition is not
available: if `α q < X · sph` then `X > α q / sph`. -/
theorem rescale_fails {X y s : ℝ} (hs : 0 < s) (h : y < X * s) : ¬ X ≤ y / s := by
  intro h'
  rw [le_div_iff₀ hs] at h'
  linarith

end U11CC
