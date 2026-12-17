import U02CM_Run

/-!
Lean: cost model with named primitive costs.

* Controlled walk iterates with precision amplification [3, Theorems 6 and 7].
* Radix tree updates, checks, samples, setup and extraction [1, Section 5].
* Preimage search iterations with verification [6, Lemma 2].
* Binomial tails for tests and amplified searches [7, Theorems 4.4 and 4.5].
* Zero query independence and the disjoint collision bound [4, Theorem 12].

Time counts queries, elementary gates and QRAM operations. The two budgets
in round j are both 2^j. The promise eliminates the preimage searches.
-/

noncomputable section
namespace U02CM
open Finset Real MeasureTheory U02T1

variable {N M K C d : ℕ} {f : Fin N → Fin M} {a : Prices}
variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass Ξ] [Finite Ω] [Finite Ξ]
  (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Independent attempts in a round stop if either budget suffices. -/
def stopProb (A : Ω → ℝ) (B : Ξ → ℝ) (j : ℕ) : ℝ :=
  1 - (1 - μ.real {ω | A ω ≤ 2^j}) * (1 - ν.real {ω | B ω ≤ 2^j})

def alternate (A : Ω → ℝ) (B : Ξ → ℝ) : ℝ :=
  ∑' j : ℕ, 2 * (2 : ℝ)^j * reach (stopProb μ ν A B) j

theorem alternate_le (A : Ω → ℝ) (B : Ξ → ℝ)
    (ha : ∀ ω, 1 ≤ A ω) (hb : ∀ ω, 1 ≤ B ω) :
    alternate μ ν A B ≤ 48 * min (∫ ω, A ω ∂μ) (∫ ω, B ω ∂ν) := by
  let q := stopProb μ ν A B
  have hh (j : ℕ) :
      0 ≤ q j ∧ q j ≤ 1 ∧ μ.real {ω | A ω ≤ 2^j} ≤ q j ∧ ν.real {ω | B ω ≤ 2^j} ≤ q j := by
    have h1 : μ.real {ω | A ω ≤ 2^j} ≤ 1 := measureReal_le_one
    have h2 : ν.real {ω | B ω ≤ 2^j} ≤ 1 := measureReal_le_one
    have h3 : 0 ≤ μ.real {ω | A ω ≤ 2^j} := measureReal_nonneg
    have h4 : 0 ≤ ν.real {ω | B ω ≤ 2^j} := measureReal_nonneg
    unfold q stopProb
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  have h0 := fun j => (hh j).1
  have h1 := fun j => (hh j).2.1
  have hA : 1 ≤ ∫ ω, A ω ∂μ := by
    simpa using (integral_mono (μ := μ) (integrable_const (1 : ℝ)) Integrable.of_finite ha)
  have hB : 1 ≤ ∫ ω, B ω ∂ν := by
    simpa using (integral_mono (μ := ν) (integrable_const (1 : ℝ)) Integrable.of_finite hb)
  unfold alternate
  refine Real.tsum_le_of_sum_range_le (fun j => mul_nonneg (by positivity)
    (reach_nonneg h0 h1 j)) ?_
  intro n
  exact theorem1_min μ ν A B (fun ω => zero_le_one.trans (ha ω)) (fun ω => zero_le_one.trans (hb ω))
    Integrable.of_finite Integrable.of_finite hA hB rfl rfl h0 h1
    (fun j => (hh j).2.2.1) (fun j => (hh j).2.2.2) n

/-- Theorem 1. The input determines K, L and the sum of square roots.
The Boolean p selects the two element promise. -/
theorem theorem1 (X : Ω → Path f false) (Y : Ξ → Path f true)
    (p : Bool) (hn : 1 ≤ N) (hp : p = true → Targets.AllPairs f)
    (hr : Radix a N M C d) (hw : WalkIterate a) (hg : Grover a N M C d)
    (hx : Chernoff μ N (fault X)) (hy : Chernoff ν N (fault Y)) :
    (∫ ω, time a p (X ω) ∂μ) ≤ overhead N M C d * BA N (pairs f) (roots f p) ∧
    (∫ ω, time a p (Y ω) ∂ν) ≤ overhead N M C d * BB N (count f) (roots f p) ∧
    alternate μ ν (fun ω => time a p (X ω)) (fun ω => time a p (Y ω)) ≤
      48 * (overhead N M C d * min (BA N (pairs f) (roots f p)) (BB N (count f) (roots f p))) := by
  have hA := mean_bound μ X p hn hp hr hw hg hx
  have hB := mean_bound ν Y p hn hp hr hw hg hy
  have hu := (price_nonneg a N).trans (price_le hn hr hw hg)
  have hl : 0 ≤ overhead N M C d := by unfold overhead; positivity
  refine ⟨hA, hB, ?_⟩
  rw [mul_min_of_nonneg _ _ hl]
  exact (alternate_le μ ν (fun ω => time a p (X ω)) (fun ω => time a p (Y ω))
    (fun ω => time_one a p (X ω)) (fun ω => time_one a p (Y ω))).trans
    (mul_le_mul_of_nonneg_left (min_le_min hA hB) (by norm_num))

theorem all_pairs_of_promised [NeZero M] (hp : U02C2.Promised K f) : Targets.AllPairs f := by
  intro u
  by_contra h
  let S := (univ : Finset (Fin N)).filter fun x => f x = u
  have hs : 2 < S.card := lt_of_not_ge h
  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < S.card)
  have hu : u ∈ univ.image f := mem_image.mpr ⟨x, mem_univ _, (mem_filter.mp hx).2⟩
  have hm : S ∈ U02C2.classes f := mem_filter.mpr
    ⟨mem_image.mpr ⟨u, hu, rfl⟩, hs.le⟩
  exact (ne_of_gt hs) (hp.1 S hm)

def scale (N K : ℕ) : ℝ := (N : ℝ)^((2 : ℝ)/3) * (K : ℝ)^((1 : ℝ)/3)

theorem promise_scale [NeZero M] (hn : 1 ≤ N) (hk : 1 ≤ K)
    (hkn : (K : ℝ) ≤ (N : ℝ)^((2 : ℝ)/5)) (hp : U02C2.Promised K f) :
    target f false true ≤ 4 * scale N K := by
  have hn' : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hk' : (1 : ℝ) ≤ K := by exact_mod_cast hk
  have he : pairs f ≤ K := by rw [pairs_eq]; exact_mod_cast hp.2
  have hz : 0 ≤ pairs f := CollListMain.pairCount_nonneg _ _
  have h1 : (1+pairs f) ^ ((1 : ℝ)/3) ≤ ((K : ℝ)+1) ^ ((1 : ℝ)/3) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have h2 : pairs f ^ ((3 : ℝ)/4) ≤ ((K : ℝ)+1) ^ ((3 : ℝ)/4) :=
    Real.rpow_le_rpow hz (by linarith) (by norm_num)
  change BA N (pairs f) 0 ≤ _
  simp only [BA, mul_zero, add_zero]
  exact (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
    (mul_le_mul_of_nonneg_left h2 (by positivity))).trans (CollListMain.cor2_stage_sum hn' hk' hkn)

/-- Corollary 2. The upper bounds are for each input with at most K pairs.
The worst case query lower bound uses the uniform function model at
M = ⌈N²/K⌉. Its Chebyshev and Markov estimates are those of U02C2.Pr_good. -/
theorem corollary2 [NeZero M] (X : Ω → Path f false) (hn : 2 ≤ N) (hk : 1 ≤ K)
    (hkn : (K : ℝ) ≤ (N : ℝ)^((2 : ℝ)/5)) (hp : U02C2.Promised K f)
    (hr : Radix a N M C d) (hw : WalkIterate a) (hg : Grover a N M C d)
    (hx : Chernoff μ N (fault X)) {Adm : U02C2.AlgModel} {c : ℝ}
    (hz : U02C2.ZeroQuery Adm) (hlz : U02C2.LiuZhandry Adm c) :
    (∫ ω, queries a true (X ω) ∂μ) ≤ 4 * overhead N M C d * scale N K ∧
    (∫ ω, time a true (X ω) ∂μ) ≤ 4 * overhead N M C d * scale N K ∧
    U02C2.Cor2Lower Adm := by
  have hn1 : 1 ≤ N := by omega
  have hA := mean_bound μ X true hn1 (fun _ => all_pairs_of_promised hp) hr hw hg hx
  have hu := (price_nonneg a N).trans (price_le hn1 hr hw hg)
  have hl : 0 ≤ overhead N M C d := by unfold overhead; positivity
  have ht := hA.trans (mul_le_mul_of_nonneg_left (promise_scale hn1 hk hkn hp) hl)
  rw [show overhead N M C d * (4 * scale N K) = 4 * overhead N M C d * scale N K by ring] at ht
  exact ⟨(integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite
    (fun ω => queries_le a true (X ω))).trans ht, ht, U02C2.cor2_lower_of hz hlz⟩

end U02CM

namespace U02CM
open Finset Real MeasureTheory U02T1

/-- A deterministic run on an injection has one stage and an empty search. -/
def injectiveRun (b : Bool) (_ : Unit) : Path (id : Fin 512 → Fin 512) b :=
  .regular {
    large := le_rfl
    last := 0
    live := by
      rw [pow_zero]
      cases b
      · change (1 : ℝ) < ((512 : ℕ) : ℝ) ^ ((2 : ℝ)/3)
        exact Real.one_lt_rpow (by norm_num) (by norm_num)
      · change (1 : ℝ) < √((512 : ℕ) : ℝ)
        exact Real.lt_sqrt_of_sq_lt (by norm_num)
    advance := by intro i hi; omega
    attempts := fun _ => 0
    probes := fun _ _ => ⟨univ, 2, le_rfl, by simp⟩
    progress := by intro i hi j hj; simp at hj
    sizeRange := by intro i hi j hj; simp at hj
    resets := fun _ => 0
    deleted := fun _ => 0
    shrink := by intros; simp
    distinct := by
      simp only [Nat.cast_zero, sum_const_zero]
      exact sum_nonneg fun _ _ => Nat.cast_nonneg _
    scan := false
    stop := by simp }

def samplePrices (n : ℕ) : Prices := ⟨⟨n, 0, 0⟩, 13, ⟨2, 1, 1⟩⟩

theorem no_fault (b : Bool) :
    Chernoff (Measure.dirac ()) 512 (fault (injectiveRun b)) := by
  intro i _
  have he : fault (injectiveRun b) i = ∅ := by ext; exact Iff.rfl
  rw [he, measureReal_empty]
  exact (Real.exp_pos _).le

theorem theorem1_content :
    Radix (samplePrices 1) 512 512 0 0 ∧ WalkIterate (samplePrices 1) ∧
    Grover (samplePrices 1) 512 512 0 0 ∧
    Chernoff (Measure.dirac ()) 512 (fault (injectiveRun false)) ∧
    Chernoff (Measure.dirac ()) 512 (fault (injectiveRun true)) ∧
    alternate (Measure.dirac ()) (Measure.dirac ())
      (fun ω => time (samplePrices 1) false (injectiveRun false ω))
      (fun ω => time (samplePrices 1) false (injectiveRun true ω)) ≤
      48 * (overhead 512 512 0 0 *
        min (target (id : Fin 512 → Fin 512) false false) (target (id : Fin 512 → Fin 512) true false)) := by
  have hr : Radix (samplePrices 1) 512 512 0 0 := by norm_num [Radix, U0, samplePrices, Meter.time]
  have hw : WalkIterate (samplePrices 1) := le_rfl
  have hg : Grover (samplePrices 1) 512 512 0 0 := by norm_num [Grover, U0, samplePrices, Meter.time]
  exact ⟨hr, hw, hg, no_fault false, no_fault true,
    (theorem1 (Measure.dirac ()) (Measure.dirac ()) (injectiveRun false) (injectiveRun true)
      false (by norm_num) (by simp) hr hw hg (no_fault false) (no_fault true)).2.2⟩

theorem corollary2_content :
    U02C2.Promised 1 (id : Fin 512 → Fin 512) ∧
    U02C2.ZeroQuery U02C2.fullModel ∧ U02C2.LiuZhandry U02C2.fullModel (1/3) ∧
    (∫ ω, time (samplePrices 1) true (injectiveRun false ω) ∂Measure.dirac ()) ≤
      4 * overhead 512 512 0 0 * scale 512 1 ∧ U02C2.Cor2Lower U02C2.fullModel := by
  have hp : U02C2.Promised 1 (id : Fin 512 → Fin 512) := by
    refine ⟨?_, ?_⟩
    · classical
      intro s hs
      rw [U02C2.classes_eq (U02C2.T3_eq_zero_of_inj (f := (id : Fin 512 → Fin 512)) Function.injective_id)] at hs
      exact (mem_powersetCard.mp (mem_filter.mp hs).1).2
    · rw [U02C2.Z_eq_zero_of_inj Function.injective_id]; decide
  have hk : ((1 : ℕ) : ℝ) ≤ ((512 : ℕ) : ℝ)^((2 : ℝ)/5) := by
    rw [Nat.cast_one]
    exact Real.one_le_rpow (by norm_num) (by norm_num)
  exact ⟨hp, U02C2.zero_fullModel, U02C2.LZ_fullModel,
    (corollary2 (Measure.dirac ()) (injectiveRun false) (by norm_num) le_rfl hk hp
      theorem1_content.1 theorem1_content.2.1 theorem1_content.2.2.1 (no_fault false)
      U02C2.zero_fullModel U02C2.LZ_fullModel).2⟩

/-- On two inputs the scan alone can exceed both upper estimates if the
radix cost is unrestricted, even when the remaining primitives are fixed. -/
def scanRun (b : Bool) (_ : Unit) : Path (id : Fin 2 → Fin 2) b := .small (by decide)

theorem inflated (B : ℝ) :
    ∃ n : ℕ, ¬ Radix (samplePrices n) 2 2 0 0 ∧ WalkIterate (samplePrices n) ∧
      Grover (samplePrices n) 2 2 0 0 ∧
      ∀ p : Bool, B < ∫ ω, time (samplePrices n) p (scanRun false ω) ∂Measure.dirac () := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max B 1)
  have hn1 := (max_lt_iff.mp hn).2
  refine ⟨n, ?_, le_rfl, by norm_num [Grover, U0, samplePrices, Meter.time], ?_⟩
  · simpa [Radix, U0, samplePrices, Meter.time] using hn1
  intro p
  have hr : (1 : ℝ) ≤ reps 2 := by exact_mod_cast (show 1 ≤ reps 2 by unfold reps; omega)
  have hc : (1 : ℝ) ≤ 3 + 4 * (reps 2 : ℝ) * (rates (samplePrices n) p).controlled := by
    linarith [show 0 ≤ 4 * (reps 2 : ℝ) * (rates (samplePrices n) p).controlled by positivity]
  have he : (rates (samplePrices n) p).radix.time = n := by
    cases p <;> simp [rates, samplePrices, Meter.time]
  have hg : 0 ≤ (rates (samplePrices n) p).grover.time := by unfold Meter.time; positivity
  have h : (n : ℝ) ≤ price (rates (samplePrices n) p) 2 := by
    unfold price
    rw [he]
    exact ((le_mul_of_one_le_left (Nat.cast_nonneg n) hc).trans
      (le_add_of_nonneg_right hg)).trans (le_mul_of_one_le_left (by positivity) hr)
  change B < ∫ _ω : Unit, 1 + price (rates (samplePrices n) p) 2 * ((2 : ℕ) : ℝ) ∂Measure.dirac ()
  rw [integral_const, probReal_univ, one_smul, show ((2 : ℕ) : ℝ) = 2 by norm_num]
  linarith [(max_lt_iff.mp hn).1]

theorem theorem1_needs_radix :
    ∃ n : ℕ, ¬ Radix (samplePrices n) 2 2 0 0 ∧
      ¬ ((∫ ω, time (samplePrices n) false (scanRun false ω) ∂Measure.dirac ()) ≤
        overhead 2 2 0 0 * target (id : Fin 2 → Fin 2) false false) := by
  obtain ⟨n, h, _, _, hbad⟩ :=
    inflated (overhead 2 2 0 0 * target (id : Fin 2 → Fin 2) false false)
  exact ⟨n, h, not_le.mpr (hbad false)⟩

theorem corollary2_needs_radix :
    ∃ n : ℕ, ¬ Radix (samplePrices n) 2 2 0 0 ∧
      ¬ ((∫ ω, time (samplePrices n) true (scanRun false ω) ∂Measure.dirac ()) ≤
        4 * overhead 2 2 0 0 * scale 2 1) := by
  obtain ⟨n, h, _, _, hbad⟩ := inflated (4 * overhead 2 2 0 0 * scale 2 1)
  exact ⟨n, h, not_le.mpr (hbad true)⟩

end U02CM
