import Units.T01_Link_Classes
import Units.T18_AlgB_Arithmetic
import Units.T03_Test_Sampling
import U02T1_Theorem1
import U02C2_Content

/-!
A unit of work includes the classical test, the walk update and check, and a
search iteration. Charging all three gives a common upper bound for a unit
of any one kind. Time is the sum of oracle, elementary gate and QRAM counts.
-/

noncomputable section
namespace U02CM
open Finset Real MeasureTheory

structure Meter where
  queries : ℕ
  gates : ℕ
  qram : ℕ

def Meter.time (m : Meter) : ℝ := (m.queries : ℝ) + m.gates + m.qram

structure Prices where
  radix : Meter
  controlled : ℕ
  grover : Meter

/-- The factor polynomial in the bit lengths of the argument and the value. -/
def U0 (N M C d : ℕ) : ℝ :=
  ((C : ℝ) + 1) * (1 + log N + log M) ^ d

/-- [1, Section 5, Appendix Theorems 7 and 8, Algorithm 5].
One lookup, insertion, deletion, sample by index, check, or setup per element.
The same unit includes sorting and writing per element. -/
def Radix (p : Prices) (N M C d : ℕ) : Prop :=
  p.radix.time ≤ U0 N M C d

/-- [3, Theorems 6 and 7, Proposition 2] and [1, Section 3.1].
Controlled steps per unit of reflection precision and square root of the
subset size. Each controlled step uses four updates. -/
def WalkIterate (p : Prices) : Prop := p.controlled ≤ 13

/-- [6, Lemma 2]. The Grover iteration with the known preimage table,
including the probe and verification, costs at most four units. -/
def Grover (p : Prices) (N M C d : ℕ) : Prop :=
  p.grover.time ≤ 4 * U0 N M C d

/-- Sample count with η = 1/1500 and exponent 8. This also suffices for
the repetitions at each dyadic level and the reflection precision. -/
def reps (N : ℕ) : ℕ := ⌈192000 * log (N : ℝ)⌉₊ + 1

def factor (N : ℕ) : ℝ := 192000 * log (N : ℝ) + 2

def price (p : Prices) (N : ℕ) : ℝ :=
  (reps N : ℝ) * ((3 + 4 * (reps N : ℝ) * p.controlled) * p.radix.time + p.grover.time)

def unitBound (N M C d : ℕ) : ℝ :=
  factor N * ((7 + 52 * factor N) * U0 N M C d)

theorem price_nonneg (p : Prices) (N : ℕ) : 0 ≤ price p N := by
  unfold price Meter.time
  positivity

theorem price_le {p : Prices} {N M C d : ℕ} (hn : 1 ≤ N)
    (hr : Radix p N M C d) (hw : WalkIterate p) (hg : Grover p N M C d) :
    price p N ≤ unitBound N M C d := by
  have hn' : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hlog := Real.log_nonneg hn'
  have ht : (reps N : ℝ) ≤ factor N := by
    unfold reps factor
    push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 192000 * log (N : ℝ))]
  have hf : 0 ≤ factor N := (Nat.cast_nonneg _).trans ht
  have hc : (p.controlled : ℝ) ≤ 13 := by exact_mod_cast (show p.controlled ≤ 13 from hw)
  have hr0 : 0 ≤ p.radix.time := by unfold Meter.time; positivity
  have hg0 : 0 ≤ p.grover.time := by unfold Meter.time; positivity
  have hu : 0 ≤ U0 N M C d := hr0.trans hr
  unfold price unitBound
  calc
    _ ≤ factor N * ((3 + 4 * factor N * 13) * U0 N M C d + 4 * U0 N M C d) := by
      unfold Radix at hr
      unfold Grover at hg
      gcongr
    _ = _ := by ring

/-- First exceptional test or amplified search among at most N² positions.
The two binomial tails are [7, Theorems 4.4 and 4.5] of the proof.
The slower tail also bounds repeated misses with success probability at least
one quarter, as in [6, Lemma 2]. -/
def Chernoff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (N : ℕ)
    (fault : ℕ → Set Ω) : Prop :=
  ∀ i < N ^ 2, μ.real (fault i) ≤ Real.exp (-((1/1500 : ℝ) * reps N) / 16)

theorem amplified {N : ℕ} (hn : 2 ≤ N) :
    Real.exp (-((1/1500 : ℝ) * reps N) / 16) ≤ 1 / (N : ℝ)^8 := by
  have hn' : (2 : ℝ) ≤ N := by exact_mod_cast hn
  have ht : 16 * (8 : ℝ) * log N / (1 / 1500) ≤ reps N := by
    unfold reps
    push_cast
    linarith [Nat.le_ceil (192000 * log (N : ℝ))]
  have h := (Targets.test_samples (η := 1/1500) (c := 8) (by norm_num) (by norm_num) hn' ht).1
  rw [Real.rpow_neg (Nat.cast_nonneg N), show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast] at h
  rw [one_div ((N : ℝ)^8)]
  exact h

def exceptional {Ω : Type*} (N : ℕ) (fault : ℕ → Set Ω) : Set Ω :=
  ⋃ i ∈ range (N ^ 2), fault i

theorem exception_mass {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} {fault : ℕ → Set Ω}
    (hn : 2 ≤ N) (hc : Chernoff μ N fault) :
    μ.real (exceptional N fault) * (N : ℝ)^4 ≤ 1 := by
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn0 : (0 : ℝ) < N := by linarith
  have h : μ.real (exceptional N fault) ≤ ∑ _i ∈ range (N ^ 2), 1 / (N : ℝ)^8 :=
    (measureReal_biUnion_finset_le (μ := μ) _ fault).trans
      (sum_le_sum fun i hi => (hc i (mem_range.mp hi)).trans (amplified hn))
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow] at h
  calc
    _ ≤ ((N : ℝ)^2 * (1 / (N : ℝ)^8)) * (N : ℝ)^4 :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = 1 / (N : ℝ)^2 := by field_simp <;> ring
    _ ≤ 1 := by rw [div_le_iff₀ (by positivity), one_mul]; exact one_le_pow₀ hn1

/-- A dyadic schedule through the first level whose length is at least 4x. -/
def trials (x : ℝ) : ℝ :=
  if h : 1 ≤ x then
    ∑ i ∈ range ((U02T1.exists_round h).choose + 1), (2 : ℝ)^i
  else 0

theorem trials_le {x : ℝ} (hx : 0 ≤ x) : trials x ≤ 16 * x := by
  unfold trials
  split_ifs with h
  · rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1), pow_succ]
    have := (U02T1.exists_round h).choose_spec.2
    norm_num
    linarith
  · positivity

end U02CM
