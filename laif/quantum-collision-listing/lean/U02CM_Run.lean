import U02CM_Stages

/-!
Cost of a full run. Regular paths have the stage counters of the two walks.
An exceptional path has a first unsuccessful amplification and is charged
the entire guard of N² positions with N² units each. A position can be a
test, filter, walk search or preimage search. The guard applies to the
entire run. The same amplification factor is used for all positions.
-/
noncomputable section
namespace U02CM
open Finset Real MeasureTheory CollListMain U02T1

variable {N M C d : ℕ} {f : Fin N → Fin M} {b : Bool}

def rebuild (H : History f b) : ℝ :=
  ∑ i ∈ range (H.last+1), (H.resets i : ℝ) * radius N b ((2 : ℝ)^i)

theorem rebuild_bound (H : History f b) : rebuild H ≤ 2 * mass f := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left H.distinct (by norm_num : (0 : ℝ) ≤ 2))
  rw [mul_sum]
  exact sum_le_sum fun i hi => restart_cost (H.shrink i (Nat.le_of_lt_succ (mem_range.mp hi)))

theorem scan_bound (H : History f b) (p : Bool) (hp : p = true → Targets.AllPairs f) :
    (if H.scan then (N : ℝ) else 0) ≤ 96000 * target f b p := by
  have hn : 1 ≤ N := by have := H.large; omega
  have hn' : (12 : ℝ) ≤ N := by exact_mod_cast (by have := H.large; omega : 12 ≤ N)
  have hn0 : (0 : ℝ) < N := by linarith
  have ht := (target_parts f b p hn).1
  split_ifs with h
  · rcases H.stop h with hmass | ⟨hl, ha⟩
    · linarith [mass_bound f b p hn hp]
    cases b with
    | false =>
      have hk : 0 ≤ pairs f := pairCount_nonneg _ _
      have hth := threshold_scan hn0 hk (by norm_num : (1 : ℝ) ≤ 96000)
        (hl.trans (advance_A hn' H.live ha))
      change _ ≤ 96000 * BA N (pairs f) (roots f p)
      unfold BA
      linarith only [hth, mul_nonneg (sqrt_nonneg (N : ℝ)) (roots_nonneg f p),
        show 0 ≤ (N : ℝ)^((2 : ℝ)/3) * (1+pairs f)^((1 : ℝ)/3) by positivity]
    | true =>
      have hcount : √(N : ℝ) ≤ count f := hl.trans (advance_B ha)
      have hle : (N : ℝ) ≤ target f true p := by
        change _ ≤ BB N (count f) (roots f p)
        unfold BB
        calc
          _ = (N : ℝ)^((2 : ℝ)/3) * (√(N : ℝ))^((2 : ℝ)/3) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0,
              show (2 : ℝ)/3 + 1/2 * (2/3) = 1 by norm_num, Real.rpow_one]
          _ ≤ (N : ℝ)^((2 : ℝ)/3) * (1 + count f)^((2 : ℝ)/3) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sqrt_nonneg _)
              (by linarith) (by norm_num)) (by positivity)
          _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (sqrt_nonneg _) (roots_nonneg _ _))
      linarith
  · linarith

def volume (H : History f b) (p : Bool) : ℝ :=
  (∑ i ∈ range (H.last+1), stage H i) + rebuild H + mass f + recovery f p +
    (if H.scan then (N : ℝ) else 0)

theorem volume_bound (H : History f b) (p : Bool) (hp : p = true → Targets.AllPairs f) :
    volume H p ≤ 7000000000 * target f b p := by
  have hn : 1 ≤ N := by have := H.large; omega
  obtain ⟨ht, hs⟩ := target_parts f b p hn
  have hst : ∑ i ∈ range (H.last+1), stage H i ≤ 6000000000 * target f b p := by
    cases b
    · exact stages_A H p
    · linarith [stages_B H p]
  unfold volume
  linarith only [hst, ht, hs, rebuild_bound H, mass_bound f b p hn hp, recovery_bound f p,
    scan_bound H p hp]

/-- A path is indexed by the input and by the choice of fresh walks. -/
inductive Path (f : Fin N → Fin M) (b : Bool) where
  | small (h : N < 512)
  | regular (H : History f b)
  | failed (h : 512 ≤ N) (slot : Fin (N^2))

def work (p : Bool) : Path f b → ℝ
  | .small _ => N
  | .regular H => max 0 (volume H p)
  | .failed _ _ => (N : ℝ)^4

def faultAt (i : ℕ) : Path f b → Prop
  | .failed _ j => j.val = i
  | _ => False

variable {Ω : Type*}

def fault (X : Ω → Path f b) (i : ℕ) : Set Ω := {ω | faultAt i (X ω)}

/-- The promised procedure has no Grover calls. -/
def rates (a : Prices) (p : Bool) : Prices :=
  if p then {a with grover := ⟨0, 0, 0⟩} else a

def time (a : Prices) (p : Bool) (x : Path f b) : ℝ :=
  1 + price (rates a p) N * work p x

def queries (a : Prices) (p : Bool) (x : Path f b) : ℝ :=
  let v := rates a p
  (reps N : ℝ) * ((3 + 4 * (reps N : ℝ) * v.controlled) * v.radix.queries +
    v.grover.queries) * work p x

theorem work_nonneg (p : Bool) (x : Path f b) : 0 ≤ work p x := by
  cases x with
  | small _ => exact Nat.cast_nonneg _
  | regular H => exact le_max_left _ _
  | failed _ _ => exact pow_nonneg (Nat.cast_nonneg _) _

theorem time_one (a : Prices) (p : Bool) (x : Path f b) : 1 ≤ time a p x :=
  le_add_of_nonneg_right (mul_nonneg (price_nonneg _ _) (work_nonneg _ _))

theorem queries_le (a : Prices) (p : Bool) (x : Path f b) : queries a p x ≤ time a p x := by
  unfold queries time
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  refine mul_le_mul_of_nonneg_right ?_ (work_nonneg p x)
  unfold price
  refine mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left ?_ (by positivity)) ?_) (by positivity)
  · unfold Meter.time
    exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  · unfold Meter.time
    exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem rates_le {a : Prices} (p : Bool) (hn : 1 ≤ N)
    (hr : Radix a N M C d) (hw : WalkIterate a) (hg : Grover a N M C d) :
    price (rates a p) N ≤ unitBound N M C d := by
  cases p
  · exact price_le hn hr hw hg
  · refine price_le (p := rates a true) hn hr hw ?_
    have h : 0 ≤ a.grover.time := by unfold Meter.time; positivity
    change Meter.time ⟨0, 0, 0⟩ ≤ 4 * U0 N M C d
    simpa [Meter.time] using (h.trans hg : 0 ≤ 4 * U0 N M C d)

def overhead (N M C d : ℕ) : ℝ := 1 + 7000000001 * unitBound N M C d

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem expected_bound (X : Ω → Path f b) (p : Bool) (hn : 1 ≤ N)
    (hp : p = true → Targets.AllPairs f) (hc : Chernoff μ N (fault X)) :
    ∫ ω, work p (X ω) ∂μ ≤ 7000000001 * target f b p := by
  let E := exceptional N (fault X)
  have ht := (target_parts f b p hn).1
  have hE : MeasurableSet E := (Set.toFinite E).measurableSet
  have hprob : μ.real E * (N : ℝ)^4 ≤ 1 := by
    by_cases h : 2 ≤ N
    · exact exception_mass h hc
    · have h1 : N = 1 := by omega
      have hpow : (N : ℝ)^4 = 1 := by rw [h1]; norm_num
      rw [hpow, mul_one]
      exact measureReal_le_one
  let B := 7000000000 * target f b p
  have hb : 0 ≤ B := by unfold B; linarith
  have hw : ∀ ω, work p (X ω) ≤ B + E.indicator (fun _ => (N : ℝ)^4) ω := by
    intro ω
    have hz : 0 ≤ E.indicator (fun _ => (N : ℝ)^4) ω :=
      Set.indicator_nonneg (fun _ _ => by positivity) _
    cases he : X ω with
    | small h =>
      have h' : (N : ℝ) < 512 := by exact_mod_cast h
      change (N : ℝ) ≤ _
      unfold B
      linarith
    | regular H =>
      exact (max_le hb (volume_bound H p hp)).trans (le_add_of_nonneg_right hz)
    | failed h j =>
      have hm : ω ∈ E := by
        unfold E exceptional
        apply Set.mem_iUnion₂.mpr
        exact ⟨j.val, mem_range.mpr j.isLt, show faultAt j.val (X ω) by rw [he]; rfl⟩
      rw [Set.indicator_of_mem hm]
      exact le_add_of_nonneg_left hb
  calc
    _ ≤ ∫ ω, B + E.indicator (fun _ => (N : ℝ)^4) ω ∂μ :=
      integral_mono Integrable.of_finite Integrable.of_finite hw
    _ = B + μ.real E * (N : ℝ)^4 := by
      rw [integral_add (integrable_const _) Integrable.of_finite, integral_const,
        integral_indicator_const _ hE]
      simp
    _ ≤ _ := by unfold B; linarith

theorem mean_bound (X : Ω → Path f b) (p : Bool) (hn : 1 ≤ N)
    (hp : p = true → Targets.AllPairs f) {a : Prices}
    (hr : Radix a N M C d) (hw : WalkIterate a) (hg : Grover a N M C d)
    (hc : Chernoff μ N (fault X)) :
    ∫ ω, time a p (X ω) ∂μ ≤ overhead N M C d * target f b p := by
  have ht := (target_parts f b p hn).1
  have h := expected_bound μ X p hn hp hc
  have hprice := rates_le p hn hr hw hg
  have hw0 : 0 ≤ ∫ ω, work p (X ω) ∂μ := integral_nonneg fun _ => work_nonneg _ _
  have hu := (price_nonneg _ _).trans hprice
  unfold time overhead
  rw [integral_add (integrable_const _) Integrable.of_finite, integral_const,
    integral_const_mul]
  have h1 := mul_le_mul hprice h hw0 hu
  simp only [probReal_univ, one_smul]
  linarith only [ht, h1]

end U02CM
