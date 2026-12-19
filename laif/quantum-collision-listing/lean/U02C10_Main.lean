import U02C10_Iface

/-!
# Main collision-listing theorem and alternation bound

This module assembles the main collision-listing theorem (`listing_main`) for the explicit query
program `CollListG.listProg` (and its promise specialization `listProgP`) in the priced query model
`gcost`, together with the alternation bound (`alternate_min`) combining `listProg` with a
stage-counter trace `U02CM.Path f true` for algorithm B, non-vacuity witnesses at `N = 512`, and
failing cases for the Grover price bound and the zero-query independence condition.

Theorems exported for citation:
* `U02C10.listing_main`
* `U02C10.listing_main_general`
* `U02C10.cor2_upper_nonfree`
* `U02C10.listing_main_promise_zeroB`
* `U02C10.alternate_min`
* `U02C10.alternate_min_fin`
* `U02C10.listing_main_glue`
* `U02C10.cor2_upper_nonfree_glue`
* `U02C10.alternate_min_glue`
-/

namespace U02C10

open QueryModel QueryModel.Prog CollList CollListMain CollListG
open scoped ENNReal

section LevelAndPromise

/-- Conversion of the real constant `2 / 3` into `ℝ≥0∞`. -/
theorem ofReal_two_thirds : ENNReal.ofReal (2 / 3 : ℝ) = (2 : ℝ≥0∞) / 3 := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)]
  simp

/-- Derives the search-level specification `I_Level f aL` from the exact-law modelling hypothesis
`H_Level f aL τ levelNone` with additive error `τ ≤ 1 / 20` and the Fejer-sum bound
`I_Fejer20 levelNone`. -/
theorem level_of_pub {α β : Type} [DecidableEq α] [DecidableEq β]
    {f : α → β} {aL : LQ α → PMF (Option (Finset α))} {τ : ℝ}
    (hH : H_Level f aL τ levelNone) (hτ : τ ≤ 1 / 20) (hFejer : I_Fejer20 levelNone) :
    I_Level f aL := by
  refine ⟨?_, hH.1⟩
  intro D s i hε0 hε1 hi
  have h1 : aL ⟨D, s, i⟩ none ≤ ENNReal.ofReal (levelNone (markedFrac f D s) i + τ) :=
    hH.2 D s i
  have h2 : levelNone (markedFrac f D s) i ≤ 2 / 3 - 1 / 20 :=
    hFejer (markedFrac f D s) i hε0 hε1 hi
  have h3 : ENNReal.ofReal (levelNone (markedFrac f D s) i + τ) ≤ ENNReal.ofReal (2 / 3 : ℝ) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  exact h1.trans (h3.trans ofReal_two_thirds.le)

/-- Equality between `Kc f Finset.univ` and `U02C2.Z f` as real numbers. -/
theorem kc_eq_Z {N M : ℕ} [NeZero M] (f : Fin N → Fin M) :
    (Kc f (Finset.univ : Finset (Fin N)) : ℝ) = (U02C2.Z f : ℝ) := by
  have h1 : (Kc f (Finset.univ : Finset (Fin N)) : ℝ) = U02CM.pairs f := by
    unfold Kc U02CM.pairs
    exact (pairCount_eq_card Finset.univ f).symm
  rw [h1, U02CM.pairs_eq]

/-- Under `U02C2.Promised K f` with `1 ≤ K ≤ N^(2/5)`, the stage-sum expression in `I_RunP` is
bounded by `4 * U02CM.scale N K`. -/
theorem promise_stage_sum_le {N M K : ℕ} [NeZero M] {f : Fin N → Fin M}
    (hN : 1 ≤ N) (hK1 : 1 ≤ K) (hKN : (K : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 5))
    (hp : U02C2.Promised K f) :
    (N : ℝ) ^ ((2 : ℝ) / 3) * ((Kc f (Finset.univ : Finset (Fin N)) : ℝ) + 1) ^ ((1 : ℝ) / 3) +
      Real.sqrt (N : ℝ) * ((Kc f (Finset.univ : Finset (Fin N)) : ℝ) + 1) ^ ((3 : ℝ) / 4) ≤
      4 * U02CM.scale N K := by
  have hZK : (Kc f (Finset.univ : Finset (Fin N)) : ℝ) ≤ (K : ℝ) := by
    rw [kc_eq_Z]
    exact_mod_cast hp.2
  have hKc0 : (0 : ℝ) ≤ (Kc f (Finset.univ : Finset (Fin N)) : ℝ) := Nat.cast_nonneg _
  have e1 : ((Kc f (Finset.univ : Finset (Fin N)) : ℝ) + 1) ^ ((1 : ℝ) / 3) ≤
      ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have e2 : ((Kc f (Finset.univ : Finset (Fin N)) : ℝ) + 1) ^ ((3 : ℝ) / 4) ≤
      ((K : ℝ) + 1) ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have hsum := cor2_stage_sum (N := (N : ℝ)) (K := (K : ℝ))
    (by exact_mod_cast hN) (by exact_mod_cast hK1) hKN
  have hN23 : (0 : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  have hsq : (0 : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  have h1 := mul_le_mul_of_nonneg_left e1 hN23
  have h2 := mul_le_mul_of_nonneg_left e2 hsq
  unfold U02CM.scale
  linarith

theorem runConst_nonneg {R mT : ℕ} {C_F : ℝ} (hCF : 0 ≤ C_F) :
    0 ≤ runConst R mT C_F := by
  unfold runConst stageConst
  positivity

end LevelAndPromise

section MainTheorem

/-- General-domain version of the main listing theorem: for any finite domain `D₀` and function
`f : α → β`, establishes (i) correctness of `CollListG.listProg f D₀`, (ii) the expected-cost bound
`I_Run`, and (iv) the query lower bound `U02C2.Cor2Lower (ProgAdm E)`. -/
theorem listing_main_general {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (D₀ : Finset α)
    {aL : LQ α → PMF (Option (Finset α))}
    {aG : Finset α → Finset β → PMF (Finset (β × Finset α))}
    {P : Prm} {R B₀ mT mC : ℕ} {τ C_F : ℝ} {δ : ℝ≥0∞} {E : ProgEnv}
    (hH : H_Level f aL τ levelNone) (hτ : τ ≤ 1 / 20) (hFejer : I_Fejer20 levelNone)
    (hna : ∀ D ⊆ D₀, ∀ r, NegAssocSample D r)
    (_hRad : H_Radix P R) (hG : H_BBHT f aG P B₀ δ)
    (hT : ENNReal.ofReal (Real.exp (-(mT : ℝ) / 24000)) ≤ δ)
    (hC : ENNReal.ofReal ((2 / 3 : ℝ) ^ mC) ≤ δ)
    (hRun : I_Run f D₀ aL aG P R B₀ mT mC C_F)
    (hLow : I_Lower E) :
    (lawOut (ansG f aL aG (rN D₀.card) mT mC) (listProg f D₀)).toOuterMeasure
        {z | ¬ (z.fin = true ∧ z.out = table D₀ f)} ≤
      ((numStages D₀.card * stageBound D₀.card : ℕ) : ℝ≥0∞) * δ ∧
    I_Run f D₀ aL aG P R B₀ mT mC C_F ∧
    U02C2.Cor2Lower (ProgAdm E) := by
  have hL : I_Level f aL := level_of_pub hH hτ hFejer
  exact ⟨listing_correct f D₀ hna hL.2 hL.1 hG.1 hT hC, hRun, hLow.2⟩

/-- **Main theorem for quantum collision listing (`CollListG.listProg` and `listProgP`).**
For any function `f : Fin N → Fin M` (`12 ≤ N`, `[NeZero M]`), assuming the exact-law walk-search
level hypothesis `H_Level f aL τ levelNone` with `τ ≤ 1 / 20` ([3], [8]), the Fejer-sum bound
`I_Fejer20 levelNone`, negative association (`NegAssocSample`, [5, Theorem 2.11]), radix-tree
pricing (`H_Radix`, [1, Section 5]), preimage search (`H_BBHT`, [6, Theorem 3]), the test and
certification tail bounds `hT`, `hC`, and the expected-cost and lower-bound interfaces
(`I_Run`, `I_RunP`, `I_Lower`):
* (i) `CollListG.listProg f Finset.univ` outputs `fin = true ∧ out = table Finset.univ f` except
  with probability at most `numStages N * stageBound N * δ`.
* (ii) The expected `gcost` of `CollListG.listProg f Finset.univ` satisfies `I_Run`.
* (iii) Under the promise `U02C2.Promised K f` with `1 ≤ K ≤ N^(2/5)`, every class has size at
  most `2` (`Targets.AllPairs f`), the accounting target satisfies `U02CM.target f false true ≤
  4 * U02CM.scale N K`, and the explicit promise-version program `listProgP f Finset.univ` has
  expected `gcost` at most `4 * runConst R mT C_F * U02CM.scale N K`.
* (iv) The Corollary 2 query lower bound `U02C2.Cor2Lower (ProgAdm E)` holds in the program query
  model `ProgAdm E`.

Satisfiability of the hypotheses is established componentwise (`H_Level` in `U02C8L`, `H_LZ` in
`U02C9`, stage-counter traces `Path` in `U02C3`, whole-run cost in `U02C6`, single-search cost in
`U02C4`); a single joint instance satisfying all named hypotheses simultaneously is not
constructed. -/
theorem listing_main {N M : ℕ} [NeZero M] (f : Fin N → Fin M)
    {aL : LQ (Fin N) → PMF (Option (Finset (Fin N)))}
    {aG : Finset (Fin N) → Finset (Fin M) → PMF (Finset (Fin M × Finset (Fin N)))}
    {P : Prm} {R B₀ mT mC : ℕ} {τ C_F : ℝ} {δ : ℝ≥0∞} {E : ProgEnv}
    (hN : 12 ≤ N) (hCF : 0 ≤ C_F)
    (hH : H_Level f aL τ levelNone) (hτ : τ ≤ 1 / 20) (hFejer : I_Fejer20 levelNone)
    (hna : ∀ D ⊆ (Finset.univ : Finset (Fin N)), ∀ r, NegAssocSample D r)
    (hRad : H_Radix P R) (hG : H_BBHT f aG P B₀ δ)
    (hT : ENNReal.ofReal (Real.exp (-(mT : ℝ) / 24000)) ≤ δ)
    (hC : ENNReal.ofReal ((2 / 3 : ℝ) ^ mC) ≤ δ)
    (hRun : I_Run f (Finset.univ : Finset (Fin N)) aL aG P R B₀ mT mC C_F)
    (hRunP : ∀ K : ℕ, U02C2.Promised K f →
      I_RunP f (Finset.univ : Finset (Fin N)) aL aG P R mT mC C_F)
    (hLow : I_Lower E) :
    (lawOut (ansG f aL aG (rN N) mT mC) (listProg f (Finset.univ : Finset (Fin N)))).toOuterMeasure
        {z | ¬ (z.fin = true ∧ z.out = table (Finset.univ : Finset (Fin N)) f)} ≤
      ((numStages N * stageBound N : ℕ) : ℝ≥0∞) * δ ∧
    I_Run f (Finset.univ : Finset (Fin N)) aL aG P R B₀ mT mC C_F ∧
    (∀ K : ℕ, 1 ≤ K → (K : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 5) → U02C2.Promised K f →
      Targets.AllPairs f ∧
      U02CM.target f false true ≤ 4 * U02CM.scale N K ∧
      expCost (ansG f aL aG (rN N) mT mC) (gcost f P mT mC (rN N))
          (listProgP f (Finset.univ : Finset (Fin N))) ≤
        ENNReal.ofReal (4 * runConst R mT C_F * U02CM.scale N K)) ∧
    U02C2.Cor2Lower (ProgAdm E) := by
  have hcard : (Finset.univ : Finset (Fin N)).card = N := by simp
  have hgen := listing_main_general f (Finset.univ : Finset (Fin N))
    hH hτ hFejer hna hRad hG hT hC hRun hLow
  rw [hcard] at hgen
  refine ⟨hgen.1, hRun, ?_, hgen.2.2⟩
  intro K hK1 hKN hp
  refine ⟨U02CM.all_pairs_of_promised hp,
    U02CM.promise_scale (by omega : 1 ≤ N) hK1 hKN hp, ?_⟩
  have hP := hRunP K hp
  unfold I_RunP at hP
  rw [hcard] at hP
  refine hP.trans (ENNReal.ofReal_le_ofReal ?_)
  have hrc : 0 ≤ runConst R mT C_F := runConst_nonneg hCF
  have hsum := promise_stage_sum_le (by omega : 1 ≤ N) hK1 hKN hp
  calc runConst R mT C_F * _ ≤ runConst R mT C_F * (4 * U02CM.scale N K) :=
        mul_le_mul_of_nonneg_left hsum hrc
    _ = 4 * runConst R mT C_F * U02CM.scale N K := by ring

/-- Non-free upper bound of Corollary 2: directly extracts part (iii) of `listing_main` for the
explicit program `listProgP f Finset.univ`, without free `law` or `time` fields. -/
theorem cor2_upper_nonfree {N M K : ℕ} [NeZero M] (f : Fin N → Fin M)
    {aL : LQ (Fin N) → PMF (Option (Finset (Fin N)))}
    {aG : Finset (Fin N) → Finset (Fin M) → PMF (Finset (Fin M × Finset (Fin N)))}
    {P : Prm} {R B₀ mT mC : ℕ} {τ C_F : ℝ} {δ : ℝ≥0∞} {E : ProgEnv}
    (hN : 12 ≤ N) (hCF : 0 ≤ C_F)
    (hK1 : 1 ≤ K) (hKN : (K : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 5)) (hp : U02C2.Promised K f)
    (hH : H_Level f aL τ levelNone) (hτ : τ ≤ 1 / 20) (hFejer : I_Fejer20 levelNone)
    (hna : ∀ D ⊆ (Finset.univ : Finset (Fin N)), ∀ r, NegAssocSample D r)
    (hRad : H_Radix P R) (hG : H_BBHT f aG P B₀ δ)
    (hT : ENNReal.ofReal (Real.exp (-(mT : ℝ) / 24000)) ≤ δ)
    (hC : ENNReal.ofReal ((2 / 3 : ℝ) ^ mC) ≤ δ)
    (hRun : I_Run f (Finset.univ : Finset (Fin N)) aL aG P R B₀ mT mC C_F)
    (hRunP : ∀ K' : ℕ, U02C2.Promised K' f →
      I_RunP f (Finset.univ : Finset (Fin N)) aL aG P R mT mC C_F)
    (hLow : I_Lower E) :
    Targets.AllPairs f ∧
    U02CM.target f false true ≤ 4 * U02CM.scale N K ∧
    expCost (ansG f aL aG (rN N) mT mC) (gcost f P mT mC (rN N))
        (listProgP f (Finset.univ : Finset (Fin N))) ≤
      ENNReal.ofReal (4 * runConst R mT C_F * U02CM.scale N K) :=
  (listing_main f hN hCF hH hτ hFejer hna hRad hG hT hC hRun hRunP hLow).2.2.1 K hK1 hKN hp

/-- Specialization of `I_Run` for `CollListG.listProg` itself when Grover queries are priced at
zero (`B₀ = 0`) under `U02C2.Promised K f` with `1 ≤ K ≤ N^(2/5)`. -/
theorem listing_main_promise_zeroB {N M K : ℕ} [NeZero M] (f : Fin N → Fin M)
    {aL : LQ (Fin N) → PMF (Option (Finset (Fin N)))}
    {aG : Finset (Fin N) → Finset (Fin M) → PMF (Finset (Fin M × Finset (Fin N)))}
    {P : Prm} {R mT mC : ℕ} {C_F : ℝ}
    (hN : 12 ≤ N) (hCF : 0 ≤ C_F)
    (hK1 : 1 ≤ K) (hKN : (K : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 5)) (hp : U02C2.Promised K f)
    (hRun : I_Run f (Finset.univ : Finset (Fin N)) aL aG P R 0 mT mC C_F) :
    expCost (ansG f aL aG (rN N) mT mC) (gcost f P mT mC (rN N))
        (listProg f (Finset.univ : Finset (Fin N))) ≤
      ENNReal.ofReal (4 * runConst R mT C_F * U02CM.scale N K) := by
  have hcard : (Finset.univ : Finset (Fin N)).card = N := by simp
  unfold I_Run at hRun
  rw [hcard] at hRun
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at hRun
  refine hRun.trans (ENNReal.ofReal_le_ofReal ?_)
  have hrc : 0 ≤ runConst R mT C_F := runConst_nonneg hCF
  have hsum := promise_stage_sum_le (by omega : 1 ≤ N) hK1 hKN hp
  calc runConst R mT C_F * _ ≤ runConst R mT C_F * (4 * U02CM.scale N K) :=
        mul_le_mul_of_nonneg_left hsum hrc
    _ = 4 * runConst R mT C_F * U02CM.scale N K := by ring

end MainTheorem

section Alternation

open MeasureTheory

/-- The stage-counter bound `H_AlgB` follows from `U02CM.mean_bound` under the primitive pricing
and Chernoff hypotheses on the stage-counter trace `Y : Ξ → U02CM.Path f true`. -/
theorem H_AlgB_of_path {N M C d : ℕ} {f : Fin N → Fin M} {a : U02CM.Prices}
    {Ξ : Type*} [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ] [Finite Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (Y : Ξ → U02CM.Path f true) (p : Bool)
    (hn : 1 ≤ N) (hp : p = true → Targets.AllPairs f)
    (hr : U02CM.Radix a N M C d) (hw : U02CM.WalkIterate a) (hg : U02CM.Grover a N M C d)
    (hy : U02CM.Chernoff ν N (U02CM.fault Y)) :
    H_AlgB (C := C) (d := d) (a := a) ν Y p :=
  U02CM.mean_bound ν Y p hn hp hr hw hg hy

/-- **Minimum of the two bounds by alternation (`U02CM.alternate_le`).**
Combines a run-time random variable `A` whose expected value is bounded by the `expCost` of the
explicit program `CollListG.listProg f Finset.univ` (`I_Run`) with the stage-counter run time
`U02CM.time a p (Y ξ)` of algorithm B under the named hypothesis `H_AlgB`.
Algorithm B is formalized at the stage-counter trace level (`U02CM.Path f true`) and is not
constructed as an explicit `GProg` program. -/
theorem alternate_min {N M C d : ℕ} {f : Fin N → Fin M} {a : U02CM.Prices}
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass Ξ] [Finite Ω] [Finite Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {aL : LQ (Fin N) → PMF (Option (Finset (Fin N)))}
    {aG : Finset (Fin N) → Finset (Fin M) → PMF (Finset (Fin M × Finset (Fin N)))}
    {P : Prm} {R B₀ mT mC : ℕ} {C_F : ℝ}
    (A : Ω → ℝ) (Y : Ξ → U02CM.Path f true) (p : Bool)
    (hCF : 0 ≤ C_F)
    (hA1 : ∀ ω, 1 ≤ A ω)
    (hA_cost : ENNReal.ofReal (∫ ω, A ω ∂μ) ≤
      expCost (ansG f aL aG (rN N) mT mC) (gcost f P mT mC (rN N))
        (listProg f (Finset.univ : Finset (Fin N))))
    (hRun : I_Run f (Finset.univ : Finset (Fin N)) aL aG P R B₀ mT mC C_F)
    (hB : H_AlgB (C := C) (d := d) (a := a) ν Y p) :
    U02CM.alternate μ ν A (fun ξ => U02CM.time a p (Y ξ)) ≤
      48 * min
        (runConst R mT C_F *
            ((N : ℝ) ^ ((2 : ℝ) / 3) * ((Kc f (Finset.univ : Finset (Fin N)) : ℝ) + 1) ^ ((1 : ℝ) / 3) +
              Real.sqrt (N : ℝ) * ((Kc f (Finset.univ : Finset (Fin N)) : ℝ) + 1) ^ ((3 : ℝ) / 4)) +
          3 * (B₀ : ℝ) * Real.sqrt (N : ℝ) *
            ∑ u ∈ classes (Finset.univ : Finset (Fin N)) f,
              Real.sqrt ((cls (Finset.univ : Finset (Fin N)) f u).card : ℝ))
        (U02CM.overhead N M C d * U02T1.BB N (U02CM.count f) (U02CM.roots f p)) := by
  have hcard : (Finset.univ : Finset (Fin N)).card = N := by simp
  have hRun' : expCost (ansG f aL aG (rN N) mT mC) (gcost f P mT mC (rN N))
      (listProg f (Finset.univ : Finset (Fin N))) ≤
      ENNReal.ofReal
        (runConst R mT C_F *
            ((N : ℝ) ^ ((2 : ℝ) / 3) * ((Kc f (Finset.univ : Finset (Fin N)) : ℝ) + 1) ^ ((1 : ℝ) / 3) +
              Real.sqrt (N : ℝ) * ((Kc f (Finset.univ : Finset (Fin N)) : ℝ) + 1) ^ ((3 : ℝ) / 4)) +
          3 * (B₀ : ℝ) * Real.sqrt (N : ℝ) *
            ∑ u ∈ classes (Finset.univ : Finset (Fin N)) f,
              Real.sqrt ((cls (Finset.univ : Finset (Fin N)) f u).card : ℝ)) := by
    simpa [I_Run, hcard] using hRun
  have hRHS0 : 0 ≤ runConst R mT C_F *
      ((N : ℝ) ^ ((2 : ℝ) / 3) * ((Kc f (Finset.univ : Finset (Fin N)) : ℝ) + 1) ^ ((1 : ℝ) / 3) +
        Real.sqrt (N : ℝ) * ((Kc f (Finset.univ : Finset (Fin N)) : ℝ) + 1) ^ ((3 : ℝ) / 4)) +
      3 * (B₀ : ℝ) * Real.sqrt (N : ℝ) *
        ∑ u ∈ classes (Finset.univ : Finset (Fin N)) f,
          Real.sqrt ((cls (Finset.univ : Finset (Fin N)) f u).card : ℝ) := by
    have hrc : 0 ≤ runConst R mT C_F := runConst_nonneg hCF
    have hsum : 0 ≤ ∑ u ∈ classes (Finset.univ : Finset (Fin N)) f,
        Real.sqrt ((cls (Finset.univ : Finset (Fin N)) f u).card : ℝ) :=
      Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    positivity
  have hA : (∫ ω, A ω ∂μ) ≤
      runConst R mT C_F *
          ((N : ℝ) ^ ((2 : ℝ) / 3) * ((Kc f (Finset.univ : Finset (Fin N)) : ℝ) + 1) ^ ((1 : ℝ) / 3) +
            Real.sqrt (N : ℝ) * ((Kc f (Finset.univ : Finset (Fin N)) : ℝ) + 1) ^ ((3 : ℝ) / 4)) +
        3 * (B₀ : ℝ) * Real.sqrt (N : ℝ) *
          ∑ u ∈ classes (Finset.univ : Finset (Fin N)) f,
            Real.sqrt ((cls (Finset.univ : Finset (Fin N)) f u).card : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff hRHS0).1 (hA_cost.trans hRun')
  exact (U02CM.alternate_le μ ν A (fun ξ => U02CM.time a p (Y ξ))
    hA1 (fun ξ => U02CM.time_one a p (Y ξ))).trans
    (mul_le_mul_of_nonneg_left (min_le_min hA hB) (by norm_num))

/-- Finite-horizon alternation bound via `U02T1.theorem1_min`, for any round-stopping schedule
`q` dominating both `A` and the stage-counter run time of algorithm B. Algorithm B is not
constructed as an explicit `GProg` program. -/
theorem alternate_min_fin {N M C d : ℕ} {f : Fin N → Fin M} {a : U02CM.Prices}
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass Ξ] [Finite Ω] [Finite Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {aL : LQ (Fin N) → PMF (Option (Finset (Fin N)))}
    {aG : Finset (Fin N) → Finset (Fin M) → PMF (Finset (Fin M × Finset (Fin N)))}
    {P : Prm} {R B₀ mT mC : ℕ} {C_F : ℝ}
    (A : Ω → ℝ) (Y : Ξ → U02CM.Path f true) (p : Bool)
    (hCF : 0 ≤ C_F) (hA1 : ∀ ω, 1 ≤ A ω)
    (hA_cost : ENNReal.ofReal (∫ ω, A ω ∂μ) ≤
      expCost (ansG f aL aG (rN N) mT mC) (gcost f P mT mC (rN N))
        (listProg f (Finset.univ : Finset (Fin N))))
    (hRun : I_Run f (Finset.univ : Finset (Fin N)) aL aG P R B₀ mT mC C_F)
    (hB : H_AlgB (C := C) (d := d) (a := a) ν Y p)
    {q : ℕ → ℝ} (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1)
    (hqA : ∀ j, μ.real {ω | A ω ≤ 2 ^ j} ≤ q j)
    (hqB : ∀ j, ν.real {ξ | U02CM.time a p (Y ξ) ≤ 2 ^ j} ≤ q j)
    (n : ℕ) :
    ∑ j ∈ Finset.range n, 2 * (2 : ℝ) ^ j * U02T1.reach q j ≤
      48 * min
        (runConst R mT C_F *
            ((N : ℝ) ^ ((2 : ℝ) / 3) * ((Kc f (Finset.univ : Finset (Fin N)) : ℝ) + 1) ^ ((1 : ℝ) / 3) +
              Real.sqrt (N : ℝ) * ((Kc f (Finset.univ : Finset (Fin N)) : ℝ) + 1) ^ ((3 : ℝ) / 4)) +
          3 * (B₀ : ℝ) * Real.sqrt (N : ℝ) *
            ∑ u ∈ classes (Finset.univ : Finset (Fin N)) f,
              Real.sqrt ((cls (Finset.univ : Finset (Fin N)) f u).card : ℝ))
        (U02CM.overhead N M C d * U02T1.BB N (U02CM.count f) (U02CM.roots f p)) := by
  have hcard : (Finset.univ : Finset (Fin N)).card = N := by simp
  have hRun' : expCost (ansG f aL aG (rN N) mT mC) (gcost f P mT mC (rN N))
      (listProg f (Finset.univ : Finset (Fin N))) ≤
      ENNReal.ofReal
        (runConst R mT C_F *
            ((N : ℝ) ^ ((2 : ℝ) / 3) * ((Kc f (Finset.univ : Finset (Fin N)) : ℝ) + 1) ^ ((1 : ℝ) / 3) +
              Real.sqrt (N : ℝ) * ((Kc f (Finset.univ : Finset (Fin N)) : ℝ) + 1) ^ ((3 : ℝ) / 4)) +
          3 * (B₀ : ℝ) * Real.sqrt (N : ℝ) *
            ∑ u ∈ classes (Finset.univ : Finset (Fin N)) f,
              Real.sqrt ((cls (Finset.univ : Finset (Fin N)) f u).card : ℝ)) := by
    simpa [I_Run, hcard] using hRun
  have hRHS0 : 0 ≤ runConst R mT C_F *
      ((N : ℝ) ^ ((2 : ℝ) / 3) * ((Kc f (Finset.univ : Finset (Fin N)) : ℝ) + 1) ^ ((1 : ℝ) / 3) +
        Real.sqrt (N : ℝ) * ((Kc f (Finset.univ : Finset (Fin N)) : ℝ) + 1) ^ ((3 : ℝ) / 4)) +
      3 * (B₀ : ℝ) * Real.sqrt (N : ℝ) *
        ∑ u ∈ classes (Finset.univ : Finset (Fin N)) f,
          Real.sqrt ((cls (Finset.univ : Finset (Fin N)) f u).card : ℝ) := by
    have hrc : 0 ≤ runConst R mT C_F := runConst_nonneg hCF
    have hsum : 0 ≤ ∑ u ∈ classes (Finset.univ : Finset (Fin N)) f,
        Real.sqrt ((cls (Finset.univ : Finset (Fin N)) f u).card : ℝ) :=
      Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    positivity
  have hA : (∫ ω, A ω ∂μ) ≤ _ :=
    (ENNReal.ofReal_le_ofReal_iff hRHS0).1 (hA_cost.trans hRun')
  have hIntA : 1 ≤ ∫ ω, A ω ∂μ := by
    simpa using (integral_mono (μ := μ) (integrable_const (1 : ℝ)) Integrable.of_finite hA1)
  have hIntB : 1 ≤ ∫ ξ, U02CM.time a p (Y ξ) ∂ν := by
    simpa using (integral_mono (μ := ν) (integrable_const (1 : ℝ)) Integrable.of_finite
      (fun ξ => U02CM.time_one a p (Y ξ)))
  have hmin := U02T1.theorem1_min μ ν A (fun ξ => U02CM.time a p (Y ξ))
    (fun ω => zero_le_one.trans (hA1 ω))
    (fun ξ => zero_le_one.trans (U02CM.time_one a p (Y ξ)))
    Integrable.of_finite Integrable.of_finite hIntA hIntB rfl rfl hq0 hq1 hqA hqB n
  exact hmin.trans (mul_le_mul_of_nonneg_left (min_le_min hA hB) (by norm_num))

end Alternation

section NonVacuity

/-- Arithmetic non-vacuity witness for `listing_main` at `N = 512`, `K = 1`, `R = 1`, `mT = 1`,
`C_F = 1`: verifies positivity of `numStages`, `stageBound`, `stageConst`, `runConst`, and
`U02CM.scale`, together with the promise-range inequality at `N = 512, K = 1`. -/
theorem listing_main_arith_nonvac :
    12 ≤ (512 : ℕ) ∧
    numStages 512 = 10 ∧
    0 < numStages 512 ∧
    0 < stageBound 512 ∧
    0 < stageConst 1 1 1 ∧
    0 < runConst 1 1 1 ∧
    0 < U02CM.scale 512 1 ∧
    ((1 : ℕ) : ℝ) ≤ (512 : ℝ) ^ ((2 : ℝ) / 5) ∧
    (512 : ℝ) ^ ((2 : ℝ) / 3) * ((1 : ℝ) + 1) ^ ((1 : ℝ) / 3) +
      Real.sqrt 512 * ((1 : ℝ) + 1) ^ ((3 : ℝ) / 4) ≤ 4 * U02CM.scale 512 1 := by
  have hclog : Nat.clog 2 512 = 9 := by
    rw [show (512 : ℕ) = 2 ^ 9 by norm_num]
    exact Nat.clog_pow 2 9 (by norm_num)
  have hnum : numStages 512 = 10 := by unfold numStages; omega
  have hsb : 0 < stageBound 512 := by unfold stageBound; omega
  have hsc : 0 < stageConst 1 1 1 := by unfold stageConst; norm_num
  have hrc : 0 < runConst 1 1 1 := by unfold runConst stageConst; norm_num
  have hscale : 0 < U02CM.scale 512 1 := by unfold U02CM.scale; positivity
  have hKN : ((1 : ℕ) : ℝ) ≤ (512 : ℝ) ^ ((2 : ℝ) / 5) := by
    rw [Nat.cast_one]
    exact Real.one_le_rpow (by norm_num) (by norm_num)
  have hsum : (512 : ℝ) ^ ((2 : ℝ) / 3) * ((1 : ℝ) + 1) ^ ((1 : ℝ) / 3) +
      Real.sqrt 512 * ((1 : ℝ) + 1) ^ ((3 : ℝ) / 4) ≤ 4 * U02CM.scale 512 1 := by
    simpa [U02CM.scale] using
      cor2_stage_sum (N := (512 : ℝ)) (K := (1 : ℝ)) (by norm_num) le_rfl (by simpa using hKN)
  exact ⟨by norm_num, hnum, by omega, hsb, hsc, hrc, hscale, hKN, hsum⟩

/-- Non-vacuity witness for `H_AlgB` and `alternate_min` at `N = 512` on `id : Fin 512 → Fin 512`
using the stage-counter run `U02CM.injectiveRun true` and `MeasureTheory.Measure.dirac ()`. -/
theorem alternate_min_nonvac :
    H_AlgB (C := 0) (d := 0) (a := U02CM.samplePrices 1) (MeasureTheory.Measure.dirac ())
      (U02CM.injectiveRun true) false :=
  H_AlgB_of_path (MeasureTheory.Measure.dirac ()) (U02CM.injectiveRun true) false (by norm_num)
    (by simp) U02CM.theorem1_content.1 U02CM.theorem1_content.2.1 U02CM.theorem1_content.2.2.1
    (U02CM.no_fault true)

end NonVacuity

section FailingCases

/-- Function on `Fin 512` with a single two-element collision class `{0, 1}`. -/
def fOne512 (x : Fin 512) : Fin 512 :=
  if x.val = 1 then ⟨0, by decide⟩ else x

/-- Sound deterministic level answer law for `fOne512`: returns `{0, 1}` whenever `{0, 1} ⊆ q.D`
and `2 ≤ q.s`, and `none` otherwise. -/
noncomputable def aL_fOne512 (q : LQ (Fin 512)) : PMF (Option (Finset (Fin 512))) :=
  if ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin 512)) ⊆ q.D ∧ 2 ≤ q.s then
    PMF.pure (some ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin 512)))
  else PMF.pure none

/-- Exact deterministic Grover answer law for `fOne512`. -/
noncomputable def aG_fOne512 (D : Finset (Fin 512)) (U : Finset (Fin 512)) :
    PMF (Finset (Fin 512 × Finset (Fin 512))) :=
  PMF.pure (groverAns D fOne512 U)

theorem groverSpec_aG_fOne512 (δ : ℝ≥0∞) : GroverSpec fOne512 aG_fOne512 δ := by
  intro D U
  unfold aG_fOne512
  rw [PMF.toOuterMeasure_pure_apply]
  simp

theorem sound_pair01_fOne512 {D : Finset (Fin 512)} {s : ℕ}
    (hsub : ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin 512)) ⊆ D) (hs : 2 ≤ s) :
    Sound fOne512 D s ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin 512)) := by
  refine ⟨hsub, ⟨⟨⟨0, by decide⟩, by simp⟩, ?_⟩, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨⟨1, by decide⟩, by simp, by decide, by simp [fOne512]⟩
    · exact ⟨⟨0, by decide⟩, by simp, by decide, by simp [fOne512]⟩
  · rw [Finset.card_pair (by decide)]
    exact hs

theorem levelSound_aL_fOne512 : LevelSound fOne512 aL_fOne512 := by
  intro q X hne
  unfold aL_fOne512 at hne
  split_ifs at hne with h
  · simp only [PMF.pure_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not,
      Option.some.injEq] at hne
    subst hne
    exact sound_pair01_fOne512 h.1 h.2
  · simp [PMF.pure_apply] at hne

theorem phaseSearchSpec_aL_fOne512 : PhaseSearchSpec fOne512 aL_fOne512 := by
  classical
  intro D s i hε0 _ _
  have hcnt : 0 < markedCount D fOne512 s := by
    by_contra hc
    have h0 : markedCount D fOne512 s = 0 := by omega
    unfold markedFrac at hε0
    rw [h0, Nat.cast_zero, zero_div] at hε0
    exact lt_irrefl 0 hε0
  obtain ⟨S, hS⟩ := Finset.card_pos.1 hcnt
  have hSmem := (Finset.mem_filter.1 hS).1
  have hSmark : Marked fOne512 S := (Finset.mem_filter.1 hS).2
  obtain ⟨hSD, hScard⟩ := Finset.mem_powersetCard.1 hSmem
  obtain ⟨x, hxS, y, hyS, hxy, hfeq⟩ := hSmark
  have h01 : ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin 512)) ⊆ S := by
    have hcases : (x = ⟨0, by decide⟩ ∧ y = ⟨1, by decide⟩) ∨
        (x = ⟨1, by decide⟩ ∧ y = ⟨0, by decide⟩) := by
      unfold fOne512 at hfeq
      by_cases hx1 : x.val = 1 <;> by_cases hy1 : y.val = 1
      · exact absurd (Fin.ext (hx1.trans hy1.symm)) hxy
      · simp only [hx1, hy1, ↓reduceIte] at hfeq
        exact Or.inr ⟨Fin.ext hx1, hfeq.symm⟩
      · simp only [hx1, hy1, ↓reduceIte] at hfeq
        exact Or.inl ⟨hfeq, Fin.ext hy1⟩
      · simp only [hx1, hy1, ↓reduceIte] at hfeq
        exact absurd hfeq hxy
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hz with rfl | rfl <;> assumption
  have hsub : ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin 512)) ⊆ D := h01.trans hSD
  have hs2 : 2 ≤ s := by
    have := Finset.card_le_card h01
    rw [Finset.card_pair (by decide), hScard] at this
    exact this
  unfold aL_fOne512
  rw [ite_eq_left ⟨hsub, hs2⟩]
  simp [PMF.pure_apply]

private theorem chain_expCost_ge_first {Q : Type} {R : Q → Type} {σ : Type}
    (ans : (q : Q) → PMF (R q)) (cost : Q → ℕ)
    (step : ℕ → σ → Prog Q R σ) (x₀ : σ) :
    ∀ n : ℕ, 1 ≤ n → expCost ans cost (step 0 x₀) ≤ expCost ans cost (chain step x₀ n)
  | 0, hn => by omega
  | 1, _ => by simp [chain, Prog.bind]
  | n + 2, _ => by
    rw [chain, expCost_bind]
    exact (chain_expCost_ge_first ans cost step x₀ (n + 1) (by omega)).trans le_self_add

private theorem lawOut_embed_eq {α β γ : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (rr : ℕ → ℕ) (mT mC : ℕ) (p : Prog (LQ α) (LR α) γ) :
    lawOut (ansG f aL aG rr mT mC) (embed p : GProg α β γ) = lawOut aL p := by
  induction p with
  | pure a => rfl
  | query q k ih =>
    simp only [embed, lawOut, ansG]
    congr 1
    funext r
    exact ih r

private theorem expCost_query_test {α β γ : Type} [DecidableEq α] [DecidableEq β]
    (ans : (q : GQ α β) → PMF (GR α β q)) (cost : GQ α β → ℕ)
    (D : Finset α) (i : ℕ) (k : Bool → GProg α β γ) :
    expCost ans cost (Prog.query (GQ.test D i) k) =
      ∑' ok : Bool, ans (GQ.test D i) ok *
        ((cost (GQ.test D i) : ℝ≥0∞) + expCost ans cost (k ok)) :=
  expCost_query ans cost (GQ.test D i) k

private theorem expCost_query_setup {α β γ : Type} [DecidableEq α] [DecidableEq β]
    (ans : (q : GQ α β) → PMF (GR α β q)) (cost : GQ α β → ℕ)
    (D : Finset α) (i : ℕ) (k : GR α β (GQ.setup D i) → GProg α β γ) :
    expCost ans cost (Prog.query (GQ.setup D i) k) =
      ∑' u : Unit, ans (GQ.setup D i) u *
        ((cost (GQ.setup D i) : ℝ≥0∞) + expCost ans cost (k u)) := by
  rw [expCost_query]; rfl

private theorem expCost_query_grover {α β γ : Type} [DecidableEq α] [DecidableEq β]
    (ans : (q : GQ α β) → PMF (GR α β q)) (cost : GQ α β → ℕ)
    (D : Finset α) (U : Finset β) (k : GR α β (GQ.grover D U) → GProg α β γ) :
    expCost ans cost (Prog.query (GQ.grover D U) k) =
      ∑' T : Finset (β × Finset α), ans (GQ.grover D U) T *
        ((cost (GQ.grover D U) : ℝ≥0∞) + expCost ans cost (k T)) := by
  rw [expCost_query]; rfl

/-- **Failing case for `listing_main` (ii): inflated Grover price.**
On `fOne512 : Fin 512 → Fin 512`, keeping `H_Radix P 1`, `I_Level fOne512 aL_fOne512`, and
`GroverSpec fOne512 aG_fOne512 δ` valid while inflating the Grover price `P.B` above `B₀ = 1`
violates `H_BBHT` and causes the expected cost of `listProg fOne512 Finset.univ` to exceed the
`I_Run` bound for `R = 1, B₀ = 1, mT = 1, mC = 1, C_F = 1`. -/
theorem listing_main_needs_grover_price (δ : ℝ≥0∞) :
    ∃ P : Prm,
      H_Radix P 1 ∧
      I_Level fOne512 aL_fOne512 ∧
      GroverSpec fOne512 aG_fOne512 δ ∧
      ¬ H_BBHT fOne512 aG_fOne512 P 1 δ ∧
      ¬ I_Run fOne512 (Finset.univ : Finset (Fin 512)) aL_fOne512 aG_fOne512 P 1 1 1 1 1 := by
  set D0 : Finset (Fin 512) := Finset.univ
  have h512 : D0.card = 512 := Finset.card_univ.trans (Fintype.card_fin 512)
  set r := rN 512 0
  have hlt1 : (1 : ℝ) < (512 : ℝ) ^ ((2 : ℝ) / 3) :=
    Real.one_lt_rpow (by norm_num) (by norm_num)
  have hrg := rg_bounds (N := (512 : ℝ)) (g := (1 : ℝ)) (by norm_num) le_rfl hlt1
  have hr2 : 2 ≤ r := by
    unfold r rN
    rw [pow_zero]
    exact Nat.le_floor (by exact_mod_cast hrg.1)
  have hr128 : r ≤ 128 := by
    unfold r rN
    rw [pow_zero]
    refine Nat.floor_le_of_le ?_
    simp only [Nat.cast_ofNat]
    linarith [hrg.2.1]
  have hmf_lt1 : markedFrac fOne512 D0 r < 1 := by
    set S0 : Finset (Fin 512) := D0.filter fun x => 2 ≤ x.val ∧ x.val < r + 2
    have hS0_card : S0.card = r := by
      have hbij : S0 = (Finset.range r).attach.image (fun k => (⟨k.1 + 2, by
          have := Finset.mem_range.1 k.2; omega⟩ : Fin 512)) := by
        ext x
        simp only [S0, D0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩
          exact ⟨x.val - 2, by omega, Fin.ext (by dsimp only; omega)⟩
        · rintro ⟨k, hk, rfl⟩
          dsimp only
          omega
      rw [hbij, Finset.card_image_of_injective]
      · rw [Finset.card_attach, Finset.card_range]
      · intro a b hab
        apply Subtype.ext
        have := congrArg Fin.val hab
        dsimp only at this
        omega
    have hS0_mem : S0 ∈ D0.powersetCard r :=
      Finset.mem_powersetCard.2 ⟨Finset.filter_subset _ _, hS0_card⟩
    have hS0_unmarked : ¬ Marked fOne512 S0 := by
      rintro ⟨x, hx, y, hy, hxy, hfeq⟩
      have hx2 : 2 ≤ x.val := (Finset.mem_filter.1 hx).2.1
      have hy2 : 2 ≤ y.val := (Finset.mem_filter.1 hy).2.1
      unfold fOne512 at hfeq
      rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hfeq
      exact hxy hfeq
    have hlt_card : markedCount D0 fOne512 r < (D0.powersetCard r).card := by
      unfold markedCount
      exact Finset.card_lt_card
        ((@Finset.filter_ssubset _ (Marked fOne512) (fun _ => Classical.propDecidable _)
          (D0.powersetCard r)).2 ⟨S0, hS0_mem, hS0_unmarked⟩)
    rw [Finset.card_powersetCard] at hlt_card
    have hch_pos : (0 : ℝ) < (D0.card.choose r : ℝ) := by
      have : 0 < D0.card.choose r := Nat.choose_pos (by omega)
      exact_mod_cast this
    unfold markedFrac
    rw [div_lt_one hch_pos]
    exact_mod_cast hlt_card
  set p := min 1 (max 0 (markedFrac fOne512 D0 r))
  have hp_lt1 : p < 1 := lt_of_le_of_lt (min_le_right _ _) (max_lt (by norm_num) hmf_lt1)
  set pPass : ℝ := (1 - p) ^ (1 : ℕ)
  have hpPass_pos : 0 < pPass := pow_pos (by linarith) 1
  have htest_ge : ENNReal.ofReal pPass ≤ testLaw (markedFrac fOne512 D0 r) 1 true := by
    have h1 : ENNReal.ofReal pPass ≤ (testLaw (markedFrac fOne512 D0 r) 1).toOuterMeasure {true} := by
      rw [testLaw_outer]
      refine ENNReal.ofReal_le_ofReal ?_
      have h0mem : 0 ∈ (Finset.range (1 + 1)).filter (fun k => decide (1000 * k ≤ 1) = true) := by
        simp
      have hle := Finset.single_le_sum (f := fun k => binomW 1 k p)
        (fun k _ => binomW_nonneg (le_min zero_le_one (le_max_left _ _)) (min_le_left _ _) 1 k) h0mem
      simpa [binomW, pPass] using hle
    simpa [PMF.toOuterMeasure_apply_singleton] using h1
  set Bnd : ℝ := runConst 1 1 1 *
      ((D0.card : ℝ) ^ ((2 : ℝ) / 3) * ((Kc fOne512 D0 : ℝ) + 1) ^ ((1 : ℝ) / 3) +
        Real.sqrt (D0.card : ℝ) * ((Kc fOne512 D0 : ℝ) + 1) ^ ((3 : ℝ) / 4)) +
    3 * ((1 : ℕ) : ℝ) * Real.sqrt (D0.card : ℝ) *
      ∑ u ∈ classes D0 fOne512, Real.sqrt ((cls D0 fOne512 u).card : ℝ)
  have hBnd0 : 0 ≤ Bnd := by
    have hrc : 0 ≤ runConst 1 1 1 := runConst_nonneg (by norm_num)
    have hsum : 0 ≤ ∑ u ∈ classes D0 fOne512, Real.sqrt ((cls D0 fOne512 u).card : ℝ) :=
      Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    have h1 : 0 ≤ ((D0.card : ℝ) ^ ((2 : ℝ) / 3)) * (((Kc fOne512 D0 : ℝ) + 1) ^ ((1 : ℝ) / 3)) :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.rpow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) _)
    have h2 : 0 ≤ Real.sqrt (D0.card : ℝ) * (((Kc fOne512 D0 : ℝ) + 1) ^ ((3 : ℝ) / 4)) :=
      mul_nonneg (Real.sqrt_nonneg _)
        (Real.rpow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) _)
    exact add_nonneg (mul_nonneg hrc (add_nonneg h1 h2))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)) hsum)
  obtain ⟨B, hB⟩ := exists_nat_gt (max (Bnd / pPass) 1)
  have hBp : Bnd < pPass * (B : ℝ) := by
    have h1 : Bnd / pPass < (B : ℝ) := lt_of_le_of_lt (le_max_left _ _) hB
    rw [div_lt_iff₀ hpPass_pos] at h1
    linarith
  have hB1 : (1 : ℝ) < (B : ℝ) := lt_of_le_of_lt (le_max_right _ _) hB
  refine ⟨⟨1, B, 1, 1⟩, ⟨le_rfl, le_rfl⟩, ⟨phaseSearchSpec_aL_fOne512, levelSound_aL_fOne512⟩,
    groverSpec_aG_fOne512 δ, ?_, ?_⟩
  · intro hBBHT
    have : (B : ℝ) ≤ 1 := by exact_mod_cast hBBHT.2
    linarith
  · intro hRun
    set P : Prm := ⟨1, B, 1, 1⟩
    set ans := ansG fOne512 aL_fOne512 aG_fOne512 (rN D0.card) 1 1
    set cost := gcost fOne512 P 1 1 (rN D0.card)
    have hstep := chain_expCost_ge_first ans cost
      (fun i y => stage fOne512 D0.card i y) (St.init D0) (Nat.clog 2 D0.card + 1) (by omega)
    have hIst1 : 1 ≤ Ist 512 r := by unfold Ist; omega
    obtain ⟨I', hI'⟩ : ∃ I', Ist 512 r = I' + 1 := ⟨Ist 512 r - 1, by omega⟩
    set X0 : Finset (Fin 512) := {⟨0, by decide⟩, ⟨1, by decide⟩}
    have haL1 : aL_fOne512 ⟨D0, r, 1⟩ = PMF.pure (some X0) := by
      unfold aL_fOne512
      rw [ite_eq_left ⟨Finset.subset_univ _, hr2⟩]
    have hsp_law : lawOut ans (searchP D0 r (Ist 512 r)) = PMF.pure (some X0) := by
      rw [searchP, hI', lawOut_bind, lawOut_embed_eq]
      simp only [searchLoop, lawOut, haL1, PMF.pure_bind]
    have hgrover_ge : B ≤ gcost fOne512 P 1 1 (rN D0.card) (GQ.grover D0 (X0.image fOne512)) := by
      dsimp only [P]
      unfold gcost
      exact Nat.le_mul_of_pos_right B (by omega)
    have hstage0 : ENNReal.ofReal pPass * (B : ℝ≥0∞) ≤
        expCost ans cost (stage fOne512 D0.card 0 (St.init D0)) := by
      have hnotscan : ¬ (D0.card < 12 ∨ ¬ ((2 ^ 0) ^ 3 < D0.card ^ 2)) := by rw [h512]; omega
      rw [stage, ite_eq_right (by simp [St.init]), ite_eq_right hnotscan, expCost_query_test]
      refine le_trans ?_ (ENNReal.le_tsum true)
      dsimp only [St.init]
      refine mul_le_mul' (by
        change ENNReal.ofReal pPass ≤ testLaw (markedFrac fOne512 D0 (rN D0.card 0)) 1 true
        rw [h512]
        exact htest_ge) ?_
      refine le_trans ?_ le_add_self
      rw [ite_eq_left rfl, expCost_query_setup]
      have hset1 : ans (GQ.setup D0 0) () = 1 := by
        change PMF.pure () () = 1
        exact PMF.pure_apply_self ()
      refine le_trans ?_ (ENNReal.le_tsum ())
      rw [hset1, one_mul]
      refine le_trans ?_ le_add_self
      have h20 : 2 * 2 ^ 0 = 1 + 1 := by norm_num
      rw [h20, findLoop, expCost_bind]
      refine le_trans ?_ le_add_self
      have hlaw' : lawOut ans (searchP D0 (rN D0.card 0) (Ist D0.card (rN D0.card 0))) =
          PMF.pure (some X0) := by
        rw [h512]
        exact hsp_law
      refine le_trans ?_ (ENNReal.le_tsum (some X0))
      dsimp only
      rw [hlaw', PMF.pure_apply_self, one_mul]
      rw [expCost_query_grover]
      refine le_trans ?_ (ENNReal.le_tsum (groverAns D0 fOne512 (X0.image fOne512)))
      have hgr1 : ans (GQ.grover D0 (X0.image fOne512)) (groverAns D0 fOne512 (X0.image fOne512)) = 1 := by
        change aG_fOne512 D0 (X0.image fOne512) (groverAns D0 fOne512 (X0.image fOne512)) = 1
        unfold aG_fOne512
        exact PMF.pure_apply_self _
      rw [hgr1, one_mul]
      exact ((by exact_mod_cast hgrover_ge : (B : ℝ≥0∞) ≤
        (cost (GQ.grover D0 (X0.image fOne512)) : ℝ≥0∞))).trans le_self_add
    have hcontra : ENNReal.ofReal (pPass * (B : ℝ)) ≤ ENNReal.ofReal Bnd := by
      rw [ENNReal.ofReal_mul hpPass_pos.le, ENNReal.ofReal_natCast]
      exact (hstage0.trans hstep).trans hRun
    rw [ENNReal.ofReal_le_ofReal_iff hBnd0] at hcontra
    linarith

/-- Query model dropping `U02C2.ZeroQuery` at `(N, M, T) = (2, 4, 0)` while vacuously satisfying
`H_LZ` for all `M ≥ 5`. -/
def dropZeroAdm : U02C2.AlgModel := fun N M T law =>
  N = 2 ∧ M = 4 ∧ T = 0 ∧ law = fun f => PMF.pure (U02C2.classes f)

/-- **Failing case for `listing_main` (iv): dropping `U02C2.ZeroQuery`.**
`dropZeroAdm` satisfies `H_LZ` and the fixed-probability random-function lower bound with constant
`1`, yet violates both `U02C2.ZeroQuery` and `U02C2.Cor2Lower`. -/
theorem listing_main_needs_zeroQuery :
    H_LZ dropZeroAdm ∧
    U02C2.LiuZhandry dropZeroAdm 1 ∧
    ¬ U02C2.ZeroQuery dropZeroAdm ∧
    ¬ U02C2.Cor2Lower dropZeroAdm := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p₀ _
    refine ⟨1, 5, zero_lt_one, ?_⟩
    intro N M _ j T law hM _ hA _
    rcases hA with ⟨_, hM4, _, _⟩
    omega
  · refine ⟨zero_lt_one, ?_⟩
    intro N M _ j T law hN _ _ _ hA _
    rcases hA with ⟨hN2, _, _, _⟩
    omega
  · intro hzero
    have hA : dropZeroAdm 2 4 0 (fun f => PMF.pure (U02C2.classes f)) := ⟨rfl, rfl, rfl, rfl⟩
    let fconst : Fin 2 → Fin 4 := fun _ => ⟨0, by decide⟩
    let finj : Fin 2 → Fin 4 := fun x => ⟨x.val, by omega⟩
    have heq := hzero 2 4 _ hA fconst finj
    have hval : (PMF.pure (U02C2.classes fconst) : PMF (U02C2.Out 2)) (U02C2.classes fconst) =
        (PMF.pure (U02C2.classes finj) : PMF (U02C2.Out 2)) (U02C2.classes fconst) :=
      congrArg (fun p => p (U02C2.classes fconst)) heq
    have hne : U02C2.classes fconst ≠ U02C2.classes finj := by
      intro hcl
      have hmem : (Finset.univ : Finset (Fin 2)) ∈ U02C2.classes fconst := by
        unfold U02C2.classes
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_image.2 ⟨⟨0, by decide⟩, Finset.mem_image.2 ⟨⟨0, by decide⟩,
          Finset.mem_univ _, rfl⟩, ?_⟩, by simp⟩
        ext x; simp [fconst]
      rw [hcl] at hmem
      simp only [U02C2.classes, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
        true_and] at hmem
      obtain ⟨⟨v, _, hv⟩, _⟩ := hmem
      have hf0 : finj ⟨0, by decide⟩ = v :=
        (Finset.mem_filter.1 ((Finset.ext_iff.1 hv ⟨0, by decide⟩).2 (Finset.mem_univ _))).2
      have hf1 : finj ⟨1, by decide⟩ = v :=
        (Finset.mem_filter.1 ((Finset.ext_iff.1 hv ⟨1, by decide⟩).2 (Finset.mem_univ _))).2
      have : (finj ⟨0, by decide⟩).val = (finj ⟨1, by decide⟩).val :=
        congrArg Fin.val (hf0.trans hf1.symm)
      simp [finj] at this
    simp [PMF.pure_apply, hne] at hval
  · rintro ⟨c₁, hc₁, h⟩
    have : NeZero (4 : ℕ) := ⟨by norm_num⟩
    have hA : dropZeroAdm 2 4 0 (fun f => PMF.pure (U02C2.classes f)) := ⟨rfl, rfl, rfl, rfl⟩
    have hbound := h 2 4 1 0 (fun f => PMF.pure (U02C2.classes f)) (by norm_num) le_rfl
      (by simpa using Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 2 / 5))
      (by norm_num) hA (fun f _ => by simp [PMF.pure_apply]; norm_num)
    have hpos : (0 : ℝ) < c₁ * ((2 : ℝ) ^ ((2 : ℝ) / 3) * (1 : ℝ) ^ ((1 : ℝ) / 3)) := by
      positivity
    simp only [Nat.cast_zero, Nat.cast_ofNat, Nat.cast_one] at hbound
    linarith

end FailingCases

end U02C10
