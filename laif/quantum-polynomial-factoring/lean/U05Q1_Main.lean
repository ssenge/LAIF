import U05Q1_Average
import U05D_Main

/-!
# Theorem 1(c) with logarithmic retries and vanishing exceptional density

Lean: cost model with named primitive costs.

With constant per-run success probability `c0` in `(0, 1)` ([1, Proposition 2,
Algorithm 1]), running `retries c0 n` retries (`⌈log₂ n⌉` at `c0 = 1/2`)
forces the residual failure probability below `1 / n <= n ^ (-1/3)` on all
good inputs (`decay_log`). Combining this with the balanced fallback bound of
Theorem 1(b) gives total expected cost `n ^ (1 + η n) * (fieldLog q) ^ D`
with `η -> 0` on all good inputs and exceptional density tending to zero
uniformly in the prime power `q`.
-/

namespace U05Q1
open U05C2 U05CM U05Z U05B U05D Filter Topology

/-- Theorem 1(c) for `0 <= γ <= 1/2` with logarithmic retries for any constant
per-run success lower bound `c0` in `(0, 1)`. The residual failure probability
decays as `1 / n <= n ^ (-1/3)` via `decay_log`, and the exceptional density
tends to zero uniformly in `q`. -/
theorem theorem1c_log_c0 {γ c0 : ℝ} (hγ : 0 ≤ γ) (hh : γ ≤ 1 / 2)
    (hc0 : 0 < c0) (hc1 : c0 < 1)
    (P : Prims) (E : ℕ → ℕ → ℝ → ℝ) (c : ℕ) (hx : Extraction γ E)
    (ho : OrderBound P) (hs : StepBound P) (hf : FactorOrderBound P) (hq : SqEdfBound P)
    (S : Stage) {G : GoodSets} (hS : AverageOnV S G) (hcs : ConstSuccess S G c0) :
    TypicalOnN G S (retries c0) (residualN S (retries c0)) (balanced γ P E c) :=
  combineN (retries c0) hS (decay_log hc0 hc1 hcs)
    (balanced_bound hγ hh P E c hx ho hs hf hq)

/-- Theorem 1(c) for `0 <= γ <= 1/2` with `⌈log₂ n⌉` retries and per-run
success probability at least `1/2` on the good inputs. Both the exponent error
and the exceptional density tend to zero uniformly in the prime power `q`. -/
theorem theorem1c_log {γ : ℝ} (hγ : 0 ≤ γ) (hh : γ ≤ 1 / 2)
    (P : Prims) (E : ℕ → ℕ → ℝ → ℝ) (c : ℕ) (hx : Extraction γ E)
    (ho : OrderBound P) (hs : StepBound P) (hf : FactorOrderBound P) (hq : SqEdfBound P)
    (S : Stage) {G : GoodSets} (hS : AverageOnV S G) (hcs : ConstSuccess S G (1 / 2)) :
    TypicalOnN G S (fun n => ⌈Real.logb 2 n⌉₊)
      (residualN S (fun n => ⌈Real.logb 2 n⌉₊)) (balanced γ P E c) := by
  have hr : retries (1 / 2) = fun n : ℕ => ⌈Real.logb 2 n⌉₊ := funext retries_half
  rw [← hr]
  exact theorem1c_log_c0 hγ hh (by norm_num) (by norm_num) P E c hx ho hs hf hq S hS hcs

/-- Theorem 1(c) with logarithmic retries derived directly from [1, Theorem 4]
(`ShapeTail S.order`), the small-order cost bound `SmallOrderCost S`, and
constant per-run success `c0` in `(0, 1)`. -/
theorem theorem1c_log_c0_of_shapeTail {γ c0 : ℝ} (hγ : 0 ≤ γ) (hh : γ ≤ 1 / 2)
    (hc0 : 0 < c0) (hc1 : c0 < 1)
    (P : Prims) (E : ℕ → ℕ → ℝ → ℝ) (c : ℕ) (hx : Extraction γ E)
    (ho : OrderBound P) (hs : StepBound P) (hf : FactorOrderBound P) (hq : SqEdfBound P)
    (S : Stage) (htail : ShapeTail S.order) (hcost : SmallOrderCost S)
    (hcs : ConstSuccess S (goodOfShape S.order) c0) :
    TypicalOnN (goodOfShape S.order) S (retries c0)
      (residualN S (retries c0)) (balanced γ P E c) :=
  theorem1c_log_c0 hγ hh hc0 hc1 P E c hx ho hs hf hq S
    (averageOnV_of_shapeTail htail hcost) hcs

/-- Theorem 1(c) with `⌈log₂ n⌉` retries derived directly from [1, Theorem 4]
(`ShapeTail S.order`), `SmallOrderCost S`, and per-run success at least `1/2`. -/
theorem theorem1c_log_of_shapeTail {γ : ℝ} (hγ : 0 ≤ γ) (hh : γ ≤ 1 / 2)
    (P : Prims) (E : ℕ → ℕ → ℝ → ℝ) (c : ℕ) (hx : Extraction γ E)
    (ho : OrderBound P) (hs : StepBound P) (hf : FactorOrderBound P) (hq : SqEdfBound P)
    (S : Stage) (htail : ShapeTail S.order) (hcost : SmallOrderCost S)
    (hcs : ConstSuccess S (goodOfShape S.order) (1 / 2)) :
    TypicalOnN (goodOfShape S.order) S (fun n => ⌈Real.logb 2 n⌉₊)
      (residualN S (fun n => ⌈Real.logb 2 n⌉₊)) (balanced γ P E c) :=
  theorem1c_log hγ hh P E c hx ho hs hf hq S
    (averageOnV_of_shapeTail htail hcost) hcs

theorem halfStage_constSuccess : ConstSuccess halfStage allInputs (1 / 2) := by
  intro n q _ _ x _
  change (1 / 2 : ℝ) ≤ 1 - 1 / 2 ∧ (1 - 1 / 2 : ℝ) ≤ 1
  norm_num

theorem halfStage_averageOnV : AverageOnV halfStage allInputs :=
  averageOnV_of_averageOn (split_average (f := fun _ => 1 / 2) (fun _ _ => by norm_num))

/-- Non-vacuity witness for `theorem1c_log`: at `pc1 = 1/2` (`halfStage`),
`unitCosts` and `checked (trial (1/2))`, all hypotheses hold simultaneously
and the conclusion holds for both `powerCharge` and `balanced (1/2)`. -/
theorem theorem1c_log_content :
    OrderBound unitCosts ∧ StepBound unitCosts ∧ FactorOrderBound unitCosts ∧
    SqEdfBound unitCosts ∧ Extraction (1 / 2) (checked (trial (1 / 2))) ∧
    ShapeTail halfStage.order ∧
    AverageOnV halfStage allInputs ∧
    ConstSuccess halfStage allInputs (1 / 2) ∧
    DecayN allInputs (residualN halfStage (fun n => ⌈Real.logb 2 n⌉₊)) ∧
    WorstBound powerCharge ∧
    TypicalOnN allInputs halfStage (fun n => ⌈Real.logb 2 n⌉₊)
      (residualN halfStage (fun n => ⌈Real.logb 2 n⌉₊)) powerCharge ∧
    TypicalOnN allInputs halfStage (fun n => ⌈Real.logb 2 n⌉₊)
      (residualN halfStage (fun n => ⌈Real.logb 2 n⌉₊))
      (balanced (1 / 2) unitCosts (checked (trial (1 / 2))) 1) := by
  obtain ⟨ho, hs, hf, hq⟩ := unit_bounds
  have hx := checked_extraction (by norm_num : (0 : ℝ) < 1 / 2) (trial_bound (1 / 2))
  have htail : ShapeTail halfStage.order := split_tail
  have havg : AverageOnV halfStage allInputs := halfStage_averageOnV
  have hcs : ConstSuccess halfStage allInputs (1 / 2) := halfStage_constSuccess
  have hr : retries (1 / 2) = fun n : ℕ => ⌈Real.logb 2 n⌉₊ := funext retries_half
  have hd : DecayN allInputs (residualN halfStage (fun n => ⌈Real.logb 2 n⌉₊)) := by
    rw [← hr]
    exact decay_log (by norm_num) (by norm_num) hcs
  have hγ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  exact ⟨ho, hs, hf, hq, hx, htail, havg, hcs, hd, power_bound,
    combineN (fun n => ⌈Real.logb 2 n⌉₊) havg hd power_bound,
    theorem1c_log hγ le_rfl unitCosts _ 1 hx ho hs hf hq halfStage havg hcs⟩

/-- Failing case for constant retry counts: at per-run success `1 / 2`, every
fixed `r : ℕ` fails `Decay` because `(1 / 2) ^ (r + 1) > n ^ (-1 / 3)` for
`n = 2 ^ (3 * (r + 2))`. -/
theorem halfStage_no_const_decay (r : ℕ) :
    ¬ Decay allInputs (residual halfStage r) := by
  intro hd
  let n : ℕ := 2 ^ (3 * (r + 2))
  have hn : 1 ≤ n := one_le_pow₀ (by norm_num : 1 ≤ (2 : ℕ))
  let x : Fin n → Fin 2 := fun _ => 0
  have hle := (hd n 2 hn Nat.prime_two.isPrimePow x (Finset.mem_univ x)).2
  have hres : U05D.residual halfStage r n 2 x = (1 / 2 : ℝ) ^ (r + 1) := by
    simp only [U05D.residual, halfStage, splitStage]
    norm_num
  have hrhs : (n : ℝ) ^ (-(1 / 3 : ℝ)) = (1 / 2 : ℝ) ^ (r + 2) := by
    change ((2 ^ (3 * (r + 2)) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) = (1 / 2 : ℝ) ^ (r + 2)
    push_cast
    rw [← Real.rpow_natCast (2 : ℝ) (3 * (r + 2)),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : ((3 * (r + 2) : ℕ) : ℝ) * (-(1 / 3 : ℝ)) = -((r + 2 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
      div_pow, one_pow, one_div]
  rw [hres, hrhs] at hle
  have hstep : (1 / 2 : ℝ) ^ (r + 2) = (1 / 2 : ℝ) ^ (r + 1) * (1 / 2) :=
    pow_succ (1 / 2 : ℝ) (r + 1)
  rw [hstep] at hle
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (r + 1) := by positivity
  linarith

/-- Stage on split inputs with vanishing per-run success probability `1 / n`. -/
noncomputable def invStage : Stage where
  order := splitShape
  params := fun n _ _ => { P0 with pc1 := 1 / (n : ℝ) }
  cost := fun _ _ _ _ _ _ => 1

theorem invStage_constSuccess_zero : ConstSuccess invStage allInputs 0 := by
  intro n q hn _ x _
  change (0 : ℝ) ≤ 1 / (n : ℝ) ∧ 1 / (n : ℝ) ≤ 1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  exact ⟨by positivity, (div_le_one hn0).mpr hn1⟩

theorem invStage_averageOnV : AverageOnV invStage allInputs := by
  refine ⟨fun _ => 0, fun n _ => (n : ℝ), tendsto_const_nhds, Bnd.nat, ?_⟩
  intro n q hn _
  refine ⟨by simp [outside, allInputs], ?_⟩
  intro x _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hcut : ¬ 2 ^ precision n < 1 :=
    not_lt.mpr (one_le_pow₀ (by norm_num : 1 ≤ (2 : ℕ)))
  have hp : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have hp1 : 1 / (n : ℝ) ≤ 1 := (div_le_one hn0).mpr hn1
  refine ⟨?_, hp, hp1, zero_le_one, ?_⟩
  · intro hx
    exact hcut (Finset.mem_filter.mp hx).2
  change repeatCost (1 / (n : ℝ)) 1 ≤ (n : ℝ)
  rw [repeatCost_eq hp hp1]
  have hinv : (1 : ℝ) / (1 / (n : ℝ)) = (n : ℝ) := by field_simp
  exact hinv.le

/-- Failing case for `c0 = 0`: with per-run success `1 / n`, `ConstSuccess`
holds at `c0 = 0` (together with `AverageOnV`), yet `retries (1 / 2)` fails
`DecayN` at `n = 8`. -/
theorem invStage_no_decay_log :
    ¬ DecayN allInputs (residualN invStage (retries (1 / 2))) := by
  intro hd
  have hle := (hd 8 2 (by norm_num) Nat.prime_two.isPrimePow
    (fun _ => 0) (Finset.mem_univ _)).2
  have hlog8 : Real.logb 2 ((8 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by
    rw [show ((8 : ℕ) : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  have hr8 : retries (1 / 2) 8 = 3 := by
    rw [retries_half, hlog8]
    exact Nat.ceil_natCast 3
  have hres : residualN invStage (retries (1 / 2)) 8 2 (fun _ => 0) = (7 / 8 : ℝ) ^ 4 := by
    simp only [residualN, invStage, hr8]
    norm_num
  have hrhs : ((8 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) = 1 / 2 := by
    rw [show ((8 : ℕ) : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
      ← Real.rpow_natCast (2 : ℝ) 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : ((3 : ℕ) : ℝ) * (-(1 / 3 : ℝ)) = (-1 : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg_one, one_div]
  rw [hres, hrhs] at hle
  norm_num at hle

end U05Q1
