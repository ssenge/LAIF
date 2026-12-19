import Mathlib
import U11M7_Run

/-!
# A Chernoff bound for an adaptive keeping procedure over independent runs

For independent runs with values in a countable discrete space, a procedure that keeps a run
whenever a success event of conditional probability at least `p` occurs, as long as fewer
than `i` runs are kept, keeps `i` runs except with probability at most `2^i (1 - p/2)^T` after
`T` runs.
-/

open MeasureTheory
open scoped ENNReal

namespace U11M7

section Abstract

variable {E : Type*} [MeasurableSpace E]

/-- The state after `t` runs, folding a step function over a sequence of run values. -/
def foldS {S : Type*} (s0 : S) (step : S → E → S) : (t : ℕ) → (Fin t → E) → S
  | 0, _ => s0
  | t + 1, y => step (foldS s0 step t (fun j => y j.castSucc)) (y (Fin.last t))

lemma foldS_snoc {S : Type*} (s0 : S) (step : S → E → S) (t : ℕ) (b : Fin t → E) (a : E) :
    foldS s0 step (t + 1) (Fin.snoc b a) = step (foldS s0 step t b) a := by
  simp [foldS]

lemma foldS_inv {S : Type*} (s0 : S) (step : S → E → S) (Inv : S → Prop) (hInv0 : Inv s0)
    (hInvs : ∀ κ a, Inv κ → Inv (step κ a)) : ∀ t (y : Fin t → E), Inv (foldS s0 step t y) := by
  intro t
  induction t with
  | zero => intro y; simpa [foldS] using hInv0
  | succ t ih => intro y; exact hInvs _ _ (ih _)

lemma foldS_comp {F : Type*} {S : Type*} (s0 : S) (step : S → E → S) (f : F → E) :
    ∀ t (w : Fin t → F), foldS s0 (fun κ a => step κ (f a)) t w = foldS s0 step t (fun j => f (w j))
  | 0, _ => rfl
  | t + 1, w => by
    simp only [foldS]
    rw [foldS_comp s0 step f t]

/-- Splitting the product measure of `t + 1` runs into the first `t` runs and the last run. -/
lemma lintegral_pi_succ (ν : Measure E) [IsProbabilityMeasure ν] (t : ℕ)
    (F : (Fin (t + 1) → E) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ y, F y ∂(Measure.pi fun _ : Fin (t + 1) => ν) =
      ∫⁻ b, ∫⁻ a, F (Fin.snoc b a) ∂ν ∂(Measure.pi fun _ : Fin t => ν) := by
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) => ν) (Fin.last t)
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) => E) (Fin.last t) with he
  have h1 : ∫⁻ y, F y ∂(Measure.pi fun _ : Fin (t + 1) => ν) =
      ∫⁻ p, F (e.symm p) ∂(ν.prod (Measure.pi fun _ : Fin t => ν)) := by
    rw [← h.lintegral_comp_emb e.measurableEmbedding (fun p => F (e.symm p))]
    simp
  rw [h1, lintegral_prod_symm' (fun p : E × (Fin t → E) => F (e.symm p))
    (hF.comp e.symm.measurable)]
  refine lintegral_congr fun b => lintegral_congr fun a => ?_
  congr 1
  simp [he, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_last']

end Abstract

section Chernoff

variable {E : Type*} [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]
variable {S : Type*}

/-- The weight `2^{-k}` of a state with `k < i` kept runs, and `0` once `i` runs are kept. -/
noncomputable def wgt (cnt : S → ℕ) (i : ℕ) (κ : S) : ℝ≥0∞ :=
  if cnt κ < i then (2⁻¹ : ℝ≥0∞) ^ cnt κ else 0

/-- One step: the conditional expectation of the weight does not increase by more than the
factor `1 - p/2`. -/
lemma step_bound (ν : Measure E) [IsProbabilityMeasure ν] (step : S → E → S) (cnt : S → ℕ)
    (i : ℕ) (p : ℝ) (hmono : ∀ κ a, cnt κ ≤ cnt (step κ a))
    (hinc : ∀ κ a, cnt (step κ a) ≤ cnt κ + 1) (κ : S)
    (hsucc : cnt κ < i → ENNReal.ofReal p ≤ ν {a | cnt (step κ a) = cnt κ + 1}) :
    ∫⁻ a, wgt cnt i (step κ a) ∂ν ≤ wgt cnt i κ * ENNReal.ofReal (1 - p / 2) := by
  by_cases hc : cnt κ < i
  · set J : Set E := {a | cnt (step κ a) = cnt κ + 1} with hJ
    have hJm : MeasurableSet J := MeasurableSet.of_discrete
    have hpt : ∀ a, wgt cnt i (step κ a) ≤ (2⁻¹ : ℝ≥0∞) ^ cnt κ *
        (J.indicator (fun _ => (2⁻¹ : ℝ≥0∞)) a + Jᶜ.indicator (fun _ => (1 : ℝ≥0∞)) a) := by
      intro a
      by_cases ha : a ∈ J
      · have h1 : cnt (step κ a) = cnt κ + 1 := ha
        simp only [wgt, h1, Set.indicator_of_mem ha, Set.indicator_of_notMem (by simpa using ha : a ∉ Jᶜ),
          pow_succ]
        split_ifs <;> simp [mul_comm]
      · have h1 : cnt (step κ a) = cnt κ := by
          have := hmono κ a; have := hinc κ a
          have h3 : cnt (step κ a) ≠ cnt κ + 1 := ha
          omega
        simp [wgt, h1, Set.indicator_of_notMem ha, hc, Set.indicator_of_mem (show a ∈ Jᶜ from ha)]
    calc ∫⁻ a, wgt cnt i (step κ a) ∂ν
        ≤ ∫⁻ a, (2⁻¹ : ℝ≥0∞) ^ cnt κ *
            (J.indicator (fun _ => (2⁻¹ : ℝ≥0∞)) a + Jᶜ.indicator (fun _ => (1 : ℝ≥0∞)) a) ∂ν :=
          lintegral_mono hpt
      _ = (2⁻¹ : ℝ≥0∞) ^ cnt κ * (2⁻¹ * ν J + ν Jᶜ) := by
          rw [lintegral_const_mul' _ _ (by simp),
            lintegral_add_left (measurable_const.indicator hJm),
            lintegral_indicator_const hJm, lintegral_indicator_const hJm.compl, one_mul]
      _ ≤ wgt cnt i κ * ENNReal.ofReal (1 - p / 2) := by
          have hx := hsucc hc
          have hfin : ν J ≠ ⊤ := measure_ne_top _ _
          set x := (ν J).toReal with hxdef
          have hνJ : ν J = ENNReal.ofReal x := (ENNReal.ofReal_toReal hfin).symm
          have hx1 : x ≤ 1 := by
            have := prob_le_one (μ := ν) (s := J)
            rw [hxdef]; exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using this)
          have hx0 : 0 ≤ x := ENNReal.toReal_nonneg
          have hpx : p ≤ x := by
            rw [hνJ] at hx
            exact (ENNReal.ofReal_le_ofReal_iff hx0).1 hx
          have hcomp : ν Jᶜ = ENNReal.ofReal (1 - x) := by
            rw [prob_compl_eq_one_sub hJm, hνJ, ← ENNReal.ofReal_one,
              ← ENNReal.ofReal_sub _ hx0]
          rw [hcomp, hνJ, wgt, if_pos hc]
          refine mul_le_mul' le_rfl ?_
          rw [show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
              rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp,
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by linarith)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
  · have : ∀ a, wgt cnt i (step κ a) = 0 := fun a => by
      have := hmono κ a
      simp only [wgt]; rw [if_neg (by omega)]
    simp [this]

/-- The Chernoff bound for the adaptive procedure: after `T` independent runs, fewer than `i`
runs are kept with probability at most `2^i (1 - p/2)^T`. -/
theorem chernoff_abs (ν : Measure E) [IsProbabilityMeasure ν] (s0 : S) (step : S → E → S)
    (cnt : S → ℕ) (Inv : S → Prop) (i : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hInv0 : Inv s0) (hInvs : ∀ κ a, Inv κ → Inv (step κ a)) (hc0 : cnt s0 = 0)
    (hmono : ∀ κ a, cnt κ ≤ cnt (step κ a)) (hinc : ∀ κ a, cnt (step κ a) ≤ cnt κ + 1)
    (hsucc : ∀ κ, Inv κ → cnt κ < i →
      ENNReal.ofReal p ≤ ν {a | cnt (step κ a) = cnt κ + 1}) (T : ℕ) :
    Measure.pi (fun _ : Fin T => ν) {y | cnt (foldS s0 step T y) < i} ≤
      ENNReal.ofReal (2 ^ i * (1 - p / 2) ^ T) := by
  have hInvAll : ∀ t (y : Fin t → E), Inv (foldS s0 step t y) := by
    intro t
    induction t with
    | zero => intro y; simpa [foldS] using hInv0
    | succ t ih => intro y; exact hInvs _ _ (ih _)
  have hq : (0 : ℝ) ≤ 1 - p / 2 := by linarith
  have hIH : ∀ t, ∫⁻ y, wgt cnt i (foldS s0 step t y) ∂(Measure.pi fun _ : Fin t => ν) ≤
      ENNReal.ofReal ((1 - p / 2) ^ t) := by
    intro t
    induction t with
    | zero =>
      simp only [foldS, lintegral_const, measure_univ, mul_one]
      unfold wgt
      split_ifs <;> simp [hc0]
    | succ t ih =>
      rw [lintegral_pi_succ ν t _ (Measurable.of_discrete)]
      calc ∫⁻ b, ∫⁻ a, wgt cnt i (foldS s0 step (t + 1) (Fin.snoc b a)) ∂ν ∂(Measure.pi fun _ : Fin t => ν)
          ≤ ∫⁻ b, wgt cnt i (foldS s0 step t b) * ENNReal.ofReal (1 - p / 2)
              ∂(Measure.pi fun _ : Fin t => ν) := by
            refine lintegral_mono fun b => ?_
            simp only [foldS_snoc]
            exact step_bound ν step cnt i p hmono hinc _ (hsucc _ (hInvAll t b))
        _ = (∫⁻ b, wgt cnt i (foldS s0 step t b) ∂(Measure.pi fun _ : Fin t => ν)) *
              ENNReal.ofReal (1 - p / 2) := by
            rw [lintegral_mul_const _ Measurable.of_discrete]
        _ ≤ ENNReal.ofReal ((1 - p / 2) ^ t) * ENNReal.ofReal (1 - p / 2) :=
            mul_le_mul' ih le_rfl
        _ = ENNReal.ofReal ((1 - p / 2) ^ (t + 1)) := by
            rw [← ENNReal.ofReal_mul (pow_nonneg hq _), pow_succ]
  -- Markov
  set π := Measure.pi fun _ : Fin T => ν with hπ
  set Ev : Set (Fin T → E) := {y | cnt (foldS s0 step T y) < i} with hEv
  have hEvm : MeasurableSet Ev := MeasurableSet.of_discrete
  have hlow : (2⁻¹ : ℝ≥0∞) ^ i * π Ev ≤ ∫⁻ y, wgt cnt i (foldS s0 step T y) ∂π := by
    calc (2⁻¹ : ℝ≥0∞) ^ i * π Ev = ∫⁻ y, Ev.indicator (fun _ => (2⁻¹ : ℝ≥0∞) ^ i) y ∂π := by
          rw [lintegral_indicator_const hEvm]
      _ ≤ ∫⁻ y, wgt cnt i (foldS s0 step T y) ∂π := by
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ Ev
          · rw [Set.indicator_of_mem hy]
            have hlt : cnt (foldS s0 step T y) < i := hy
            simp only [wgt, if_pos hlt]
            exact pow_le_pow_of_le_one (by simp) (by norm_num) hlt.le
          · rw [Set.indicator_of_notMem hy]; exact bot_le
  calc π Ev = (2 : ℝ≥0∞) ^ i * ((2⁻¹ : ℝ≥0∞) ^ i * π Ev) := by
        rw [← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow,
          one_mul]
    _ ≤ (2 : ℝ≥0∞) ^ i * ENNReal.ofReal ((1 - p / 2) ^ T) :=
        mul_le_mul' le_rfl (hlow.trans (hIH T))
    _ = ENNReal.ofReal (2 ^ i * (1 - p / 2) ^ T) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2)]
        simp

end Chernoff

/-- The numerical step of the Chernoff argument with `p = 0.15`: `20 (i + ln(1/ε))` runs make the
bound `2^i (1 - p/2)^T` at most `ε`. -/
lemma chern_num (i : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (T : ℕ)
    (hT : 20 * ((i : ℝ) + Real.log (1 / ε)) ≤ T) :
    2 ^ i * ((1 : ℝ) - 0.15 / 2) ^ T ≤ ε := by
  have hL : 0 ≤ Real.log (1 / ε) :=
    Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have hq : ((1 : ℝ) - 0.15 / 2) ≤ Real.exp (-0.07) := by
    have := Real.add_one_le_exp (-0.07 : ℝ)
    norm_num at this ⊢; linarith
  have hq0 : (0 : ℝ) ≤ 1 - 0.15 / 2 := by norm_num
  have h1 : ((1 : ℝ) - 0.15 / 2) ^ T ≤ Real.exp (-0.07 * T) := by
    rw [mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ hq0 hq T
  have h2 : Real.exp (-0.07 * T) ≤ Real.exp (-1.4 * i) * ε := by
    have hε : ε = Real.exp (-Real.log (1 / ε)) := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]; simp
    rw [hε, ← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith
  have h3 : (2 : ℝ) ^ i * Real.exp (-1.4 * i) ≤ 1 := by
    have h2e : (2 : ℝ) * Real.exp (-1.4) ≤ 1 := by
      have := Real.add_one_le_exp (1.4 : ℝ)
      have h := Real.exp_neg (1.4 : ℝ)
      rw [show (-1.4 : ℝ) = -(1.4) by norm_num, h]
      rw [mul_inv_le_iff₀ (Real.exp_pos _)]
      norm_num at this ⊢; linarith
    have : Real.exp (-1.4 * i) = Real.exp (-1.4) ^ i := by
      rw [mul_comm, Real.exp_nat_mul]
    rw [this, ← mul_pow]
    exact pow_le_one₀ (by positivity) h2e
  calc 2 ^ i * ((1 : ℝ) - 0.15 / 2) ^ T ≤ 2 ^ i * (Real.exp (-1.4 * i) * ε) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ = (2 ^ i * Real.exp (-1.4 * i)) * ε := by ring
    _ ≤ 1 * ε := mul_le_mul_of_nonneg_right h3 hε0.le
    _ = ε := one_mul ε

end U11M7
