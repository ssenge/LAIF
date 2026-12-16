import CollList
import CollListMain

/-!
# Output laws and expected costs of composed programs

`lawOut` is the law of the output of a program. The expected cost of a sequential composition is the expected
cost of the first part plus the average, over the output of the first part, of the expected cost of the
second part (`expCost_bind`). If every run of a program costs at most `n`, its expected cost is at most `n`.
-/

namespace CollListG

open QueryModel QueryModel.Prog CollList
open scoped ENNReal

variable {Q : Type} {R : Q → Type} {σ τ : Type}

/-- The law of the output of a program. -/
noncomputable def lawOut (ans : (q : Q) → PMF (R q)) : Prog Q R σ → PMF σ
  | Prog.pure a => PMF.pure a
  | Prog.query q k => (ans q).bind fun r => lawOut ans (k r)

section
variable (ans : (q : Q) → PMF (R q)) (cost : Q → ℕ)

theorem lawOut_pure (a : σ) : lawOut ans (Prog.pure a : Prog Q R σ) = PMF.pure a := rfl

theorem lawOut_query (q : Q) (k : R q → Prog Q R σ) :
    lawOut ans (Prog.query q k) = (ans q).bind fun r => lawOut ans (k r) := rfl

theorem map_fst_eval (p : Prog Q R σ) : (eval ans cost p).map Prod.fst = lawOut ans p := by
  induction p with
  | pure a => simp [eval, lawOut, PMF.pure_map]
  | query q k ih =>
    simp only [eval, lawOut]
    rw [PMF.map_bind]
    congr 1
    funext r
    rw [PMF.map_comp]
    exact ih r

theorem lawOut_bind (p : Prog Q R σ) (k : σ → Prog Q R τ) :
    lawOut ans (p.bind k) = (lawOut ans p).bind fun y => lawOut ans (k y) := by
  induction p with
  | pure a => simp [Prog.bind, lawOut]
  | query q c ih =>
    simp only [Prog.bind, lawOut]
    rw [PMF.bind_bind]
    congr 1
    funext r
    exact ih r

/-- The expected cost of a composition. -/
theorem expCost_bind (p : Prog Q R σ) (k : σ → Prog Q R τ) :
    expCost ans cost (p.bind k) = expCost ans cost p + ∑' y, lawOut ans p y * expCost ans cost (k y) := by
  classical
  induction p with
  | pure a =>
    simp only [Prog.bind, expCost_pure, zero_add, lawOut, PMF.pure_apply]
    rw [tsum_eq_single a]
    · simp
    · intro b hb; simp [hb]
  | query q c ih =>
    simp only [Prog.bind, expCost_query, lawOut]
    have h1 : ∀ r, ans q r * ((cost q : ℝ≥0∞) + expCost ans cost ((c r).bind k)) =
        ans q r * ((cost q : ℝ≥0∞) + expCost ans cost (c r)) +
        ans q r * ∑' y, lawOut ans (c r) y * expCost ans cost (k y) := by
      intro r; rw [ih r, ← mul_add]; congr 1; ring
    simp_rw [h1]
    rw [ENNReal.tsum_add]
    congr 1
    simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun r => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun y => ?_
    ring

/-- Every run costs at most `n`: the expected cost is at most `n`. -/
theorem expCost_le_of_costLE {p : Prog Q R σ} {n : ℕ} (h : CostLE cost p n) :
    expCost ans cost p ≤ n := by
  induction h with
  | pure a n => simp [expCost_pure]
  | query q k n hq hk ih =>
    rw [expCost_query]
    calc ∑' r, ans q r * ((cost q : ℝ≥0∞) + expCost ans cost (k r))
        ≤ ∑' r, ans q r * (n : ℝ≥0∞) := by
          refine ENNReal.tsum_le_tsum fun r => mul_le_mul' le_rfl ?_
          calc (cost q : ℝ≥0∞) + expCost ans cost (k r) ≤ (cost q : ℝ≥0∞) + ((n - cost q : ℕ) : ℝ≥0∞) :=
                add_le_add le_rfl (ih r)
            _ = n := by rw [← Nat.cast_add]; congr 1; omega
      _ = n := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem costLE_bind {p : Prog Q R σ} {k : σ → Prog Q R τ} {n m : ℕ} (hp : CostLE cost p n)
    (hk : ∀ y, CostLE cost (k y) m) : CostLE cost (p.bind k) (n + m) := by
  induction hp with
  | pure a n => exact (hk a).mono cost (by omega)
  | query q c n hq hc ih =>
    simp only [Prog.bind]
    refine CostLE.query q _ _ (by omega) fun r => ?_
    have := ih r
    rwa [show n + m - cost q = n - cost q + m by omega]

/-- Splitting the continuation into a good set of outputs, with a sharp bound, and the rest, with a crude
bound that holds for every output that can occur. -/
theorem expCost_bind_split (p : Prog Q R σ) (k : σ → Prog Q R τ) (G : Set σ) (b W : ℝ≥0∞)
    (hG : ∀ y ∈ G, expCost ans cost (k y) ≤ b)
    (hW : ∀ y ∈ (lawOut ans p).support, expCost ans cost (k y) ≤ W) :
    expCost ans cost (p.bind k) ≤ expCost ans cost p + (b + (lawOut ans p).toOuterMeasure Gᶜ * W) := by
  classical
  rw [expCost_bind]
  refine add_le_add le_rfl ?_
  have h1 : ∀ y, lawOut ans p y * expCost ans cost (k y) ≤
      lawOut ans p y * b + Set.indicator Gᶜ (fun y => lawOut ans p y * W) y := by
    intro y
    by_cases hy : y ∈ G
    · simp only [Set.indicator_of_notMem (show y ∉ Gᶜ from fun h => h hy), add_zero]
      exact mul_le_mul' le_rfl (hG y hy)
    · simp only [Set.indicator_of_mem (show y ∈ Gᶜ from hy)]
      by_cases hs : y ∈ (lawOut ans p).support
      · exact le_add_left (mul_le_mul' le_rfl (hW y hs))
      · have : lawOut ans p y = 0 := by simpa [PMF.mem_support_iff] using hs
        simp [this]
  calc ∑' y, lawOut ans p y * expCost ans cost (k y)
      ≤ ∑' y, (lawOut ans p y * b + Set.indicator Gᶜ (fun y => lawOut ans p y * W) y) :=
        ENNReal.tsum_le_tsum h1
    _ = b + (lawOut ans p).toOuterMeasure Gᶜ * W := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, PMF.toOuterMeasure_apply,
          ← ENNReal.tsum_mul_right]
        congr 1
        refine tsum_congr fun y => ?_
        by_cases hy : y ∈ Gᶜ <;> simp [Set.indicator, hy]

/-- Failure probability of a program that is safe on good answers, for the output law. -/
theorem lawOut_fail_le {good : (q : Q) → R q → Prop} {P : σ → Prop} {δ : ℝ≥0∞}
    (hans : GoodAnswers ans good δ) {p : Prog Q R σ} {m : ℕ} (h : SafeWithin good P p m) :
    (lawOut ans p).toOuterMeasure {x | ¬ P x} ≤ m * δ := by
  have := fail_le ans (fun _ => 0) hans h
  rw [← map_fst_eval ans (fun _ => 0), PMF.toOuterMeasure_map_apply]
  exact this

/-- A chain of stages that keeps an invariant on good answers fails with probability at most `n m δ`. -/
theorem lawOut_chain_fail {good : (q : Q) → R q → Prop} {δ : ℝ≥0∞}
    (hans : GoodAnswers ans good δ) (step : ℕ → σ → Prog Q R σ)
    (P : ℕ → σ → Prop) (x : σ) (hx : P 0 x) (m n : ℕ)
    (hs : ∀ i < n, ∀ y, P i y → SafeWithin good (P (i+1)) (step i y) m) :
    (lawOut ans (CollListMain.chain step x n)).toOuterMeasure {z | ¬ P n z} ≤ ((n*m : ℕ) : ℝ≥0∞) * δ := by
  have := CollListMain.chain_failure ans (fun _ => 0) hans step P x hx m n hs
  rw [← map_fst_eval ans (fun _ => 0), PMF.toOuterMeasure_map_apply]
  exact this

end

end CollListG
