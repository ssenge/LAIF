import CutQuery.SimpleMod4
import CutQuery.DegCircuit
import QueryModel

/-!
# Upper bound with answers modulo 4 (README Section 11, Proposition 9)

The program is an explicit tree in `QueryModel.Prog`. It sees the graph only through the answers of two
primitives:

* `find`: one run of quantum minimum finding over the vertices, with the coherent degree evaluation as its
  oracle. Specification `FindSpec`, the cited guarantee of minimum finding (success probability at least `1/2`,
  with `mfCalls n` oracle evaluations);
* `evalDeg u`: the measured degree of `u`, obtained from `4` cut queries (answers modulo `4`) by the
  exact circuit of `CutQuery.DegCircuit`. Its answer law is the output law of that circuit.

A cut query costs `1`, so `find` costs `4 * mfCalls n` and `evalDeg u` costs `4`.
-/

open Finset QueryModel QueryModel.Prog
open scoped ENNReal

namespace CutQuery

/-- The queries of the minimum degree program. -/
inductive DQ (n : ℕ) : Type
  | find : DQ n
  | evalDeg : Fin n → DQ n

/-- The answer types. -/
abbrev DR (n : ℕ) : DQ n → Type
  | .find => Fin n
  | .evalDeg _ => ℤ

/-- The number of oracle evaluations of quantum minimum finding over `n` items that succeeds with probability at
least `1/2`: `⌈22.5 √n + 1.4 (log₂ n)²⌉`. -/
noncomputable def mfCalls (n : ℕ) : ℕ := ⌈(45 / 2 : ℝ) * Real.sqrt n + (7 / 5 : ℝ) * (Real.logb 2 n) ^ 2⌉₊

/-- Costs in cut queries: each oracle evaluation takes `4` cut queries. -/
noncomputable def dqCost (n : ℕ) : DQ n → ℕ
  | .find => 4 * mfCalls n
  | .evalDeg _ => 4

section Spec

variable {n : ℕ} [NeZero n]

/-- Specification of quantum minimum finding: the returned vertex has minimum degree with probability at least
`1/2`. -/
def FindSpec (A : Weights n) (ans : (q : DQ n) → PMF (DR n q)) : Prop :=
  (ans .find).toOuterMeasure {u | degree A u ≠ minDegree A} ≤ 1 / 2

/-- The answer law of `evalDeg u` is the output law of the explicit four-query circuit `degAlg u` on the graph. -/
def EvalSpec (A : Weights n) (ans : (q : DQ n) → PMF (DR n q)) : Prop :=
  ∀ u (d : ℤ), ans (.evalDeg u) d = ENNReal.ofReal ((degAlg u).acc 4 A d)

/-- The consequence used by the correctness proof: the degree evaluation returns the exact degree. -/
def EvalPure (A : Weights n) (ans : (q : DQ n) → PMF (DR n q)) : Prop :=
  ∀ u, ans (.evalDeg u) = (PMF.pure (degree A u) : PMF ℤ)

theorem evalPure_of_evalSpec {A : Weights n} {ans : (q : DQ n) → PMF (DR n q)} (hA : IsSimple A)
    (he : EvalSpec A ans) : EvalPure A ans := by
  intro u
  refine PMF.ext fun d => ?_
  rw [he u d, degAlg_acc u A hA d, PMF.pure_apply]
  by_cases h : d = degree A u <;> simp [h]

end Spec

/-- Further rounds: find a vertex, read its degree, keep the smaller value. -/
def loopProg (n : ℕ) : ℕ → ℤ → Prog (DQ n) (DR n) ℤ
  | 0, acc => .pure acc
  | r + 1, acc => .query .find fun u => .query (.evalDeg u) fun d => loopProg n r (min acc d)

/-- `r + 1` rounds of find and evaluate; the output is the smallest degree read. -/
def degProg (n r : ℕ) : Prog (DQ n) (DR n) ℤ :=
  .query .find fun u => .query (.evalDeg u) fun d => loopProg n r d

theorem loopProg_cost (n : ℕ) : ∀ (r : ℕ) (acc : ℤ), CostLE (dqCost n) (loopProg n r acc) (r * (4 * mfCalls n + 4)) := by
  intro r
  induction r with
  | zero => intro acc; exact CostLE.pure _ _
  | succ r ih =>
    intro acc
    have e : (r + 1) * (4 * mfCalls n + 4) = r * (4 * mfCalls n + 4) + 4 * mfCalls n + 4 := by ring
    refine CostLE.query _ _ _ ?_ fun u => CostLE.query _ _ _ ?_ fun d => ?_
    · simp only [dqCost]; omega
    · simp only [dqCost]; omega
    · refine CostLE.mono (dqCost n) (ih _) ?_
      simp only [dqCost]
      omega

theorem degProg_cost (n r : ℕ) : CostLE (dqCost n) (degProg n r) ((r + 1) * (4 * mfCalls n + 4)) := by
  have e : (r + 1) * (4 * mfCalls n + 4) = r * (4 * mfCalls n + 4) + 4 * mfCalls n + 4 := by ring
  refine CostLE.query _ _ _ ?_ fun u => CostLE.query _ _ _ ?_ fun d => ?_
  · simp only [dqCost]; omega
  · simp only [dqCost]; omega
  · refine CostLE.mono (dqCost n) (loopProg_cost n r d) ?_
    simp only [dqCost]
    omega

section Correct

variable {n : ℕ} [NeZero n] (A : Weights n) (ans : (q : DQ n) → PMF (DR n q))

/-- The failure probability of a program. -/
noncomputable def failP (p : Prog (DQ n) (DR n) ℤ) : ℝ≥0∞ :=
  (eval ans (dqCost n) p).toOuterMeasure {x | x.1 ≠ minDegree A}

theorem failP_pure (a : ℤ) : failP A ans (.pure a) = if a = minDegree A then 0 else 1 := by
  simp only [failP, eval, PMF.toOuterMeasure_pure_apply]
  by_cases h : a = minDegree A <;> simp [h]

/-- One round: find, evaluate, continue with `K`. -/
theorem failP_round (hf : FindSpec A ans) (he : EvalPure A ans) (K : ℤ → Prog (DQ n) (DR n) ℤ) (c : ℝ≥0∞)
    (hbad : ∀ u, degree A u ≠ minDegree A → failP A ans (K (degree A u)) ≤ c)
    (hgood : ∀ u, degree A u = minDegree A → failP A ans (K (degree A u)) = 0) :
    failP A ans (.query .find fun u => .query (.evalDeg u) fun d => K d) ≤ c / 2 := by
  classical
  have hinner : ∀ u, failP A ans (.query (.evalDeg u) fun d => K d)
      = failP A ans (K (degree A u)) := by
    intro u
    simp only [failP, eval, he u, PMF.pure_bind, PMF.toOuterMeasure_map_apply]
    rfl
  unfold failP at *
  rw [eval, PMF.toOuterMeasure_bind_apply]
  have h1 : ∀ u, ((eval ans (dqCost n) (Prog.query (.evalDeg u) fun d => K d)).map
        fun p => (p.1, p.2 + dqCost n .find)).toOuterMeasure {x | x.1 ≠ minDegree A}
      ≤ Set.indicator {u | degree A u ≠ minDegree A} (fun _ => c) u := by
    intro u
    rw [PMF.toOuterMeasure_map_apply]
    have := hinner u
    unfold failP at this
    by_cases hu : degree A u = minDegree A
    · have h0 := hgood u hu
      unfold failP at h0
      have : ((eval ans (dqCost n) (Prog.query (.evalDeg u) fun d => K d))).toOuterMeasure
          ((fun p : ℤ × ℕ => (p.1, p.2 + dqCost n .find)) ⁻¹' {x | x.1 ≠ minDegree A}) = 0 := by
        simpa [Set.preimage] using (hinner u).trans h0
      have hind : Set.indicator {u | degree A u ≠ minDegree A} (fun _ => c) u = 0 := by
        simp [Set.indicator, hu]
      rw [hind, nonpos_iff_eq_zero]
      exact this
    · have := hbad u hu
      unfold failP at this
      have e : ((eval ans (dqCost n) (Prog.query (.evalDeg u) fun d => K d))).toOuterMeasure
          ((fun p : ℤ × ℕ => (p.1, p.2 + dqCost n .find)) ⁻¹' {x | x.1 ≠ minDegree A})
          ≤ c := by
        simpa [Set.preimage] using (hinner u).trans_le this
      simpa [hu] using e
  calc ∑' u, (ans .find) u * ((eval ans (dqCost n) (Prog.query (.evalDeg u) fun d => K d)).map
        fun p => (p.1, p.2 + dqCost n .find)).toOuterMeasure {x | x.1 ≠ minDegree A}
      ≤ ∑' u, (ans .find) u * Set.indicator {u | degree A u ≠ minDegree A} (fun _ => c) u :=
        ENNReal.tsum_le_tsum fun u => mul_le_mul' le_rfl (h1 u)
    _ = ∑' u, c * Set.indicator {u | degree A u ≠ minDegree A} (ans .find) u := by
        refine tsum_congr fun u => ?_
        by_cases hu : degree A u ≠ minDegree A <;> simp [Set.indicator, hu, mul_comm]
    _ = c * (ans .find).toOuterMeasure {u | degree A u ≠ minDegree A} := by
        rw [ENNReal.tsum_mul_left, PMF.toOuterMeasure_apply]
    _ ≤ c * (1 / 2) := mul_le_mul' le_rfl hf
    _ = c / 2 := by rw [ENNReal.div_eq_inv_mul, mul_comm]; simp [ENNReal.div_eq_inv_mul]

theorem minDegree_le_degree (v : Fin n) : minDegree A ≤ degree A v := inf'_le _ (mem_univ v)

theorem failP_loop (hf : FindSpec A ans) (he : EvalPure A ans) :
    ∀ (r : ℕ) (acc : ℤ), minDegree A ≤ acc →
      failP A ans (loopProg n r acc) ≤ if acc = minDegree A then 0 else (1 / 2 : ℝ≥0∞) ^ r := by
  intro r
  induction r with
  | zero =>
    intro acc _
    simp only [loopProg, failP_pure, pow_zero]
    split_ifs <;> simp
  | succ r ih =>
    intro acc hacc
    have hr := failP_round A ans hf he (fun d => loopProg n r (min acc d))
      (if acc = minDegree A then 0 else (1 / 2 : ℝ≥0∞) ^ r)
      (fun u hu => by
        refine (ih _ (le_min hacc (minDegree_le_degree A u))).trans ?_
        by_cases h1 : acc = minDegree A
        · have : min acc (degree A u) = minDegree A := by
            rw [h1]; exact min_eq_left (minDegree_le_degree A u)
          rw [if_pos this, if_pos h1]
        · simp only [h1, ↓reduceIte]
          split_ifs <;> simp)
      (fun u hu => by
        have h := ih _ (le_min hacc (minDegree_le_degree A u))
        have : min acc (degree A u) = minDegree A := by
          rw [hu]; exact min_eq_right hacc
        rw [if_pos this] at h
        exact le_antisymm h bot_le)
    refine hr.trans ?_
    by_cases h1 : acc = minDegree A
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      rw [pow_succ, ENNReal.div_eq_inv_mul, mul_comm]
      simp [ENNReal.div_eq_inv_mul, mul_comm]

/-- `r + 1` rounds fail with probability at most `2⁻⁽ʳ⁺¹⁾`. -/
theorem failP_degProg (hf : FindSpec A ans) (he : EvalPure A ans) (r : ℕ) :
    failP A ans (degProg n r) ≤ (1 / 2 : ℝ≥0∞) ^ (r + 1) := by
  have hr := failP_round A ans hf he (fun d => loopProg n r d) ((1 / 2 : ℝ≥0∞) ^ r)
    (fun u hu => by
      refine (failP_loop A ans hf he r _ (minDegree_le_degree A u)).trans ?_
      simp [hu])
    (fun u hu => by
      have h := failP_loop A ans hf he r _ (minDegree_le_degree A u)
      rw [if_pos hu] at h
      exact le_antisymm h bot_le)
  refine hr.trans ?_
  rw [pow_succ, ENNReal.div_eq_inv_mul, mul_comm]
  simp [ENNReal.div_eq_inv_mul, mul_comm]

end Correct

theorem logb_sq_le (n : ℕ) (hn : 1 ≤ n) : (Real.logb 2 n) ^ 2 ≤ 34 * Real.sqrt n := by
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set t : ℝ := Real.sqrt (Real.sqrt n) with ht
  have hs : 1 ≤ Real.sqrt n := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hn0
  have ht1 : 1 ≤ t := by rw [ht, show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hs
  have ht2 : t ^ 2 = Real.sqrt n := Real.sq_sqrt (Real.sqrt_nonneg _)
  have ht4 : t ^ 4 = n := by
    have : t ^ 4 = (t ^ 2) ^ 2 := by ring
    rw [this, ht2, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hlog : Real.log n ≤ 4 * t := by
    have h := Real.log_le_sub_one_of_pos (show 0 < t by linarith)
    have : Real.log n = 4 * Real.log t := by rw [← ht4, Real.log_pow]; push_cast; ring
    rw [this]
    linarith
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn0
  have hl2 : 0.69 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hsq : (Real.log n) ^ 2 ≤ 16 * Real.sqrt n := by
    calc (Real.log n) ^ 2 ≤ (4 * t) ^ 2 := pow_le_pow_left₀ hlog0 hlog 2
      _ = 16 * t ^ 2 := by ring
      _ = _ := by rw [ht2]
  unfold Real.logb
  rw [div_pow]
  have hl2' : (0.69 : ℝ) ^ 2 ≤ (Real.log 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hl2.le 2
  rw [div_le_iff₀ (by positivity)]
  have hs0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  nlinarith

theorem mfCalls_le (n : ℕ) (hn : 1 ≤ n) : (mfCalls n : ℝ) ≤ 71 * Real.sqrt n + 1 := by
  have hs0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have h1 := logb_sq_le n hn
  have h2 : 0 ≤ (45 / 2 : ℝ) * Real.sqrt n + (7 / 5 : ℝ) * (Real.logb 2 n) ^ 2 := by positivity
  have h3 := Nat.ceil_lt_add_one h2
  unfold mfCalls
  nlinarith

variable {n : ℕ} [NeZero n]

/-- **Proposition 9 (README Section 11), upper bound with answers modulo 4.** For every graph `A`, every answer
law meeting the specification of minimum finding and of the degree evaluation, the program `degProg n 1` outputs
the minimum degree with probability at least `3/4`, and every run makes at most `568 √n + 16` cut queries. -/
theorem mod4_upper_bound (A : Weights n) (hA : IsSimple A) (ans : (q : DQ n) → PMF (DR n q))
    (hf : FindSpec A ans) (he : EvalSpec A ans) :
    (eval ans (dqCost n) (degProg n 1)).toOuterMeasure {x | x.1 ≠ minDegree A} ≤ 1 / 4 ∧
    ∀ x ∈ (eval ans (dqCost n) (degProg n 1)).support, (x.2 : ℝ) ≤ 568 * Real.sqrt n + 16 := by
  refine ⟨?_, fun x hx => ?_⟩
  · have := failP_degProg A ans hf (evalPure_of_evalSpec hA he) 1
    refine this.trans ?_
    have e : (1 / 2 : ℝ≥0∞) ^ (1 + 1) = 1 / 4 := by
      rw [pow_two, one_div, one_div, ← ENNReal.mul_inv (by simp) (by simp)]
      norm_num
    rw [e]

  · have h1 := cost_le_of_mem_support ans (dqCost n) (degProg_cost n 1) x hx
    have h2 := mfCalls_le n (Nat.pos_of_ne_zero (NeZero.ne n))
    have h3 : (x.2 : ℝ) ≤ ((1 + 1) * (4 * mfCalls n + 4) : ℕ) := by exact_mod_cast h1
    push_cast at h3
    nlinarith


end CutQuery
