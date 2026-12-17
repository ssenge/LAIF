import U03CM_Counts

/-!
Lean: cost model with named primitive costs.

* ReductionCost for the reduction, residual oracle and decoding [1, Proposition 2].
* SplitCost for the semidirect product solver [2, Theorem 6].
* HeisenbergCost for the order p⁵ solver [5, Theorem 1].
* SearchCost for amplification with unknown success probability [4, Theorem 3].
* LocalCost for arithmetic, label comparison, preparation and reflection [8, 9].

For B = c (log p)^k the query bound has degree 2k in log p and the
further gate bound has degree 4k. The constants are independent of p.
-/

namespace U03CM
open UnitriHSP UnitriHSP.QueryModel
noncomputable section

def budget (c : ℝ) (k p : ℕ) : ℝ := c * Real.log p ^ k

def queryLimit (c C : ℝ) (k p : ℕ) : ℝ :=
  (5 + 13 * (20 * C + 1)) * c ^ 2 * Real.sqrt p * Real.log p ^ (k * 2)

def gateLimit (c C : ℝ) (k p : ℕ) : ℝ :=
  (63 + 802 * (20 * C + 1)) * c ^ 4 * Real.sqrt p * Real.log p ^ (k * 4)

theorem budget_one {c : ℝ} (hc : 1 ≤ c) (k : ℕ) {p : ℕ} (hp : 5 ≤ p) :
    1 ≤ budget c k p := by
  have hp' : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have hl : 1 ≤ Real.log p :=
    (Real.le_log_iff_exp_le (by linarith : 0 < (p : ℝ))).mpr
      (Real.exp_one_lt_three.le.trans (by linarith))
  exact one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hl)

theorem cutoff_bound {C : ℝ} (hC : 0 ≤ C) {p : ℕ} (hp : 5 ≤ p) :
    (cutoff C (p - 1) : ℝ) ≤ (20 * C + 1) * Real.sqrt p := by
  have h := calls_bound hC (p - 1) 1 le_rfl (by omega)
  rw [calls_one, Nat.cast_one, div_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le p 1)) (by positivity))

theorem sum_bound {r t f n : ℕ} {a b d X L R : ℝ}
    (hr : (r : ℝ) ≤ a * X) (ht : (t : ℝ) ≤ b * X) (hf : (f : ℝ) ≤ d * X)
    (hn : (n : ℝ) ≤ L * R) (hR : 1 ≤ R) :
    ((r + n * t + f : ℕ) : ℝ) ≤ (a + d + b * L) * R * X := by
  push_cast
  have hm := mul_le_mul hn ht (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hn)
  have he := mul_le_mul_of_nonneg_left hR
    (add_nonneg ((Nat.cast_nonneg _).trans hr) ((Nat.cast_nonneg _).trans hf))
  linarith only [hr, hf, hm, he]

variable {p : ℕ} [Fact p.Prime] {S : Type}

/-- The output distribution is that of the reduction followed by the capped
direction search and fresh recovery. Both counters cover even the longest branch. -/
def procedure (d : Primitives p S) (B C : ℝ) (f : U4 p → S) :
    Block (Prog (Subgroup (U4 p))) :=
  ⟨algorithm d.red.run d.split.run d.heis.run (capped d.search C) B f, total d C⟩

theorem total_bound {c C : ℝ} {k : ℕ} (hc : 1 ≤ c) (hC : 0 < C) (hp : 5 ≤ p)
    {d : Primitives p S} (hr : ReductionCost d (budget c k p))
    (ha : SplitCost d (budget c k p)) (hh : HeisenbergCost d (budget c k p))
    (hw : LocalCost d.prices (budget c k p)) :
    ((total d C).queries : ℝ) ≤ queryLimit c C k p ∧
    ((total d C).gates : ℝ) ≤ gateLimit c C k p := by
  let B := budget c k p
  have hB : 1 ≤ B := budget_one hc k hp
  have hb : B ≤ B ^ 2 := by nlinarith
  have hb4 : B ^ 2 ≤ B ^ 4 := pow_le_pow_right₀ hB (by decide)
  have hR : 1 ≤ Real.sqrt p := Real.one_le_sqrt.mpr (by
    exact_mod_cast (show 1 ≤ p by omega))
  have hn := cutoff_bound hC.le hp
  obtain ⟨rq, rg⟩ := reduction_bound hr.2.1 ha.2 hh.2
  obtain ⟨lq, lg⟩ := line_bound hB ha.2 hr.2.2.1 hw
  obtain ⟨tq, tg⟩ := test_bound hB lq lg hr.2.2.1 hw
  obtain ⟨sq', sg⟩ := step_bound hB tq tg hw
  obtain ⟨fq, fg⟩ := recovery_bound hB lq lg hw hr.2.2.2
  constructor
  · have hq := sum_bound
      (rq.trans (mul_le_mul_of_nonneg_left hb (by norm_num))) sq'
      (fq.trans (one_mul (B ^ 2)).ge) hn hR
    refine hq.trans (le_of_eq ?_)
    unfold queryLimit
    dsimp only [B, budget]
    rw [pow_mul (Real.log p) k 2]
    ring
  · have hg := sum_bound
      (rg.trans (mul_le_mul_of_nonneg_left (hb.trans hb4) (by norm_num))) sg
      (fg.trans (mul_le_mul_of_nonneg_left hb4 (by norm_num))) hn hR
    refine hg.trans (le_of_eq ?_)
    unfold gateLimit
    dsimp only [B, budget]
    rw [pow_mul (Real.log p) k 4]
    ring

/-- Theorem 1. For fixed primitive constants c, C and k, every prime p ≥ 5
and every hiding oracle have success probability at least 2/3 with separate
query and further gate bounds of order √p times a polynomial in log p. -/
theorem unitriangular_hsp (c C : ℝ) (k : ℕ) (hc : 1 ≤ c) (hC : 0 < C)
    (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) {S : Type} (d : Primitives p S)
    (hr : ReductionCost d (budget c k p)) (ha : SplitCost d (budget c k p))
    (hh : HeisenbergCost d (budget c k p)) (hs : SearchCost d.search C)
    (hw : LocalCost d.prices (budget c k p))
    (f : U4 p → S) (H : Subgroup (U4 p)) (hf : Hides f H) :
    let alg := procedure d (budget c k p) C f
    2 / 3 ≤ alg.run.prob (· = H) ∧
    (alg.count.queries : ℝ) ≤ queryLimit c C k p ∧
    (alg.count.gates : ℝ) ≤ gateLimit c C k p :=
  ⟨algorithm_success hp hr.1 ha.1 hh.1 (capped_valid hp hC hs) hf,
    total_bound hc hC hp hr ha hh hw⟩

/-- The probability table has four directions. -/
def scan : Search 5 := fun test => Prog.point (Five.select test, 4)

theorem scan_cost : SearchCost scan 2 := by
  intro test t ht
  constructor
  · simp [scan, Prog.prob, Prog.point, Five.select_eq ht]
  · intro r hr
    have hb := (ht r).1 hr
    have hu : (test r).prob (· = true) ≤ 1 := by
      unfold Prog.prob
      refine ((test r).mono ?_).trans ((test r).const 1).le
      intro b
      split <;> norm_num
    have hs : 2 ≤ Real.sqrt (((5 - 1 : ℕ) : ℝ) / (test r).prob (· = true)) := by
      apply Real.le_sqrt_of_sq_le
      rw [le_div_iff₀ (by linarith : 0 < (test r).prob (· = true))]
      norm_num
      linarith
    change ((4 : ℕ) : ℝ) ≤ _
    exact (show ((4 : ℕ) : ℝ) ≤ 2 * 2 by norm_num).trans
      (mul_le_mul_of_nonneg_left hs (by norm_num))

def five : Primitives 5 Five.Labels where
  red := ⟨Five.reduction, ⟨5 ^ 6, 5 ^ 6⟩⟩
  split := ⟨Five.table, ⟨5 ^ 6, 5 ^ 6⟩⟩
  heis := ⟨Five.table, ⟨5 ^ 6, 5 ^ 6⟩⟩
  search := scan
  residual := ⟨1, 0⟩
  decode := 0
  prices := ⟨32, 36, 32, 4, 36⟩

/-- Only the number of queries of the initial reduction changes. -/
def inflated : Primitives 5 Five.Labels :=
  { five with red := ⟨five.red.run, ⟨10 ^ 13, five.red.count.gates⟩⟩ }

theorem red_le_total (d : Primitives p S) (C : ℝ) :
    d.red.count.queries ≤ (total d C).queries := by
  simp only [total, stages, reductionStage]
  omega

/-- The gate count is independent of the query count of the initial reduction. -/
theorem procedure_gates_update (d : Primitives p S) (q : ℕ) (B C : ℝ) (f : U4 p → S) :
    (procedure { d with red := ⟨d.red.run, ⟨q, d.red.count.gates⟩⟩ } B C f).count.gates =
      (procedure d B C f).count.gates := by
  simp only [procedure, total, stages, reductionStage]

/-- A reduction query count above both budgets preserves the output distribution
and gate count while violating the primitive and total query bounds. -/
theorem procedure_query_inflation (d d' : Primitives p S) (q : ℕ) (B C L : ℝ)
    (f : U4 p → S) (hd : d' = { d with red := ⟨d.red.run, ⟨q, d.red.count.gates⟩⟩ })
    (hb : B < (q : ℝ)) (hl : L < (q : ℝ)) :
    let good := procedure d B C f
    let bad := procedure d' B C f
    bad.run = good.run ∧ bad.count.gates = good.count.gates ∧
    ¬ ReductionCost d' B ∧ ¬ ((bad.count.queries : ℝ) ≤ L) := by
  have ht : (d'.red.count.queries : ℝ) ≤ ((procedure d' B C f).count.queries : ℝ) :=
    Nat.cast_le.mpr (red_le_total d' C)
  subst d'
  exact ⟨rfl, procedure_gates_update d q B C f, fun h => (not_le_of_gt hb) h.2.1.1,
    not_le_of_gt (lt_of_lt_of_le hl ht)⟩

set_option maxRecDepth 8192 in
/-- The cyclic subgroup of slope three at p = 5 satisfies all the hypotheses.
Inflating only the reduction query count violates the query bound with the
same success probability and the same number of further gates. -/
theorem unitriangular_hsp_content :
    let c : ℝ := 5 ^ 6
    let B := budget c 0 5
    let good := procedure five B 2 Five.oracle
    let bad := procedure inflated B 2 Five.oracle
    ReductionCost five B ∧ SplitCost five B ∧ HeisenbergCost five B ∧
    SearchCost five.search 2 ∧ LocalCost five.prices B ∧
    Hides Five.oracle Five.hidden ∧ Marked Five.hidden ⊥ Five.rightSlope ∧
    2 / 3 ≤ good.run.prob (· = Five.hidden) ∧
    (good.count.queries : ℝ) ≤ queryLimit c 2 0 5 ∧
    (good.count.gates : ℝ) ≤ gateLimit c 2 0 5 ∧
    bad.run = good.run ∧ bad.count.gates = good.count.gates ∧
    ¬ ReductionCost inflated B ∧
    ¬ ((bad.count.queries : ℝ) ≤ queryLimit c 2 0 5) := by
  intro c B good bad
  have he : B = 5 ^ 6 := by simp [B, budget, c]
  have hr : ReductionCost five B := by
    rw [he]
    refine ⟨Five.reduction_valid, ?_, ?_, ?_⟩ <;> norm_num [five, Counts.Within]
  have ha : SplitCost five B := by
    rw [he]
    exact ⟨fun A _ => Five.table_solves A, by norm_num [Counts.Within, five]⟩
  have hh : HeisenbergCost five B := by
    rw [he]
    exact ⟨Five.table_solves _, by norm_num [Counts.Within, five]⟩
  have hw : LocalCost five.prices B := by
    rw [he]
    norm_num [LocalCost, five]
  have h := U03CM.unitriangular_hsp c 2 0 (by norm_num [c])
    (by norm_num) 5 le_rfl five hr ha hh scan_cost hw Five.oracle Five.hidden Five.hides
  have hb : B < ((10 ^ 13 : ℕ) : ℝ) := by
    rw [he]
    norm_num
  have hl : queryLimit c 2 0 5 < ((10 ^ 13 : ℕ) : ℝ) := by
    have hroot : Real.sqrt 5 ≤ 3 := by norm_num [Real.sqrt_le_iff]
    norm_num [queryLimit, c]
    linarith only [hroot]
  exact ⟨hr, ha, hh, scan_cost, hw, Five.hides, (marked_unique Five.direction _).mpr rfl,
    h.1, h.2.1, h.2.2,
    procedure_query_inflation five inflated (10 ^ 13) B 2 (queryLimit c 2 0 5)
      Five.oracle rfl hb hl⟩

end
end U03CM
