import Arborescence.Lower
import Arborescence.Replay

/-!
# Theorem 1 (README sections 3 and 4): the query program, its error and its query bound

The program `solveM` of `Arborescence/Program.lean` finds a minimum arborescence of `g`, or reports that none exists,
by queries to the TopK subroutine. Its primitives are specified by two named hypotheses, results of the cited paper:

* `TopKSpec g ans k`: Theorem 6 of quant-ph/0401091 with its Remark 1, for the answer law `ans`: a call returns a correct
  TopK answer, with its weights, except with probability `2^(-k)`.
* `TopKCostSpec d c₀ k cost`: the same theorem as a cost: a call with budget `K` on the group `G` costs at most
  `c₀ k √(K N(G))` queries, `N(G) = Σ_{v ∈ G} d v`. The read-all branch of the README, which costs `N ≤ √(2 K N)`, is
  part of this constant.

The program is cut off by `truncate` when the charge of its queries would exceed the budget `B`, so the bound on the
queries holds on every run, and the error is the probability that an answer on the path is wrong. The union bound is
`QueryModel.Prog.fail_le`, over at most `n (1 + 2L + 2L²)` queries, `L = ⌊log₂ n⌋ + 1`, because every query has
`K ≥ 1` and `Σ K ≤ n + 2 n L + 2 n L²` (README Lemma 4(e)).
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Finset QueryModel ENNReal

namespace Arborescence

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Theorem 6 of quant-ph/0401091 with Remark 1**, as the answer law of the subroutine: with error `2^(-k)`, an answer is a correct
TopK answer for the items `inEdges g verts`, with the true weights. -/
def TopKSpec (g : Graph V) (ans : (q : TopKQ V) → PMF (TopKR V q)) (k : ℕ) : Prop :=
  Prog.GoodAnswers ans (TopKGood g) ((2 : ℝ≥0∞)⁻¹ ^ k)

/-- **Theorem 6 of quant-ph/0401091**, as a cost: a call with budget `K` on the group `G` costs at most `c₀ k √(K N(G))`, with
`N(G) = Σ_{v ∈ G} d v`. -/
def TopKCostSpec (d : V → ℕ) (c₀ : ℝ) (k : ℕ) (cost : TopKQ V → ℕ) : Prop :=
  ∀ q : TopKQ V, (cost q : ℝ) ≤ c₀ * k * topKCost q.K (wt d q.verts)

/-- The number of queries of a run is at most `m₀ = n (1 + 2L + 2L²)`. -/
def queryBound (n : ℕ) : ℕ := n * (1 + 2 * logL n + 2 * logL n ^ 2)

/-- The budget: `c₀ k · 6 √(n m) L²`, rounded up, with `m = Σ_v d v`. -/
noncomputable def costBound (c₀ : ℝ) (k n m : ℕ) : ℕ :=
  ⌈c₀ * k * (6 * Real.sqrt ((n : ℝ) * (m : ℝ)) * (logL n : ℝ) ^ 2)⌉₊

/-- The charges and the number of the queries of a good run. -/
theorem solveM_accounting {g : Graph V} {vs : List V} (hvs : vs.Nodup) (hall : ∀ v, v ∈ vs) (d : V → ℕ)
    {a : Option (V → V)} {L : List (Σ q : TopKQ V, TopKR V q)}
    (h : GoodRet (TopKGood g) (solveM g.root vs) a L) :
    (L.map fun p => topKCost p.1.K (wt d p.1.verts)).sum ≤
        6 * Real.sqrt ((Fintype.card V : ℝ) * (wt d univ : ℝ)) * (logL (Fintype.card V) : ℝ) ^ 2 ∧
      L.length ≤ queryBound (Fintype.card V) := by
  obtain ⟨-, -, hK, us, evs, σ, hus, hrun, hperm⟩ := solveM_replay hvs hall h
  constructor
  · have h5 := lemma5 hus hrun d
    have e : (L.map fun p => topKCost p.1.K (wt d p.1.verts)).sum =
        ((allBuilds us evs).map fun b => topKCost b.2 (wt d b.1)).sum := by
      rw [(hperm.map fun b : Finset V × ℕ => topKCost b.2 (wt d b.1)).sum_eq]
      simp [List.map_map, Function.comp_def, vk]
    rw [e]
    exact h5
  · have h4 := lemma4e hus hrun
    have e1 : L.length ≤ (L.map fun p => p.1.K).sum := by
      have := List.length_le_sum_of_one_le (L.map fun p => p.1.K) (by
        intro i hi
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
        exact hK p hp)
      simpa using this
    have e2 : ((allBuilds us evs).map Prod.snd).sum = (L.map fun p => p.1.K).sum := by
      rw [(hperm.map Prod.snd).sum_eq]
      simp [List.map_map, Function.comp_def, vk]
    have e3 : Fintype.card V + 2 * Fintype.card V * logL (Fintype.card V) +
        2 * Fintype.card V * logL (Fintype.card V) ^ 2 = queryBound (Fintype.card V) := by
      simp only [queryBound]
      ring
    omega

theorem exists_good_of_spec {g : Graph V} {ans : (q : TopKQ V) → PMF (TopKR V q)} {k : ℕ} (hk : 1 ≤ k)
    (hs : TopKSpec g ans k) : ∀ q, ∃ r, TopKGood g q r := by
  intro q
  by_contra hne
  push Not at hne
  have h1 := hs q
  have hu : {r | ¬ TopKGood g q r} = Set.univ := by
    ext r
    simp [hne r]
  rw [hu, (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)] at h1
  have h2 : (2 : ℝ≥0∞)⁻¹ ^ k < 1 := by
    have : (2 : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.mpr (by norm_num)
    exact pow_lt_one₀ (by positivity) this (by omega)
  exact absurd h1 (not_le.mpr h2)

theorem sum_cast_le {α : Type*} (l : List α) (c : α → ℕ) (f : α → ℝ) (a : ℝ)
    (h : ∀ x ∈ l, (c x : ℝ) ≤ a * f x) : (((l.map c).sum : ℕ) : ℝ) ≤ a * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
    exact add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

/-- **Theorem 1, the program, with a general weight.** Let `ans` be an answer law with `TopKSpec g ans k` and `cost` a cost
function with `TopKCostSpec d c₀ k cost`. The program `solveM g.root vs`, cut off at the budget
`⌈c₀ k · 6 √(n m) L²⌉` with `m = Σ_v d v`, makes at most that many queries on every run, and with probability at least
`1 - n (1 + 2L + 2L²) 2^(-k)` outputs a minimum arborescence, or the correct report that none exists. -/
theorem upper_general (g : Graph V) {vs : List V} (hvs : vs.Nodup) (hall : ∀ v, v ∈ vs)
    (ans : (q : TopKQ V) → PMF (TopKR V q)) (cost : TopKQ V → ℕ) (d : V → ℕ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) {k : ℕ}
    (hk : 1 ≤ k) (hspec : TopKSpec g ans k) (hcost : TopKCostSpec d c₀ k cost) {B : ℕ}
    (hB : costBound c₀ k (Fintype.card V) (wt d univ) ≤ B) :
    (∀ x ∈ ((truncate cost B (solveM g.root vs)).eval ans cost).support, x.2 ≤ B) ∧
    ((truncate cost B (solveM g.root vs)).eval ans cost).toOuterMeasure
        {x | ¬ ∃ a, x.1 = some a ∧ ArbCorrect g a} ≤ (queryBound (Fintype.card V) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k := by
  have hex := exists_good_of_spec hk hspec
  refine ⟨fun x hx => Prog.cost_le_of_mem_support ans cost (truncate_costLE cost _ B) x hx, ?_⟩
  -- every good run of the program is within the budget
  have hbudget : ∀ a L, GoodRet (TopKGood g) (solveM g.root vs) a L → (L.map fun x => cost x.1).sum ≤ B := by
    intro a L h
    obtain ⟨h1, -⟩ := solveM_accounting hvs hall d h
    have h2 := sum_cast_le L (fun x => cost x.1) (fun p => topKCost p.1.K (wt d p.1.verts)) (c₀ * k)
      (fun x _ => hcost x.1)
    have h3 : c₀ * k * (L.map fun p => topKCost p.1.K (wt d p.1.verts)).sum ≤
        c₀ * k * (6 * Real.sqrt ((Fintype.card V : ℝ) * (wt d univ : ℝ)) * (logL (Fintype.card V) : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 := Nat.le_ceil (c₀ * k * (6 * Real.sqrt ((Fintype.card V : ℝ) * (wt d univ : ℝ)) *
      (logL (Fintype.card V) : ℝ) ^ 2))
    have h5 : (((L.map fun x => cost x.1).sum : ℕ) : ℝ) ≤ (costBound c₀ k (Fintype.card V) (wt d univ) : ℝ) :=
      (h2.trans h3).trans h4
    exact (by exact_mod_cast h5 : (L.map fun x => cost x.1).sum ≤ costBound c₀ k (Fintype.card V) (wt d univ)).trans hB
  have hsafe : Prog.SafeWithin (TopKGood g) (fun o : Option (Option (V → V)) => ∃ a, o = some a ∧ ArbCorrect g a)
      (truncate cost B (solveM g.root vs)) (queryBound (Fintype.card V)) := by
    refine safeWithin_of_goodRet hex fun o L h => ?_
    cases o with
    | none =>
      obtain ⟨a, L', h1, h2⟩ := truncate_none hex h
      exact absurd (hbudget a L' h1) (not_le.mpr h2)
    | some a =>
      obtain ⟨h1, -⟩ := truncate_some h
      obtain ⟨hc1, hc2, -⟩ := solveM_replay hvs hall h1
      refine ⟨⟨a, rfl, ?_⟩, (solveM_accounting hvs hall d h1).2⟩
      cases a with
      | none => exact hc2 rfl
      | some p => exact hc1 p rfl
  exact Prog.fail_le ans cost hspec hsafe

theorem ennreal_bound (m j : ℕ) (h : 3 * m ≤ 2 ^ j) : (m : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ j ≤ 3⁻¹ := by
  rw [← ENNReal.inv_pow]
  have h3 : ((3 * m : ℕ) : ℝ≥0∞) ≤ ((2 ^ j : ℕ) : ℝ≥0∞) := by exact_mod_cast h
  push_cast at h3
  have h2 : (2 : ℝ≥0∞) ^ j * ((2 : ℝ≥0∞) ^ j)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by simp) (by simp)
  have h4 : 3 * (m : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ j)⁻¹ ≤ 1 := by
    calc 3 * (m : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ j)⁻¹ ≤ (2 : ℝ≥0∞) ^ j * ((2 : ℝ≥0∞) ^ j)⁻¹ := by gcongr
      _ = 1 := h2
  have h5 : (3 : ℝ≥0∞)⁻¹ * 3 = 1 := ENNReal.inv_mul_cancel (by simp) (by simp)
  calc (m : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ j)⁻¹ = 3⁻¹ * (3 * (m : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ j)⁻¹) := by
        rw [← mul_assoc, ← mul_assoc, h5, one_mul]
    _ ≤ 3⁻¹ * 1 := by gcongr
    _ = 3⁻¹ := mul_one _

theorem poly_pow (L : ℕ) (hL : 1 ≤ L) : 3 * (1 + 2 * L + 2 * L ^ 2) * 2 ^ L ≤ 2 ^ (8 * L) := by
  have h1 : 3 * (1 + 2 * L + 2 * L ^ 2) ≤ 15 * L ^ 2 := by nlinarith
  have h2 : L < 2 ^ L := Nat.lt_two_pow_self
  have h3 : L ^ 2 ≤ 4 ^ L := by
    calc L ^ 2 ≤ (2 ^ L) ^ 2 := Nat.pow_le_pow_left h2.le 2
      _ = 4 ^ L := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h4 : 15 ≤ 32 ^ L := by
    calc 15 ≤ 32 ^ 1 := by norm_num
      _ ≤ 32 ^ L := Nat.pow_le_pow_right (by norm_num) hL
  calc 3 * (1 + 2 * L + 2 * L ^ 2) * 2 ^ L ≤ 15 * 4 ^ L * 2 ^ L := Nat.mul_le_mul_right _ (h1.trans (Nat.mul_le_mul_left _ h3))
    _ ≤ 32 ^ L * 4 ^ L * 2 ^ L := by gcongr
    _ = 2 ^ (8 * L) := by
      rw [← mul_pow, ← mul_pow]; rw [show 8 * L = 8 * L from rfl, pow_mul]; norm_num


theorem two_thirds (a : ℝ≥0∞) (h : 1 ≤ a + 3⁻¹) : (2 : ℝ≥0∞) / 3 ≤ a := by
  have e : (2 : ℝ≥0∞) / 3 + 3⁻¹ = 1 := by
    rw [ENNReal.div_eq_inv_mul]
    calc (3 : ℝ≥0∞)⁻¹ * 2 + 3⁻¹ = 3⁻¹ * (2 + 1) := by ring
      _ = 3⁻¹ * 3 := by norm_num
      _ = 1 := ENNReal.inv_mul_cancel (by simp) (by simp)
  by_contra hlt
  push Not at hlt
  have : a + 3⁻¹ < (2 : ℝ≥0∞) / 3 + 3⁻¹ := ENNReal.add_lt_add_right (by simp) hlt
  rw [e] at this
  exact absurd h (not_le.mpr this)


theorem queryBound_le (n : ℕ) : 3 * queryBound n ≤ 2 ^ (8 * logL n) := by
  have hL : 1 ≤ logL n := by simp [logL]
  have h1 : n ≤ 2 ^ logL n := (Nat.lt_pow_succ_log_self (by norm_num) n).le
  have h2 := poly_pow (logL n) hL
  unfold queryBound
  calc 3 * (n * (1 + 2 * logL n + 2 * logL n ^ 2)) = 3 * (1 + 2 * logL n + 2 * logL n ^ 2) * n := by ring
    _ ≤ 3 * (1 + 2 * logL n + 2 * logL n ^ 2) * 2 ^ logL n := Nat.mul_le_mul_left _ h1
    _ ≤ 2 ^ (8 * logL n) := h2

theorem success_of_failure_le {α : Type} (μ : PMF α) (P : α → Prop)
    (h : μ.toOuterMeasure {x | ¬ P x} ≤ 3⁻¹) : (2 : ℝ≥0∞) / 3 ≤ μ.toOuterMeasure {x | P x} := by
  apply two_thirds
  have h1 : μ.toOuterMeasure Set.univ = 1 := (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)
  calc (1 : ℝ≥0∞) = μ.toOuterMeasure Set.univ := h1.symm
    _ ≤ μ.toOuterMeasure ({x | P x} ∪ {x | ¬ P x}) := by
        refine MeasureTheory.OuterMeasure.mono _ fun x _ => ?_
        by_cases hx : P x <;> simp [hx]
    _ ≤ μ.toOuterMeasure {x | P x} + μ.toOuterMeasure {x | ¬ P x} := MeasureTheory.measure_union_le _ _
    _ ≤ μ.toOuterMeasure {x | P x} + 3⁻¹ := by gcongr

/-- **Theorem 1, the array model, with explicit constants.** With the error `2^(-8L)` per call, `L = ⌊log₂ n⌋ + 1`, the
program `solveM g.root vs`, cut off at `⌈48 c₀ √(n m) L³⌉` queries, outputs a minimum arborescence, or the correct
report that none exists, with probability at least `2/3`. Here `m` is the number of edges, `n = |V|`, and `c₀` is the
constant of Theorem 6 of quant-ph/0401091: a call with budget `K` on the items `inEdges g verts` costs at most `c₀ · 8L · √(K N)`, `N` the
number of items. So `O(√(n m) log³ n)` queries. -/
theorem theorem1_array (g : Graph V) {vs : List V} (hvs : vs.Nodup) (hall : ∀ v, v ∈ vs)
    (ans : (q : TopKQ V) → PMF (TopKR V q)) (cost : TopKQ V → ℕ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hspec : TopKSpec g ans (8 * logL (Fintype.card V)))
    (hcost : ∀ q : TopKQ V, (cost q : ℝ) ≤ c₀ * ((8 * logL (Fintype.card V) : ℕ) : ℝ) *
      topKCost q.K (inEdges g q.verts).card) :
    (∀ x ∈ ((truncate cost ⌈48 * c₀ * Real.sqrt ((Fintype.card V : ℝ) * (numEdges g : ℝ)) *
        (logL (Fintype.card V) : ℝ) ^ 3⌉₊ (solveM g.root vs)).eval ans cost).support,
      x.2 ≤ ⌈48 * c₀ * Real.sqrt ((Fintype.card V : ℝ) * (numEdges g : ℝ)) * (logL (Fintype.card V) : ℝ) ^ 3⌉₊) ∧
    (2 : ℝ≥0∞) / 3 ≤ ((truncate cost ⌈48 * c₀ * Real.sqrt ((Fintype.card V : ℝ) * (numEdges g : ℝ)) *
        (logL (Fintype.card V) : ℝ) ^ 3⌉₊ (solveM g.root vs)).eval ans cost).toOuterMeasure
      {x | ∃ a, x.1 = some a ∧ ArbCorrect g a} := by
  have hk : 1 ≤ 8 * logL (Fintype.card V) := by simp [logL]; omega
  have hcost' : TopKCostSpec (indeg g) c₀ (8 * logL (Fintype.card V)) cost := fun q => by
    rw [← card_inEdges]
    exact hcost q
  have hB : costBound c₀ (8 * logL (Fintype.card V)) (Fintype.card V) (wt (indeg g) univ) =
      ⌈48 * c₀ * Real.sqrt ((Fintype.card V : ℝ) * (numEdges g : ℝ)) * (logL (Fintype.card V) : ℝ) ^ 3⌉₊ := by
    unfold costBound
    congr 1
    push_cast
    show _ = _ * Real.sqrt ((Fintype.card V : ℝ) * ((∑ v, indeg g v : ℕ) : ℝ)) * _
    simp only [wt]
    ring
  obtain ⟨h1, h2⟩ := upper_general g hvs hall ans cost (indeg g) hc₀ hk hspec hcost' hB.le
  refine ⟨h1, success_of_failure_le _ _ (h2.trans ?_)⟩
  have := ennreal_bound (queryBound (Fintype.card V)) (8 * logL (Fintype.card V)) (queryBound_le _)
  exact this

theorem sqrt_matrix_le (n : ℕ) :
    Real.sqrt ((n : ℝ) * ((n : ℝ) * (((n - 1 : ℕ)) : ℝ))) ≤ (n : ℝ) * Real.sqrt n := by
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (n : ℝ) * ((n : ℝ) * (((n - 1 : ℕ)) : ℝ)) ≤ (n : ℝ) ^ 2 * n := by
    have : (((n - 1 : ℕ)) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    nlinarith [mul_nonneg h0 h0]
  calc Real.sqrt ((n : ℝ) * ((n : ℝ) * (((n - 1 : ℕ)) : ℝ))) ≤ Real.sqrt ((n : ℝ) ^ 2 * n) := Real.sqrt_le_sqrt h1
    _ = (n : ℝ) * Real.sqrt n := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq h0]

/-- **Theorem 1, the matrix model, with explicit constants.** The matrix model is the array model with the `n - 1`
positions of the column of `v` as the entering list of `v`, an absent edge having weight `∞`. A call with budget `K`
on `G` searches `|G| (n - 1)` positions, so costs at most `c₀ · 8L · √(K |G| (n - 1))` by Theorem 6 of quant-ph/0401091. The program,
cut off at `⌈48 c₀ n √n L³⌉`, outputs a correct answer with probability at least `2/3`. So `O(n^{3/2} log³ n)`. -/
theorem theorem1_matrix (g : Graph V) {vs : List V} (hvs : vs.Nodup) (hall : ∀ v, v ∈ vs)
    (ans : (q : TopKQ V) → PMF (TopKR V q)) (cost : TopKQ V → ℕ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hspec : TopKSpec g ans (8 * logL (Fintype.card V)))
    (hcost : ∀ q : TopKQ V, (cost q : ℝ) ≤ c₀ * ((8 * logL (Fintype.card V) : ℕ) : ℝ) *
      topKCost q.K (q.verts.card * (Fintype.card V - 1))) :
    (∀ x ∈ ((truncate cost ⌈48 * c₀ * ((Fintype.card V : ℝ) * Real.sqrt (Fintype.card V)) *
        (logL (Fintype.card V) : ℝ) ^ 3⌉₊ (solveM g.root vs)).eval ans cost).support,
      x.2 ≤ ⌈48 * c₀ * ((Fintype.card V : ℝ) * Real.sqrt (Fintype.card V)) * (logL (Fintype.card V) : ℝ) ^ 3⌉₊) ∧
    (2 : ℝ≥0∞) / 3 ≤ ((truncate cost ⌈48 * c₀ * ((Fintype.card V : ℝ) * Real.sqrt (Fintype.card V)) *
        (logL (Fintype.card V) : ℝ) ^ 3⌉₊ (solveM g.root vs)).eval ans cost).toOuterMeasure
      {x | ∃ a, x.1 = some a ∧ ArbCorrect g a} := by
  have hk : 1 ≤ 8 * logL (Fintype.card V) := by simp [logL]; omega
  set d : V → ℕ := fun _ => Fintype.card V - 1 with hd
  have hwt : ∀ G : Finset V, wt d G = G.card * (Fintype.card V - 1) := fun G => by
    simp [wt, hd]
  have hcost' : TopKCostSpec d c₀ (8 * logL (Fintype.card V)) cost := fun q => by
    rw [hwt]
    exact hcost q
  have hB : costBound c₀ (8 * logL (Fintype.card V)) (Fintype.card V) (wt d univ) ≤
      ⌈48 * c₀ * ((Fintype.card V : ℝ) * Real.sqrt (Fintype.card V)) * (logL (Fintype.card V) : ℝ) ^ 3⌉₊ := by
    unfold costBound
    apply Nat.ceil_mono
    rw [hwt, Finset.card_univ]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    have h3 := sqrt_matrix_le (Fintype.card V)
    have h4 : (0 : ℝ) ≤ c₀ * (8 * (logL (Fintype.card V) : ℝ)) * 6 * (logL (Fintype.card V) : ℝ) ^ 2 := by positivity
    calc c₀ * (8 * (logL (Fintype.card V) : ℝ)) * (6 * Real.sqrt ((Fintype.card V : ℝ) *
          ((Fintype.card V : ℝ) * (((Fintype.card V - 1 : ℕ)) : ℝ))) * (logL (Fintype.card V) : ℝ) ^ 2)
        = (c₀ * (8 * (logL (Fintype.card V) : ℝ)) * 6 * (logL (Fintype.card V) : ℝ) ^ 2) *
          Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) * (((Fintype.card V - 1 : ℕ)) : ℝ))) := by ring
      _ ≤ (c₀ * (8 * (logL (Fintype.card V) : ℝ)) * 6 * (logL (Fintype.card V) : ℝ) ^ 2) *
          ((Fintype.card V : ℝ) * Real.sqrt (Fintype.card V)) := mul_le_mul_of_nonneg_left h3 h4
      _ = 48 * c₀ * ((Fintype.card V : ℝ) * Real.sqrt (Fintype.card V)) * (logL (Fintype.card V) : ℝ) ^ 3 := by ring
  obtain ⟨h1, h2⟩ := upper_general g hvs hall ans cost d hc₀ hk hspec hcost' hB
  exact ⟨h1, success_of_failure_le _ _ (h2.trans (ennreal_bound _ _ (queryBound_le _)))⟩

end Arborescence
