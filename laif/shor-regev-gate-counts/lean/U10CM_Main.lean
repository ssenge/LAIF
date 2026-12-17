import U10CM_Network
import U10CM_Runs

/-! Lean: cost model with named primitive costs.

* P_j, the fixed record windows and time budgets of [1, Theorem 5.1 and Section 6].
* PhaseSimulation, the local oblivious simulation cost of [8].
* Assumption1, the oblivious record multiplier of [1, Sections 2 to 6].
* Thm1Cost, the Boolean multiplication bound of Theorem 1.
* SamplingCost, the round count, preparation and Fourier costs of [3, Theorem 1.1].
-/

namespace U10CM
open Filter ShorB ShorC
noncomputable section

/-- Gate counts for multiplication, modular control, order finding and one sample,
together with auxiliary space and network rates. -/
def Bounds (M : Cost) (S : Sampling) (C : ℝ) : Prop :=
  Thm1Cost (1 / 2) M ∧
  Bnd 1 (1 / 2) (revGates M) ∧ Bnd 1 (1 / 2) (revAncillas M) ∧
  Bnd 1 (1 / 2) (controlGates M) ∧ Bnd 1 (1 / 2) (controlAncillas M) ∧
  Bnd 2 (1 / 2) (orderBudget M) ∧ Bnd (3 / 2) (1 / 2) (sampleGates M S C) ∧
  (∀ d : ℕ, runs (d ^ 2) = d + 4) ∧
  (∀ n : ℕ, 2 ≤ n → (network M).maxDeg n ≤ 4 ∧ (network M).codingRate n = 1) ∧
  ShorD.FlowGapBound (network M).flowRate ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, 0 < (network M).flowRate n →
    Real.log n ^ (1 / 2 - ε) ≤ (network M).codingRate n / (network M).flowRate n)

theorem compose {M : Cost} (h : Thm1Cost (1 / 2) M) {S : Sampling} {C : ℝ}
    (hs : SamplingCost S C) : Bounds M S C := by
  obtain ⟨r, a, g, w⟩ := corollary2 h
  obtain ⟨b, d, _⟩ := corollary3b h hs
  exact ⟨h, r, a, g, w, (corollary3a h).1, b, d, corollary4 h⟩

/-- Theorem 1 and Corollaries 2 through 4 with the least valid product circuit size. -/
theorem from_machine {T : Templates}
    (hp : ∀ j : ℕ, 1 ≤ j → P_j product T j)
    (hs : ∀ j : ℕ, 1 ≤ j → PhaseSimulation T j)
    {S : Sampling} {C : ℝ} (hq : SamplingCost S C) :
    (∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ ∀ᶠ n : ℕ in atTop,
      ∃ c : List Ins, ValidC c (2 * n) ∧ ComputesMul n c ∧
        (sizeC c : ℝ) ≤ n * Real.log n ^ (1 / 2 + ε n)) ∧
    Bounds ShorG.Msize S C :=
  ⟨(multiplication hp hs).1, compose (multiplication hp hs).2 hq⟩

/-- The same cost bounds for the oblivious record hypothesis of [1, Sections 2 to 6]. -/
theorem from_records (h : Assumption1) {S : Sampling} {C : ℝ} (hs : SamplingCost S C) :
    Bounds ShorG.Msize S C :=
  compose (ShorG.thm1Cost_of_assumption1 h) hs

def identities (k : ℕ) : List Ins := List.replicate k (.g1 id)

def singlePhase (g : ℕ → ℕ) : Templates :=
  fun _ n => ⟨1, [⟨[], 1, id⟩], fun _ => identities (g n)⟩

def unchanged : Output := fun n x y => (bits n x ++ bits n y).take (2 * n)

lemma identities_run (k : ℕ) (l : List Bool) : runC (identities k) l = l := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : Ins.step (.g1 id) l = l := by cases l <;> rfl
    unfold identities
    rw [List.replicate_succ]
    change runC (identities k) (Ins.step (.g1 id) l) = l
    rw [e, ih]

lemma single_budget (g : ℕ → ℕ) (j : ℕ) : P_j unchanged (singlePhase g) j := by
  refine ⟨1, le_rfl, ?_⟩
  filter_upwards [ShorD.eventually_one_le_log, eventually_ge_atTop (1 : ℕ)] with n hl hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht := Real.one_le_rpow (by linarith : 1 ≤ 1 + Real.log n)
    (show 0 ≤ theta j by unfold theta; positivity)
  refine ⟨le_rfl, by simpa [singlePhase] using hl, ?_, ?_, ?_⟩
  · simp [singlePhase]
  · simpa [singlePhase] using one_le_mul_of_one_le_of_one_le hn' ht
  · intro x y _ _
    simp [singlePhase, Schedule.run, Phase.step, unchanged]

/-- A fixed one gate schedule and a quadratic inflation at the same time budget.
The one bit product requires a positive gate count. -/
lemma theorem1_content :
    (∀ j : ℕ, 1 ≤ j → P_j unchanged (singlePhase (fun _ => 1)) j ∧
      PhaseSimulation (singlePhase (fun _ => 1)) j) ∧
    (∀ j : ℕ, 1 ≤ j → P_j unchanged (singlePhase (fun n => n ^ 2)) j) ∧
    (¬ ∃ J : ℕ → ℕ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧
      ∀ᶠ n : ℕ in atTop,
        (sizeC ((singlePhase (fun m => m ^ 2)) (J n + 1) n).phases.circ : ℝ) ≤
          n * Real.log n ^ (1 / 2 + ε n)) ∧
    Admissible 100 1 3 mul1 ∧ ¬ ∃ c : List Ins, ValidC c 2 ∧ sizeC c ≤ 0 ∧ ComputesMul 1 c := by
  refine ⟨fun j _ => ⟨single_budget _ j, 2, by norm_num, ?_⟩,
    fun j _ => single_budget _ j, ?_, admissible_content, ShorB.theorem1_content⟩
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    constructor
    · change ValidC [.wire [], .g1 id] (2 * n)
      exact ⟨⟨Nat.zero_le _, List.Perm.refl []⟩, show 1 ≤ 2 * n by omega, trivial⟩
    · intro p hp
      simp only [singlePhase, List.mem_singleton] at hp
      subst p
      refine ⟨identities_run 1, ?_⟩
      change ((1 : ℕ) : ℝ) ≤ 2 * ((1 : ℕ) : ℝ) * Real.log (2 * ((1 : ℕ) : ℝ))
      rw [Nat.cast_one, mul_one]
      linarith [Real.log_two_gt_d9]
  · rintro ⟨J, ε, he, hb⟩
    apply ShorD.not_sizeBound_bad 4
    intro δ hd
    filter_upwards [hb, he.eventually (gt_mem_nhds hd), ShorD.eventually_one_le_log]
      with n h hn hl
    change ε n < δ at hn
    have hu : (n : ℝ) ^ 2 ≤ n * Real.log n ^ (1 / 2 + ε n) := by
      rw [sizeC_circ] at h
      simpa [singlePhase, Schedule.phases, identities, sizeC, Ins.cost, List.sum_const_nat] using h
    exact hu.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hl (by linarith)) (by positivity))

def linear : Cost := fun x => x
def quadratic : Cost := fun x => x ^ (2 : ℝ)

lemma linear_cost : Thm1Cost (1 / 2) linear := bnd_id (by norm_num)

lemma corollary2_content :
    Thm1Cost (1 / 2) linear ∧ BennettRev (block linear) (revGates linear) (revAncillas linear) ∧
    ModMulStep (revGates linear) (revAncillas linear) (controlGates linear) (controlAncillas linear) ∧
    Bnd 1 (1 / 2) (controlAncillas linear) ∧ ¬ Bnd 1 (1 / 2) (revAncillas quadratic) := by
  refine ⟨linear_cost, simulation_cost _, modular_cost _, (corollary2 linear_cost).2.2.2, fun h => ?_⟩
  apply not_bnd_rpow (a := 1) (a' := 2) (e := 1 / 2) (by norm_num)
  exact h.mono 1 fun x _ => (le_max_left _ _).trans (le_max_right _ _)

lemma corollary3a_content :
    Thm1Cost (1 / 2) linear ∧ ShorCircuitCost (controlGates linear) (orderBudget linear) ∧
    Bnd 2 (1 / 2) (orderBudget linear) ∧ ¬ Bnd 2 (1 / 2) (orderBudget quadratic) := by
  refine ⟨linear_cost, order_cost _, (corollary3a linear_cost).1, fun h => ?_⟩
  apply not_bnd_rpow (a := 2) (a' := 3) (e := 1 / 2) (by norm_num)
  refine h.mono 1 fun x hx => ?_
  have hx0 : 0 < x := by linarith
  have hb : x ^ (2 : ℝ) ≤ block quadratic x := (le_max_left _ _).trans (le_max_right _ _)
  have hc : x ^ (2 : ℝ) ≤ controlGates quadratic x := by
    dsimp only [controlGates, clean, reduction]
    linarith [block_ge quadratic x]
  have he : x ^ (3 : ℝ) = x * x ^ (2 : ℝ) := by
    rw [show (3 : ℝ) = 1 + 2 by norm_num, Real.rpow_add hx0, Real.rpow_one]
  rw [he]
  calc
    _ ≤ 2 * x * controlGates quadratic x :=
      mul_le_mul (by linarith) hc (Real.rpow_nonneg hx0.le _) (by positivity)
    _ ≤ orderBudget quadratic x :=
      le_add_of_nonneg_right (show 0 ≤ 15 * x ^ 2 by positivity)

def exampleSample : Sampling :=
  ⟨dimension, Real.sqrt, fun x => Real.sqrt x * (Real.sqrt x * Real.log x)⟩

lemma sample_cost : SamplingCost exampleSample 2 := by
  refine ⟨by norm_num, 0, fun x hx => ⟨(dimension_le hx).2, ?_⟩⟩
  have hl : 0 ≤ Real.log x := by linarith [one_le_log_of_three hx]
  simp only [exampleSample, pow_zero, mul_one]
  linarith [Real.sqrt_nonneg x,
    mul_nonneg (Real.sqrt_nonneg x) (mul_nonneg (Real.sqrt_nonneg x) hl)]

lemma corollary3b_content :
    Thm1Cost (1 / 2) linear ∧ SamplingCost exampleSample 2 ∧
    Bnd (3 / 2) (1 / 2) (sampleGates linear exampleSample 2) ∧
    ¬ Bnd (3 / 2) (1 / 2) (sampleGates linear ⟨fun _ => 0, quadratic, fun _ => 0⟩ 2) := by
  refine ⟨linear_cost, sample_cost, (corollary3b linear_cost sample_cost).1, fun h => ?_⟩
  apply not_bnd_rpow (a := 3 / 2) (a' := 2) (e := 1 / 2) (by norm_num)
  refine h.mono 1 fun x hx => ?_
  simp [sampleGates, quadratic, clean]
  <;> linarith [Nat.cast_nonneg (α := ℝ) (dimension x)]

lemma corollary4_content :
    Thm1Cost (1 / 2) linear ∧ ShorD.FlowGapBound (network linear).flowRate ∧
    ¬ ShorD.FlowGapBound (network quadratic).flowRate := by
  refine ⟨linear_cost, (corollary4 linear_cost).2.1, fun h => ?_⟩
  obtain ⟨hr, hf⟩ := ShorD.cor4_content.2 4 (by decide)
  apply hf
  intro ε he
  filter_upwards [h ε he, eventually_ge_atTop (2 : ℕ)] with n hu hn
  refine (hr n hn).2.2.trans (le_trans ?_ hu)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : 0 < Real.logb (2 * (4 : ℝ)) n := Real.logb_pos (by norm_num) (by linarith)
  have hs : (n : ℝ) ^ 2 ≤ shiftSize quadratic n := by
    unfold shiftSize quadratic
    rw [Real.rpow_two]
    exact (le_max_left _ _).trans (le_add_of_nonneg_right (by positivity))
  simp only [ShorD.badFam, network, Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num))
    (mul_nonneg (Nat.cast_nonneg n) hb.le)

/-- Linear multiplication and square root sampling satisfy all bounds together.
Quadratic multiplication violates the space bound, and quadratic preparation
violates the gate bound for one sample. -/
lemma compose_content :
    Thm1Cost (1 / 2) linear ∧ SamplingCost exampleSample 2 ∧
    Bounds linear exampleSample 2 ∧ ¬ Bounds quadratic exampleSample 2 ∧
    ¬ Bounds linear ⟨fun _ => 0, quadratic, fun _ => 0⟩ 2 := by
  refine ⟨linear_cost, sample_cost, compose linear_cost sample_cost, ?_, ?_⟩
  · intro h
    exact corollary2_content.2.2.2.2 h.2.2.1
  · intro h
    exact corollary3b_content.2.2.2 h.2.2.2.2.2.2.1

end
end U10CM
