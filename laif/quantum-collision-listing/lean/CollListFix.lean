import CollListMain
import CollListFixNA

/-!
# Repairs of the statements of the collision-listing library

1. The cost cap on one level of the phase search is an assumption about the implementation: it is named
   `LevelCostCap`. The cost of a quantum-walk level is stated through setup, update and check costs and the
   spectral gap (`MNRSWalkCost`), and the cap is derived from it.
2. The lower bound of [4, Theorem 12] is stated over an abstract query model with one universal constant `c`
   and an explicit parameter regime (`LiuZhandryModel`); the reduction `cor2_lower_model` is proved from it.
-/

namespace CollListMain

open CollList QueryModel.Prog Real

section LevelCost

variable {α : Type}

/-- Assumption on the implementation of one level of the phase search: at precision `2^(-i)` on a subset
of size `s` a level takes at most `κ 2^i (⌊√s⌋ + 1)` units of time. -/
abbrev LevelCostCap (actual : LQ α → ℕ) (κ : ℕ) : Prop := MNRSIterateCost actual κ

theorem LevelCostCap_iff {actual : LQ α → ℕ} {κ : ℕ} :
    LevelCostCap actual κ ↔ MNRSIterateCost actual κ := Iff.rfl

/-- Cost of a quantum-walk level in terms of setup `S`, update `U`, check `C` and a spectral gap `δ q`
with `1/δ q ≤ max 1 s`: setup once, then `2^i` rounds of `⌈Real.sqrt (1/δ)⌉` updates and one check. -/
def MNRSWalkCost (actual : LQ α → ℕ) (S U C : ℕ) (δ : LQ α → ℝ) : Prop :=
  (∀ q, 0 < δ q ∧ 1 / δ q ≤ max 1 (q.s : ℝ)) ∧
  ∀ q, actual q ≤ S + 2 ^ q.i * (⌈Real.sqrt (1 / δ q)⌉₊ * U + C)

theorem ceil_sqrt_le (s : ℕ) {x : ℝ} (hx : x ≤ max 1 (s : ℝ)) : ⌈Real.sqrt x⌉₊ ≤ Nat.sqrt s + 1 := by
  rw [Nat.ceil_le]
  push_cast
  calc Real.sqrt x ≤ Real.sqrt (max 1 (s:ℝ)) := Real.sqrt_le_sqrt hx
    _ ≤ _ := by
      rcases le_total 1 (s:ℝ) with h | h
      · rw [max_eq_right h]; exact Real.real_sqrt_lt_nat_sqrt_succ.le
      · rw [max_eq_left h]; simp

/-- The cap on a level follows from the walk cost, with `κ = S + U + C`. -/
theorem walkCost_levelCap {actual : LQ α → ℕ} {S U C : ℕ} {δ : LQ α → ℝ}
    (h : MNRSWalkCost actual S U C δ) : LevelCostCap actual (S + U + C) := by
  intro q
  have h1 := ceil_sqrt_le q.s (h.1 q).2
  have h2 := h.2 q
  have hp : 1 ≤ 2 ^ q.i := Nat.one_le_two_pow
  unfold levelCost
  set P := 2 ^ q.i
  set R := Nat.sqrt q.s + 1
  have hR : 1 ≤ R := by omega
  have hPR : 1 ≤ P * R := Nat.mul_pos hp hR
  calc actual q ≤ S + P * (⌈Real.sqrt (1 / δ q)⌉₊ * U + C) := h2
    _ ≤ S + P * (R * U + C) := by gcongr
    _ ≤ (S + U + C) * P * R := by
      have e1 : S * 1 ≤ S * (P * R) := Nat.mul_le_mul le_rfl hPR
      have e2 : U * 1 ≤ U * (P * R) := Nat.mul_le_mul le_rfl hPR
      have e3 : C * 1 ≤ C * (P * R) := Nat.mul_le_mul le_rfl hPR
      nlinarith [e1, e2, e3]

/-- The expected-cost bound for the phase search in terms of the walk costs. -/
theorem level_cost_bound_walk {actual : LQ α → ℕ} {S U C : ℕ} {δ : LQ α → ℝ}
    (h : MNRSWalkCost actual S U C δ) (ans : (q : LQ α) → PMF (Option (Finset α)))
    (p : QueryModel.Prog (LQ α) (LR α) (Option (Finset α))) :
    expCost ans actual p ≤ expCost ans (levelCost (S + U + C)) p :=
  level_cost_bound (walkCost_levelCap h) ans p

/-- Non-vacuity: the cap holds for `levelCost κ` itself, and the walk cost holds for the cost it describes. -/
theorem walkCost_content (S U C : ℕ) :
    MNRSWalkCost (α := ℕ) (fun q => S + 2 ^ q.i * (⌈Real.sqrt (max 1 (q.s : ℝ))⌉₊ * U + C)) S U C
      (fun q => 1 / max 1 (q.s : ℝ)) := by
  refine ⟨fun q => ⟨by positivity, by simp⟩, fun q => ?_⟩
  simp

/-- The cap can fail: with `κ = 1` it does not cover a level that costs `levelCost 2`. -/
theorem levelCostCap_needs_kappa : ¬ LevelCostCap (α := ℕ) (levelCost 2) 1 := by
  intro h
  have := h ⟨∅, 1, 0⟩
  simp [levelCost] at this

/-- The walk cost can fail: a level costing more than the setup-update-check budget violates it. -/
theorem walkCost_needs_budget :
    ¬ MNRSWalkCost (α := ℕ) (fun _ => 10) 1 1 1 (fun _ => 1) := by
  intro h
  have := h.2 ⟨∅, 0, 0⟩
  simp at this

end LevelCost

section LZ

/-- An abstract query model for finding `j` disjoint 2-collisions of a random function with range size `M`:
`Ach j M` is the set of pairs (success probability, number of queries) that algorithms attain, and `Reg j M` is
the parameter regime in which the cited lower bound is stated. -/
structure CollModel where
  Ach : ℕ → ℝ → Set (ℝ × ℝ)
  Reg : ℕ → ℝ → Prop

/-- The lower bound [4, Theorem 12] over the model `Mo`, with one constant `c` for all parameters in the regime:
every algorithm with success probability at least `1/42` uses at least `c j^(2/3) M^(1/3)` queries. -/
def LiuZhandryModel (Mo : CollModel) (c : ℝ) : Prop :=
  0 < c ∧ ∀ j M, Mo.Reg j M → ∀ p q, (p, q) ∈ Mo.Ach j M → 1/42 ≤ p →
    c * ((j:ℝ) ^ ((2:ℝ)/3) * M ^ ((1:ℝ)/3)) ≤ q

/-- Corollary 2 lower bound over the model: an algorithm for the problem with `N` points whose reduction yields
`demand K` disjoint collisions in the regime of the cited bound needs `c/16 N^(2/3) K^(1/3)` queries. -/
theorem cor2_lower_model {Mo : CollModel} {c N M μ V loss p queries : ℝ} {K : ℕ}
    (hN : 0 < N) (hM : 0 < M) (hK : 1 ≤ K) (hsize : N^2 ≤ M * K)
    (hμ1 : (K:ℝ)/4 ≤ μ) (hμ2 : μ ≤ (K:ℝ)/2) (hV : V ≤ μ) (hV0 : 0 ≤ V)
    (hloss : loss ≤ 1/56) (hsuccess : (2/3) * (goodMass K μ V - loss) ≤ p)
    (hLZ : LiuZhandryModel Mo c) (hreg : Mo.Reg (demand K) M)
    (hach : (p, queries) ∈ Mo.Ach (demand K) M) :
    c/16 * (N ^ ((2:ℝ)/3) * (K:ℝ) ^ ((1:ℝ)/3)) ≤ queries :=
  cor2_lower hN hM hK hsize hμ1 hμ2 hV hV0 hloss hsuccess hLZ.1
    (fun hp => hLZ.2 _ _ hreg p queries hach hp)

/-- A model in which the success probability is at most the number of queries divided by `j^(2/3) M^(1/3)`. -/
noncomputable def linModel : CollModel where
  Ach j M := {pq | 0 ≤ pq.2 ∧ pq.1 ≤ pq.2 / ((j:ℝ) ^ ((2:ℝ)/3) * M ^ ((1:ℝ)/3))}
  Reg j M := 1 ≤ j ∧ 1 ≤ M

/-- Non-vacuity: the cited bound holds in `linModel` with `c = 1/42`. -/
theorem linModel_LZ : LiuZhandryModel linModel (1/42) := by
  refine ⟨by norm_num, ?_⟩
  rintro j M ⟨hj, hM⟩ p q ⟨hq, hpq⟩ hp
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hX : 0 < (j:ℝ) ^ ((2:ℝ)/3) * M ^ ((1:ℝ)/3) := by positivity
  have h1 : 1/42 ≤ q / ((j:ℝ) ^ ((2:ℝ)/3) * M ^ ((1:ℝ)/3)) := hp.trans hpq
  rw [le_div_iff₀ hX] at h1
  linarith

/-- The cited bound fails in a model that contains an algorithm with no queries and success probability one. -/
def badModel : CollModel where
  Ach _ _ := {pq | pq = (1, 0)}
  Reg _ _ := True

theorem badModel_not_LZ (c : ℝ) : ¬ LiuZhandryModel badModel c := by
  rintro ⟨hc, h⟩
  have := h 1 1 trivial 1 0 rfl (by norm_num)
  simp at this
  linarith

/-- The hypotheses of `cor2_lower_model` can hold together: `K = 1`, `N = M = 1`, and the model `linModel`. -/
theorem cor2_lower_model_content :
    ∃ p q : ℝ, (2/3) * (goodMass 1 (1/4) 0 - 0) ≤ p ∧ (p, q) ∈ linModel.Ach (demand 1) 1 ∧
      linModel.Reg (demand 1) 1 ∧ 0 < q ∧
      (1/42 : ℝ)/16 * ((1:ℝ) ^ ((2:ℝ)/3) * ((1:ℕ):ℝ) ^ ((1:ℝ)/3)) ≤ q := by
  have hg : 1/28 ≤ goodMass 1 (1/4) 0 - 0 := (by norm_num [goodMass])
  refine ⟨(2/3) * (goodMass 1 (1/4) 0 - 0), (2/3) * (goodMass 1 (1/4) 0 - 0), le_rfl, ?_, ?_, ?_, ?_⟩
  · have : demand 1 = 1 := by norm_num [demand]
    simp only [linModel, Set.mem_setOf_eq, this]
    constructor <;> norm_num <;> linarith
  · norm_num [linModel, demand]
  · linarith
  · norm_num; linarith

end LZ

#print axioms ceil_sqrt_le
#print axioms walkCost_levelCap
#print axioms level_cost_bound_walk
#print axioms walkCost_content
#print axioms levelCostCap_needs_kappa
#print axioms walkCost_needs_budget
#print axioms cor2_lower_model
#print axioms linModel_LZ
#print axioms badModel_not_LZ
#print axioms cor2_lower_model_content

end CollListMain
