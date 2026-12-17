import U08T1_Cost
import U08Z_Values
import U08Z_Verify

/-!
# Hidden constant reconstruction

The primitives are uniform preparation, a character oracle, coherent evaluation
and root ranking with `LegCirc.RankLabelling`, rank and output measurements,
forward and inverse Fourier transforms over the field, character phases,
and arithmetic at unit price `A`. The two measurements each cost `L = ⌈log₂ q⌉`.
A run reserves one additional character operation and `2d + 2` arithmetic
operations for evaluation by multiply and add, flag handling and decoding.
An optional comparison uses one further query, one character evaluation
and `2d + 2` arithmetic operations for evaluation, subtraction and comparison.
-/

open Finset Polynomial U08T1
open scoped Classical
noncomputable section
namespace U08Z

/-- Arithmetic and character operations for one evaluation and its two scalar operations. -/
def evaluationCost (c : Costs) (A d L : ℕ) : ℕ :=
  c.charPhase d L + A * (2 * d + 2)

/-- The nonquery cost of recovery, including output decoding. -/
def runCost (c : Costs) (A : ℕ) (real : Bool) (d L : ℕ) : ℕ :=
  totalCost c real d L + evaluationCost c A d L

/-- Query count with a single additional observation. -/
def checkedCalls (real : Bool) : ℕ :=
  List.count Op.query (program real ++ [Op.query])

/-- A polynomial bound for a run with a comparison at all input lengths,
and for recovery alone at the given degree and field size. -/
def Budget (c : Costs) (A : ℕ) (real : Bool) (d q : ℕ) : Prop :=
  ∃ B k : ℕ,
    (∀ (s : Bool) (n L : ℕ), runCost c A s n L + evaluationCost c A n L ≤
      B * (n + L + 1) ^ k) ∧
    runCost c A real d (Nat.clog 2 q) ≤
      B * (d + Nat.clog 2 q + 1) ^ k

theorem budget_bound (c : Costs) (A : ℕ) (hR : RootFindingCost c)
    (hF : FourierCost c) (hP : PhaseCost c) (real : Bool) (d q : ℕ) :
    Budget c A real d q := by
  obtain ⟨C₀, k₀, hp⟩ := totalCost_poly c hR hF hP
  have ht : PolyBounded (totalCost c true) := ⟨C₀, k₀, hp true⟩
  have ha : PolyBounded (fun n _ => A * (2 * n + 2)) := by
    refine ⟨A * 2, 1, fun n L => ?_⟩
    rw [pow_one, mul_assoc]
    exact Nat.mul_le_mul_left A (by omega)
  have he : PolyBounded (evaluationCost c A) := hP.1.add ha
  obtain ⟨B, k, hk⟩ := (ht.add he).add he
  have hub : ∀ (s : Bool) (n L : ℕ), runCost c A s n L + evaluationCost c A n L ≤
      B * (n + L + 1) ^ k := by
    intro s n L
    have h := hk n L
    change totalCost c true n L + evaluationCost c A n L + evaluationCost c A n L ≤ _ at h
    rw [totalCost_eq] at h
    rw [runCost, totalCost_eq]
    exact h
  exact ⟨B, k, hub, (Nat.le_add_right _ _).trans (hub real d (Nat.clog 2 q))⟩

/-- Constant prices for preparation, the coherent root map, a Fourier transform
in either direction, and a character operation. -/
def fixedPrices (P R T H : ℕ) : Costs where
  prepare := fun _ _ => P
  rootMap := fun _ _ => R
  fourier := fun _ _ => T
  charPhase := fun _ _ => H

/-- Fixed primitive prices give an affine bound in the degree and bit length. -/
theorem fixed_cost (P R T H A : ℕ) (s : Bool) (d L : ℕ) :
    runCost (fixedPrices P R T H) A s d L =
      P + R + 2 * T + 2 * H + 2 * L + A * (2 * d + 2) ∧
    (∀ q, Budget (fixedPrices P R T H) A s d q) := by
  constructor
  · rw [runCost, totalCost_eq, evaluationCost]
    simp only [fixedPrices]
    ring
  · intro q
    exact budget_bound (fixedPrices P R T H) A (polyBounded_const R) (polyBounded_const T)
      ⟨polyBounded_const H, polyBounded_const P⟩ s d q

/-- An exponential root map violates the uniform bound even at fixed arithmetic price. -/
theorem budget_without_root_bound (A : ℕ) (real : Bool) (d q : ℕ) :
    ∃ c : Costs, FourierCost c ∧ PhaseCost c ∧ ¬ RootFindingCost c ∧ ¬ Budget c A real d q := by
  obtain ⟨c, hf, hp, hn, hb⟩ := theorem1_cost_fails_without_rootfinding_bound
  refine ⟨c, hf, hp, hn, ?_⟩
  rintro ⟨B, k, hu, _⟩
  apply hb
  refine ⟨B, k, fun s n L => ?_⟩
  have h := hu s n L
  unfold runCost at h
  omega

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Queries for recovery, queries with a comparison, and the bound on all other operations. -/
def Resources (c : Costs) (A : ℕ) (χ : MulChar F ℂ) (d : ℕ) : Prop :=
  oracleCalls (decide (IsRealChar χ)) = (if IsRealChar χ then 1 else 2) ∧
  checkedCalls (decide (IsRealChar χ)) = oracleCalls (decide (IsRealChar χ)) + 1 ∧
  Budget c A (decide (IsRealChar χ)) d (Fintype.card F)

/-- Mass of a field output after discarding both flagged branches and forgetting the rank. -/
def mass (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (h : F[X])
    (r : F → Fin h.natDegree) (D z : F) : ℝ :=
  ∑ j : Fin h.natDegree, Complex.normSq (LegCirc.stateFinal χ ψ h r D (z, ((j, false), false)))

/-- Theorem 1. The ideal circuit has unit norm, with a polynomial cost bound
uniform in the degree and bit length. Its success probability is the rank sum,
with the power map bound and the exact quadratic value in odd characteristic. -/
theorem theorem1 (c : Costs) (A : ℕ) (hR : RootFindingCost c) (hF : FourierCost c)
    (hP : PhaseCost c) (χ : MulChar F ℂ) (hχ : χ ≠ 1) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (h : F[X]) (hd : 1 ≤ h.natDegree) (hq : h.natDegree < Fintype.card F)
    (r : F → Fin h.natDegree) (hr : LegCirc.RankLabelling h r) (D : F) :
    Resources c A χ h.natDegree ∧
    LegCirc.nrm (LegCirc.stateFinal χ ψ h r D) = 1 ∧
    mass χ ψ h r D D = rankSum h D ∧
    (1 - (h.natDegree : ℝ) / Fintype.card F) ^ 2 / h.natDegree ≤ mass χ ψ h r D D ∧
    (∀ d : ℕ, h = X ^ d →
      (1 - (Nat.gcd d (Fintype.card F - 1) : ℝ) / Fintype.card F) ^ 2 /
        Nat.gcd d (Fintype.card F - 1) ≤ mass χ ψ h r D D) ∧
    (h.natDegree = 2 → (2 : F) ≠ 0 →
      mass χ ψ h r D D = quadraticValue (Fintype.card F) (LegF.fibre h D).card) := by
  have hm : mass χ ψ h r D D = rankSum h D :=
    (LegCirc.circuit_success χ hχ ψ hψ h hd hq r hr D).trans
      (LegF.success_exact χ hχ ψ hψ h hd hq D)
  refine ⟨⟨?_, ?_, budget_bound c A hR hF hP _ _ _⟩,
    LegCirc.stateFinal_nrm χ ψ hψ h r hr, hm,
    LegCirc.circuit_theorem1 χ hχ ψ hψ h hd hq r hr D, ?_, ?_⟩
  · by_cases he : IsRealChar χ
    · simp [he, oracleCalls_real]
    · simp [he, oracleCalls_nonreal]
  · simp only [checkedCalls, oracleCalls, List.count_append, List.count_singleton_self]
  · intro d he
    have hn : h.natDegree = d := by rw [he, natDegree_X_pow]
    rw [hm, he]
    exact monomial_value d (by omega) (by omega) D
  · intro hn h2
    exact hm.trans (quadratic_value h hn h2 D)

/-- The known part of a monic quadratic with linear coefficient `b`. -/
def known (b : F) : F[X] := X ^ 2 + C b * X

theorem degree_known (b : F) : (known b).natDegree = 2 := by
  unfold known
  rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  exact (natDegree_C_mul_le b X).trans_lt (by simp)

/-- The polynomial decoded from a measured shift. -/
def decode (b z : F) : F[X] := known b - C z

/-- Probability of the decoded polynomial being exactly `X² + bX + c`. -/
def recoveryProb (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (b c : F)
    (r : F → Fin (known b).natDegree) : ℝ :=
  ∑ z : F, if decode b z = X ^ 2 + C b * X + C c then mass χ ψ (known b) r (-c) z else 0

theorem recovery_eq (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (b c : F)
    (r : F → Fin (known b).natDegree) :
    recoveryProb χ ψ b c r = mass χ ψ (known b) r (-c) (-c) := by
  have he : ∀ z, decode b z = X ^ 2 + C b * X + C c ↔ z = -c := by
    intro z
    change known b - C z = known b + C c ↔ _
    rw [sub_eq_add_neg, add_right_inj, ← map_neg, C_inj, neg_eq_iff_eq_neg]
  simp only [recoveryProb, he, Fintype.sum_ite_eq']

/-- With known linear coefficient the output polynomial is obtained by negating
the measured shift. One additional comparison always accepts the true constant.
Every false constant is rejected at some point. -/
theorem monic_recovery (cost : Costs) (A : ℕ) (hR : RootFindingCost cost)
    (hF : FourierCost cost) (hP : PhaseCost cost)
    (χ : MulChar F ℂ) (hχ : χ ≠ 1) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (hq : 2 < Fintype.card F) (b c : F)
    (r : F → Fin (known b).natDegree) (hr : LegCirc.RankLabelling (known b) r) :
    Resources cost A χ 2 ∧
    (∀ x, oracle χ (known b) (-c) x = χ (x ^ 2 + b * x + c)) ∧
    recoveryProb χ ψ b c r = rankSum (known b) (-c) ∧
    (1 - 2 / (Fintype.card F : ℝ)) ^ 2 / 2 ≤ recoveryProb χ ψ b c r ∧
    ((2 : F) ≠ 0 → recoveryProb χ ψ b c r =
      quadraticValue (Fintype.card F) (LegF.fibre (known b) (-c)).card) ∧
    (∀ e : F, (∀ x, matchesAt χ (known b) (-e) x (χ (x ^ 2 + b * x + c))) ↔ e = c) := by
  have hd := degree_known b
  obtain ⟨ht, _, hm, hge, _, hex⟩ := theorem1 cost A hR hF hP χ hχ ψ hψ (known b)
    (by omega) (by omega) r hr (-c)
  have ho : ∀ x, oracle χ (known b) (-c) x = χ (x ^ 2 + b * x + c) := by
    intro x
    simp [oracle, known]
  rw [recovery_eq]
  refine ⟨?_, ho, hm, ?_, hex hd, ?_⟩
  · rwa [hd] at ht
  · simpa only [hd, Nat.cast_ofNat] using hge
  · intro e
    simpa only [ho, neg_inj] using comparison_iff χ hχ (known b) hd (-c) (-e)

/-- At `q = 5` and `h = X²` both value formulas apply. At degree zero
the power lower bound and the quadratic formula both fail. -/
theorem values_content :
    (1 : ℕ) ≤ 2 ∧ 2 < Fintype.card (ZMod 5) ∧ (2 : ZMod 5) ≠ 0 ∧
    (X ^ 2 : (ZMod 5)[X]).natDegree = 2 ∧
    rankSum (X ^ 2 : (ZMod 5)[X]) 0 = 8 / 25 ∧
    rankSum (X ^ 0 : (ZMod 5)[X]) 0 <
      (1 - (Nat.gcd 0 (5 - 1) : ℝ) / 5) ^ 2 / Nat.gcd 0 (5 - 1) ∧
    rankSum (X ^ 0 : (ZMod 5)[X]) 0 ≠
      quadraticValue 5 (LegF.fibre (X ^ 0 : (ZMod 5)[X]) 0).card := by
  have hp : rankSum (X ^ 2 : (ZMod 5)[X]) 0 = 8 / 25 := by
    unfold rankSum
    rw [natDegree_X_pow]
    simp only [sum_range_succ, sum_range_zero, LegF.rankDiff_X_sq_zero,
      LegF.rankDiff_X_sq_one, ZMod.card]
    norm_num
  have hz : rankSum (X ^ 0 : (ZMod 5)[X]) 0 = 0 := by simp [rankSum]
  refine ⟨by decide, by rw [ZMod.card]; decide, by decide, natDegree_X_pow 2, hp, ?_, ?_⟩
  · rw [hz]
    norm_num
  · rw [hz]
    norm_num [quadraticValue, LegF.fibre]

/-- At five elements with the quadratic character the squared input has
success mass `8/25`. An exponential root cost breaks the resource conclusion
on the same field with the same arithmetic price. -/
theorem theorem1_content :
    LegF.chi5 ≠ 1 ∧ (ZMod.stdAddChar : AddChar (ZMod 5) ℂ).IsPrimitive ∧
    1 ≤ (X ^ 2 : (ZMod 5)[X]).natDegree ∧
    (X ^ 2 : (ZMod 5)[X]).natDegree < Fintype.card (ZMod 5) ∧
    (RootFindingCost polyCosts ∧ FourierCost polyCosts ∧ PhaseCost polyCosts) ∧
    (∃ r : ZMod 5 → Fin (X ^ 2 : (ZMod 5)[X]).natDegree,
      LegCirc.RankLabelling (X ^ 2) r ∧ Resources polyCosts 1 LegF.chi5 2 ∧
      mass LegF.chi5 ZMod.stdAddChar (X ^ 2) r 0 0 = 8 / 25) ∧
    (∃ cost : Costs, FourierCost cost ∧ PhaseCost cost ∧ ¬ RootFindingCost cost ∧
      ¬ Resources cost 1 LegF.chi5 2) := by
  have hd : 1 ≤ (X ^ 2 : (ZMod 5)[X]).natDegree := by rw [natDegree_X_pow]; decide
  have hq : (X ^ 2 : (ZMod 5)[X]).natDegree < Fintype.card (ZMod 5) := by
    rw [natDegree_X_pow, ZMod.card]; decide
  obtain ⟨r, hr⟩ := LegCirc.exists_rankLabelling _ hd
  obtain ⟨hR, hF, hP⟩ := polyCosts_hyps
  have hψ := ZMod.isPrimitive_stdAddChar 5
  obtain ⟨ht, _, hm, _⟩ := theorem1 polyCosts 1 hR hF hP LegF.chi5 LegF.chi5_ne_one
    ZMod.stdAddChar hψ (X ^ 2) hd hq r hr 0
  rw [natDegree_X_pow] at ht
  obtain ⟨cost, hf, hp, hn, hb⟩ :=
    budget_without_root_bound 1 (decide (IsRealChar LegF.chi5)) 2 (Fintype.card (ZMod 5))
  exact ⟨LegF.chi5_ne_one, hψ, hd, hq, polyCosts_hyps,
    ⟨r, hr, ht, hm.trans values_content.2.2.2.2.1⟩, ⟨cost, hf, hp, hn, fun h => hb h.2.2⟩⟩

/-- For `X² - 2` over five elements no root is removed and the recovery
probability is `13/25`. Dropping nontriviality permits the false constant
`-3` to pass at every point. -/
theorem monic_recovery_content :
    LegF.chi5 ≠ 1 ∧ (ZMod.stdAddChar : AddChar (ZMod 5) ℂ).IsPrimitive ∧
    2 < Fintype.card (ZMod 5) ∧ (2 : ZMod 5) ≠ 0 ∧
    (RootFindingCost polyCosts ∧ FourierCost polyCosts ∧ PhaseCost polyCosts) ∧
    (∃ r : ZMod 5 → Fin (known (0 : ZMod 5)).natDegree,
      LegCirc.RankLabelling (known 0) r ∧ Resources polyCosts 1 LegF.chi5 2 ∧
      recoveryProb LegF.chi5 ZMod.stdAddChar 0 (-2) r = 13 / 25) ∧
    ¬ (∀ e : ZMod 5, (∀ x, matchesAt 1 (known 0) (-e) x
      ((1 : MulChar (ZMod 5) ℂ) (x ^ 2 + 0 * x + -2))) ↔ e = -2) := by
  have hq : 2 < Fintype.card (ZMod 5) := by rw [ZMod.card]; decide
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  have hd : 1 ≤ (known (0 : ZMod 5)).natDegree := by rw [degree_known]; decide
  obtain ⟨r, hr⟩ := LegCirc.exists_rankLabelling _ hd
  obtain ⟨hR, hF, hP⟩ := polyCosts_hyps
  have hψ := ZMod.isPrimitive_stdAddChar 5
  obtain ⟨ht, _, _, _, hv, _⟩ := monic_recovery polyCosts 1 hR hF hP LegF.chi5
    LegF.chi5_ne_one ZMod.stdAddChar hψ hq 0 (-2) r hr
  refine ⟨LegF.chi5_ne_one, hψ, hq, h2, polyCosts_hyps, ⟨r, hr, ht, ?_⟩, ?_⟩
  · have hf : (LegF.fibre (known (0 : ZMod 5)) 2).card = 0 := by
      simp only [LegF.fibre, known, eval_add, eval_mul, eval_C, eval_pow, eval_X]
      decide
    rw [hv h2, neg_neg, hf, ZMod.card]
    norm_num [quadraticValue]
  · intro hall
    have he : (-3 : ZMod 5) = -2 := by
      apply (hall (-3)).mp
      intro x
      simpa [known, oracle, sub_eq_add_neg] using comparison_without_nontrivial.2 x
    exact comparison_without_nontrivial.1 (neg_inj.mp he)

end U08Z
