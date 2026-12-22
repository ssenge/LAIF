import LPType.Model
import Mathlib

/-!
# The law of the outcome and of the number of queries of an adaptive quantum algorithm
-/

open Finset
open scoped ENNReal

namespace LPType

variable {J : Type} [Fintype J] [DecidableEq J] {k w T : ℕ} {E : Type}

/-- A unitary matrix preserves the squared norm. -/
theorem sum_normSq_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix.unitaryGroup ι ℂ)
    (v : ι → ℂ) : ∑ i, Complex.normSq ((U : Matrix ι ι ℂ).mulVec v i) = ∑ i, Complex.normSq (v i) := by
  have h : ∀ u : ι → ℂ, ((∑ i, Complex.normSq (u i) : ℝ) : ℂ) = dotProduct (star u) u := by
    intro u
    rw [Complex.ofReal_sum]
    exact sum_congr rfl fun i _ => by
      rw [Complex.normSq_eq_conj_mul_self]; rfl
  apply Complex.ofReal_injective
  rw [h, h, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  have : (U : Matrix ι ι ℂ).conjTranspose * (U : Matrix ι ι ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.1 U.2
  rw [this, Matrix.one_mulVec]

/-- The query permutes the basis states. -/
theorem sum_normSq_query (x : J → Fin k) (v : QBasis J k w → ℂ) :
    ∑ s, Complex.normSq ((queryMatrix x).mulVec v s) = ∑ s, Complex.normSq (v s) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : IsEmpty (QBasis J 0 w) := ⟨fun s => s.2.1.elim0⟩
    simp
  have : NeZero k := ⟨by omega⟩
  let e : QBasis J k w ≃ QBasis J k w :=
    { toFun := fun s => (s.1, s.2.1 + x s.1, s.2.2)
      invFun := fun s => (s.1, s.2.1 - x s.1, s.2.2)
      left_inv := fun s => by simp
      right_inv := fun s => by simp }
  have h : ∀ s, (queryMatrix x).mulVec v (e s) = v s := by
    intro s
    rw [Matrix.mulVec, dotProduct, sum_eq_single s]
    · simp [queryMatrix, e]
    · intro s' _ hs'
      have : e s ≠ e s' := fun h => hs' (e.injective h).symm
      simp only [queryMatrix, Matrix.of_apply]
      rw [if_neg (show ¬ e s = (s'.1, s'.2.1 + x s'.1, s'.2.2) from this), zero_mul]
    · simp
  rw [← e.sum_comp]
  exact sum_congr rfl fun s _ => by rw [h]

/-- The final state has norm one. -/
theorem sum_normSq_state (A : QAlg J k w T E) (x : J → Fin k) (t : ℕ) (ht : t ≤ T) :
    ∑ s, Complex.normSq (A.state x t ht s) = 1 := by
  induction t with
  | zero =>
    rw [QAlg.state, sum_normSq_unitary]
    rw [sum_eq_single A.init]
    · simp
    · intro s _ hs; simp [Pi.single_apply, hs]
    · simp
  | succ t ih =>
    rw [QAlg.state, sum_normSq_unitary, sum_normSq_query]
    exact ih _

theorem outProb_nonneg [DecidableEq E] (A : QAlg J k w T E) (x : J → Fin k) (e : E) :
    0 ≤ A.outProb x e :=
  sum_nonneg fun s _ => by
    split_ifs
    · exact Complex.normSq_nonneg _
    · exact le_rfl

theorem sum_outProb {m : ℕ} (A : QAlg J k w T (Fin m)) (x : J → Fin k) :
    ∑ o, A.outProb x o = 1 := by
  unfold QAlg.outProb
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, if_true]
  exact sum_normSq_state A x T le_rfl

/-- The law of the measurement outcome of a circuit. -/
noncomputable def outLaw {m : ℕ} (A : QAlg J k w T (Fin m)) (x : J → Fin k) : PMF (Fin m) :=
  PMF.ofFintype (fun o => ENNReal.ofReal (A.outProb x o)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun o _ => outProb_nonneg A x o, sum_outProb,
      ENNReal.ofReal_one])

/-- The joint law of the output and the number of queries. -/
noncomputable def AdaptiveAlg.law (x : J → Fin k) : AdaptiveAlg J k E → PMF (E × ℕ)
  | .done e => PMF.pure (e, 0)
  | .step _ _ T A next => (outLaw A x).bind fun o =>
      ((next o).law x).map fun y => (y.1, y.2 + T)

theorem AdaptiveAlg.failProb_nonneg (x : J → Fin k) (good : E → Prop) (A : AdaptiveAlg J k E) :
    0 ≤ A.failProb x good := by
  induction A with
  | done e => simp only [failProb]; split_ifs <;> norm_num
  | step m w T A next ih =>
    exact sum_nonneg fun o _ => mul_nonneg (outProb_nonneg A x o) (ih o)

theorem AdaptiveAlg.expCost_nonneg (x : J → Fin k) (A : AdaptiveAlg J k E) : 0 ≤ A.expCost x := by
  induction A with
  | done e => exact le_rfl
  | step m w T A next ih =>
    exact add_nonneg (Nat.cast_nonneg _) (sum_nonneg fun o _ => mul_nonneg (outProb_nonneg A x o) (ih o))

theorem AdaptiveAlg.law_fail (x : J → Fin k) (good : E → Prop) (A : AdaptiveAlg J k E) :
    (A.law x).toOuterMeasure {y | ¬ good y.1} = ENNReal.ofReal (A.failProb x good) := by
  classical
  induction A with
  | done e =>
    simp only [law, failProb, PMF.toOuterMeasure_pure_apply, Set.mem_setOf_eq]
    by_cases h : good e <;> simp [h]
  | step m w T A next ih =>
    rw [law, PMF.toOuterMeasure_bind_apply, tsum_fintype, failProb,
      ENNReal.ofReal_sum_of_nonneg fun o _ =>
        mul_nonneg (outProb_nonneg A x o) (failProb_nonneg x good _)]
    refine sum_congr rfl fun o _ => ?_
    rw [PMF.toOuterMeasure_map_apply, ENNReal.ofReal_mul (outProb_nonneg A x o), ← ih o]
    rfl

theorem tsum_map_nat {α γ : Type*} (μ : PMF α) (g : α → γ) (f : γ → ℝ≥0∞) :
    ∑' r, (μ.map g) r * f r = ∑' y, μ y * f (g y) := by
  classical
  simp only [PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun y => ?_
  rw [tsum_eq_single (g y)]
  · simp
  · intro c hc
    simp [hc]

theorem AdaptiveAlg.law_cost (x : J → Fin k) (A : AdaptiveAlg J k E) :
    ∑' y, A.law x y * (y.2 : ℝ≥0∞) = ENNReal.ofReal (A.expCost x) := by
  induction A with
  | done e =>
    rw [law, expCost, ENNReal.ofReal_zero, ENNReal.tsum_eq_zero]
    intro y
    rw [PMF.pure_apply]
    split_ifs with h
    · simp [h]
    · simp
  | step m w T A next ih =>
    have hb : ∑' y, ((AdaptiveAlg.step m w T A next).law x) y * (y.2 : ℝ≥0∞)
        = ∑ o, outLaw A x o * ∑' y, (((next o).law x).map fun y => (y.1, y.2 + T)) y * (y.2 : ℝ≥0∞) := by
      simp only [law, PMF.bind_apply, ← ENNReal.tsum_mul_right]
      rw [ENNReal.tsum_comm, tsum_fintype]
      exact sum_congr rfl fun o _ => by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun y => mul_assoc _ _ _
    have hin : ∀ o, ∑' y, (((next o).law x).map fun y => (y.1, y.2 + T)) y * (y.2 : ℝ≥0∞)
        = ENNReal.ofReal ((next o).expCost x + T) := by
      intro o
      rw [tsum_map_nat ((next o).law x) (fun y => (y.1, y.2 + T)) (fun y => (y.2 : ℝ≥0∞))]
      simp only [Nat.cast_add, mul_add]
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ih o,
        ENNReal.ofReal_add (expCost_nonneg _ _) (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [hb, expCost]
    have h1 : (T : ℝ) + ∑ o, A.outProb x o * (next o).expCost x
        = ∑ o, A.outProb x o * ((next o).expCost x + T) := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, sum_outProb, one_mul]
      ring
    rw [h1, ENNReal.ofReal_sum_of_nonneg fun o _ => mul_nonneg (outProb_nonneg A x o)
      (add_nonneg (expCost_nonneg _ _) (Nat.cast_nonneg _))]
    refine sum_congr rfl fun o _ => ?_
    rw [hin, ENNReal.ofReal_mul (outProb_nonneg A x o)]
    rfl

end LPType
