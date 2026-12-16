import Mathlib
import LegendreRecon.Amplitude

/-!
# Theorem 1: success probability of the hidden constant term algorithm

Uses `LegendreRecon.success_probability` and `LegendreRecon.normSq_gaussSum`.

Statements (all proved below):
* `LegF.success_exact` : success probability equals `∑_{j<d} |H_j \ {D}|² / q²`.
* `LegF.theorem1` : success probability `≥ (1 - d/q)² / d`  (`1 ≤ d < q`, `d = natDegree h`).
* `LegF.theorem1_content` : the hypotheses are satisfiable (`ZMod 5`, `h = X²`), the probability is then
  `1/2 + ...` exactly computed, and the conclusion fails when `d < q` is dropped.

Model. `F` finite field with `q` elements, `h ∈ F[X]` of degree `d ≥ 1`, `D ∈ F`, `f = h - D`.
`H_j = {y : #h⁻¹(y) > j}` for `j < d`.  Step 1 keeps the run with probability `N/q`, `N = #{x : f x ≠ 0}`;
the rank `j` is measured with probability `|H_j \ {D}|/N`; step 3 returns `D` with probability
`|H_j \ {D}|/q` (the exact quantity of `LegendreRecon.success_probability`).

The condition `d < q` is implicit in the bound `N ≥ q - d`; for `q ≤ d` the claim is false
(see `theorem1_content`).
-/

open Finset Polynomial

namespace LegF

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The fibre `h⁻¹(y)`. -/
def fibre (h : F[X]) (y : F) : Finset F := univ.filter fun x => h.eval x = y

/-- `H_j = {y : #h⁻¹(y) > j}`. -/
def rankSet (h : F[X]) (j : ℕ) : Finset F := univ.filter fun y => j < (fibre h y).card

/-- `H_j \ {D}`. -/
def rankDiff (h : F[X]) (D : F) (j : ℕ) : Finset F := (rankSet h j).filter (· ≠ D)

/-- `N = #{x : f(x) ≠ 0}` for `f = h - D`. -/
noncomputable def nonzeroCount (h : F[X]) (D : F) : ℕ := (univ.filter fun x => (h - C D).eval x ≠ 0).card

/-- Probability of measuring rank `j`: `(N/q) * (|H_j \ {D}| / N)`. -/
noncomputable def rankProb (h : F[X]) (D : F) (j : ℕ) : ℝ :=
  ((nonzeroCount h D : ℝ) / Fintype.card F) * (((rankDiff h D j).card : ℝ) / nonzeroCount h D)

/-- Probability that step 3 returns `D` given the measured rank `j`: the exact quantity of
`LegendreRecon.success_probability` for the start state `1_{H_j}(y) χ(y - D)`. -/
noncomputable def rankSuccess (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (h : F[X]) (D : F) (j : ℕ) : ℝ :=
  Complex.normSq ((Fintype.card F : ℂ)⁻¹ *
      ∑ k, χ k * ψ (-(k * D)) * ∑ y, (if y ∈ rankSet h j then 1 else 0) * χ (y - D) * ψ (k * y)) /
    ∑ y, Complex.normSq ((if y ∈ rankSet h j then 1 else 0) * χ (y - D))

/-- Total success probability: sum over the ranks `j < d` of `P(j) * P(D | j)`. -/
noncomputable def successProb (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (h : F[X]) (D : F) : ℝ :=
  ∑ j ∈ range h.natDegree, rankProb h D j * rankSuccess χ ψ h D j

/-! ### Fibres -/

theorem fibre_card_le (h : F[X]) (hd : 1 ≤ h.natDegree) (y : F) : (fibre h y).card ≤ h.natDegree := by
  have hne : h - C y ≠ 0 := by
    intro h0
    have : h = C y := sub_eq_zero.mp h0
    rw [this, natDegree_C] at hd
    omega
  calc (fibre h y).card ≤ (h - C y).roots.toFinset.card := by
        apply Finset.card_le_card
        intro x hx
        simp only [fibre, mem_filter, mem_univ, true_and] at hx
        simp [Multiset.mem_toFinset, mem_roots hne, hx]
    _ ≤ (h - C y).roots.card := Multiset.toFinset_card_le _
    _ ≤ (h - C y).natDegree := card_roots' _
    _ = h.natDegree := natDegree_sub_C

theorem mem_rankSet {h : F[X]} {j : ℕ} {y : F} : y ∈ rankSet h j ↔ j < (fibre h y).card := by
  simp [rankSet]

theorem nonzeroCount_eq (h : F[X]) (D : F) :
    nonzeroCount h D = (univ.filter fun x => h.eval x ≠ D).card := by
  unfold nonzeroCount
  congr 1
  ext x
  simp [sub_eq_zero]

/-- `∑_j |H_j \ {D}| = N`: each point `y ≠ D` lies in exactly `m(y)` of the sets `H_j`, `j < d`. -/
theorem sum_rankDiff (h : F[X]) (hd : 1 ≤ h.natDegree) (D : F) :
    ∑ j ∈ range h.natDegree, (rankDiff h D j).card = nonzeroCount h D := by
  rw [nonzeroCount_eq]
  have e1 : ∀ j, (rankDiff h D j).card = ∑ y ∈ univ.filter (· ≠ D), if j < (fibre h y).card then 1 else 0 := by
    intro j
    rw [Finset.sum_boole]
    congr 1
    ext y
    simp [rankDiff, mem_rankSet, and_comm]
  simp_rw [e1]
  rw [Finset.sum_comm]
  have e2 : ∀ y ∈ univ.filter (· ≠ D),
      ∑ j ∈ range h.natDegree, (if j < (fibre h y).card then 1 else 0) = (fibre h y).card := by
    intro y _
    rw [Finset.sum_boole]
    have : (range h.natDegree).filter (fun j => j < (fibre h y).card) = range (fibre h y).card := by
      have := fibre_card_le h hd y
      ext j
      simp only [mem_filter, mem_range]
      omega
    rw [this, card_range]
    simp
  rw [Finset.sum_congr rfl e2]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => h.eval x) (t := univ.filter (· ≠ D))]
  · refine Finset.sum_congr rfl fun y hy => ?_
    have hy' : y ≠ D := by simpa using hy
    congr 1
    ext x
    simp only [fibre, mem_filter, mem_univ, true_and]
    constructor
    · intro hx; exact ⟨by rw [hx]; exact hy', hx⟩
    · exact fun hx => hx.2
  · intro x hx
    simpa using hx

theorem nonzeroCount_ge (h : F[X]) (hd : 1 ≤ h.natDegree) (D : F) :
    Fintype.card F - h.natDegree ≤ nonzeroCount h D := by
  rw [nonzeroCount_eq]
  have h1 : (univ.filter fun x => h.eval x = D).card ≤ h.natDegree := fibre_card_le h hd D
  have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset F)) (fun x => h.eval x = D)
  simp only [card_univ, ne_eq] at h2 ⊢
  omega

/-! ### Step 3 per rank and the exact formula -/

theorem rankSuccess_eq (χ : MulChar F ℂ) (hχ : χ ≠ 1) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (h : F[X]) (D : F) (j : ℕ) (hN : 0 < (rankDiff h D j).card) :
    rankSuccess χ ψ h D j = ((rankDiff h D j).card : ℝ) / Fintype.card F :=
  LegendreRecon.success_probability χ hχ ψ hψ (rankSet h j) D hN

/-- Each term of the total: `P(j) * P(D | j) = |H_j \ {D}|² / q²`. -/
theorem term_eq (χ : MulChar F ℂ) (hχ : χ ≠ 1) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (h : F[X]) (hd : 1 ≤ h.natDegree) (hq : h.natDegree < Fintype.card F) (D : F) (j : ℕ) :
    rankProb h D j * rankSuccess χ ψ h D j = ((rankDiff h D j).card : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ 2 := by
  have hNpos : 0 < nonzeroCount h D := by
    have := nonzeroCount_ge h hd D
    omega
  have hq0 : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hN0 : (nonzeroCount h D : ℝ) ≠ 0 := by exact_mod_cast hNpos.ne'
  by_cases ha : (rankDiff h D j).card = 0
  · simp [rankProb, ha]
  · rw [rankSuccess_eq χ hχ ψ hψ h D j (Nat.pos_of_ne_zero ha)]
    unfold rankProb
    field_simp

/-- **Exact success probability** `∑_{j<d} |H_j \ {D}|² / q²`. -/
theorem success_exact (χ : MulChar F ℂ) (hχ : χ ≠ 1) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (h : F[X]) (hd : 1 ≤ h.natDegree) (hq : h.natDegree < Fintype.card F) (D : F) :
    successProb χ ψ h D =
      ∑ j ∈ range h.natDegree, ((rankDiff h D j).card : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ 2 := by
  unfold successProb
  exact Finset.sum_congr rfl fun j _ => term_eq χ hχ ψ hψ h hd hq D j

/-- Cauchy-Schwarz over the at most `d` ranks. -/
theorem cauchy_ranks (h : F[X]) (hd : 1 ≤ h.natDegree) (D : F) :
    (nonzeroCount h D : ℝ) ^ 2 / h.natDegree ≤
      ∑ j ∈ range h.natDegree, ((rankDiff h D j).card : ℝ) ^ 2 := by
  have hdpos : (0 : ℝ) < h.natDegree := by exact_mod_cast hd
  have hs : (nonzeroCount h D : ℝ) = ∑ j ∈ range h.natDegree, ((rankDiff h D j).card : ℝ) := by
    rw [← sum_rankDiff h hd D]; push_cast; rfl
  have := sq_sum_le_card_mul_sum_sq (s := range h.natDegree) (f := fun j => ((rankDiff h D j).card : ℝ))
  rw [card_range, ← hs] at this
  rw [div_le_iff₀ hdpos]
  linarith

/-- **Theorem 1.** For `1 ≤ d = deg h < q`, the success probability is at least `(1 - d/q)² / d`. -/
theorem theorem1 (χ : MulChar F ℂ) (hχ : χ ≠ 1) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (h : F[X]) (hd : 1 ≤ h.natDegree) (hq : h.natDegree < Fintype.card F) (D : F) :
    (1 - (h.natDegree : ℝ) / Fintype.card F) ^ 2 / h.natDegree ≤ successProb χ ψ h D := by
  rw [success_exact χ hχ ψ hψ h hd hq D, ← Finset.sum_div]
  have hdpos : (0 : ℝ) < h.natDegree := by exact_mod_cast hd
  have hq0 : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hge : (Fintype.card F : ℝ) - h.natDegree ≤ nonzeroCount h D := by
    have := nonzeroCount_ge h hd D
    have h3 : ((Fintype.card F - h.natDegree : ℕ) : ℝ) ≤ nonzeroCount h D := by exact_mod_cast this
    rwa [Nat.cast_sub hq.le] at h3
  have hpos : (0 : ℝ) ≤ (Fintype.card F : ℝ) - h.natDegree := by
    have : (h.natDegree : ℝ) < Fintype.card F := by exact_mod_cast hq
    linarith
  have hsq : ((Fintype.card F : ℝ) - h.natDegree) ^ 2 ≤ (nonzeroCount h D : ℝ) ^ 2 :=
    pow_le_pow_left₀ hpos hge 2
  have hc := cauchy_ranks h hd D
  have e : (1 - (h.natDegree : ℝ) / Fintype.card F) ^ 2 / h.natDegree =
      (((Fintype.card F : ℝ) - h.natDegree) ^ 2 / h.natDegree) / (Fintype.card F : ℝ) ^ 2 := by
    field_simp
  rw [e]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc ((Fintype.card F : ℝ) - h.natDegree) ^ 2 / h.natDegree
      ≤ (nonzeroCount h D : ℝ) ^ 2 / h.natDegree := by gcongr
    _ ≤ _ := hc

/-! ### Non-vacuity -/

section Content

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

/-- The quadratic character of `ZMod 5` with complex values. -/
noncomputable def chi5 : MulChar (ZMod 5) ℂ :=
  MulChar.ringHomComp (quadraticChar (ZMod 5)) (Int.castRingHom ℂ)

theorem chi5_ne_one : chi5 ≠ 1 := by
  intro h
  have h2 : quadraticChar (ZMod 5) 2 = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr (by unfold IsSquare; decide)
  have := congrArg (fun c : MulChar (ZMod 5) ℂ => c 2) h
  rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr (by decide))] at this
  simp [chi5, h2] at this
  norm_num at this

theorem rankDiff_X_sq_zero : (rankDiff (X ^ 2 : (ZMod 5)[X]) 0 0).card = 2 := by
  simp only [rankDiff, rankSet, fibre, eval_pow, eval_X]; decide

theorem rankDiff_X_sq_one : (rankDiff (X ^ 2 : (ZMod 5)[X]) 0 1).card = 2 := by
  simp only [rankDiff, rankSet, fibre, eval_pow, eval_X]; decide

/-- The hypotheses of `theorem1` hold together (`ZMod 5`, `h = X²`, `D = 0`, quadratic character, standard
additive character), and the success probability is then exactly `8/25 ≥ (1 - 2/5)²/2 = 9/50`. -/
theorem theorem1_content :
    ∃ (χ : MulChar (ZMod 5) ℂ) (ψ : AddChar (ZMod 5) ℂ) (h : (ZMod 5)[X]),
      χ ≠ 1 ∧ ψ.IsPrimitive ∧ 1 ≤ h.natDegree ∧ h.natDegree < Fintype.card (ZMod 5) ∧
      successProb χ ψ h 0 = 8 / 25 ∧
      (1 - (h.natDegree : ℝ) / Fintype.card (ZMod 5)) ^ 2 / h.natDegree ≤ successProb χ ψ h 0 := by
  have hdeg : (X ^ 2 : (ZMod 5)[X]).natDegree = 2 := natDegree_X_pow 2
  have hψ : (ZMod.stdAddChar : AddChar (ZMod 5) ℂ).IsPrimitive := ZMod.isPrimitive_stdAddChar 5
  have hq : (X ^ 2 : (ZMod 5)[X]).natDegree < Fintype.card (ZMod 5) := by
    rw [hdeg, ZMod.card]; norm_num
  have h1 : 1 ≤ (X ^ 2 : (ZMod 5)[X]).natDegree := by rw [hdeg]; norm_num
  have hP : successProb chi5 ZMod.stdAddChar (X ^ 2 : (ZMod 5)[X]) 0 = 8 / 25 := by
    rw [success_exact chi5 chi5_ne_one _ hψ _ h1 hq, hdeg]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, rankDiff_X_sq_zero, rankDiff_X_sq_one, ZMod.card]
    norm_num
  refine ⟨chi5, ZMod.stdAddChar, X ^ 2, chi5_ne_one, hψ, h1, hq, hP, ?_⟩
  rw [hP, hdeg, ZMod.card]
  norm_num

/-- The conclusion fails without `d < q`: over `ZMod 3` with `h = X⁵ - X` (zero function, `d = 5 > q = 3`)
and `D = 0` the success probability is `0 < (1 - 5/3)² / 5`. -/
theorem theorem1_fails_without_degree_bound (χ : MulChar (ZMod 3) ℂ) (ψ : AddChar (ZMod 3) ℂ) :
    successProb χ ψ (X ^ 5 - X : (ZMod 3)[X]) 0 <
      (1 - ((X ^ 5 - X : (ZMod 3)[X]).natDegree : ℝ) / Fintype.card (ZMod 3)) ^ 2 /
        (X ^ 5 - X : (ZMod 3)[X]).natDegree := by
  have hdeg : (X ^ 5 - X : (ZMod 3)[X]).natDegree = 5 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp
  have hz : ∀ j, (rankDiff (X ^ 5 - X : (ZMod 3)[X]) 0 j).card = 0 := by
    intro j
    have hf : ∀ x : ZMod 3, (X ^ 5 - X : (ZMod 3)[X]).eval x = 0 := by
      intro x; simp only [eval_sub, eval_pow, eval_X]; revert x; decide
    rw [card_eq_zero]
    ext y
    simp only [rankDiff, rankSet, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
    rintro ⟨hj, hy⟩
    have : fibre (X ^ 5 - X : (ZMod 3)[X]) y = ∅ := by
      ext x
      simp only [fibre, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      intro hx
      exact hy (by rw [← hx, hf])
    rw [this] at hj
    simp at hj
  have h0 : successProb χ ψ (X ^ 5 - X : (ZMod 3)[X]) 0 = 0 := by
    unfold successProb
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [rankProb, hz j]
  rw [h0, hdeg, ZMod.card]
  norm_num

end Content

#print axioms success_exact
#print axioms theorem1
#print axioms theorem1_content
#print axioms theorem1_fails_without_degree_bound

end LegF
