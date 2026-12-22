import LPType.Upper
import LPType.Laws
import LPType.Geometry

/-!
# Theorem 1: success probability and query bound
-/

open Finset QueryModel
open scoped ENNReal

namespace LPType

variable {n k : ℕ}

/-! ## Failure probabilities of programs -/

section Fail

variable (x : Fin n → Fin k)
  (μA : (Fin n → Fin k → Bool) → PMF (Finset (Fin n) × ℕ))
  (μO : (Fin n → Fin k → Bool) → PMF (Option (Fin n) × ℕ))
variable {β : Type} (Good : β → Prop)

/-- The probability that the output of a program is not good. -/
noncomputable def failP (p : Prog (LQ n k) LR β) : ℝ≥0∞ :=
  (Prog.eval (answers x μA μO) lcost p).toOuterMeasure {o | ¬ Good o.1}

theorem failP_le_one (p : Prog (LQ n k) LR β) : failP x μA μO Good p ≤ 1 := by
  unfold failP
  refine (PMF.toOuterMeasure_mono (t := Set.univ) _ (by simp)).trans (le_of_eq ?_)
  exact (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)

theorem failP_query (q : LQ n k) (f : LR q → Prog (LQ n k) LR β) :
    failP x μA μO Good (.query q f)
      = ∑' r, answers x μA μO q r * failP x μA μO Good (f r) := by
  unfold failP
  rw [Prog.eval, PMF.toOuterMeasure_bind_apply]
  refine tsum_congr fun r => ?_
  rw [PMF.toOuterMeasure_map_apply]
  rfl

theorem failP_pure_good {a : β} (h : Good a) : failP x μA μO Good (.pure a) = 0 := by
  simp [failP, Prog.eval, PMF.toOuterMeasure_pure_apply, h]

theorem tsum_pure_mul {α : Type*} (a : α) (f : α → ℝ≥0∞) : ∑' r, PMF.pure a r * f r = f a := by
  rw [tsum_eq_single a]
  · simp
  · intro b hb
    simp [PMF.pure_apply, hb]

theorem tsum_map_mul {α γ : Type*} (μ : PMF α) (g : α → γ) (f : γ → ℝ≥0∞) :
    ∑' r, (μ.map g) r * f r = ∑' y, μ y * f (g y) := by
  classical
  simp only [PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun y => ?_
  rw [tsum_eq_single (g y)]
  · simp
  · intro c hc
    simp [hc]

theorem failP_charge (c : ℕ) (f : Unit → Prog (LQ n k) LR β) :
    failP x μA μO Good (.query (.charge c) f) = failP x μA μO Good (f ()) := by
  rw [failP_query]
  exact tsum_pure_mul () _

theorem failP_read (j : Fin n) (f : Fin k → Prog (LQ n k) LR β) :
    failP x μA μO Good (.query (.read j) f) = failP x μA μO Good (f (x j)) := by
  rw [failP_query]
  exact tsum_pure_mul (x j) _

/-- Fresh randomness is averaged over. -/
theorem failP_flip (p : Fin n → Fin k → ℝ) (f : (Fin n → Fin k → Bool) → Prog (LQ n k) LR β)
    (g : Finset (Fin n) → ℝ) (hg : ∀ S, 0 ≤ g S)
    (h : ∀ M, failP x μA μO Good (f M) ≤ ENNReal.ofReal (g (markedSet M x))) :
    failP x μA μO Good (.query (.flip p) f)
      ≤ ENNReal.ofReal (prodExp (fun j => clip (p j (x j))) g) := by
  rw [failP_query, tsum_fintype, ← coin_marked,
    ENNReal.ofReal_sum_of_nonneg fun M _ => mul_nonneg (coinWeight_nonneg p M) (hg _)]
  refine sum_le_sum fun M _ => ?_
  rw [ENNReal.ofReal_mul (coinWeight_nonneg p M)]
  exact mul_le_mul' le_rfl (h M)

/-- The truncation inequality: `min(1, C / (b - c + 1)) ≤ (C + c) / (b + 1)`. -/
theorem trunc_ineq {C F ε : ℝ} {b c : ℕ} (hC : 0 ≤ C) (hcb : c ≤ b) (hF1 : F ≤ 1) (hε : 0 ≤ ε)
    (hF : F ≤ ε + C / ((b - c : ℕ) + 1)) : F ≤ ε + (C + c) / ((b : ℝ) + 1) := by
  have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  rw [Nat.cast_sub hcb] at hF
  have hcb' : (c : ℝ) ≤ b := by exact_mod_cast hcb
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hd : (0 : ℝ) < (b : ℝ) - c + 1 := by linarith
  by_cases h : (b : ℝ) - c + 1 ≤ C
  · have : (1 : ℝ) ≤ (C + c) / ((b : ℝ) + 1) := by
      rw [le_div_iff₀ hb]; linarith
    linarith
  · have : C / ((b : ℝ) - c + 1) ≤ (C + c) / ((b : ℝ) + 1) := by
      rw [div_le_div_iff₀ hd hb]
      have := mul_nonneg hc (show (0 : ℝ) ≤ (b : ℝ) - c + 1 - C by linarith)
      nlinarith
    linarith

/-- One truncated subroutine of random cost: the bound for one outcome. -/
theorem outcome_le {Fy : ℝ≥0∞} {ε C : ℝ} {b c : ℕ} (hε : 0 ≤ ε) (hC : 0 ≤ C) (h1 : Fy ≤ 1)
    (hle : c ≤ b → Fy ≤ ENNReal.ofReal (ε + C / ((b - c : ℕ) + 1))) :
    Fy ≤ ENNReal.ofReal (ε + C / ((b : ℝ) + 1)) + (c : ℝ≥0∞) * ENNReal.ofReal (1 / ((b : ℝ) + 1)) := by
  have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have e : ENNReal.ofReal (ε + C / ((b : ℝ) + 1)) + (c : ℝ≥0∞) * ENNReal.ofReal (1 / ((b : ℝ) + 1))
      = ENNReal.ofReal (ε + (C + c) / ((b : ℝ) + 1)) := by
    rw [← ENNReal.ofReal_natCast c, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [e]
  have hfin : Fy ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h1
  rw [ENNReal.le_ofReal_iff_toReal_le hfin (by positivity)]
  have hF1 : Fy.toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top h1
  by_cases hcb : c ≤ b
  · refine trunc_ineq hC hcb hF1 hε ?_
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hle hcb)
  · have : (1 : ℝ) ≤ (C + c) / ((b : ℝ) + 1) := by
      rw [le_div_iff₀ hb]
      have : ((b + 1 : ℕ) : ℝ) ≤ c := by exact_mod_cast (show b + 1 ≤ c by omega)
      push_cast at this
      linarith
    linarith

/-- **A search call**: it adds its error probability, and its expected queries to the numerator. -/
theorem failP_searchCall {α : Type} (μ : PMF (α × ℕ)) (q : LQ n k)
    (e : LR q → Option α × ℕ) (b : ℕ) (fail : β) (next : α → ℕ → Prog (LQ n k) LR β)
    (hq : ∀ f : Option α × ℕ → ℝ≥0∞,
      ∑' r, answers x μA μO q r * f (e r) = ∑' y, μ y * f (trunc b y))
    (Right : α → Prop) (err ε C cbar : ℝ) (herr : 0 ≤ err) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hcbar : 0 ≤ cbar)
    (hwrong : μ.toOuterMeasure {y | ¬ Right y.1} ≤ ENNReal.ofReal err)
    (hcost : ∑' y, μ y * (y.2 : ℝ≥0∞) ≤ ENNReal.ofReal cbar)
    (hnext : ∀ a, Right a → ∀ b' ≤ b,
      failP x μA μO Good (next a b') ≤ ENNReal.ofReal (ε + C / ((b' : ℝ) + 1))) :
    failP x μA μO Good (searchCall q e b fail next)
      ≤ ENNReal.ofReal (err + ε + (cbar + C) / ((b : ℝ) + 1)) := by
  classical
  set cont : Option α × ℕ → ℝ≥0∞ := fun z => failP x μA μO Good
    (match z.1 with
      | some a => next a (b - min z.2 b)
      | none => .pure fail) with hcont
  have h0 : failP x μA μO Good (searchCall q e b fail next)
      = ∑' r, answers x μA μO q r * cont (e r) := by
    rw [searchCall, failP_query]
    refine tsum_congr fun r => ?_
    rw [failP_charge]
    simp only [hcont]
    cases (e r).1 <;> rfl
  rw [h0, hq]
  set K := ENNReal.ofReal (ε + C / ((b : ℝ) + 1))
  set I := ENNReal.ofReal (1 / ((b : ℝ) + 1))
  have hpt : ∀ y : α × ℕ, cont (trunc b y)
      ≤ Set.indicator {y : α × ℕ | ¬ Right y.1} 1 y + (K + (y.2 : ℝ≥0∞) * I) := by
    intro y
    have h1 : cont (trunc b y) ≤ 1 := failP_le_one _ _ _ _ _
    by_cases hr : Right y.1
    · refine le_trans ?_ (le_add_left le_rfl)
      refine outcome_le hε hC h1 fun hcb => ?_
      have : cont (trunc b y) = failP x μA μO Good (next y.1 (b - y.2)) := by
        simp [hcont, trunc, hcb]
      rw [this]
      exact hnext _ hr _ (Nat.sub_le _ _)
    · refine h1.trans (le_trans ?_ (le_add_right le_rfl))
      simp [hr]
  calc ∑' y, μ y * cont (trunc b y)
      ≤ ∑' y, (Set.indicator {y : α × ℕ | ¬ Right y.1} μ y + (μ y * K + μ y * (y.2 : ℝ≥0∞) * I)) := by
        refine ENNReal.tsum_le_tsum fun y => (mul_le_mul' le_rfl (hpt y)).trans (le_of_eq ?_)
        rw [mul_add, mul_add, mul_assoc]
        congr 1
        by_cases hr : Right y.1 <;> simp [hr, Set.indicator]
    _ = μ.toOuterMeasure {y | ¬ Right y.1} + (K + (∑' y, μ y * (y.2 : ℝ≥0∞)) * I) := by
        rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right,
          PMF.tsum_coe, one_mul, PMF.toOuterMeasure_apply]
    _ ≤ ENNReal.ofReal err + (K + ENNReal.ofReal cbar * I) :=
        add_le_add hwrong (add_le_add le_rfl (mul_le_mul' hcost le_rfl))
    _ = _ := by
        have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
        simp only [K, I]
        rw [← ENNReal.ofReal_mul hcbar, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add herr (by positivity)]
        congr 1
        ring

theorem failP_readList (l : List (Fin n)) (v : Fin n → Option (Fin k))
    (next : (Fin n → Option (Fin k)) → Prog (LQ n k) LR β) (B : ℝ≥0∞)
    (h : ∀ v', (∀ j ∈ l, v' j = some (x j)) → (∀ j, v j = some (x j) → v' j = some (x j)) →
      failP x μA μO Good (next v') ≤ B) :
    failP x μA μO Good (readList l v next) ≤ B := by
  induction l generalizing v with
  | nil => exact h v (by simp) fun _ hj => hj
  | cons a l ih =>
    rw [readList, failP_read]
    refine ih _ fun v' h1 h2 => h v' (fun j hj => ?_) fun j hj => ?_
    · rcases List.mem_cons.1 hj with rfl | hj
      · exact h2 _ (by simp)
      · exact h1 j hj
    · refine h2 j ?_
      by_cases e : j = a
      · subst e; simp
      · simpa [Function.update_of_ne e] using hj

theorem failP_readSet (A : Finset (Fin n)) (b : ℕ) (fail : β)
    (next : (Fin n → Option (Fin k)) → ℕ → Prog (LQ n k) LR β)
    (ε C : ℝ) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hnext : ∀ v, (∀ j ∈ A, v j = some (x j)) → ∀ b' ≤ b,
      failP x μA μO Good (next v b') ≤ ENNReal.ofReal (ε + C / ((b' : ℝ) + 1))) :
    failP x μA μO Good (readSet A b fail next)
      ≤ ENNReal.ofReal (ε + (#A + C) / ((b : ℝ) + 1)) := by
  have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  unfold readSet
  split_ifs with hA
  · refine failP_readList x μA μO Good _ _ _ _ fun v' h1 _ => ?_
    have h2 := hnext v' (fun j hj => h1 j (mem_toList.2 hj)) (b - #A) (Nat.sub_le _ _)
    have h3 := failP_le_one x μA μO Good (next v' (b - #A))
    have h4 := ENNReal.toReal_le_of_le_ofReal (by positivity) h2
    have h5 : (failP x μA μO Good (next v' (b - #A))).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top h3
    have h6 := trunc_ineq hC hA h5 hε h4
    rw [ENNReal.le_ofReal_iff_toReal_le (ne_top_of_le_ne_top ENNReal.one_ne_top h3)
      (by positivity), add_comm (#A : ℝ)]
    exact h6
  · refine (failP_le_one _ _ _ _ _).trans ?_
    have : (1 : ℝ) ≤ (#A + C) / ((b : ℝ) + 1) := by
      rw [le_div_iff₀ hb]
      have : ((b + 1 : ℕ) : ℝ) ≤ #A := by exact_mod_cast (show b + 1 ≤ #A by omega)
      push_cast at this
      linarith
    have : (1 : ℝ) ≤ ε + (#A + C) / ((b : ℝ) + 1) := by linarith
    simpa using ENNReal.ofReal_le_ofReal this

end Fail

/-! ## The rounds -/

section Rounds

variable {R : Type*} [PartialOrder R] (Q : Problem (Fin k) R) (δ : ℕ) (x : Fin n → Fin k)

/-- The output is a basis of the whole constraint set. -/
def GoodOut (o : Option (Finset (Fin n))) : Prop := ∃ B, o = some B ∧ (pull Q x).IsBasis B univ

/-- The state of the ideal process that corresponds to counts per content. -/
def stateOf (cnt : Fin k → ℕ) (Z : ℝ) : RoundState (Fin n) := ⟨fun j => cnt (x j), Z⟩

/-- The estimate is consistent with the weight of a previous or the current round. -/
def Inv (cnt : Fin k → ℕ) (Z : ℝ) : Prop :=
  ∃ W0 : ℝ, W0 ≤ (stateOf x cnt Z).W ∧ (stateOf x cnt Z).W ≤ 2 * W0 ∧ W0 / 4 ≤ Z ∧ Z ≤ W0

/-- The error probability added by one round. -/
noncomputable def roundErr (n : ℕ) : ℝ := 3 / (n : ℝ) ^ 3 + 2 / (n : ℝ) ^ 4

/-- The expected queries of one round. -/
noncomputable def roundD (κ : ℝ) (δ n : ℕ) : ℝ :=
  (κ + 1) * (√((n : ℝ) * (8 * sPar' n)) + √((n : ℝ) * (4 * sPar δ)))
    + 3 * κ * √((n : ℝ) * Real.log n)

/-- The probability that the ideal process has not stopped after `t` rounds. -/
noncomputable def idealN (hs : 0 < sPar δ) (hs' : 0 < sPar' n) (t : ℕ) (σ : RoundState (Fin n)) :
    ℝ :=
  ((pull Q x).clarkson hs hs').prob t σ (pull Q x).NotStopped

open scoped Classical in
theorem idealN_succ (hs : 0 < sPar δ) (hs' : 0 < sPar' n) (t : ℕ) (σ : RoundState (Fin n)) :
    idealN Q δ x hs hs' (t + 1) σ
      = ∑ A, prodWeight (inclProb (sPar' n) σ.w σ.est) A *
          ∑ S, prodWeight (inclProb (sPar δ) σ.w (estimate (sPar' n) σ A)) S *
            (if ∃ h, (pull Q x).Violates h S then
              idealN Q δ x hs hs' t (((pull Q x).clarkson hs hs').next σ (A, S)) else 0) := by
  have h : idealN Q δ x hs hs' (t + 1) σ
      = ∑ y : Finset (Fin n) × Finset (Fin n), ((pull Q x).clarkson hs hs').weight σ y *
        (if ∃ h, (pull Q x).Violates h y.2 then
          idealN Q δ x hs hs' t (((pull Q x).clarkson hs hs').next σ y) else 0) := by
    unfold idealN Kernel.prob
    simp only [Kernel.expect]
    refine sum_congr rfl fun y _ => ?_
    congr 1
    split_ifs with hv
    · refine congrArg _ (funext fun l => ?_)
      refine if_congr ?_ rfl rfl
      simp [Problem.NotStopped, hv]
    · refine Eq.trans ?_ (((pull Q x).clarkson hs hs').expect_const t
        (((pull Q x).clarkson hs hs').next σ y) 0)
      refine congrArg _ (funext fun l => ?_)
      exact if_neg fun hc : (pull Q x).NotStopped (y :: l) =>
        hv (hc y List.mem_cons_self)
  rw [h, Fintype.sum_prod_type]
  refine sum_congr rfl fun A _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun S _ => ?_
  simp only [Problem.clarkson, mul_assoc]

theorem idealN_nonneg (hs : 0 < sPar δ) (hs' : 0 < sPar' n) (t : ℕ) (σ : RoundState (Fin n)) :
    0 ≤ idealN Q δ x hs hs' t σ := by
  classical
  unfold idealN Kernel.prob
  rw [Kernel.expect_eq_sum_paths]
  exact sum_nonneg fun l _ => mul_nonneg (Kernel.pathWeight_nonneg _ _ _) (by split_ifs <;> norm_num)

theorem clip_probTable (hs : 0 < s) (cnt : Fin k → ℕ) (Z : ℝ) :
    (fun j => clip (probTable n s cnt Z j (x j))) = inclProb s (stateOf x cnt Z).w Z := by
  funext j
  have h := inclProb_isProb (Z := Z) hs (stateOf x cnt Z).w_pos j
  have e : probTable n s cnt Z j (x j) = inclProb s (stateOf x cnt Z).w Z j := rfl
  rw [e, clip, min_eq_right h.2, max_eq_right h.1]

theorem estOf_eq (s' : ℝ) (cnt : Fin k → ℕ) (Z : ℝ) {v : Fin n → Option (Fin k)}
    {A : Finset (Fin n)} (h : ∀ j ∈ A, v j = some (x j)) :
    estOf s' cnt Z v A = estimate s' (stateOf x cnt Z) A := by
  unfold estOf estimate
  congr 1
  exact sum_congr rfl fun j hj => by rw [h j hj]; rfl

open scoped Classical in
theorem next_stateOf (hs : 0 < sPar δ) (hs' : 0 < sPar' n) (cnt : Fin k → ℕ) (Z : ℝ)
    (A S : Finset (Fin n)) :
    ((pull Q x).clarkson hs hs').next (stateOf x cnt Z) (A, S)
      = stateOf x (bump Q cnt (S.image x)) (estimate (sPar' n) (stateOf x cnt Z) A) := by
  simp only [Problem.clarkson, stateOf, bump, pull_violates]

open scoped Classical in
theorem markedSet_vmarks (C : Finset (Fin k)) :
    markedSet (vmarks Q n C) x = univ.filter fun j => Q.f C < Q.f (insert (x j) C) := by
  ext j
  simp [markedSet, vmarks]

theorem sum_inclProb_nonneg {s Z : ℝ} (hs : 0 < s) (cnt : Fin k → ℕ) :
    0 ≤ ∑ j, inclProb s (stateOf x cnt Z).w Z j :=
  sum_nonneg fun j _ => (inclProb_pos hs (stateOf x cnt Z).w_pos j).le

open scoped Classical in
/-- The probability that the estimate is outside `[W/4, W]` is at most `2/n⁴`. -/
theorem prob_bad_estimate (hn : 9 ≤ n) (cnt : Fin k → ℕ) (Z : ℝ) (hI : Inv x cnt Z) :
    prodExp (inclProb (sPar' n) (stateOf x cnt Z).w Z) (fun A =>
      if (stateOf x cnt Z).W / 4 ≤ estimate (sPar' n) (stateOf x cnt Z) A
        ∧ estimate (sPar' n) (stateOf x cnt Z) A ≤ (stateOf x cnt Z).W then 0 else 1)
      ≤ 2 / (n : ℝ) ^ 4 := by
  obtain ⟨W0, h1, h2, h3, h4⟩ := hI
  set σ := stateOf x cnt Z with hσ
  have hn9 : (9 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hL : 0 < Real.log n := Real.log_pos (by linarith)
  have hs' : 32 * Real.log n ≤ sPar' n := Nat.le_ceil _
  have hs'0 : 0 < sPar' n := lt_of_lt_of_le (by positivity) hs'
  have hWpos : 0 < σ.W := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact sum_pos (fun j _ => σ.w_pos j) univ_nonempty
  have hZ : 0 < Z := by
    have : 0 < W0 := by linarith
    linarith
  have hM : 0 < Z / sPar' n := div_pos hZ hs'0
  have h := prodExp_htSum_tails (p := inclProb (sPar' n) σ.w Z) (w := σ.w) (M := Z / sPar' n)
    (inclProb_isProb hs'0 σ.w_pos) (inclProb_pos hs'0 σ.w_pos) (fun j => (σ.w_pos j).le) hM
    (fun j hj => by
      have e : inclProb (sPar' n) σ.w Z j = sPar' n * σ.w j / Z := by
        unfold inclProb at hj ⊢
        rw [if_pos hZ] at hj ⊢
        exact min_eq_right (le_of_lt (by
          by_contra hc
          rw [min_eq_left (not_lt.1 hc)] at hj
          exact lt_irrefl _ hj))
      rw [e]
      have := (σ.w_pos j).ne'
      apply le_of_eq
      field_simp)
  have hW : (∑ h, σ.w h) = σ.W := rfl
  rw [hW] at h
  have hexp : Real.exp (-(σ.W / (8 * (Z / sPar' n)))) ≤ 1 / (n : ℝ) ^ 4 := by
    have h5 : 4 * Real.log n ≤ σ.W / (8 * (Z / sPar' n)) := by
      rw [le_div_iff₀ (by positivity)]
      have h6 : Z / sPar' n * (32 * Real.log n) ≤ Z := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hs'0]
        exact mul_le_mul_of_nonneg_left hs' hZ.le
      nlinarith
    refine (Real.exp_le_exp.2 (neg_le_neg h5)).trans (le_of_eq ?_)
    rw [Real.exp_neg, one_div, ← Real.log_rpow hn0, Real.exp_log (by positivity)]
    · norm_num
  refine le_trans (le_of_eq ?_) (h.trans ?_)
  · refine congrArg _ (funext fun A => ?_)
    have e : estimate (sPar' n) σ A = (∑ j ∈ A, σ.w j / inclProb (sPar' n) σ.w Z j) / 2 := rfl
    rw [e]
    by_cases hg : σ.W / 4 ≤ (∑ j ∈ A, σ.w j / inclProb (sPar' n) σ.w Z j) / 2
        ∧ (∑ j ∈ A, σ.w j / inclProb (sPar' n) σ.w Z j) / 2 ≤ σ.W
    · rw [if_pos hg, if_neg]
      push Not
      constructor <;> linarith [hg.1, hg.2]
    · rw [if_neg hg, if_pos]
      by_contra hc
      push Not at hc
      exact hg ⟨by linarith [hc.1], by linarith [hc.2]⟩
  · have e : 2 / (n : ℝ) ^ 4 = 2 * (1 / (n : ℝ) ^ 4) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hexp (by norm_num)

theorem prodExp_affine (p : Fin n → ℝ) (a c d : ℝ) (f g : Finset (Fin n) → ℝ) :
    prodExp p (fun A => a + f A + (c * g A + d))
      = a + prodExp p f + (c * prodExp p g + d) := by
  have h1 : ∑ A : Finset (Fin n), prodWeight p A = 1 := prodWeight_sum p
  have e : ∀ A, prodWeight p A * (a + f A + (c * g A + d))
      = prodWeight p A * (a + d) + prodWeight p A * f A + c * (prodWeight p A * g A) :=
    fun A => by ring
  simp only [prodExp, e, sum_add_distrib, ← sum_mul, ← mul_sum, h1]
  ring

variable (κ : ℝ) (hκ : 0 ≤ κ)
  (μA : (Fin n → Fin k → Bool) → PMF (Finset (Fin n) × ℕ))
  (μO : (Fin n → Fin k → Bool) → PMF (Option (Fin n) × ℕ))
  (hA : FindAllSpec κ x μA) (hO : FindOneSpec κ x μO)

include hκ hA hO

open scoped Classical in
/-- **The rounds**: the failure probability is at most that of the ideal process, plus the errors of
`t` rounds, plus their expected queries divided by the budget. -/
theorem failP_rounds (hn : 9 ≤ n) (hs : 0 < sPar δ) (hs' : 0 < sPar' n) (t : ℕ)
    (cnt : Fin k → ℕ) (Z : ℝ) (hI : Inv x cnt Z) (b : ℕ) :
    failP x μA μO (GoodOut Q x) (rounds Q δ t cnt Z b)
      ≤ ENNReal.ofReal (idealN Q δ x hs hs' t (stateOf x cnt Z) + t * roundErr n
          + t * roundD κ δ n / ((b : ℝ) + 1)) := by
  induction t generalizing cnt Z b with
  | zero =>
    refine (failP_le_one _ _ _ _ _).trans (le_of_eq ?_)
    have : idealN Q δ x hs hs' 0 (stateOf x cnt Z) = 1 := by
      simp [idealN, Kernel.prob, Kernel.expect, Problem.NotStopped]
    simp [this]
  | succ t ih =>
    set σ := stateOf x cnt Z with hσ
    set L := Real.log n with hLdef
    have hn9 : (9 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) ≤ n := by linarith
    have hn2 : 2 ≤ n := by omega
    have hL : 0 ≤ L := Real.log_nonneg (by linarith)
    have hsL : 0 ≤ κ * √((n : ℝ) * L) := mul_nonneg hκ (Real.sqrt_nonneg _)
    have he3 : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 3 := by positivity
    have he : 0 ≤ roundErr n := by unfold roundErr; positivity
    have hD : 0 ≤ roundD κ δ n := by
      unfold roundD
      have := Real.sqrt_nonneg ((n : ℝ) * (8 * sPar' n))
      have := Real.sqrt_nonneg ((n : ℝ) * (4 * sPar δ))
      have := Real.sqrt_nonneg ((n : ℝ) * Real.log n)
      positivity
    have htD : 0 ≤ (t : ℝ) * roundD κ δ n := mul_nonneg (Nat.cast_nonneg _) hD
    have hte : 0 ≤ (t : ℝ) * roundErr n := mul_nonneg (Nat.cast_nonneg _) he
    set pR := inclProb (sPar' n) σ.w Z with hpR
    have hpR1 : IsProb pR := inclProb_isProb hs' σ.w_pos
    set est := fun A => estimate (sPar' n) σ A with hest
    set pS := fun A => inclProb (sPar δ) σ.w (est A) with hpS
    have hpS1 : ∀ A, IsProb (pS A) := fun A => inclProb_isProb hs σ.w_pos
    set viol := fun S : Finset (Fin n) => ∃ h, (pull Q x).Violates h S with hviol
    set nx := fun A S : Finset (Fin n) =>
      idealN Q δ x hs hs' t (((pull Q x).clarkson hs hs').next σ (A, S)) with hnx
    set inner := fun A => prodExp (pS A) (fun S => if viol S then nx A S else 0) with hinner
    have hinner0 : ∀ A, 0 ≤ inner A := fun A => sum_nonneg fun S _ =>
      mul_nonneg (prodWeight_nonneg (hpS1 A) S) (by
        dsimp only
        split_ifs
        · exact idealN_nonneg _ _ _ _ _ _ _
        · exact le_rfl)
    set good := fun A => σ.W / 4 ≤ est A ∧ est A ≤ σ.W with hgood
    set εR := fun A => (2 / (n : ℝ) ^ 3 + t * roundErr n) + ((if good A then 0 else 1) + inner A)
      with hεR
    set CR := (κ + 1) * √((n : ℝ) * (4 * sPar δ)) + 2 * κ * √((n : ℝ) * L) + t * roundD κ δ n
      with hCR
    have hCR0 : 0 ≤ CR := by
      have := Real.sqrt_nonneg ((n : ℝ) * (4 * sPar δ))
      have := Real.sqrt_nonneg ((n : ℝ) * L)
      positivity
    have hεR0 : ∀ A, 0 ≤ εR A := fun A => by
      have := hinner0 A
      have h2 : (0 : ℝ) ≤ if good A then (0 : ℝ) else 1 := by split_ifs <;> norm_num
      simp only [hεR]
      positivity
    -- after the first sample `A` has been found and read
    have key : ∀ A : Finset (Fin n), ∀ v, (∀ j ∈ A, v j = some (x j)) → ∀ b₂ : ℕ,
        failP x μA μO (GoodOut Q x)
          (.query (.flip (probTable n (sPar δ) cnt (estOf (sPar' n) cnt Z v A))) fun M' =>
            searchCall (.findAll M' b₂) id b₂ none fun S b₃ =>
            readSet S b₃ none fun v' b₄ =>
            searchCall (.findOne (vmarks Q n (contents v' S)) b₄) id b₄ none fun o b₅ =>
            match o with
            | none => .pure (some (pickBasis Q v' S))
            | some _ => rounds Q δ t (bump Q cnt (contents v' S))
                (estOf (sPar' n) cnt Z v A) b₅)
          ≤ ENNReal.ofReal (εR A + CR / ((b₂ : ℝ) + 1)) := by
      intro A v hv b₂
      by_cases hg : good A
      swap
      · refine (failP_le_one _ _ _ _ _).trans ?_
        have h1 : 1 ≤ εR A + CR / ((b₂ : ℝ) + 1) := by
          have h2 := hinner0 A
          have h3 : 0 ≤ CR / ((b₂ : ℝ) + 1) := by positivity
          have h4 : (0 : ℝ) ≤ 2 / (n : ℝ) ^ 3 := by positivity
          simp only [hεR, if_neg hg]
          linarith
        simpa using ENNReal.ofReal_le_ofReal h1
      have hest' : estOf (sPar' n) cnt Z v A = est A := estOf_eq x _ _ _ hv
      rw [hest']
      set g := fun S : Finset (Fin n) =>
        (1 / (n : ℝ) ^ 3 + (1 / (n : ℝ) ^ 3 + ((if viol S then nx A S else 0) + t * roundErr n)))
          + ((κ + 1) * √((n : ℝ) * #S) + (2 * κ * √((n : ℝ) * L) + t * roundD κ δ n))
            / ((b₂ : ℝ) + 1) with hg'
      have hnx0 : ∀ S, 0 ≤ (if viol S then nx A S else 0) := fun S => by
        split_ifs
        · exact idealN_nonneg _ _ _ _ _ _ _
        · exact le_rfl
      have hg0 : ∀ S, 0 ≤ g S := fun S => by
        have := hnx0 S
        have := Real.sqrt_nonneg ((n : ℝ) * #S)
        have := Real.sqrt_nonneg ((n : ℝ) * L)
        simp only [hg']
        positivity
      refine (failP_flip x μA μO _ _ _ g hg0 fun M' => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
      · -- the search for the second sample
        set S0 := markedSet M' x with hS0
        set εS := 1 / (n : ℝ) ^ 3 + ((if viol S0 then nx A S0 else 0) + t * roundErr n) with hεS
        set CS := κ * √((n : ℝ) * L) + t * roundD κ δ n with hCS
        have hεS0 : 0 ≤ εS := by have := hnx0 S0; positivity
        have hCS0 : 0 ≤ CS := by positivity
        have hsq : (#S0 : ℝ) ≤ √((n : ℝ) * #S0) :=
          le_sqrt_mul_self (Nat.cast_nonneg _)
            (by exact_mod_cast (card_le_univ S0).trans_eq (Fintype.card_fin n))
        refine (failP_searchCall x μA μO _ (μA M') (.findAll M' b₂) id b₂ none _
          (fun y => tsum_map_mul _ _ _) (fun S => S = S0) (1 / (n : ℝ) ^ 3) εS (#S0 + CS)
          (κ * (√((n : ℝ) * #S0) + √((n : ℝ) * L))) he3 hεS0 (by positivity)
          (mul_nonneg hκ (by positivity)) (hA M').1 (hA M').2 ?_).trans
          (ENNReal.ofReal_le_ofReal ?_)
        swap
        · simp only [hg']
          refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by positivity))
          simp only [hCS]
          linarith
        rintro S rfl b₃ -
        refine failP_readSet x μA μO _ _ _ _ _ εS CS hεS0 hCS0 fun v' hv' b₄ _ => ?_
        have hC : contents v' S0 = S0.image x := contents_eq hv'
        rw [hC]
        have hrest0 : 0 ≤ (if viol S0 then nx A S0 else 0) + (t : ℝ) * roundErr n :=
          add_nonneg (hnx0 S0) hte
        refine (failP_searchCall x μA μO _ (μO _) (.findOne _ b₄) id b₄ none _
          (fun y => tsum_map_mul _ _ _) (OneGood (vmarks Q n (S0.image x)) x) (1 / (n : ℝ) ^ 3)
          ((if viol S0 then nx A S0 else 0) + t * roundErr n) (t * roundD κ δ n)
          (κ * √((n : ℝ) * L)) he3 hrest0 htD hsL (hO _).1 (hO _).2 ?_).trans (le_of_eq rfl)
        intro o ho b₅ _
        cases o with
        | none =>
          have hnone : ∀ h, ¬ (pull Q x).Violates h S0 := by
            intro h hh
            have : h ∈ markedSet (vmarks Q n (S0.image x)) x := by
              rw [markedSet_vmarks]
              exact mem_filter.2 ⟨mem_univ _, pull_violates.1 hh⟩
            rw [show markedSet (vmarks Q n (S0.image x)) x = ∅ from ho] at this
            exact notMem_empty _ this
          have hgd : GoodOut Q x (some (pickBasis Q v' S0)) :=
            ⟨_, rfl, (Problem.stopping_correct hnone (pickBasis_isBasis Q hv')).2⟩
          dsimp only
          rw [failP_pure_good _ _ _ _ hgd]
          exact bot_le
        | some j =>
          have hj : viol S0 := by
            refine ⟨j, pull_violates.2 ?_⟩
            have : j ∈ markedSet (vmarks Q n (S0.image x)) x := ho
            rw [markedSet_vmarks] at this
            exact (mem_filter.1 this).2
          have hnext := next_stateOf Q δ x hs hs' cnt Z A S0
          have hI' : Inv x (bump Q cnt (S0.image x)) (est A) := by
            refine ⟨σ.W, ?_, ?_, ?_, ?_⟩
            all_goals
              have hW := (pull Q x).clarkson_W_next hs hs' σ (A, S0)
              rw [hnext] at hW
              have hW' : (stateOf x (bump Q cnt (S0.image x)) (est A)).W
                  = σ.W + ∑ h ∈ (pull Q x).violators S0, σ.w h := hW
              have h1 : 0 ≤ ∑ h ∈ (pull Q x).violators S0, σ.w h :=
                sum_nonneg fun h _ => (σ.w_pos h).le
              have h2 : ∑ h ∈ (pull Q x).violators S0, σ.w h ≤ σ.W :=
                sum_le_sum_of_subset_of_nonneg (subset_univ _) fun h _ _ => (σ.w_pos h).le
            · linarith
            · linarith
            · exact hg.1
            · exact hg.2
          have h := ih (bump Q cnt (S0.image x)) (est A) hI' b₅
          have e : nx A S0 = idealN Q δ x hs hs' t
              (stateOf x (bump Q cnt (S0.image x)) (est A)) := by
            simp only [hnx]; rw [hnext]
          rw [if_pos hj, e]
          exact h
      · -- averaging over the second sample
        have hcl : (fun j => clip (probTable n (sPar δ) cnt (est A) j (x j))) = pS A := by
          rw [clip_probTable x hs]
          rfl
        rw [hcl]
        have hWpos : 0 < σ.W := by
          have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
          exact sum_pos (fun j _ => σ.w_pos j) univ_nonempty
        have hestpos : 0 < est A := lt_of_lt_of_le (by linarith) hg.1
        have hES : ∑ j, pS A j ≤ 4 * sPar δ := by
          refine (sum_inclProb_le hestpos).trans ?_
          have hW : (∑ h, σ.w h) = σ.W := rfl
          rw [hW, div_le_iff₀ hestpos]
          have := mul_le_mul_of_nonneg_left hg.1 hs.le
          nlinarith
        have hsqrt : prodExp (pS A) (fun S => √((n : ℝ) * #S)) ≤ √((n : ℝ) * (4 * sPar δ)) :=
          (prodExp_sqrt_card_le (hpS1 A) _ hn0).trans
            (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hES hn0))
        have e : g = fun S => (2 / (n : ℝ) ^ 3 + t * roundErr n)
            + (if viol S then nx A S else 0)
            + ((κ + 1) / ((b₂ : ℝ) + 1) * √((n : ℝ) * #S)
              + (2 * κ * √((n : ℝ) * L) + t * roundD κ δ n) / ((b₂ : ℝ) + 1)) := by
          funext S
          simp only [hg']
          ring
        rw [e, prodExp_affine]
        simp only [hεR, if_pos hg, zero_add]
        refine add_le_add (le_of_eq (by simp only [hinner])) ?_
        have hb : (0 : ℝ) < (b₂ : ℝ) + 1 := by positivity
        have h1 := mul_le_mul_of_nonneg_left hsqrt
          (show 0 ≤ (κ + 1) / ((b₂ : ℝ) + 1) by positivity)
        refine (add_le_add h1 le_rfl).trans (le_of_eq ?_)
        simp only [hCR]
        ring
    -- the first sample
    set g := fun A : Finset (Fin n) =>
      (1 / (n : ℝ) ^ 3 + εR A)
        + ((κ + 1) * √((n : ℝ) * #A) + (κ * √((n : ℝ) * L) + CR)) / ((b : ℝ) + 1) with hg'
    have hg0 : ∀ A, 0 ≤ g A := fun A => by
      have := hεR0 A
      have := Real.sqrt_nonneg ((n : ℝ) * #A)
      have := Real.sqrt_nonneg ((n : ℝ) * L)
      simp only [hg']
      positivity
    rw [rounds]
    refine (failP_flip x μA μO _ _ _ g hg0 fun M => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · set A0 := markedSet M x with hA0
      have hsq : (#A0 : ℝ) ≤ √((n : ℝ) * #A0) :=
        le_sqrt_mul_self (Nat.cast_nonneg _)
          (by exact_mod_cast (card_le_univ A0).trans_eq (Fintype.card_fin n))
      refine (failP_searchCall x μA μO _ (μA M) (.findAll M b) id b none _
        (fun y => tsum_map_mul _ _ _) (fun A => A = A0) (1 / (n : ℝ) ^ 3) (εR A0) (#A0 + CR)
        (κ * (√((n : ℝ) * #A0) + √((n : ℝ) * L))) he3 (hεR0 _) (by positivity)
        (mul_nonneg hκ (by positivity)) (hA M).1 (hA M).2 ?_).trans (ENNReal.ofReal_le_ofReal ?_)
      swap
      · simp only [hg']
        refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by positivity))
        linarith
      rintro A rfl b₁ -
      exact failP_readSet x μA μO _ _ _ _ _ (εR A0) CR (hεR0 _) hCR0
        fun v hv b₂ _ => key A0 v hv b₂
    · have hcl : (fun j => clip (probTable n (sPar' n) cnt Z j (x j))) = pR :=
        clip_probTable x hs' _ _
      rw [hcl]
      obtain ⟨W0, h1, h2, h3, h4⟩ := hI
      rw [← hσ] at h1 h2
      have hWpos : 0 < σ.W := by
        have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
        exact sum_pos (fun j _ => σ.w_pos j) univ_nonempty
      have hZ : 0 < Z := by linarith
      have hER : ∑ j, pR j ≤ 8 * sPar' n := by
        refine (sum_inclProb_le hZ).trans ?_
        have hW : (∑ h, σ.w h) = σ.W := rfl
        rw [hW, div_le_iff₀ hZ]
        have := mul_le_mul_of_nonneg_left (show σ.W ≤ 8 * Z by linarith) hs'.le
        nlinarith
      have hsqrt : prodExp pR (fun A => √((n : ℝ) * #A)) ≤ √((n : ℝ) * (8 * sPar' n)) :=
        (prodExp_sqrt_card_le hpR1 _ hn0).trans
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hER hn0))
      have hbad : prodExp pR (fun A => if good A then (0 : ℝ) else 1) ≤ 2 / (n : ℝ) ^ 4 :=
        prob_bad_estimate x hn cnt Z ⟨W0, h1, h2, h3, h4⟩
      have e : g = fun A => (3 / (n : ℝ) ^ 3 + t * roundErr n)
          + ((if good A then (0 : ℝ) else 1) + inner A)
          + ((κ + 1) / ((b : ℝ) + 1) * √((n : ℝ) * #A)
            + (κ * √((n : ℝ) * L) + CR) / ((b : ℝ) + 1)) := by
        funext A
        simp only [hg', hεR]
        ring
      rw [e, prodExp_affine]
      have hsplit : prodExp pR (fun A => (if good A then (0 : ℝ) else 1) + inner A)
          = prodExp pR (fun A => if good A then (0 : ℝ) else 1) + prodExp pR inner := by
        simp only [prodExp, mul_add, sum_add_distrib]
      have hN : prodExp pR inner = idealN Q δ x hs hs' (t + 1) σ := by
        rw [idealN_succ]
        rfl
      rw [hsplit, hN]
      have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
      have h5 := mul_le_mul_of_nonneg_left hsqrt
        (show 0 ≤ (κ + 1) / ((b : ℝ) + 1) by positivity)
      have h6 : (κ + 1) / ((b : ℝ) + 1) * prodExp pR (fun A => √((n : ℝ) * #A))
            + (κ * √((n : ℝ) * L) + CR) / ((b : ℝ) + 1)
          ≤ ((t + 1 : ℕ) : ℝ) * roundD κ δ n / ((b : ℝ) + 1) := by
        refine (add_le_add h5 le_rfl).trans (le_of_eq ?_)
        simp only [hCR, roundD, ← hLdef]
        push_cast
        ring
      have h7 : 3 / (n : ℝ) ^ 3 + t * roundErr n + 2 / (n : ℝ) ^ 4
          = ((t + 1 : ℕ) : ℝ) * roundErr n := by
        unfold roundErr
        push_cast
        ring
      linarith

end Rounds

end LPType

namespace LPType

open Finset QueryModel
open scoped ENNReal

variable {n k : ℕ} {R : Type*} [PartialOrder R] (Q : Problem (Fin k) R) (δ : ℕ)

theorem roundD_le {κ : ℝ} (hκ : 0 ≤ κ) (hn : 9 ≤ n) :
    roundD κ δ n ≤ 20 * (κ + 1) * ((δ : ℝ) * √(n : ℝ) + √((n : ℝ) * Real.log n)) := by
  have hn9 : (9 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hL : (2 : ℝ) ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h3 := Real.exp_pos 1
    nlinarith
  set L := Real.log n with hLdef
  have hs' : sPar' n ≤ 33 * L := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 32 * L by linarith)
    unfold sPar'
    rw [← hLdef]
    linarith
  have h1 : √((n : ℝ) * (8 * sPar' n)) ≤ 17 * √((n : ℝ) * L) := by
    have e : 17 * √((n : ℝ) * L) = √(289 * ((n : ℝ) * L)) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 289),
        show (289 : ℝ) = 17 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [e]
    apply Real.sqrt_le_sqrt
    have := mul_le_mul_of_nonneg_left hs' hn0
    have : 0 ≤ (n : ℝ) * L := mul_nonneg hn0 (by linarith)
    nlinarith
  have h2 : √((n : ℝ) * (4 * sPar δ)) ≤ 3 * ((δ : ℝ) * √(n : ℝ)) := by
    have e : 3 * ((δ : ℝ) * √(n : ℝ)) = √((3 * (δ : ℝ)) ^ 2 * n) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      ring
    rw [e]
    apply Real.sqrt_le_sqrt
    unfold sPar
    have : 0 ≤ (δ : ℝ) ^ 2 * n := by positivity
    nlinarith
  unfold roundD
  rw [← hLdef]
  have a : 0 ≤ (δ : ℝ) * √(n : ℝ) := by positivity
  have b : 0 ≤ √((n : ℝ) * L) := Real.sqrt_nonneg _
  have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (show 0 ≤ κ + 1 by linarith)
  have h4 := mul_nonneg hκ a
  have h5 := mul_nonneg hκ b
  nlinarith

/-- The errors of `T` rounds are at most `1/5`. -/
theorem rounds_err_le (hδ : 1 ≤ δ) (hn : 8 * δ ^ 2 < n) :
    (numRounds δ n : ℝ) * roundErr n ≤ 1 / 5 := by
  have hδ1 : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have h8 : 8 * (δ : ℝ) ^ 2 ≤ n := by exact_mod_cast hn.le
  have hn9 : (9 : ℝ) ≤ n := by
    have : 8 < n := lt_of_le_of_lt (by nlinarith [Nat.one_le_pow 2 δ (by omega)]) hn
    exact_mod_cast (show 9 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hL0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hL : Real.log n ≤ 0.245 * n := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n / 9 by positivity)
    rw [Real.log_div hn0.ne' (by norm_num)] at h1
    have h2 : Real.log 9 = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h3 := Real.log_three_lt_d9
    linarith
  have hδn : (δ : ℝ) ≤ 0.12 * n := by
    have h1 : (8 * (δ : ℝ)) ^ 2 ≤ 8 * n := by nlinarith
    have h2 : 8 * (n : ℝ) ≤ (0.96 * n) ^ 2 := by nlinarith
    have h3 := abs_le_abs_of_nonneg (show (0:ℝ) ≤ 8 * δ by positivity)
      (le_refl (8 * (δ : ℝ)))
    have h4 : 8 * (δ : ℝ) ≤ 0.96 * n := by
      nlinarith [h1.trans h2]
    linarith
  have hT : (numRounds δ n : ℝ) ≤ 0.36 * (n : ℝ) ^ 2 + 1 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 12 * (δ : ℝ) * Real.log n by positivity)
    have h2 := mul_le_mul hδn hL hL0 (by positivity)
    unfold numRounds
    nlinarith
  have he : 0 ≤ roundErr n := by unfold roundErr; positivity
  refine (mul_le_mul_of_nonneg_right hT he).trans ?_
  have e : (0.36 * (n : ℝ) ^ 2 + 1) * roundErr n
      = (0.36 * (n : ℝ) ^ 2 + 1) * (3 * n + 2) / (n : ℝ) ^ 4 := by
    unfold roundErr
    field_simp
  rw [e, div_le_iff₀ (by positivity)]
  have h2 : 81 ≤ (n : ℝ) ^ 2 := by nlinarith
  have h3 : 0 ≤ (n : ℝ) ^ 3 := by positivity
  have h4 : (n : ℝ) ^ 4 = (n : ℝ) ^ 3 * n := by ring
  have h5 := mul_le_mul_of_nonneg_left hn9 h3
  have h6 : (n : ℝ) ^ 3 = (n : ℝ) ^ 2 * n := by ring
  have h7 := mul_le_mul_of_nonneg_right h2 hn0.le
  have h8' := mul_le_mul_of_nonneg_left hn9 hn0.le
  nlinarith

/-- The ideal process started at `W = n` has not stopped after `T` rounds with probability at most
`1/n²`. -/
theorem idealN_init_le (x : Fin n → Fin k) (hs : 0 < sPar δ) (hs' : 0 < sPar' n) (hδ : 1 ≤ δ)
    (hdim : (pull Q x).combDim ≤ δ) (hn : 1 ≤ n) :
    idealN Q δ x hs hs' (numRounds δ n) (stateOf x (fun _ => 0) n)
      ≤ (n : ℝ) ^ (-(2 : ℝ)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set P := pull Q x with hP
  have hinit : stateOf x (fun _ => 0) (n : ℝ) = RoundState.init (n : ℝ) := rfl
  rw [hinit]
  unfold idealN
  rw [← hP]
  set T := numRounds δ n with hT
  have hPd : P.combDim ≤ δ := hdim
  have hT1 : T = ⌈12 * (δ : ℝ) * Real.log n⌉₊ := rfl
  rcases Nat.eq_zero_or_pos P.combDim with h0 | hpos
  · have hnv : ∀ S : Finset (Fin n), ¬ ∃ h, P.Violates h S := by
      intro S hS
      obtain ⟨B, hB⟩ := Problem.exists_isBasis (P := P) (univ : Finset (Fin n))
      obtain ⟨b, hb, -⟩ := Problem.fact4 (Problem.exists_violates_iff.1 hS) hB
      have := hB.card_le
      rw [h0] at this
      rw [card_eq_zero.1 (Nat.le_zero.1 this)] at hb
      exact notMem_empty _ hb
    rcases Nat.eq_zero_or_pos T with hT0 | hTpos
    · have : n = 1 := by
        by_contra hne
        have h2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
        have hL : 0 < Real.log n := Real.log_pos (by linarith)
        have : 0 < T := by
          rw [hT1]; exact Nat.ceil_pos.2 (by
            have : (0 : ℝ) < δ := by exact_mod_cast hδ
            positivity)
        omega
      have hp1 : (n : ℝ) ^ (-(2 : ℝ)) = 1 := by rw [this]; simp
      rw [hp1, Kernel.prob]
      refine (Kernel.expect_mono _ (ψ := fun _ => 1) fun l _ => ?_).trans
        (le_of_eq (Kernel.expect_const _ _ _ _))
      split_ifs <;> norm_num
    · refine le_trans ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      rw [Kernel.prob]
      refine (Kernel.expect_mono _ (ψ := fun _ => 0) fun l hl => ?_).trans
        (le_of_eq (Kernel.expect_const _ _ _ _))
      rw [if_neg]
      intro hc
      cases l with
      | nil => simp at hl; omega
      | cons y l => exact hnv _ (hc y List.mem_cons_self)
  · have h := P.prob_notStopped_mul_le hs hs' hpos T (n : ℝ)
    rw [Fintype.card_fin] at h
    set p := (P.clarkson hs hs').prob T (RoundState.init (n : ℝ)) P.NotStopped with hp
    have hp0 : 0 ≤ p := by
      have := idealN_nonneg Q δ x hs hs' T (RoundState.init (n : ℝ))
      exact this
    have hδ0 : (0 : ℝ) < δ := by exact_mod_cast hδ
    have hd0 : (0 : ℝ) < P.combDim := by exact_mod_cast hpos
    have hdδ : (P.combDim : ℝ) ≤ δ := by exact_mod_cast hPd
    have h1 : (2 : ℝ) ^ ((T : ℝ) / δ) * p ≤ n * Real.exp (1 / 4 * ((T : ℝ) / δ)) := by
      refine le_trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hd0 hdδ)) hp0) (h.trans ?_)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Nat.cast_nonneg _)
      unfold sPar
      rw [div_le_iff₀ (by positivity)]
      have e : 1 / 4 * ((T : ℝ) / δ) * (2 * (2 * (δ : ℝ) ^ 2)) = T * δ := by
        field_simp
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_left hdδ (Nat.cast_nonneg _)
    have h2 := markov_arith (c := 1 / 4) (e := 2) hn hδ hT1 (by norm_num) (by norm_num)
    refine le_trans ?_ h2
    rw [le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _), mul_comm]
    exact h1

/-- **Theorem 1.** Let `Q` be an LP-type problem on an alphabet of constraints, and let the `n ≥ 2`
constraints be given by an input `x` whose induced problem has combinatorial dimension at most
`δ ≥ 1`. Assume the two
searches as cited. Then the program `theorem1Prog`, which sees `x` only through its answers, fails to
output a basis of the whole constraint set with probability at most `1/3`, and every run makes at
most `min n ⌈2800 (κ+1) (δ² √n ln n + δ √n ln^{3/2} n)⌉` queries. -/
theorem theorem1 {κ : ℝ} (hκ : 0 ≤ κ) (hδ : 1 ≤ δ) (x : Fin n → Fin k) (hdim : (pull Q x).combDim ≤ δ) (hn : 2 ≤ n)
    (μA : (Fin n → Fin k → Bool) → PMF (Finset (Fin n) × ℕ))
    (μO : (Fin n → Fin k → Bool) → PMF (Option (Fin n) × ℕ))
    (hA : FindAllSpec κ x μA) (hO : FindOneSpec κ x μO) :
    (Prog.eval (answers x μA μO) lcost (theorem1Prog Q δ κ n)).toOuterMeasure
        {o | ¬ GoodOut Q x o.1} ≤ ENNReal.ofReal (1 / 3)
      ∧ Prog.CostLE lcost (theorem1Prog (k := k) Q δ κ n) (min n (budget κ δ n)) := by
  refine ⟨?_, theorem1Prog_costLE Q δ hκ hn⟩
  change failP x μA μO (GoodOut Q x) (theorem1Prog Q δ κ n) ≤ _
  unfold theorem1Prog
  split_ifs with h
  · refine failP_readList x μA μO _ _ _ _ _ fun v hv _ => ?_
    have hgd : GoodOut Q x (some (pickBasis Q v univ)) :=
      ⟨_, rfl, pickBasis_isBasis Q fun j _ => hv j (mem_toList.2 (mem_univ j))⟩
    rw [failP_pure_good _ _ _ _ hgd]
    exact bot_le
  · push Not at h
    obtain ⟨h8, -⟩ := h
    have hn9 : 9 ≤ n := by
      have : 8 < n := lt_of_le_of_lt (by nlinarith [Nat.one_le_pow 2 δ (by omega)]) h8
      omega
    have hδ0 : (0 : ℝ) < δ := by exact_mod_cast hδ
    have hs : 0 < sPar δ := by unfold sPar; positivity
    have hnr : (9 : ℝ) ≤ n := by exact_mod_cast hn9
    have hL : 0 < Real.log n := Real.log_pos (by linarith)
    have hs' : 0 < sPar' n := lt_of_lt_of_le (show (0 : ℝ) < 32 * Real.log n by positivity)
      (Nat.le_ceil _)
    have hI : Inv x (fun _ => 0) (n : ℝ) := by
      have hW : (stateOf x (fun _ => 0) (n : ℝ)).W = n := by
        simp [stateOf, RoundState.W, RoundState.w]
      exact ⟨n, hW.ge, by rw [hW]; linarith, by linarith, le_rfl⟩
    refine (failP_rounds Q δ x κ hκ μA μO hA hO hn9 hs hs' _ _ _ hI _).trans
      (ENNReal.ofReal_le_ofReal ?_)
    set T := numRounds δ n with hT
    have h1 : idealN Q δ x hs hs' T (stateOf x (fun _ => 0) n) ≤ 1 / 81 := by
      refine (idealN_init_le Q δ x hs hs' hδ hdim (by omega)).trans ?_
      rw [Real.rpow_neg (Nat.cast_nonneg _), one_div]
      refine inv_anti₀ (by norm_num) ?_
      rw [Real.rpow_two]; nlinarith
    have h2 : (T : ℝ) * roundErr n ≤ 1 / 5 := rounds_err_le δ hδ h8
    have h3 : (T : ℝ) * roundD κ δ n / ((budget κ δ n : ℝ) + 1) ≤ 1 / 10 := by
      have hq := queryCount_le (n := n) (δ := δ) (T := T) (by omega) hδ rfl
      have hD := roundD_le (n := n) δ hκ hn9
      have h4 : (T : ℝ) * roundD κ δ n ≤ 280 * (κ + 1) * lpBound δ n := by
        refine (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg T)).trans ?_
        have := mul_le_mul_of_nonneg_left hq (show 0 ≤ 20 * (κ + 1) by positivity)
        unfold queryCount at this
        unfold lpBound
        linarith
      have h5 : 2800 * (κ + 1) * lpBound δ n ≤ budget κ δ n := Nat.le_ceil _
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith

/-- The laws of the two searches exist when the two facts about quantum search hold. -/
theorem search_specs {κ : ℝ} (hA : GroverFindAll κ) (hO : GroverFindOne κ) (hn : 2 ≤ n)
    (x : Fin n → Fin k) :
    ∃ (μA : (Fin n → Fin k → Bool) → PMF (Finset (Fin n) × ℕ))
      (μO : (Fin n → Fin k → Bool) → PMF (Option (Fin n) × ℕ)),
      FindAllSpec κ x μA ∧ FindOneSpec κ x μO := by
  choose A hA using fun m => hA n k m hn
  choose B hB using fun m => hO n k m hn
  refine ⟨fun m => (A m).law x, fun m => (B m).law x, fun m => ⟨?_, ?_⟩, fun m => ⟨?_, ?_⟩⟩
  · rw [AdaptiveAlg.law_fail x (· = markedSet m x)]
    exact ENNReal.ofReal_le_ofReal (hA m x).1
  · rw [AdaptiveAlg.law_cost]
    exact ENNReal.ofReal_le_ofReal (hA m x).2
  · have h : (fun y : Option (Fin n) × ℕ => ¬ OneGood m x y.1) = fun y => ¬ (match y.1 with
        | some j => j ∈ markedSet m x
        | none => markedSet m x = ∅) := by
      funext y
      cases y.1 <;> rfl
    change ((B m).law x).toOuterMeasure {y | ¬ OneGood m x y.1} ≤ _
    have e : {y : Option (Fin n) × ℕ | ¬ OneGood m x y.1}
        = {y | ¬ (fun e : Option (Fin n) => OneGood m x e) y.1} := rfl
    rw [e, AdaptiveAlg.law_fail x (fun e => OneGood m x e)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ (hB m x).1)
    congr 1
  · rw [AdaptiveAlg.law_cost]
    exact ENNReal.ofReal_le_ofReal (hB m x).2

/-- **Theorem 1, from the two facts about quantum search** `GroverFindAll` and `GroverFindOne`: the
answer laws are those of the cited quantum algorithms, run on the input. -/
theorem theorem1_of_grover {κ : ℝ} (hκ : 0 ≤ κ) (hGA : GroverFindAll κ) (hGO : GroverFindOne κ)
    (hδ : 1 ≤ δ) (x : Fin n → Fin k) (hdim : (pull Q x).combDim ≤ δ) (hn : 2 ≤ n) :
    ∃ (μA : (Fin n → Fin k → Bool) → PMF (Finset (Fin n) × ℕ))
      (μO : (Fin n → Fin k → Bool) → PMF (Option (Fin n) × ℕ)),
      FindAllSpec κ x μA ∧ FindOneSpec κ x μO ∧
      (Prog.eval (answers x μA μO) lcost (theorem1Prog Q δ κ n)).toOuterMeasure
        {o | ¬ GoodOut Q x o.1} ≤ ENNReal.ofReal (1 / 3)
      ∧ Prog.CostLE lcost (theorem1Prog (k := k) Q δ κ n) (min n (budget κ δ n)) := by
  obtain ⟨μA, μO, hA, hO⟩ := search_specs hGA hGO hn x
  exact ⟨μA, μO, hA, hO, theorem1 Q δ hκ hδ x hdim hn μA μO hA hO⟩

end LPType

namespace LPType

open Finset QueryModel
open scoped ENNReal

variable {n k d : ℕ}

/-- **Corollary 2, upper bound**: the exact smallest enclosing ball in `ℝ^d` of the `n ≥ 2` points
read from `x`. With probability at least `2/3` the output is a set of at most `d + 1` positions whose
smallest enclosing ball has the radius of that of all points, and every run makes at most
`min n (budget κ (d + 1) n)` queries. -/
theorem cor2_upper (pt : Fin k → EuclideanSpace ℝ (Fin d)) {κ : ℝ} (hκ : 0 ≤ κ) (hn : 2 ≤ n)
    (x : Fin n → Fin k)
    (μA : (Fin n → Fin k → Bool) → PMF (Finset (Fin n) × ℕ))
    (μO : (Fin n → Fin k → Bool) → PMF (Option (Fin n) × ℕ))
    (hA : FindAllSpec κ x μA) (hO : FindOneSpec κ x μO) :
    (Prog.eval (answers x μA μO) lcost (theorem1Prog (ballProblem pt) (d + 1) κ n)).toOuterMeasure
        {o | ¬ ∃ B, o.1 = some B ∧ #B ≤ d + 1
          ∧ radius pt (B.image x) = radius pt (univ.image x)} ≤ ENNReal.ofReal (1 / 3)
      ∧ Prog.CostLE lcost (theorem1Prog (k := k) (ballProblem pt) (d + 1) κ n)
          (min n (budget κ (d + 1) n)) := by
  have hdim := (pull_combDim_le (ballProblem pt) x).trans (ballProblem_combDim pt)
  obtain ⟨h1, h2⟩ := theorem1 (ballProblem pt) (d + 1) hκ (by omega) x hdim hn μA μO hA hO
  refine ⟨le_trans (PMF.toOuterMeasure_mono _ fun o ho => ?_) h1, h2⟩
  rintro ⟨B, hB, hb⟩
  exact ho.1 ⟨B, hB, hb.card_le.trans hdim, hb.2.1⟩

/-- **Corollary 3, upper bound**: a feasible linear program in the box `[-M, M]^d` with `d ≥ 1`,
whose `n ≥ 2` rows are read from `x`, one row per query. With probability at least `2/3` the output is
a set of at most `d` rows with the same lexicographically smallest solution as all rows. -/
theorem cor3_upper (a : Fin k → Fin d → ℝ) (b : Fin k → ℝ) (M : ℝ) (hd : 1 ≤ d) {κ : ℝ}
    (hκ : 0 ≤ κ) (hn : 2 ≤ n) (x : Fin n → Fin k)
    (hfeas : (feas a b M (univ.image x)).Nonempty)
    (μA : (Fin n → Fin k → Bool) → PMF (Finset (Fin n) × ℕ))
    (μO : (Fin n → Fin k → Bool) → PMF (Option (Fin n) × ℕ))
    (hA : FindAllSpec κ x μA) (hO : FindOneSpec κ x μO) :
    (Prog.eval (answers x μA μO) lcost (theorem1Prog (lpProblem a b M) d κ n)).toOuterMeasure
        {o | ¬ ∃ B, o.1 = some B ∧ #B ≤ d
          ∧ lpValue a b M (B.image x) = lpValue a b M (univ.image x)} ≤ ENNReal.ofReal (1 / 3)
      ∧ Prog.CostLE lcost (theorem1Prog (k := k) (lpProblem a b M) d κ n)
          (min n (budget κ d n)) := by
  have hdim := lp_pull_combDim a b M x hfeas
  obtain ⟨h1, h2⟩ := theorem1 (lpProblem a b M) d hκ hd x hdim hn μA μO hA hO
  refine ⟨le_trans (PMF.toOuterMeasure_mono _ fun o ho => ?_) h1, h2⟩
  rintro ⟨B, hB, hb⟩
  exact ho.1 ⟨B, hB, hb.card_le.trans hdim, hb.2.1⟩

/-- **The classical upper bound** `n` of Corollaries 2 and 3: reading every constraint gives a basis
of the whole set with certainty, in `n` queries. -/
theorem classical_upper {R : Type*} [PartialOrder R] (Q : Problem (Fin k) R) (x : Fin n → Fin k)
    (μA : (Fin n → Fin k → Bool) → PMF (Finset (Fin n) × ℕ))
    (μO : (Fin n → Fin k → Bool) → PMF (Option (Fin n) × ℕ)) :
    ∃ p : Prog (LQ n k) LR (Option (Finset (Fin n))),
      failP x μA μO (GoodOut Q x) p = 0 ∧ Prog.CostLE lcost p n := by
  refine ⟨readList (univ : Finset (Fin n)).toList (fun _ => none) fun v =>
    .pure (some (pickBasis Q v univ)), ?_, ?_⟩
  · refine nonpos_iff_eq_zero.1 (failP_readList x μA μO _ _ _ _ _ fun v hv _ => ?_)
    have hgd : GoodOut Q x (some (pickBasis Q v univ)) :=
      ⟨_, rfl, pickBasis_isBasis Q fun j _ => hv j (mem_toList.2 (mem_univ j))⟩
    rw [failP_pure_good _ _ _ _ hgd]
  · have := readList_costLE (univ : Finset (Fin n)).toList (fun _ => (none : Option (Fin k)))
      (fun v => (.pure (some (pickBasis Q v univ)) : Prog (LQ n k) LR _)) 0 (fun v => .pure _ _)
    simpa using this

end LPType
