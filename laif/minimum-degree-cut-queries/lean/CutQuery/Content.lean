import CutQuery.Lower
import CutQuery.Upper

/-!
# Non-vacuity of the new theorems

* Theorem 12 (`restricted_bound`, `restricted_small_sets`): on `n = 6` vertices the algorithm `readAll` (singleton
  queries, `6` queries) meets every hypothesis, with `B = 1/2`; and no algorithm without queries meets the error
  hypothesis, so the conclusion `√L ≤ 10 π T B` cannot be dropped.
* Proposition 9 (`mod4_upper_bound`): on every simple graph the idealised answer laws satisfy `FindSpec` and
  `EvalSpec` together; the program without queries fails with probability `1` when the minimum degree is not `0`.
-/

open Finset QueryModel QueryModel.Prog
open scoped ENNReal

namespace CutQuery

section Thm12

/-- The six-vertex instance: `k = 3`, `L = 2`. -/
theorem hL_six : 3 * 2 ≤ 3 + 3 := by norm_num

theorem diagGraph_degree_mem (h : Fin 2 → Bool) (w : Fin (3 + 3)) :
    0 ≤ degree (diagGraph hL_six h) w ∧ degree (diagGraph hL_six h) w < ((8 : ℕ) : ℤ) := by
  unfold diagGraph
  by_cases hw : w.val < 2
  · have hv : w = vV hL_six ⟨w.val, hw⟩ := Fin.ext rfl
    rw [hv, degree_tri_v]
    have : 0 ≤ bitZ (mkU h (fun _ => false) ⟨w.val, hw⟩ ⟨w.val, hw⟩) := by unfold bitZ; split_ifs <;> simp
    have h2 : bitZ (mkU h (fun _ => false) ⟨w.val, hw⟩ ⟨w.val, hw⟩) ≤ 1 := by unfold bitZ; split_ifs <;> simp
    constructor <;> push_cast <;> omega
  · rw [degree_tri_other hL_six _ w hw]
    constructor <;> norm_num

/-- The reading algorithm meets the hypotheses of Theorem 12 on six vertices, with `B = 1/2` and error `0`. -/
theorem content_restricted :
    (∀ h : Fin 2 → Bool, (readAll (3 + 3) 8).errAt 8 (diagGraph hL_six h) (minDegree (diagGraph hL_six h)) ≤ 1 / 3) ∧
    (∀ s, (univ.filter fun w => (readAll (3 + 3) 8).x s w = true).card ≤ 1) := by
  constructor
  · intro h
    rw [readAll_errAt]
    · norm_num
    · intro w
      exact diagGraph_degree_mem h w
  · intro s
    classical
    have : (univ.filter fun w => (readAll (3 + 3) 8).x s w = true) = {s.1} := by
      ext w
      simp [readAll, singleton]
    rw [this]
    simp

/-- The conclusion of `restricted_small_sets` holds for the reading algorithm (`T = 6`, `s₀ = 1`). -/
theorem content_restricted_conclusion :
    Real.sqrt ((3 + 3 : ℕ) : ℝ) ≤ 10 * Real.pi * ((3 + 3 : ℕ) : ℝ) * Real.sqrt ((1 : ℕ) : ℝ) :=
  restricted_small_sets hL_six (N := 8) (by norm_num) (readAll (3 + 3) 8) rfl (by norm_num) 1
    (fun s => Or.inl (content_restricted.2 s)) (fun h => content_restricted.1 h)

theorem zero_query_aux {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S] (q : QAlg n 0 S) (N : ℕ) [NeZero N]
    (A₁ A₂ : Weights n) (d₁ d₂ : ℤ) (hd : d₁ ≠ d₂) (e₁ : q.errAt N A₁ d₁ ≤ 1 / 3) (e₂ : q.errAt N A₂ d₂ ≤ 1 / 3) :
    False := by
  have hs : q.acc N A₁ d₂ = q.acc N A₂ d₂ := by
    unfold QAlg.acc
    rfl
  have h3 := q.acc_le_errAt N A₁ (d := d₂) (d' := d₁) hd.symm
  have h4 := q.acc_add_errAt N A₂ d₂
  have h5 : q.acc N A₂ d₂ ≤ 1 / 3 := hs ▸ h3.trans e₁
  linarith

/-- No algorithm without queries has error at most `1/3` on all the graphs of Theorem 12 (on six vertices), so the
error hypothesis cannot hold with `T = 0`, where the conclusion `√L ≤ 10 π T B` is false. -/
theorem no_zero_query {S : Type*} [Fintype S] [DecidableEq S] (q : QAlg (3 + 3) 0 S) (N : ℕ) (hN : 0 < N) :
    ¬ ∀ h : Fin 2 → Bool, q.errAt N (diagGraph hL_six h) (minDegree (diagGraph hL_six h)) ≤ 1 / 3 := by
  haveI : NeZero N := ⟨hN.ne'⟩
  intro H
  have m1 : minDegree (diagGraph hL_six fun _ => true) = ((2 : ℕ) : ℤ) + 1 :=
    minDegree_high hL_six _ (fun ℓ => by simp [mkU]) (le_refl 2)
  have m2 : minDegree (diagGraph hL_six fun _ => false) = ((2 : ℕ) : ℤ) - 1 :=
    minDegree_low hL_six _ ⟨0, by norm_num⟩ (by simp [mkU]) (le_refl 2)
  refine zero_query_aux q N (diagGraph hL_six fun _ => false) (diagGraph hL_six fun _ => true)
    (minDegree (diagGraph hL_six fun _ => false)) (minDegree (diagGraph hL_six fun _ => true))
    (by rw [m1, m2]; omega) (H _) (H _)

end Thm12

section Prop9

variable {n : ℕ} [NeZero n]

theorem exists_minimizer (A : Weights n) : ∃ u, degree A u = minDegree A := by
  obtain ⟨u, _, hu⟩ := exists_mem_eq_inf' (s := (univ : Finset (Fin n))) ⟨0, mem_univ _⟩ (degree A)
  exact ⟨u, hu.symm⟩

/-- On every simple graph there are answer laws meeting `FindSpec` and `EvalSpec` together. -/
theorem specs_satisfiable (A : Weights n) (hA : IsSimple A) :
    ∃ ans : (q : DQ n) → PMF (DR n q), FindSpec A ans ∧ EvalSpec A ans := by
  classical
  obtain ⟨u₀, hu₀⟩ := exists_minimizer A
  refine ⟨fun q => match q with
    | .find => (PMF.pure u₀ : PMF (Fin n))
    | .evalDeg u => (PMF.pure (degree A u) : PMF ℤ), ?_, ?_⟩
  · unfold FindSpec
    simp only [PMF.toOuterMeasure_pure_apply]
    simp [hu₀]
  · intro u d
    simp only [PMF.pure_apply, degAlg_acc u A hA d]
    by_cases h : d = degree A u <;> simp [h]

/-- The program without queries is wrong whenever the minimum degree is not `0`. -/
theorem pure_program_fails (A : Weights n) (ans : (q : DQ n) → PMF (DR n q)) (h : minDegree A ≠ 0) :
    failP A ans (.pure 0) = 1 := by
  rw [failP_pure, if_neg (Ne.symm h)]

/-- The bounds of `mod4_upper_bound` are met by the idealised answer laws on every simple graph. -/
theorem content_upper (A : Weights n) (hA : IsSimple A) :
    ∃ ans : (q : DQ n) → PMF (DR n q), FindSpec A ans ∧ EvalSpec A ans ∧
      (eval ans (dqCost n) (degProg n 1)).toOuterMeasure {x | x.1 ≠ minDegree A} ≤ 1 / 4 := by
  obtain ⟨ans, hf, he⟩ := specs_satisfiable A hA
  exact ⟨ans, hf, he, (mod4_upper_bound A hA ans hf he).1⟩

end Prop9

end CutQuery
