import CutQuery.ModK
import CutQuery.ModKUpper
import CutQuery.Lower
import CutQuery.Upper

/-!
# Non-vacuity of the new theorems

The last section covers Theorem 10 (`modK_bound`) and Proposition 11 (`modK_upper_bound`, `modK_upper_bound_four`).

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

/-! ## Theorem 10 and Proposition 11 -/

/-- The hypotheses of Theorem 10 can be met: on three vertices, with answers modulo `3`, reading all degrees computes
the minimum degree of every simple graph with error at most `1/3`. -/
theorem content_modK (A : Weights 3) (hA : IsSimple A) :
    (readAll 3 3).errAt 3 A (minDegree A) ≤ 1 / 3 := by
  have h : ∀ v, 0 ≤ degree A v ∧ degree A v < ((3 : ℕ) : ℤ) := by
    intro v
    rw [degree_eq_card hA]
    refine ⟨Int.natCast_nonneg _, ?_⟩
    have hsub : (univ.filter fun j => nbr A v j = true) ⊆ univ.erase v := by
      intro j hj
      have := (mem_filter.mp hj).2
      simp only [nbr, decide_eq_true_eq] at this
      exact mem_erase.mpr ⟨this.1, mem_univ _⟩
    have h1 := card_le_card hsub
    rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at h1
    exact_mod_cast (by omega : (univ.filter fun j => nbr A v j = true).card < 3)
  rw [readAll_errAt A h]
  norm_num

/-- Without queries the error hypothesis of Theorem 10 fails, where its conclusion would be false. -/
theorem content_modK_no_query {S : Type*} [Fintype S] [DecidableEq S] (q : QAlg 3 0 S) :
    ¬ ∀ A : Weights 3, IsSimple A → q.errAt 3 A (minDegree A) ≤ 1 / 3 := by
  intro h
  have := queries_pos (by norm_num) q 3 h
  omega

/-- The specifications of Proposition 11 (`K ≥ 3`) hold together on every simple graph. -/
theorem content_modK_specs {n : ℕ} [NeZero n] (K : ℕ) [NeZero K] (A : Weights n) (hA : IsSimple A) :
    ∃ ans : (q : KQ n) → PMF (KR n q), ProbeSpec K A ans ∧ NoisyFindSpec A ans := by
  obtain ⟨u₀, hu₀⟩ := exists_minimizer A
  have hsum : ∀ u : Fin n, ∑ Y : Fin n → Bool, ENNReal.ofReal ((probeAlg u (zK K)).acc K A (enc Y)) = 1 := by
    intro u
    rw [← ENNReal.ofReal_sum_of_nonneg fun Y _ => (probeAlg u (zK K)).acc_nonneg _ _ _]
    simp_rw [probe_acc A u _ hA]
    have h := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset Bool))
      (fun j b => coordP (fco K A u (zK K) j) b)
    rw [Fintype.piFinset_univ] at h
    rw [← h, prod_eq_one, ENNReal.ofReal_one]
    intro j _
    rw [Fintype.sum_bool, coordP_sum]
  refine ⟨fun q => match q with
    | .find => (PMF.pure u₀ : PMF (Fin n))
    | .probe u => PMF.ofFintype (fun Y => ENNReal.ofReal ((probeAlg u (zK K)).acc K A (enc Y))) (hsum u),
    fun u Y => rfl, fun η _ _ => ?_⟩
  change (PMF.pure u₀ : PMF (Fin n)).toOuterMeasure _ ≤ _
  classical
  rw [PMF.toOuterMeasure_pure_apply, if_neg (by simpa using hu₀)]
  exact bot_le

/-- The program without rounds outputs `n`, which is never the minimum degree of a simple graph on `n` vertices: the
conclusion of Proposition 11 fails for it. -/
theorem content_modK_wrong {n : ℕ} [NeZero n] (A : Weights n) (hA : IsSimple A)
    (ans : (q : KQ n) → PMF (KR n q)) :
    (outLaw ans (loopK n 0 n)).toOuterMeasure {x | x ≠ minDegree A} = 1 := by
  have h : (n : ℤ) ≠ minDegree A := by
    have h1 : minDegree A ≤ degree A 0 := minDegree_le_degree A 0
    rw [degree_eq_card hA] at h1
    have h2 : (univ.filter fun j => nbr A 0 j = true) ⊆ univ.erase 0 := by
      intro j hj
      have := (mem_filter.mp hj).2
      simp only [nbr, decide_eq_true_eq] at this
      exact mem_erase.mpr ⟨this.1, mem_univ _⟩
    have h3 := card_le_card h2
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h3
    have h4 := Nat.pos_of_ne_zero (NeZero.ne n)
    omega
  classical
  rw [loopK, outLaw_pure, PMF.toOuterMeasure_pure_apply, if_pos (by simpa using h)]

/-- The specifications of Proposition 11 for `4 ∣ K` hold together on every simple graph. -/
theorem content_modK_four {n : ℕ} [NeZero n] (K : ℕ) [NeZero K] (hK : 4 ∣ K) (A : Weights n) (hA : IsSimple A) :
    ∃ ans : (q : DQ n) → PMF (DR n q), FindSpec A ans ∧ EvalSpecK K A ans := by
  obtain ⟨ans, hf, he⟩ := specs_satisfiable A hA
  exact ⟨ans, hf, fun u d => by rw [he u d, degAlgK_acc K hK]⟩

end CutQuery
