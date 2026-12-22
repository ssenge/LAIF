import LPType.Main
import LPType.Lower
import LPType.Instance

/-!
# The hypotheses of the main theorems can hold, and the conclusions can fail
-/

open Finset QueryModel
open scoped ENNReal

namespace LPType

variable {n k : ℕ}

/-- Answer laws that meet both search specifications, on every input and for every `κ ≥ 0`. -/
theorem content_specs {κ : ℝ} (hκ : 0 ≤ κ) (x : Fin n → Fin k) :
    ∃ (μA : (Fin n → Fin k → Bool) → PMF (Finset (Fin n) × ℕ))
      (μO : (Fin n → Fin k → Bool) → PMF (Option (Fin n) × ℕ)),
      FindAllSpec κ x μA ∧ FindOneSpec κ x μO := by
  classical
  have ho : ∀ m : Fin n → Fin k → Bool, ∃ o, OneGood m x o := by
    intro m
    rcases (markedSet m x).eq_empty_or_nonempty with h | ⟨j, hj⟩
    · exact ⟨none, h⟩
    · exact ⟨some j, hj⟩
  choose o ho using ho
  refine ⟨fun m => PMF.pure (markedSet m x, 0), fun m => PMF.pure (o m, 0),
    fun m => ⟨?_, ?_⟩, fun m => ⟨?_, ?_⟩⟩
  · simp [PMF.toOuterMeasure_pure_apply]
  · rw [tsum_pure_mul]
    simp
  · simp [PMF.toOuterMeasure_pure_apply, ho m]
  · rw [tsum_pure_mul]
    simp

/-- **Theorem 1 on an instance**: the maximum of `n = 2` numbers, `δ = 1`. All hypotheses hold. -/
theorem content_theorem1 :
    ∃ (x : Fin 2 → Fin 3) (μA : (Fin 2 → Fin 3 → Bool) → PMF (Finset (Fin 2) × ℕ))
      (μO : (Fin 2 → Fin 3 → Bool) → PMF (Option (Fin 2) × ℕ)),
      FindAllSpec 1 x μA ∧ FindOneSpec 1 x μO ∧ (pull (maxProblem (Fin 3)) x).combDim ≤ 1 := by
  obtain ⟨μA, μO, hA, hO⟩ := content_specs (κ := 1) zero_le_one (![0, 1] : Fin 2 → Fin 3)
  exact ⟨_, μA, μO, hA, hO, (pull_combDim_le _ _).trans maxProblem_combDim.le⟩

/-- **The conclusion of Theorem 1 fails for a wrong algorithm**: a program that outputs nothing
fails with probability `1`. -/
theorem content_theorem1_wrong {R : Type*} [PartialOrder R] (Q : Problem (Fin k) R)
    (x : Fin n → Fin k) (ans : (q : LQ n k) → PMF (LR q)) :
    ¬ (Prog.eval ans lcost (.pure none : Prog (LQ n k) LR (Option (Finset (Fin n))))).toOuterMeasure
      {o | ¬ GoodOut Q x o.1} ≤ ENNReal.ofReal (1 / 3) := by
  have h : ¬ GoodOut Q x none := fun ⟨_, h, _⟩ => by cases h
  simp only [Prog.eval, PMF.toOuterMeasure_pure_apply, Set.mem_setOf_eq, h, not_false_eq_true,
    if_true, not_le]
  rw [ENNReal.ofReal_lt_one]
  norm_num

/-- **Corollary 2 on an instance**: two points on a line. -/
theorem content_cor2 :
    ∃ (x : Fin 2 → Fin 2) (μA : (Fin 2 → Fin 2 → Bool) → PMF (Finset (Fin 2) × ℕ))
      (μO : (Fin 2 → Fin 2 → Bool) → PMF (Option (Fin 2) × ℕ)),
      FindAllSpec 1 x μA ∧ FindOneSpec 1 x μO
        ∧ (pull (ballProblem (ballPoint (d := 1))) x).combDim ≤ 2 := by
  obtain ⟨μA, μO, hA, hO⟩ := content_specs (κ := 1) zero_le_one (id : Fin 2 → Fin 2)
  exact ⟨_, μA, μO, hA, hO, (pull_combDim_le _ _).trans (ballProblem_combDim _)⟩

/-- **Corollary 3 on an instance**: the rows are feasible. -/
theorem content_cor3 :
    ∃ x : Fin 2 → Fin 2, (feas lpA lpB 1 (univ.image x)).Nonempty
      ∧ ∃ (μA : (Fin 2 → Fin 2 → Bool) → PMF (Finset (Fin 2) × ℕ))
        (μO : (Fin 2 → Fin 2 → Bool) → PMF (Option (Fin 2) × ℕ)),
        FindAllSpec 1 x μA ∧ FindOneSpec 1 x μO := by
  refine ⟨id, ⟨fun _ => 1, ?_⟩, content_specs zero_le_one _⟩
  rw [mem_feas]
  refine ⟨fun _ _ => by norm_num, fun c _ => ?_⟩
  refine Fin.cases ?_ (fun j => ?_) c
  · exact row_zero _
  · exact (row_succ (d := 1) j _).2 le_rfl

/-! ## The algorithms of the lower bounds exist -/

/-- The two-query algorithm that reads the two positions, for `d = 2`, `m = 1`. -/
noncomputable def readTwo {E : Type} (f : (Fin 2 → Fin 2) → E) :
    QAlg (Fin 2 × Fin 1) 2 2 2 E where
  U t := if t = 1 then ⟨permMat
      { toFun := fun s => ((Equiv.swap (0 : Fin 2) 1 s.1.1, s.1.2), s.2.2, s.2.1)
        invFun := fun s => ((Equiv.swap (0 : Fin 2) 1 s.1.1, s.1.2), s.2.2, s.2.1)
        left_inv := fun s => by simp
        right_inv := fun s => by simp }, permMat_unitary _⟩ else 1
  init := ((0, 0), 0, 0)
  out s := f ![s.2.2, s.2.1]

theorem readTwo_outProb {E : Type} [DecidableEq E] (f : (Fin 2 → Fin 2) → E)
    (x : Fin 2 × Fin 1 → Fin 2) : (readTwo f).outProb x (f fun j => x (j, 0)) = 1 := by
  have hq : ∀ s : QBasis (Fin 2 × Fin 1) 2 2,
      (queryMatrix x).mulVec (Pi.single s 1) = Pi.single (s.1, s.2.1 + x s.1, s.2.2) 1 := by
    intro s
    funext t
    have e : queryMatrix (w := 2) x = permMat
        { toFun := fun s : QBasis (Fin 2 × Fin 1) 2 2 => (s.1, s.2.1 + x s.1, s.2.2)
          invFun := fun s => (s.1, s.2.1 - x s.1, s.2.2)
          left_inv := fun s => by simp
          right_inv := fun s => by simp } := rfl
    rw [e, permMat_mulVec, Pi.single_apply, Pi.single_apply]
    exact if_congr (Equiv.symm_apply_eq _) rfl rfl
  have hp : ∀ (e : QBasis (Fin 2 × Fin 1) 2 2 ≃ QBasis (Fin 2 × Fin 1) 2 2) s,
      (permMat e).mulVec (Pi.single s 1) = Pi.single (e s) 1 := by
    intro e s
    funext t
    rw [permMat_mulVec, Pi.single_apply, Pi.single_apply]
    exact if_congr (Equiv.symm_apply_eq _) rfl rfl
  have h1 : ∀ v : QBasis (Fin 2 × Fin 1) 2 2 → ℂ,
      ((1 : Matrix.unitaryGroup (QBasis (Fin 2 × Fin 1) 2 2) ℂ) : Matrix _ _ ℂ).mulVec v = v :=
    fun v => Matrix.one_mulVec v
  have hstate : (readTwo f).state x 2 le_rfl
      = Pi.single ((1, 0), x (1, 0), x (0, 0)) 1 := by
    simp only [QAlg.state, readTwo]
    rw [if_neg (show ¬ (⟨0, by omega⟩ : Fin 3) = 1 by decide),
      if_pos (show (⟨0 + 1, by omega⟩ : Fin 3) = 1 by decide),
      if_neg (show ¬ (⟨1 + 1, by omega⟩ : Fin 3) = 1 by decide), h1, h1, hq, hp, hq]
    congr 1
    simp
  unfold QAlg.outProb
  rw [hstate, sum_eq_single ((1, 0), x (1, 0), x (0, 0))]
  · have : (readTwo f).out ((1, 0), x (1, 0), x (0, 0)) = f fun j => x (j, 0) := by
      change f _ = f _
      congr 1
      funext j
      fin_cases j <;> rfl
    rw [if_pos this]
    simp
  · intro s _ hs
    simp [Pi.single_apply, hs]
  · simp

/-- **The hypothesis of the quantum lower bound of Corollary 2 holds** for a two-query algorithm,
with `d = 2`, `m = 1`: the simulation of it succeeds with certainty on the bits. -/
theorem content_cor2_quantum (x : Fin 2 × Fin 1 → Fin 2) [DecidableEq (WithBot ℝ)] :
    (readTwo fun b => radius ballPoint (univ.image fun q : Fin 2 × Fin 1 => ballCode q (b q.1))).outProb
      x (radius ballPoint (univ.image fun q => ballCode q (x q))) = 1 := by
  have e : (fun q : Fin 2 × Fin 1 => ballCode q (x q))
      = fun q : Fin 2 × Fin 1 => ballCode q (x (q.1, 0)) := by
    funext q
    rw [show (q.1, (0 : Fin 1)) = q from Prod.ext rfl (Subsingleton.elim _ _)]
  rw [e]
  exact readTwo_outProb (fun b => radius ballPoint
    (univ.image fun q : Fin 2 × Fin 1 => ballCode q (b q.1))) x

/-- **The hypothesis of the quantum lower bound of Corollary 3 holds** for a two-query algorithm,
with `d = 2`, `m = 1`. -/
theorem content_cor3_quantum (x : Fin 2 × Fin 1 → Fin 2)
    [DecidableEq (WithTop (Lex (Fin 2 → ℝ)))] :
    (readTwo fun b => lpValue lpA lpB 1
        (univ.image fun q : Fin 2 × Fin 1 => ballCode q (b q.1))).outProb
      x (lpValue lpA lpB 1 (univ.image fun q => ballCode q (x q))) = 1 := by
  have e : (fun q : Fin 2 × Fin 1 => ballCode q (x q))
      = fun q : Fin 2 × Fin 1 => ballCode q (x (q.1, 0)) := by
    funext q
    rw [show (q.1, (0 : Fin 1)) = q from Prod.ext rfl (Subsingleton.elim _ _)]
  rw [e]
  exact readTwo_outProb (fun b => lpValue lpA lpB 1
    (univ.image fun q : Fin 2 × Fin 1 => ballCode q (b q.1))) x

/-- **The hypotheses of the randomized lower bounds hold** for the program that reads every
position. -/
theorem content_randomized {K d m : ℕ} {V : Type} [Nonempty V] (f : (Fin d × Fin m → Fin K) → V) :
    ∃ p : Prog (Fin d × Fin m) (fun _ => Fin K) V,
      Prog.CostLE (fun _ => 1) p (d * m) ∧
      ∀ z, (Prog.eval (fun q => PMF.pure (z q)) (fun _ => 1) p).map Prod.fst = PMF.pure (f z) := by
  have key : ∀ (l : List (Fin d × Fin m)) (g : (Fin d × Fin m → Fin K) → V),
      (∀ z z' : Fin d × Fin m → Fin K, (∀ q ∈ l, z q = z' q) → g z = g z') →
      ∃ p : Prog (Fin d × Fin m) (fun _ => Fin K) V, Prog.CostLE (fun _ => 1) p l.length ∧
        ∀ z, (Prog.eval (fun q => PMF.pure (z q)) (fun _ => 1) p).map Prod.fst = PMF.pure (g z) := by
    intro l
    induction l with
    | nil =>
      intro g hg
      rcases isEmpty_or_nonempty (Fin d × Fin m → Fin K) with h | ⟨⟨z0⟩⟩
      · obtain ⟨v⟩ := ‹Nonempty V›
        exact ⟨.pure v, .pure _ _, fun z => (h.false z).elim⟩
      · refine ⟨.pure (g z0), .pure _ _, fun z => ?_⟩
        rw [Prog.eval, PMF.pure_map, hg z0 z (by simp)]
    | cons q l ih =>
      intro g hg
      have h := fun c => ih (fun z => g (Function.update z q c)) fun z z' hz => by
        refine hg _ _ fun a ha => ?_
        by_cases e : a = q
        · subst e; simp
        · simp only [Function.update_of_ne e]
          exact hz a ((List.mem_cons.1 ha).resolve_left e)
      choose p hp1 hp2 using h
      refine ⟨.query q p, .query _ _ _ (by simp) (fun c => by simpa using hp1 c), fun z => ?_⟩
      rw [Prog.eval, PMF.pure_bind, PMF.map_comp]
      have := hp2 (z q) z
      rw [Function.update_eq_self] at this
      exact this
  have := key (univ : Finset (Fin d × Fin m)).toList f fun z z' h => by
    exact congrArg f (funext fun q => h q (mem_toList.2 (mem_univ q)))
  simpa using this

end LPType
