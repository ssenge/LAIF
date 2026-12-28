import CutQuery.SimpleMod4

/-!
# The hybrid inequality for phase-query algorithms

For two inputs `A`, `A'` the final states of a `T`-query algorithm differ, in Euclidean norm, by at most the sum
over the queries of the norm of `(phase_A - phase_A') ψ_t`, where `ψ_t` is the state before query `t` on `A`.
-/

open Finset

namespace CutQuery

section Norm

variable {S : Type*} [Fintype S]

/-- The Euclidean norm of a vector indexed by a finite set. -/
noncomputable def nrm (v : S → ℂ) : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℂ S)‖

theorem nrm_nonneg (v : S → ℂ) : 0 ≤ nrm v := norm_nonneg _

theorem nrm_sq (v : S → ℂ) : nrm v ^ 2 = ∑ s, Complex.normSq (v s) := by
  unfold nrm
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun s _ => by positivity)]
  refine sum_congr rfl fun s _ => ?_
  simp [Complex.sq_norm]

theorem nrm_add_le (v w : S → ℂ) : nrm (fun s => v s + w s) ≤ nrm v + nrm w := by
  unfold nrm
  exact norm_add_le (WithLp.toLp 2 v : EuclideanSpace ℂ S) (WithLp.toLp 2 w)

theorem nrm_zero : nrm (fun _ : S => (0 : ℂ)) = 0 := by
  unfold nrm
  have : (WithLp.toLp 2 (fun _ : S => (0 : ℂ)) : EuclideanSpace ℂ S) = 0 := rfl
  rw [this, norm_zero]

theorem nrm_mono {v w : S → ℂ} (h : ∀ s, ‖w s‖ ≤ ‖v s‖) : nrm w ≤ nrm v := by
  unfold nrm
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (sum_le_sum fun s _ => ?_)
  exact pow_le_pow_left₀ (norm_nonneg _) (h s) 2

theorem nrm_eq_of_norm_eq {v w : S → ℂ} (h : ∀ s, ‖w s‖ = ‖v s‖) : nrm w = nrm v :=
  le_antisymm (nrm_mono fun s => (h s).le) (nrm_mono fun s => (h s).ge)

variable [DecidableEq S]

theorem nrm_mulVec (U : Matrix.unitaryGroup S ℂ) (v : S → ℂ) :
    nrm ((U : Matrix S S ℂ).mulVec v) = nrm v := by
  have h := sum_normSq_mulVec U v
  have h1 := nrm_sq ((U : Matrix S S ℂ).mulVec v)
  have h2 := nrm_sq v
  have : nrm ((U : Matrix S S ℂ).mulVec v) ^ 2 = nrm v ^ 2 := by rw [h1, h2, h]
  exact (pow_left_inj₀ (nrm_nonneg _) (nrm_nonneg _) two_ne_zero).mp this

end Norm

section Hybrid

variable {n T : ℕ} {S : Type*} [Fintype S] [DecidableEq S]

/-- The size of the change caused by one query when the input changes from `A` to `A'`, at step `i`. -/
noncomputable def QAlg.gap (q : QAlg n T S) (N : ℕ) (A A' : Weights n) (i : ℕ) : ℝ :=
  if h : i ≤ T then nrm (fun s => (q.phase N A s - q.phase N A' s) * q.state N A i h s) else 0

theorem QAlg.norm_phase (q : QAlg n T S) (N : ℕ) [NeZero N] (A : Weights n) (s : S) : ‖q.phase N A s‖ = 1 := by
  rw [q.phase_eq_char]
  exact norm_char _

/-- The hybrid inequality. -/
theorem QAlg.state_diff_le (q : QAlg n T S) (N : ℕ) [NeZero N] (A A' : Weights n) :
    ∀ (t : ℕ) (ht : t ≤ T),
      nrm (fun s => q.state N A t ht s - q.state N A' t ht s) ≤ ∑ i ∈ range t, q.gap N A A' i := by
  intro t
  induction t with
  | zero =>
    intro ht
    have : (fun s => q.state N A 0 ht s - q.state N A' 0 ht s) = fun _ => 0 := by
      funext s
      simp [QAlg.state]
    rw [this, nrm_zero]
    simp
  | succ t ih =>
    intro ht
    have ht' : t ≤ T := Nat.le_of_succ_le ht
    have hs : ∀ (B : Weights n), q.state N B (t + 1) ht
        = (q.U ⟨t + 1, Nat.succ_lt_succ ht⟩ : Matrix S S ℂ).mulVec
          fun s => q.phase N B s * q.state N B t ht' s := fun B => rfl
    have hdiff : (fun s => q.state N A (t + 1) ht s - q.state N A' (t + 1) ht s)
        = (q.U ⟨t + 1, Nat.succ_lt_succ ht⟩ : Matrix S S ℂ).mulVec fun s =>
          (q.phase N A s - q.phase N A' s) * q.state N A t ht' s
            + q.phase N A' s * (q.state N A t ht' s - q.state N A' t ht' s) := by
      have hf : (fun s => (q.phase N A s - q.phase N A' s) * q.state N A t ht' s
            + q.phase N A' s * (q.state N A t ht' s - q.state N A' t ht' s))
          = (fun s => q.phase N A s * q.state N A t ht' s) - fun s => q.phase N A' s * q.state N A' t ht' s := by
        funext s
        simp only [Pi.sub_apply]
        ring
      rw [hf, Matrix.mulVec_sub, ← hs, ← hs]
      rfl
    rw [hdiff, nrm_mulVec, sum_range_succ]
    refine (nrm_add_le _ _).trans ?_
    have h2 : nrm (fun s => q.phase N A' s * (q.state N A t ht' s - q.state N A' t ht' s))
        = nrm (fun s => q.state N A t ht' s - q.state N A' t ht' s) := by
      refine nrm_eq_of_norm_eq fun s => ?_
      rw [norm_mul, q.norm_phase, one_mul]
    rw [h2]
    have h3 := ih ht'
    have h4 : nrm (fun s => (q.phase N A s - q.phase N A' s) * q.state N A t ht' s) = q.gap N A A' t := by
      simp [QAlg.gap, ht']
    rw [h4]
    linarith

end Hybrid

end CutQuery
