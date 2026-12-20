import Mathlib
import U09W1_Discrete
import U09M1_Main
/-! # The nested search program with operation counts

For every model of the four rules, a valid strategy `L` gives a well-formed program `sieveProg M (memM M L) L`,
whose cost exponent in `M` equals the exponent `Prog.cost M0`. Hence an achievable exponent `t` of the sieve
predicate is the exponent of the discrete operation count, up to `2^(eps d)`. -/
namespace U09W1

open TupE TupC2 Filter

section
variable {M : Model}

/-- On well-formed programs the cost exponent of a model satisfying the search rule is `Prog.cost M0`. -/
lemma cost_eq_M0 (hG : GroverRule M) : ∀ P : TupE.Prog, P.WF → TupE.Prog.cost M P = TupE.Prog.cost M0 P
  | .pre c, _ => rfl
  | .grover n s q, h => by
      have ih := cost_eq_M0 hG q h.2.2
      have hq := costExp_nonneg q h.2.2
      simp only [TupE.Prog.cost, cost_M0_grover]
      rw [ih, hG _ _ _ h.1 h.2.1 hq]; rfl
  | .seq a b, h => by
      simp only [TupE.Prog.cost, cost_M0_seq]
      rw [cost_eq_M0 hG a h.1, cost_eq_M0 hG b h.2]
  | .rep l q, h => by
      simp only [TupE.Prog.cost, cost_M0_rep]
      rw [cost_eq_M0 hG q h.2]

lemma wf_complete (hC : CapVolume M) (hW : WedgeVolume M) (hR : RandomLike M) (m : ℝ) :
    ∀ r : List (ℝ × ℝ), (∀ x ∈ r, Rng x) → (∀ x ∈ r, 0 ≤ m + p x.2) → (complete M m r).WF := by
  intro r
  induction r with
  | nil => intro _ _; exact le_rfl
  | cons x t ih =>
    intro h hB
    have hx : Rng x := h x (by simp)
    have hbx : 0 ≤ m + p x.2 := hB x (by simp)
    have hbk : bucketN M m x.2 = m + p x.2 := bucket_eq hC hR m hx
    have hb : (TupE.Prog.grover (bucketN M m x.2) 0 (.pre 0)).WF :=
      ⟨le_rfl, by rw [hbk]; exact hbx, le_rfl⟩
    cases t with
    | nil => exact hb
    | cons y r =>
      have := ih (fun z hz => h z (by simp [hz])) (fun z hz => hB z (by simp [hz]))
      exact ⟨le_rfl, le_max_left _ _, hb, this⟩

/-- A valid strategy gives a well-formed program. -/
lemma wf_sieve (hH : ModelHyp M) {L : List (ℝ × ℝ)} (hv : Valid L) : (sieveProg M (memM M L) L).WF := by
  obtain ⟨hG, hC, hW, hR⟩ := hH
  rcases L with _ | ⟨x, r⟩
  · exact absurd hv.1 (by simp)
  have hrng : ∀ y ∈ x :: r, Rng y := hv.2.1
  have hx : Rng x := hrng x (by simp)
  have hr : ∀ y ∈ r, Rng y := fun y hy => hrng y (by simp [hy])
  have hmem : memM M (x :: r) = memOf (x :: r) := memM_eq hC hrng
  have hrep : reps M (x :: r) = ell (x :: r) := reps_eq hC hW hrng
  have hsol := sol_eq hC hW hR hrng
  have hB : ∀ y ∈ x :: r, 0 ≤ memOf (x :: r) + p y.2 := hv.2.2.1
  have hcomp := wf_complete hC hW hR (memOf (x :: r)) r hr (fun y hy => hB y (by simp [hy]))
  have hb1 : 0 ≤ memOf (x :: r) + p x.2 := hB x (by simp)
  have hp1 : p x.2 ≤ 0 := p_nonpos hx.2.2.1 hx.2.2.2.1
  have hm0 : 0 ≤ memOf (x :: r) := by linarith
  have hw1 : 0 ≤ memOf (x :: r) + Wf x.1 x.2 x.2 := hv.2.2.2.1.1
  have hell : 0 ≤ ell (x :: r) := ell_nonneg hrng
  have hS0 : 0 ≤ max 0 (memOf (x :: r) - ell (x :: r)) := le_max_left _ _
  have hS1 : max 0 (memOf (x :: r) - ell (x :: r)) ≤ memOf (x :: r) + (memOf (x :: r) + p x.2) :=
    max_le (by linarith) (by linarith)
  have hS2 : max 0 (memOf (x :: r) - ell (x :: r)) ≤ memOf (x :: r) + (memOf (x :: r) + Wf x.1 x.2 x.2) :=
    max_le (by linarith) (by linarith)
  unfold sieveProg
  rw [hmem]
  simp only [hrep, hsol, bucket_eq hC hR _ hx, right_eq hW hR _ hx]
  exact ⟨hell, hm0, ⟨hS0, hS1, le_rfl⟩, ⟨hS0, hS2, hcomp⟩⟩

/-- (3) The nested search program with real operation counts runs in `2^((t + eps) d)`. -/
theorem sieve_discrete {g : ℕ → ℝ → ℝ → ℝ → ℝ} (hH : ModelHyp M) (hg : GroverD g) (hp : GroverPos g)
    (k : ℕ) (m t : ℝ) (hA : Ach M k m t) (eps : ℝ) (heps : 0 < eps) :
    ∃ L : List (ℝ × ℝ), memOf L ≤ m ∧ ∃ D0 : ℕ, ∀ d ≥ D0,
      (sieveProg M (memM M L) L).costD g d ≤ (2 : ℝ) ^ ((t + eps) * (d : ℝ)) := by
  obtain ⟨L, _, hv, hm, ht⟩ := hA
  have hwf := wf_sieve hH hv
  obtain ⟨D0, hD⟩ := costD_le_exp hg hp _ hwf eps heps
  refine ⟨L, hm, D0, fun d hd => le_trans (hD d hd) (two_rpow_mono ?_)⟩
  have e : TupE.Prog.cost M0 (sieveProg M (memM M L) L) = costM M L := by
    unfold costM; rw [cost_eq_M0 hH.1 _ hwf]
  rw [e]
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

end

/-! ## Non-vacuity -/

/-- The standard model at memory exponent `0.17`: the program of a valid strategy runs in
`2^((tPlus 0.17 + eps) d)` operations, for the search family `sqrt (N S) c`. -/
theorem sieve_discrete_instance (eps : ℝ) (heps : 0 < eps) :
    ∃ L : List (ℝ × ℝ), memOf L ≤ 0.17 ∧ ∃ D0 : ℕ, ∀ d ≥ D0,
      (sieveProg stdModel (memM stdModel L) L).costD gSqrt d ≤
        (2 : ℝ) ^ ((U09T2.tPlus 0.17 + eps) * (d : ℝ)) :=
  sieve_discrete stdModel_hyp gSqrt_D gSqrt_pos _ _ _ (U09M1.theorem1_2_std_instance.2.1) eps heps

end U09W1
