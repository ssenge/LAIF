import U05CM_Main

/-!
Lean: cost model with named primitive costs.

The primitive costs are the extraction attempt, its check, polynomial arithmetic,
squarefree and equal-degree factorization, order finding, and splitting with
power sequences. Each independent extraction trial passes exactly on success.
The trial charge includes the check on both accepted and rejected outputs.
-/

namespace U05Z
open U05CM U05C2

/-- The probability of reaching trial k + 1 is (1 - p)^k. The stopping
probabilities sum to one, and summing the charges of the reached trials
gives the same expectation as charging all trials at the stopping time. -/
theorem geometric_expected {s p T : ℝ} (hs : 0 < s) (hsp : s ≤ p) (hp : p ≤ 1)
    (hT : 0 ≤ T) :
    HasSum (fun k : ℕ => (1 - p) ^ k * p) 1 ∧
    HasSum (fun k : ℕ => (1 - p) ^ k * T) (repeatCost p T) ∧
    repeatCost p T = T / p ∧ repeatCost p T ≤ T / s := by
  have hp0 := hs.trans_le hsp
  have h := hasSum_geometric_of_lt_one (sub_nonneg.mpr hp) (sub_lt_self 1 hp0)
  rw [sub_sub_cancel] at h
  have he := repeatCost_eq hp0 hp T
  refine ⟨?_, ?_, he, he.le.trans (repeatCost_le hs hsp hT)⟩
  · simpa only [inv_mul_cancel₀ hp0.ne'] using h.mul_right p
  · rw [he, div_eq_mul_inv, mul_comm T]
    exact h.mul_right T

/-- Theorem 1, checked extraction as in [2, Theorem 4.8] and [3].
The two cost bounds of the small-degree interface apply to one trial.
Its probability of passing is at least the fixed constant s. -/
def CheckedTrials (γ s : ℝ) (A : Small) : Prop :=
  s ≤ A.p ∧ A.p ≤ 1 ∧ SmallDegreeBound γ { A with p := 1 }

/-- The whole sequence of trials charged as one successful extraction. -/
noncomputable def paid (A : Small) : Small where
  p := 1
  attempt := checked A
  check := fun _ _ _ => 0

theorem paid_bound {γ s : ℝ} {A : Small} (hs : 0 < s) (ha : CheckedTrials γ s A) :
    SmallDegreeBound γ (paid A) := by
  obtain ⟨hsp, hp, _, _, U, hU, hu⟩ := ha
  refine ⟨by norm_num [paid], le_rfl, _, Bnd.const_mul (2 / s) (by positivity) hU, ?_⟩
  intro n m t L ht htm hmn hL
  obtain ⟨ha', hv⟩ := hu n m t L ht htm hmn hL
  change 0 ≤ A.attempt m t L ∧ A.attempt m t L ≤ m * (t : ℝ) ^ γ * U n L at ha'
  change 0 ≤ A.check m t L ∧ A.check m t L ≤ m * (t : ℝ) ^ γ * U n L at hv
  have h0 := add_nonneg ha'.1 hv.1
  have h := (geometric_expected hs hsp hp h0).2.2
  have hnon : 0 ≤ checked A m t L := by
    unfold checked
    rw [h.1]
    exact div_nonneg h0 (hs.trans_le hsp).le
  have hup : checked A m t L ≤ m * (t : ℝ) ^ γ * (2 / s * U n L) := by
    calc
      _ ≤ (A.attempt m t L + A.check m t L) / s := h.2
      _ ≤ (m * (t : ℝ) ^ γ * U n L + m * (t : ℝ) ^ γ * U n L) / s :=
        div_le_div_of_nonneg_right (add_le_add ha'.2 hv.2) hs.le
      _ = _ := by ring
  exact ⟨⟨hnon, hup⟩, le_rfl, hnon.trans hup⟩

theorem checked_paid (A : Small) (m t : ℕ) (L : ℝ) :
    checked (paid A) m t L = checked A m t L := by
  change repeatCost 1 (checked A m t L + 0) = _
  rw [repeatCost_eq zero_lt_one le_rfl, add_zero, div_one]

theorem slow_paid (P : Prims) (A : Small) {n t M : ℕ} (R : Trace n t M) (L : ℝ) :
    slowCost P (paid A) R L = slowCost P A R L := by
  have he : piece (paid A) P t L = piece A P t L := by
    funext m
    unfold piece
    rw [checked_paid]
  unfold slowCost
  rw [he]

/-- Every admissible trial has the geometric stopping law and the
expected charge is bounded using the common success lower bound. -/
def TrialBound (s : ℝ) (A : Small) : Prop :=
  ∀ (m t : ℕ) (L : ℝ), 1 ≤ t → t ≤ m → 2 ≤ L →
    let T := A.attempt m t L + A.check m t L
    HasSum (fun k : ℕ => (1 - A.p) ^ k * A.p) 1 ∧
    HasSum (fun k : ℕ => (1 - A.p) ^ k * T) (checked A m t L) ∧
    checked A m t L = T / A.p ∧ checked A m t L ≤ T / s

/-- Theorem 1(d). Independent checked repetitions preserve the exponent
1 + γ/(1+γ) for the full reduction, for every fixed positive s. -/
theorem theorem1d {γ s : ℝ} (hγ : 0 ≤ γ) (_hhalf : γ ≤ 1 / 2)
    (P : Prims) (hc : ReductionCosts P) (A : Small)
    (hs : 0 < s) (ha : CheckedTrials γ s A) :
    TrialBound s A ∧ TimeBounds γ P A := by
  constructor
  · intro m t L ht htm hL
    obtain ⟨_, _, h⟩ := ha.2.2.2.2
    have hcost := h m m t L ht htm le_rfl hL
    exact geometric_expected hs ha.1 ha.2.1 (add_nonneg hcost.1.1 hcost.2.1)
  · simpa only [TimeBounds, expected, slow_paid] using
      time_bounds hc hγ (paid_bound hs ha)

end U05Z
