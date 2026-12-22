import NeuralSynchronizer.LowerBound

/-!
# Networks that meet the hypotheses of the lower bounds

* `chain_silent`, `chain_fires`: in the chain of `n` gates the last gate is silent before round `n` and fires, for all latencies `≥ 1`.
* `chain_attains`: so the chain is a timer with parameter `n`, and the bound of `timer_lower_bound` is attained.
* `not_example`: one gate with threshold `0` and weight `-1` from the input computes NOT when all latencies are `1`, so the
  hypotheses of `not_lower_bound` can be met.
-/

noncomputable section

namespace NeuralSynchronizer

open Finset Classical

/-- Weights of the chain `0 → 1 → ... → n`. -/
def chainW (n : ℕ) (u v : Fin (n + 1)) : ℝ := if v.val = u.val + 1 then 1 else 0

theorem chain_silent (n : ℕ) (l : Fin (n + 1) → Fin (n + 1) → ℕ) :
    ∀ τ v, Fires (chainW n) (fun _ => 1) {0} l τ v → v.val ≤ τ := by
  intro τ
  induction τ using Nat.strong_induction_on with
  | _ τ ih =>
    intro v hv
    cases τ with
    | zero =>
      rw [fires_zero, mem_singleton] at hv
      simp [hv]
    | succ τ =>
      rw [fires_succ] at hv
      by_contra hcon
      have h0 : pot (chainW n) (fun _ => 1) {0} l τ v = 0 := by
        rw [pot]
        apply Finset.sum_eq_zero
        intro u _
        split_ifs with h
        · have h1 := ih _ (by omega) u h.2.2
          have h2 : ¬ v.val = u.val + 1 := by omega
          simp [chainW, h2]
        · rfl
      rw [h0] at hv
      norm_num at hv

theorem chain_step (n : ℕ) (l : Fin (n + 1) → Fin (n + 1) → ℕ) (hl : ∀ u v, 1 ≤ l u v) {k σ : ℕ} (hk : k + 1 < n + 1)
    (hσ : Fires (chainW n) (fun _ => 1) {0} l σ ⟨k, by omega⟩) :
    ∃ τ, τ = σ + l ⟨k, by omega⟩ ⟨k + 1, hk⟩ ∧ Fires (chainW n) (fun _ => 1) {0} l τ ⟨k + 1, hk⟩ := by
  set u : Fin (n + 1) := ⟨k, by omega⟩ with hu
  set v : Fin (n + 1) := ⟨k + 1, hk⟩ with hv
  have huv : u ≠ v := fun h => by simp [hu, hv] at h
  have hlat : lat l u v = l u v := by simp [lat, huv]
  have h1 := hl u v
  refine ⟨σ + l u v - 1 + 1, by omega, ?_⟩
  rw [fires_succ, pot]
  have hterm : (if 1 ≤ lat l u v ∧ lat l u v ≤ σ + l u v - 1 + 1 ∧
      Fires (chainW n) (fun _ => 1) {0} l (σ + l u v - 1 + 1 - lat l u v) u then chainW n u v else 0) = 1 := by
    rw [hlat, show σ + l u v - 1 + 1 - l u v = σ by omega, if_pos ⟨h1, by omega, hσ⟩]
    simp [chainW, hu, hv]
  have hnn : ∀ x ∈ (univ : Finset (Fin (n + 1))), 0 ≤ (if 1 ≤ lat l x v ∧ lat l x v ≤ σ + l u v - 1 + 1 ∧
      Fires (chainW n) (fun _ => 1) {0} l (σ + l u v - 1 + 1 - lat l x v) x then chainW n x v else 0) := by
    intro x _
    unfold chainW
    split_ifs <;> norm_num
  have h2 := Finset.single_le_sum hnn (mem_univ u)
  rw [hterm] at h2
  exact h2

theorem chain_fires (n : ℕ) (l : Fin (n + 1) → Fin (n + 1) → ℕ) (hl : ∀ u v, 1 ≤ l u v) :
    ∀ k (hk : k < n + 1), ∃ τ, Fires (chainW n) (fun _ => 1) {0} l τ ⟨k, hk⟩ := by
  intro k
  induction k with
  | zero => intro hk; exact ⟨0, by rw [fires_zero, mem_singleton]; rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨σ, hσ⟩ := ih (by omega)
    obtain ⟨τ, _, hτ⟩ := chain_step n l hl hk hσ
    exact ⟨τ, hτ⟩

theorem chain_fires_le (n : ℕ) (l : Fin (n + 1) → Fin (n + 1) → ℕ) (hl : ∀ u v, 1 ≤ l u v) {L : ℕ} (hL : ∀ u v, l u v ≤ L) :
    ∀ k (hk : k < n + 1), ∃ τ ≤ L * k, Fires (chainW n) (fun _ => 1) {0} l τ ⟨k, hk⟩ := by
  intro k
  induction k with
  | zero => intro hk; exact ⟨0, Nat.zero_le _, by rw [fires_zero, mem_singleton]; rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨σ, hσL, hσ⟩ := ih (by omega)
    obtain ⟨τ, h1, hτ⟩ := chain_step n l hl hk hσ
    have h2 := hL ⟨k, by omega⟩ ⟨k + 1, hk⟩
    exact ⟨τ, by rw [Nat.mul_succ]; omega, hτ⟩

/-- The chain of `n` gates is a timer with parameter `n`. -/
theorem chain_attains (n : ℕ) (l : Fin (n + 1) → Fin (n + 1) → ℕ) (hl : ∀ u v, 1 ≤ l u v) :
    (∃ τ, Fires (chainW n) (fun _ => 1) {0} l τ (Fin.last n)) ∧
      ∀ τ < n, ¬ Fires (chainW n) (fun _ => 1) {0} l τ (Fin.last n) := by
  refine ⟨chain_fires n l hl n (Nat.lt_succ_self n), fun τ hτ h => ?_⟩
  have := chain_silent n l τ _ h
  simp at this
  omega

theorem not_example (l : Unit → Unit → ℕ) :
    (∃ τ, 1 ≤ τ ∧ FiresIn (fun _ _ : Unit => (0 : ℝ)) (fun _ => 0) ∅ l (fun _ => -1) (fun _ => 1) false τ ()) ∧
      ∀ τ, 1 ≤ τ → ¬ FiresIn (fun _ _ : Unit => (0 : ℝ)) (fun _ => 0) ∅ l (fun _ => -1) (fun _ => 1) true τ () := by
  constructor
  · refine ⟨1, le_rfl, ?_⟩
    rw [FiresIn]
    simp
  · intro τ hτ
    obtain ⟨σ, rfl⟩ : ∃ σ, τ = σ + 1 := ⟨τ - 1, by omega⟩
    rw [FiresIn]
    simp

end NeuralSynchronizer
