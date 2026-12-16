import Mathlib
import UnitriHSPMain
import Targets.QModel
import Units.T07_PrepC

/-!
# One rotation stage

The amplitude vector after the first `k` stages and the effect of stage `k`.
-/

namespace Targets
open scoped Classical

theorem arith_cos (N0 N1 m : ℝ) (h0 : 0 ≤ N0) (h1 : 0 ≤ N1) (hm : 0 < m) :
    Real.cos (-Real.arcsin (Real.sqrt (N1 / (N0 + N1)))) * Real.sqrt ((N0 + N1) / m) =
      Real.sqrt (N0 / m) := by
  rcases eq_or_lt_of_le (add_nonneg h0 h1) with hN | hN
  · have e0 : N0 = 0 := by linarith
    have e1 : N1 = 0 := by linarith
    subst e0; subst e1; simp
  · have hq : 0 ≤ N1 / (N0 + N1) := div_nonneg h1 hN.le
    rw [Real.cos_neg, Real.cos_arcsin, Real.sq_sqrt hq]
    have : 0 ≤ 1 - N1 / (N0 + N1) := by
      have : N1 / (N0 + N1) ≤ 1 := by rw [div_le_one hN]; linarith
      linarith
    rw [← Real.sqrt_mul this]
    congr 1
    field_simp
    ring

theorem arith_sin (N0 N1 m : ℝ) (h0 : 0 ≤ N0) (h1 : 0 ≤ N1) (hm : 0 < m) :
    -Real.sin (-Real.arcsin (Real.sqrt (N1 / (N0 + N1)))) * Real.sqrt ((N0 + N1) / m) =
      Real.sqrt (N1 / m) := by
  rcases eq_or_lt_of_le (add_nonneg h0 h1) with hN | hN
  · have e0 : N0 = 0 := by linarith
    have e1 : N1 = 0 := by linarith
    subst e0; subst e1; simp
  · have hq : 0 ≤ N1 / (N0 + N1) := div_nonneg h1 hN.le
    have hle : N1 / (N0 + N1) ≤ 1 := by rw [div_le_one hN]; linarith
    have hs1 : Real.sqrt (N1 / (N0 + N1)) ≤ 1 := Real.sqrt_le_one.mpr hle
    have hs0 : 0 ≤ Real.sqrt (N1 / (N0 + N1)) := Real.sqrt_nonneg _
    rw [Real.sin_neg, Real.sin_arcsin (by linarith) hs1, neg_neg,
      ← Real.sqrt_mul hq]
    congr 1
    field_simp

variable (w : ℕ)

/-- The data qubits of a basis state as a bit string. -/
def data (b : Bits (2 * w + 1)) : Bits w := fun j => b (dq w j.val)

/-- Amplitudes after the first `k` stages. -/
noncomputable def psi (S : Finset (Bits w)) (k : ℕ) : Bits (2 * w + 1) → ℂ := fun b =>
  if Zc w b ∧ (∀ j, k ≤ j → j < w → b (dq w j) = false) then
    ((Real.sqrt ((Ncnt S k (data w b) : ℝ) / (S.card : ℝ)) : ℝ) : ℂ) else 0

theorem psi_step (S : Finset (Bits w)) (hS : 0 < S.card) {k : ℕ} (hk : k < w)
    (b : Bits (2 * w + 1)) :
    (if Zc w b then rot (dq w k) (thf S k (data w b)) (psi w S k) b else psi w S k b) =
      psi w S (k + 1) b := by
  by_cases hz : Zc w b
  swap
  · rw [if_neg hz]
    simp [psi, hz]
  rw [if_pos hz]
  have hm : (0 : ℝ) < S.card := by exact_mod_cast hS
  have hZ0 : Zc w (Function.update b (dq w k) false) := (Zc_update w hk b false).mpr hz
  have hd : ∀ c, ∀ j : Fin w, j.val < k →
      data w (Function.update b (dq w k) c) j = data w b j := by
    intro c j hj
    simp only [data]
    rw [Function.update_of_ne (dq_ne w (by omega) (by omega) (by omega))]
  have hN : ∀ c, Ncnt S k (data w (Function.update b (dq w k) c)) = Ncnt S k (data w b) :=
    fun c => Ncnt_congr S k (hd c)
  have p1 : psi w S k (Function.update b (dq w k) true) = 0 := by
    unfold psi
    rw [if_neg]
    rintro ⟨_, h⟩
    have := h k le_rfl hk
    simp at this
  have hc : (∀ j, k ≤ j → j < w → Function.update b (dq w k) false (dq w j) = false) ↔
      (∀ j, k + 1 ≤ j → j < w → b (dq w j) = false) := by
    constructor
    · intro h j hj hjw
      have := h j (by omega) hjw
      rwa [Function.update_of_ne (dq_ne w (by omega) (by omega) (by omega))] at this
    · intro h j hj hjw
      by_cases hjk : j = k
      · subst hjk; simp
      · rw [Function.update_of_ne (dq_ne w (by omega) (by omega) hjk)]
        exact h j (by omega) hjw
  have hsplit := Ncnt_split S hk (data w b)
  have hsplitR : ((Ncnt S (k + 1) (setb (data w b) k false) : ℕ) : ℝ) +
      ((Ncnt S (k + 1) (setb (data w b) k true) : ℕ) : ℝ) = (Ncnt S k (data w b) : ℝ) := by
    exact_mod_cast hsplit
  by_cases H : ∀ j, k + 1 ≤ j → j < w → b (dq w j) = false
  · have e1 : psi w S (k + 1) b =
        ((Real.sqrt ((Ncnt S (k + 1) (data w b) : ℝ) / (S.card : ℝ)) : ℝ) : ℂ) := by
      unfold psi; rw [if_pos ⟨hz, H⟩]
    have e0 : psi w S k (Function.update b (dq w k) false) =
        ((Real.sqrt ((Ncnt S k (data w b) : ℝ) / (S.card : ℝ)) : ℝ) : ℂ) := by
      unfold psi; rw [if_pos ⟨hZ0, hc.mpr H⟩, hN false]
    rw [e1]
    unfold rot thf
    rw [p1, e0]
    have hN0 : (0 : ℝ) ≤ (Ncnt S (k + 1) (setb (data w b) k false) : ℝ) := Nat.cast_nonneg _
    have hN1 : (0 : ℝ) ≤ (Ncnt S (k + 1) (setb (data w b) k true) : ℝ) := Nat.cast_nonneg _
    rw [← hsplitR]
    cases hbt : b (dq w k)
    · have hx : setb (data w b) k false = data w b := setb_self hk hbt
      have hb0 : Function.update b (dq w k) false = b := by
        funext q; by_cases h : q = dq w k
        · subst h; simp [hbt]
        · simp [Function.update_apply, h]
      rw [hx] at hsplitR ⊢
      simp only [Bool.false_eq_true, ite_false]
      have := arith_cos _ _ _ hN0 hN1 hm
      rw [hx] at this
      simp only [mul_zero, add_zero]
      exact_mod_cast this
    · have hx : setb (data w b) k true = data w b := setb_self hk hbt
      simp only [ite_true]
      have := arith_sin _ _ _ hN0 hN1 hm
      rw [hx] at this ⊢
      simp only [mul_zero, add_zero]
      exact_mod_cast this
  · have e1 : psi w S (k + 1) b = 0 := by
      unfold psi; rw [if_neg]; rintro ⟨_, h⟩; exact H h
    have e0 : psi w S k (Function.update b (dq w k) false) = 0 := by
      unfold psi; rw [if_neg]; rintro ⟨_, h⟩; exact H (hc.mp h)
    rw [e1]
    unfold rot
    rw [p1, e0]
    split_ifs <;> simp

end Targets
