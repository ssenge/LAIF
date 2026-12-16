import Mathlib

/-!
Binary search for the optimum with a one-sided randomized threshold test.

`p W` is the probability that one call of the test at threshold `W` answers yes.  The search keeps an
interval `(lo, hi]`, calls the test at the midpoint and moves `hi` on yes, `lo` on no.  The expected
value of a payoff `φ` of the final `hi` is given by the recursion `searchE`; independence of the
calls is built into this recursion.  If the test never answers yes below the optimum and answers yes
with probability at least `1 - δ` at or above it, the output is never below the optimum, and equals
the optimum with probability at least `1 - f δ` after `f` rounds.
-/

namespace U01C2

/-- Expected payoff of the final upper end after at most `f` rounds. -/
noncomputable def searchE (p : ℤ → ℝ) (φ : ℤ → ℝ) : ℕ → ℤ → ℤ → ℝ
  | 0, _, hi => φ hi
  | f + 1, lo, hi =>
      if hi - lo ≤ 1 then φ hi
      else p ((lo + hi) / 2) * searchE p φ f lo ((lo + hi) / 2) +
        (1 - p ((lo + hi) / 2)) * searchE p φ f ((lo + hi) / 2) hi

section

variable {p : ℤ → ℝ} {OPT : ℤ} {δ : ℝ}

/-- Hypotheses on the threshold test. -/
structure OneSided (p : ℤ → ℝ) (OPT : ℤ) (δ : ℝ) : Prop where
  range : ∀ W, 0 ≤ p W ∧ p W ≤ 1
  sound : ∀ W, W < OPT → p W = 0
  complete : ∀ W, OPT ≤ W → 1 - δ ≤ p W

theorem searchE_nonneg (h : OneSided p OPT δ) {φ : ℤ → ℝ} (hφ : ∀ x, 0 ≤ φ x) :
    ∀ f lo hi, 0 ≤ searchE p φ f lo hi := by
  intro f
  induction f with
  | zero => intro lo hi; exact hφ hi
  | succ f ih =>
    intro lo hi
    unfold searchE
    split_ifs
    · exact hφ hi
    · have h1 := (h.range ((lo + hi) / 2)).1
      have h2 := (h.range ((lo + hi) / 2)).2
      exact add_nonneg (mul_nonneg h1 (ih _ _)) (mul_nonneg (by linarith) (ih _ _))

/-- The output is never below the optimum. -/
theorem searchE_ge (h : OneSided p OPT δ) :
    ∀ f lo hi, OPT ≤ hi →
      searchE p (fun x => if OPT ≤ x then 1 else 0) f lo hi = 1 := by
  intro f
  induction f with
  | zero => intro lo hi hh; simp [searchE, hh]
  | succ f ih =>
    intro lo hi hh
    unfold searchE
    split_ifs with h1
    · simp [hh]
    · by_cases hm : OPT ≤ (lo + hi) / 2
      · rw [ih _ _ hm, ih _ _ hh]; ring
      · push_neg at hm
        rw [h.sound _ hm, ih _ _ hh]; ring

/-- Probability of returning the optimum after `f` rounds. -/
theorem searchE_opt (h : OneSided p OPT δ) (hδ : 0 ≤ δ) :
    ∀ f lo hi, lo < OPT → OPT ≤ hi → hi - lo ≤ 2 ^ f →
      1 - f * δ ≤ searchE p (fun x => if x = OPT then 1 else 0) f lo hi := by
  intro f
  induction f with
  | zero =>
    intro lo hi h1 h2 h3
    have : hi = OPT := by simp at h3; omega
    simp [searchE, this]
  | succ f ih =>
    intro lo hi h1 h2 h3
    unfold searchE
    by_cases hs : hi - lo ≤ 1
    · rw [if_pos hs]
      have : hi = OPT := by omega
      simp only [this, if_true]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) f]
    · rw [if_neg hs]
      have hmid1 : lo < (lo + hi) / 2 := by omega
      have hmid2 : (lo + hi) / 2 < hi := by omega
      have hpow : (2 : ℤ) ^ (f + 1) = 2 * 2 ^ f := by ring
      have hA : (lo + hi) / 2 - lo ≤ 2 ^ f := by omega
      have hB : hi - (lo + hi) / 2 ≤ 2 ^ f := by omega
      have hnn := searchE_nonneg h (φ := fun x => if x = OPT then (1 : ℝ) else 0)
        (fun x => by split_ifs <;> norm_num)
      by_cases hm : OPT ≤ (lo + hi) / 2
      · have e1 := ih lo ((lo + hi) / 2) h1 hm hA
        have hp1 := h.complete _ hm
        have hp2 := (h.range ((lo + hi) / 2)).2
        have hn := hnn f ((lo + hi) / 2) hi
        have hp0 := (h.range ((lo + hi) / 2)).1
        push_cast
        set P := p ((lo + hi) / 2)
        set E1 := searchE p (fun x => if x = OPT then (1 : ℝ) else 0) f lo ((lo + hi) / 2)
        set E2 := searchE p (fun x => if x = OPT then (1 : ℝ) else 0) f ((lo + hi) / 2) hi
        have hf0 := Nat.cast_nonneg (α := ℝ) f
        have k1 : P * (E1 - (1 - f * δ)) ≥ 0 := mul_nonneg hp0 (by linarith)
        have k2 : (1 - P) * E2 ≥ 0 := mul_nonneg (by linarith) hn
        by_cases hneg : 0 ≤ 1 - f * δ
        · have k3 : (P - (1 - δ)) * (1 - f * δ) ≥ 0 := mul_nonneg (by linarith) hneg
          nlinarith [mul_nonneg hf0 (mul_self_nonneg δ)]
        · push_neg at hneg
          have k3 : (1 - P) * (1 - f * δ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg.le
          nlinarith
      · push_neg at hm
        rw [h.sound _ hm]
        have e2 := ih ((lo + hi) / 2) hi hm h2 hB
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) f]

/-- Success probability of the whole search, including the first call at threshold `w`. -/
theorem search_success (h : OneSided p OPT δ) (hδ : 0 ≤ δ) (w : ℕ) (f : ℕ)
    (h0 : 0 ≤ OPT) (hw : OPT ≤ w) (hf : (w : ℤ) + 1 ≤ 2 ^ f) :
    1 - (f + 1) * δ ≤
      p w * searchE p (fun x => if x = OPT then 1 else 0) f (-1) w := by
  have e := searchE_opt h hδ f (-1) w (by omega) hw (by omega)
  have hp := h.complete w hw
  have hp1 := (h.range w).2
  have hn := searchE_nonneg h (φ := fun x => if x = OPT then (1 : ℝ) else 0)
    (fun x => by split_ifs <;> norm_num) f (-1) w
  have hf0 := Nat.cast_nonneg (α := ℝ) f
  set E := searchE p (fun x => if x = OPT then (1 : ℝ) else 0) f (-1) w
  have hp0 := (h.range w).1
  have k1 : p w * (E - (1 - f * δ)) ≥ 0 := mul_nonneg hp0 (by linarith)
  by_cases hneg : 0 ≤ 1 - f * δ
  · have k3 : (p w - (1 - δ)) * (1 - f * δ) ≥ 0 := mul_nonneg (by linarith) hneg
    nlinarith [mul_nonneg hf0 (mul_self_nonneg δ)]
  · push_neg at hneg
    nlinarith [mul_nonneg hp0 hn]

/-- With `δ = 1/(3B)` and at most `B` calls, the search errs with probability at most `1/3`. -/
theorem search_error_third (B f : ℕ) (hB : f + 1 ≤ B) (hB0 : 0 < B) :
    (2 : ℝ) / 3 ≤ 1 - (f + 1) * (1 / (3 * B)) := by
  have h1 : ((f : ℝ) + 1) ≤ B := by exact_mod_cast hB
  have h2 : (0 : ℝ) < B := by exact_mod_cast hB0
  have : ((f : ℝ) + 1) * (1 / (3 * B)) ≤ 1 / 3 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

/-- If there is no tour the first call answers no with probability one. -/
theorem search_no_tour (h : OneSided p OPT δ) (w : ℕ) (hw : (w : ℤ) < OPT) : p w = 0 :=
  h.sound _ hw

end

end U01C2
