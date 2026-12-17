import Mathlib
import U05C2_Defs

/-!
# Sizes of the divisor data as functions of `n`

With `t = ⌈n ^ (1/(1+γ))⌉`, the number of progressions is `n ^ o(1)`, the product of the lengths is
`n ^ (β/(1+γ) + o(1))` and the number of bits is `n ^ (α/(1+γ) + o(1))`.
-/

namespace U05C2
open Filter Topology

variable {α β : ℝ} {prep : ℕ → ℕ → ℝ} (D : DivisorData α β prep)

theorem SBnd.mono {b b' : ℝ} {x : ℕ → ℝ} (h : SBnd b x) (hb : b ≤ b') : SBnd b' x := by
  intro η hη
  obtain ⟨K, hK, hx⟩ := h η hη
  refine ⟨K, hK, fun n hn => ⟨(hx n hn).1, (hx n hn).2.trans ?_⟩⟩
  have : (n : ℝ) ^ (b + η) ≤ (n : ℝ) ^ (b' + η) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  exact mul_le_mul_of_nonneg_left this hK

theorem SBnd.toBnd {b : ℝ} {x : ℕ → ℝ} (h : SBnd b x) : Bnd b (fun n _ => x n) := by
  refine ⟨0, fun η hη => ?_⟩
  obtain ⟨K, hK, hx⟩ := h η hη
  exact ⟨K, hK, fun n hn L hL => ⟨(hx n hn).1, by simpa using (hx n hn).2⟩⟩

/-- From a bound in `t` to a bound in `n` for `t = ⌈n ^ (1/(1+γ))⌉`. -/
theorem sbnd_of_tbnd {γ b : ℝ} (hγ : 0 ≤ γ) (hb : 0 ≤ b) {φ : ℕ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℕ, 1 ≤ t → 0 ≤ φ t ∧ φ t ≤ K * (t : ℝ) ^ (b + ε)) :
    SBnd (b / (1 + γ)) (fun n => φ (tpar γ n)) := by
  intro η hη
  obtain ⟨K, hK, hφ⟩ := h η hη
  refine ⟨K * 2 ^ (b + η), by positivity, fun n hn => ?_⟩
  obtain ⟨h0, h1⟩ := hφ (tpar γ n) (one_le_tpar hγ hn)
  refine ⟨h0, h1.trans ?_⟩
  have h2 := tpar_rpow_le hγ hn (s := b + η) (by linarith)
  have h3 : (n : ℝ) ^ ((b + η) / (1 + γ)) ≤ (n : ℝ) ^ (b / (1 + γ) + η) := by
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
    rw [add_div]
    have : η / (1 + γ) ≤ η := div_le_self hη.le (by linarith)
    linarith
  calc K * (tpar γ n : ℝ) ^ (b + η) ≤ K * (2 ^ (b + η) * (n : ℝ) ^ ((b + η) / (1 + γ))) :=
        mul_le_mul_of_nonneg_left h2 hK
    _ ≤ K * (2 ^ (b + η) * (n : ℝ) ^ (b / (1 + γ) + η)) := by gcongr
    _ = _ := by ring

/-- Clipped number of progressions. -/
noncomputable def numProgC (t : ℕ) : ℝ := if D.t0 ≤ t then (numProg D t : ℝ) else 1
/-- Clipped sum of the products of lengths. -/
noncomputable def sizeProgC (t : ℕ) : ℝ := if D.t0 ≤ t then (sizeProg D t : ℝ) else 1
/-- Clipped number of bits. -/
noncomputable def bitBC (t : ℕ) : ℝ := if D.t0 ≤ t then (bitB D t : ℝ) else 1

theorem numProgC_tbnd (hα : 0 ≤ α) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℕ, 1 ≤ t → 0 ≤ numProgC D t ∧ numProgC D t ≤ K * (t : ℝ) ^ (0 + ε) := by
  intro ε hε
  obtain ⟨K, hK1, hK⟩ := exists_K_rpow D.tend2 hε
  refine ⟨2 * K, by positivity, fun t ht => ?_⟩
  have ht1 : (1 : ℝ) ≤ (t : ℝ) ^ (0 + ε) := Real.one_le_rpow (by exact_mod_cast ht) (by linarith)
  unfold numProgC
  split_ifs with h
  · refine ⟨by positivity, ?_⟩
    obtain ⟨a, b⟩ := D.count t h
    unfold numProg; push_cast
    have := hK t ht
    simp only [zero_add] at ht1 ⊢
    nlinarith
  · exact ⟨zero_le_one, by nlinarith⟩

theorem sizeProgC_tbnd (hβ : 0 ≤ β) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℕ, 1 ≤ t → 0 ≤ sizeProgC D t ∧ sizeProgC D t ≤ K * (t : ℝ) ^ (β + ε) := by
  intro ε hε
  obtain ⟨K, hK1, hK⟩ := exists_K_rpow D.tend3 hε
  refine ⟨2 * K, by positivity, fun t ht => ?_⟩
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have ht1 : (1 : ℝ) ≤ (t : ℝ) ^ (β + ε) := Real.one_le_rpow (by exact_mod_cast ht) (by linarith)
  unfold sizeProgC
  split_ifs with h
  · refine ⟨by positivity, ?_⟩
    obtain ⟨a, b⟩ := D.lens t h
    unfold sizeProg; push_cast
    have h3 : (t : ℝ) ^ (β + D.η3 t) ≤ K * (t : ℝ) ^ (β + ε) := by
      rw [Real.rpow_add ht0, Real.rpow_add ht0]
      have := hK t ht
      have h4 : 0 ≤ (t : ℝ) ^ β := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this h4]
    nlinarith
  · refine ⟨zero_le_one, ?_⟩
    nlinarith

theorem bitBC_tbnd (hα : 0 ≤ α) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℕ, 1 ≤ t → 0 ≤ bitBC D t ∧ bitBC D t ≤ K * (t : ℝ) ^ (α + ε) := by
  intro ε hε
  obtain ⟨K, hK1, hK⟩ := exists_K_rpow D.tend1 hε
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨K / Real.log 2 + 3, by positivity, fun t ht => ?_⟩
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have ht1 : (1 : ℝ) ≤ (t : ℝ) ^ (α + ε) := Real.one_le_rpow (by exact_mod_cast ht) (by linarith)
  unfold bitBC
  split_ifs with h
  · refine ⟨by positivity, ?_⟩
    unfold bitB
    have h3 : (t : ℝ) ^ (α + D.η1 t) ≤ K * (t : ℝ) ^ (α + ε) := by
      rw [Real.rpow_add ht0, Real.rpow_add ht0]
      have := hK t ht
      have h4 : 0 ≤ (t : ℝ) ^ α := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this h4]
    have h5 := Nat.ceil_lt_add_one (show 0 ≤ (t : ℝ) ^ (α + D.η1 t) / Real.log 2 by positivity)
    push_cast
    have h6 : (t : ℝ) ^ (α + D.η1 t) / Real.log 2 ≤ K / Real.log 2 * (t : ℝ) ^ (α + ε) := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right h3 hl.le
    nlinarith
  · have hk0 : 0 ≤ K / Real.log 2 := by positivity
    exact ⟨zero_le_one, by nlinarith⟩

end U05C2
