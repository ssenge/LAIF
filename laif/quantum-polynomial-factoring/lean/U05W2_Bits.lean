import Mathlib
import U05W2_Defs

/-!
# Bit bound for the distinct-degree calls

The values of `B` at which the distinct-degree cost is evaluated are `bitB D t` with `t ≤ n`. For `t` large this is
at most `n ^ C` with `C` depending only on `α`.
-/

namespace U05C2
open Filter Topology

/-- The exponent of the range `B ≤ n ^ C`, depending on `α` only. -/
noncomputable def expC (α : ℝ) : ℕ := ⌈α⌉₊ + 3

theorem exists_t1 {α β : ℝ} {prep : ℕ → ℕ → ℝ} (D : DivisorData α β prep) :
    ∃ t1 : ℕ, ∀ t, t1 ≤ t → D.η1 t ≤ 1 := by
  have := (D.tend1.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  obtain ⟨t1, h⟩ := eventually_atTop.1 this
  exact ⟨t1, fun t ht => (h t ht).le⟩

theorem bitB_le {α β : ℝ} {prep : ℕ → ℕ → ℝ} (D : DivisorData α β prep) (hα : 0 ≤ α) {t n : ℕ}
    (h1 : D.η1 t ≤ 1) (ht : 1 ≤ t) (htn : t ≤ n) (hn : 4 ≤ n) : bitB D t ≤ n ^ expC α := by
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have htnR : (t : ℝ) ≤ n := by exact_mod_cast htn
  set N : ℝ := (n : ℝ) ^ (⌈α⌉₊ + 1) with hN
  have hx : (t : ℝ) ^ (α + D.η1 t) ≤ N := by
    calc (t : ℝ) ^ (α + D.η1 t) ≤ (t : ℝ) ^ (α + 1) :=
          Real.rpow_le_rpow_of_exponent_le htR (by linarith)
      _ ≤ (n : ℝ) ^ (α + 1) := Real.rpow_le_rpow (by linarith) htnR (by linarith)
      _ ≤ (n : ℝ) ^ ((⌈α⌉₊ + 1 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by
            have := Nat.le_ceil α
            push_cast; linarith)
      _ = N := by rw [hN, Real.rpow_natCast]
  have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlogpos : 0 < Real.log 2 := by linarith
  have hN1 : (4 : ℝ) ≤ N := by
    calc (4 : ℝ) ≤ n := hnR
      _ = (n : ℝ) ^ 1 := by simp
      _ ≤ N := pow_le_pow_right₀ (by linarith) (by omega)
  have hq : (t : ℝ) ^ (α + D.η1 t) / Real.log 2 ≤ 2 * N := by
    rw [div_le_iff₀ hlogpos]
    have h0 : 0 ≤ N := by linarith
    nlinarith
  have hceil : ((⌈(t : ℝ) ^ (α + D.η1 t) / Real.log 2⌉₊ : ℕ) : ℝ) < 2 * N + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).trans_le (by linarith)
  have hfin : (bitB D t : ℝ) ≤ (n : ℝ) ^ expC α := by
    unfold bitB expC
    push_cast
    have e : (n : ℝ) ^ (⌈α⌉₊ + 3) = (n : ℝ) ^ 2 * N := by rw [hN]; ring
    rw [e]
    have : (16 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    nlinarith
  exact_mod_cast hfin

/-- Replacing `Cddf` by its restriction does not change the cost of a run, when the single value of `B` that
occurs is in range. -/
theorem mainCost_restrict {P : Prims} {α β : ℝ} {prep : ℕ → ℕ → ℝ} (D : DivisorData α β prep) (C : ℕ)
    {K : Type*} [Field K] {n t G c7 : ℕ} (run : Run K n t G c7) (L : ℝ) (h : bitB D t ≤ n ^ C) :
    mainCost (restrictP P C) D run L = mainCost P D run L := by
  have hleaf : ∀ d, leafCost (restrictP P C) D t n d L = leafCost P D t n d L := by
    intro d
    simp only [leafCost, restrictP, if_pos h]
  unfold mainCost
  simp only [hleaf]
  rfl

end U05C2
