import Mathlib
import U05W2_Bits

/-!
# Corollary 2 with the distinct-degree premise in the range of its source

The bound of Corollary 2 holds under `CitedPoly P`: the distinct-degree cost is evaluated only at
`B = bitB D t ≤ n ^ C` with `C` depending on `α` only, so the premise in that range suffices.
-/

universe u

namespace U05C2
open Filter Topology

/-- **Corollary 2 under the premise in the range of its source.** -/
theorem corollary2_poly {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (P : Prims) (hC : CitedPoly P) {prep : ℕ → ℕ → ℝ}
    (hD : DivisorHyp α β prep) (c7 : ℕ) :
    ∃ (D : DivisorData α β prep) (n0 : ℕ) (ε : ℕ → ℝ) (C0 : ℕ),
      (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ (K : Type u) [Field K] [Fintype K] [DecidableEq K] (n : ℕ), 2 ≤ n →
        ∀ run : Run K n (tpar (max α β) n) (GC D (max α β) n) c7,
          algCost P D n0 c7 n (Real.logb 2 (Fintype.card K) + 2) run ≤
            (n : ℝ) ^ (1 + max α β / (1 + max α β) + ε n) * (Real.logb 2 (Fintype.card K) + 2) ^ C0 := by
  obtain ⟨D, n0, ε, C0, hε0, hεt, H⟩ := corollary2 hα hβ (restrictP P (expC α)) (cited_restrict hC (expC α)) hD c7
  set γ := max α β with hγdef
  have hγ : 0 ≤ γ := le_max_of_le_left hα
  obtain ⟨t1, ht1⟩ := exists_t1 D
  obtain ⟨k, Cfb, hfb⟩ := hC.fallback
  set n0' : ℕ := max n0 (max 4 (⌈(t1 : ℝ) ^ (1 + γ)⌉₊ + 1)) with hn0'
  set Kc : ℕ := (n0' + 1) * k with hKc
  refine ⟨D, n0', fun n => ε n + (if n < n0' then (Kc : ℝ) else 0), max C0 Cfb, ?_, ?_, ?_⟩
  · intro n
    have := hε0 n
    show 0 ≤ ε n + (if n < n0' then (Kc : ℝ) else 0)
    split_ifs <;> positivity
  · refine hεt.congr' ?_
    filter_upwards [eventually_ge_atTop n0'] with n hn
    rw [if_neg (by omega)]; simp
  · intro K _ _ _ n hn run
    set L := Real.logb 2 (Fintype.card K) + 2 with hL
    have hL2 : 2 ≤ L := by
      have : 0 ≤ Real.logb 2 (Fintype.card K) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos)
      linarith
    have hL1 : (1 : ℝ) ≤ L := by linarith
    have hn1 : 1 ≤ n := by omega
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hLC : L ^ C0 ≤ L ^ (max C0 Cfb) := pow_le_pow_right₀ hL1 (le_max_left _ _)
    have hLF : L ^ Cfb ≤ L ^ (max C0 Cfb) := pow_le_pow_right₀ hL1 (le_max_right _ _)
    by_cases hlt : n < n0'
    · have hA : algCost P D n0' c7 n L run = P.Cfb n L := by unfold algCost; rw [if_pos hlt]
      rw [hA]
      obtain ⟨_, hcf⟩ := hfb n L hL2
      have h1 : ((n : ℝ) + 1) ^ k ≤ ((n0' : ℝ) + 1) ^ k := by
        apply pow_le_pow_left₀ (by positivity)
        have : (n : ℝ) ≤ n0' := by exact_mod_cast hlt.le
        linarith
      have h2 : ((n0' : ℝ) + 1) ^ k ≤ (2 : ℝ) ^ Kc := by
        have : (n0' + 1 : ℕ) < 2 ^ (n0' + 1) := Nat.lt_two_pow_self
        have h3 : ((n0' : ℝ) + 1) ≤ 2 ^ (n0' + 1) := by exact_mod_cast this.le
        calc ((n0' : ℝ) + 1) ^ k ≤ ((2 : ℝ) ^ (n0' + 1)) ^ k := pow_le_pow_left₀ (by positivity) h3 k
          _ = (2 : ℝ) ^ Kc := by rw [← pow_mul]
      have h4 : (2 : ℝ) ^ Kc ≤ (n : ℝ) ^ Kc :=
        pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hn) Kc
      have h5 : (n : ℝ) ^ Kc ≤ (n : ℝ) ^ (1 + γ / (1 + γ) + (ε n + (if n < n0' then (Kc : ℝ) else 0))) := by
        rw [if_pos hlt, ← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le hnR
        have : 0 ≤ γ / (1 + γ) := by positivity
        have := hε0 n
        linarith
      have hLpos : 0 ≤ L ^ (max C0 Cfb) := by positivity
      have hLpos2 : 0 ≤ L ^ Cfb := by positivity
      calc P.Cfb n L ≤ ((n : ℝ) + 1) ^ k * L ^ Cfb := hcf
        _ ≤ (n : ℝ) ^ (1 + γ / (1 + γ) + (ε n + (if n < n0' then (Kc : ℝ) else 0))) * L ^ (max C0 Cfb) := by
          have := h1.trans (h2.trans (h4.trans h5))
          exact mul_le_mul this hLF hLpos2 (by positivity)
    · have hn0 : n0 ≤ n := le_trans (le_max_left _ _) (not_lt.1 hlt)
      have hn4 : 4 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (not_lt.1 hlt)
      have hbig : (t1 : ℝ) ^ (1 + γ) ≤ n := by
        have h' : ⌈(t1 : ℝ) ^ (1 + γ)⌉₊ + 1 ≤ n :=
          le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (not_lt.1 hlt)
        have : ((⌈(t1 : ℝ) ^ (1 + γ)⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈(t1 : ℝ) ^ (1 + γ)⌉₊ ≤ n)
        exact (Nat.le_ceil _).trans this
      have ht1' : t1 ≤ tpar γ n := tpar_ge_of_large hγ hbig
      have hbit : bitB D (tpar γ n) ≤ n ^ expC α :=
        bitB_le D hα (ht1 _ ht1') (one_le_tpar hγ hn1) (tpar_le_n hγ hn1) hn4
      have hA : algCost P D n0' c7 n L run = mainCost P D run L := by unfold algCost; rw [if_neg hlt]
      have hB : algCost (restrictP P (expC α)) D n0 c7 n L run = mainCost (restrictP P (expC α)) D run L := by
        unfold algCost; rw [if_neg (not_lt.2 hn0)]
      rw [hA, ← mainCost_restrict D (expC α) run L hbit, ← hB]
      refine (H K n hn run).trans ?_
      show _ ≤ (n : ℝ) ^ (1 + γ / (1 + γ) + (ε n + (if n < n0' then (Kc : ℝ) else 0))) * L ^ (max C0 Cfb)
      rw [if_neg hlt]
      simp only [add_zero]
      exact mul_le_mul_of_nonneg_left hLC (by positivity)

end U05C2
