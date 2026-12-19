import Mathlib
import U05C2_Content

/-!
# Unsatisfiability of the divisor hypothesis below the counting boundary

For real parameters `α` and `β` with `α + 2 * β < 1`, the divisor hypothesis `D(α, β)` of
`U05C2.DivisorHyp` (the uniform sumset-of-progressions form of [2, Conjecture 3.3]) has no
realization: for sufficiently large `t`, every integer in `[1, t]` divides a nonzero difference
`s - s'` with `s ∈ S` and `s' ∈ T`, so `lcm {1, ..., t}` divides the product of all nonzero
differences, while `2 ^ t ≤ lcm {1, ..., t}` and the product is at most
`exp (t ^ (α + 2 * β + o(1)))`, a contradiction for large `t`.
-/

namespace U05Q2
open Filter Topology U05C2
open scoped Pointwise

/-- The cardinality of a sumset of arithmetic progressions is at most the product of their
lengths. -/
theorem card_sumsetL_le (ts : List Tri) : (sumsetL ts).card ≤ lenProd ts := by
  induction ts with
  | nil => simp [sumsetL, lenProd]
  | cons p r ih =>
    simp only [sumsetL, lenProd, List.map_cons, List.prod_cons]
    refine Finset.card_add_le.trans (Nat.mul_le_mul ?_ ih)
    dsimp only [Prog]
    exact Finset.card_image_le.trans_eq (Finset.card_range p.2.2)

/-- For any `t ≥ D.t0`, the least common multiple of `{1, ..., t}` is at most the product of
`|s - s'|` over all pairs `(s, s') ∈ sumsetL (D.S t) × sumsetL (D.T t)` with `s ≠ s'`. -/
theorem lcmUpto_le_prod_diff {α β : ℝ} {prep : ℕ → ℕ → ℝ} (D : DivisorData α β prep)
    {t : ℕ} (ht : D.t0 ≤ t) :
    Nat.lcmUpto t ≤
      ∏ q ∈ (sumsetL (D.S t) ×ˢ sumsetL (D.T t)).filter (fun q => q.1 ≠ q.2),
        ((q.1 : ℤ) - (q.2 : ℤ)).natAbs := by
  set P := (sumsetL (D.S t) ×ˢ sumsetL (D.T t)).filter (fun q => q.1 ≠ q.2)
  set prodDiff := ∏ q ∈ P, ((q.1 : ℤ) - (q.2 : ℤ)).natAbs
  have hprod_pos : 0 < prodDiff := by
    apply Finset.prod_pos
    intro q hq
    have hne : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
    have hzne : (q.1 : ℤ) - (q.2 : ℤ) ≠ 0 := by omega
    exact Int.natAbs_pos.mpr hzne
  have hdvd : Nat.lcmUpto t ∣ prodDiff := by
    unfold Nat.lcmUpto
    apply Finset.lcm_dvd
    intro e he
    rw [Finset.mem_Icc] at he
    obtain ⟨s, hs, s', hs', hne, hedvd⟩ := D.cover t ht e he.1 he.2
    have hmem : (s, s') ∈ P :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs, hs'⟩, hne⟩
    have hnat : e ∣ ((s : ℤ) - (s' : ℤ)).natAbs := Int.natCast_dvd.mp hedvd
    exact hnat.trans
      (Finset.dvd_prod_of_mem (fun q : ℕ × ℕ => ((q.1 : ℤ) - (q.2 : ℤ)).natAbs) hmem)
  exact Nat.le_of_dvd hprod_pos hdvd

/-- For `t ≥ max 1 D.t0`, the product of `|s - s'|` over pairs `(s, s')` with `s ≠ s'` is at most
`exp (t ^ (α + 2 * β + η1 t + 2 * η3 t))`. -/
theorem prod_diff_le_exp {α β : ℝ} {prep : ℕ → ℕ → ℝ} (D : DivisorData α β prep)
    {t : ℕ} (ht1 : 1 ≤ t) (ht : D.t0 ≤ t) :
    ((∏ q ∈ (sumsetL (D.S t) ×ˢ sumsetL (D.T t)).filter (fun q => q.1 ≠ q.2),
        ((q.1 : ℤ) - (q.2 : ℤ)).natAbs : ℕ) : ℝ) ≤
      Real.exp ((t : ℝ) ^ (α + 2 * β + D.η1 t + 2 * D.η3 t)) := by
  set P := (sumsetL (D.S t) ×ˢ sumsetL (D.T t)).filter (fun q => q.1 ≠ q.2)
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprod : ((∏ q ∈ P, ((q.1 : ℤ) - (q.2 : ℤ)).natAbs : ℕ) : ℝ) ≤
      (Real.exp ((t : ℝ) ^ (α + D.η1 t))) ^ P.card := by
    rw [Nat.cast_prod]
    calc ∏ q ∈ P, (((q.1 : ℤ) - (q.2 : ℤ)).natAbs : ℝ)
        ≤ ∏ _q ∈ P, Real.exp ((t : ℝ) ^ (α + D.η1 t)) := by
          apply Finset.prod_le_prod₀
          · intro q _; exact Nat.cast_nonneg _
          · intro q hq
            have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
            have hs1 : (q.1 : ℝ) ≤ Real.exp ((t : ℝ) ^ (α + D.η1 t)) :=
              (D.size t ht).1 q.1 hmem.1
            have hs2 : (q.2 : ℝ) ≤ Real.exp ((t : ℝ) ^ (α + D.η1 t)) :=
              (D.size t ht).2 q.2 hmem.2
            have h01 : (0 : ℝ) ≤ q.1 := Nat.cast_nonneg _
            have h02 : (0 : ℝ) ≤ q.2 := Nat.cast_nonneg _
            simp only [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast]
            rw [abs_le]
            exact ⟨by linarith, by linarith⟩
      _ = (Real.exp ((t : ℝ) ^ (α + D.η1 t))) ^ P.card := Finset.prod_const _
  have hcard_nat : P.card ≤ lenProd (D.S t) * lenProd (D.T t) := by
    calc P.card ≤ (sumsetL (D.S t) ×ˢ sumsetL (D.T t)).card := Finset.card_filter_le _ _
      _ = (sumsetL (D.S t)).card * (sumsetL (D.T t)).card := Finset.card_product _ _
      _ ≤ lenProd (D.S t) * lenProd (D.T t) :=
        Nat.mul_le_mul (card_sumsetL_le _) (card_sumsetL_le _)
  have hcard : (P.card : ℝ) ≤ (t : ℝ) ^ (β + D.η3 t) * (t : ℝ) ^ (β + D.η3 t) := by
    have h1 : (P.card : ℝ) ≤ (lenProd (D.S t) : ℝ) * (lenProd (D.T t) : ℝ) := by
      exact_mod_cast hcard_nat
    exact h1.trans (mul_le_mul (D.lens t ht).1 (D.lens t ht).2 (Nat.cast_nonneg _)
      (Real.rpow_nonneg (Nat.cast_nonneg t) _))
  have hexp : (P.card : ℝ) * (t : ℝ) ^ (α + D.η1 t) ≤
      (t : ℝ) ^ (α + 2 * β + D.η1 t + 2 * D.η3 t) := by
    calc (P.card : ℝ) * (t : ℝ) ^ (α + D.η1 t)
        ≤ ((t : ℝ) ^ (β + D.η3 t) * (t : ℝ) ^ (β + D.η3 t)) * (t : ℝ) ^ (α + D.η1 t) :=
          mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (Nat.cast_nonneg t) _)
      _ = (t : ℝ) ^ ((β + D.η3 t) + (β + D.η3 t) + (α + D.η1 t)) := by
          rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
      _ = (t : ℝ) ^ (α + 2 * β + D.η1 t + 2 * D.η3 t) := by congr 1; ring
  rw [← Real.exp_nat_mul] at hprod
  exact hprod.trans (Real.exp_le_exp.mpr hexp)

/-- For real parameters `α` and `β` with `α + 2 * β < 1`, there is no `DivisorData α β prep`. -/
theorem not_divisorData_of_lt {α β : ℝ} (h : α + 2 * β < 1) (prep : ℕ → ℕ → ℝ) :
    IsEmpty (DivisorData α β prep) := by
  refine ⟨fun D => ?_⟩
  set δ : ℝ := (1 - (α + 2 * β)) / 2 with hδ_def
  have hδ : 0 < δ := by linarith
  have hε : 0 < δ / 3 := by linarith
  obtain ⟨T1, hT1⟩ := (Metric.tendsto_atTop.1 D.tend1) (δ / 3) hε
  obtain ⟨T3, hT3⟩ := (Metric.tendsto_atTop.1 D.tend3) (δ / 3) hε
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set M : ℝ := (1 / Real.log 2) ^ (1 / δ) with hM_def
  set t : ℕ := max (max 7 D.t0) (max (max T1 T3) (⌈M⌉₊ + 1)) with ht_def
  have ht7 : 7 ≤ t := le_trans (le_max_left 7 D.t0) (le_max_left _ _)
  have ht0 : D.t0 ≤ t := le_trans (le_max_right 7 D.t0) (le_max_left _ _)
  have htT1 : T1 ≤ t := le_trans (le_max_left T1 T3) (le_trans (le_max_left _ _) (le_max_right _ _))
  have htT3 : T3 ≤ t := le_trans (le_max_right T1 T3) (le_trans (le_max_left _ _) (le_max_right _ _))
  have htM_nat : ⌈M⌉₊ + 1 ≤ t := le_trans (le_max_right _ _) (le_max_right _ _)
  have ht1 : 1 ≤ t := by omega
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
  have hlow_nat : 2 ^ t ≤
      ∏ q ∈ (sumsetL (D.S t) ×ˢ sumsetL (D.T t)).filter (fun q => q.1 ≠ q.2),
        ((q.1 : ℤ) - (q.2 : ℤ)).natAbs :=
    (Chebyshev.two_pow_le_lcmUpto ht7).trans (lcmUpto_le_prod_diff D ht0)
  have hlow : (2 : ℝ) ^ t ≤ Real.exp ((t : ℝ) ^ (α + 2 * β + D.η1 t + 2 * D.η3 t)) := by
    have hcast : (2 : ℝ) ^ t ≤
        ((∏ q ∈ (sumsetL (D.S t) ×ˢ sumsetL (D.T t)).filter (fun q => q.1 ≠ q.2),
          ((q.1 : ℤ) - (q.2 : ℤ)).natAbs : ℕ) : ℝ) := by
      exact_mod_cast hlow_nat
    exact hcast.trans (prod_diff_le_exp D ht1 ht0)
  have h2pow : Real.exp ((t : ℝ) * Real.log 2) = (2 : ℝ) ^ t := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hlog_le : (t : ℝ) * Real.log 2 ≤ (t : ℝ) ^ (α + 2 * β + D.η1 t + 2 * D.η3 t) := by
    rw [← Real.exp_le_exp, h2pow]
    exact hlow
  have hη1 : D.η1 t < δ / 3 := by
    have h1 := hT1 t htT1
    rw [Real.dist_eq, sub_zero] at h1
    exact (le_abs_self _).trans_lt h1
  have hη3 : D.η3 t < δ / 3 := by
    have h3 := hT3 t htT3
    rw [Real.dist_eq, sub_zero] at h3
    exact (le_abs_self _).trans_lt h3
  have hexp_le : α + 2 * β + D.η1 t + 2 * D.η3 t ≤ 1 - δ := by linarith
  have hrpow_le : (t : ℝ) ^ (α + 2 * β + D.η1 t + 2 * D.η3 t) ≤ (t : ℝ) ^ (1 - δ) :=
    Real.rpow_le_rpow_of_exponent_le ht_ge1 hexp_le
  have hmain : (t : ℝ) * Real.log 2 ≤ (t : ℝ) ^ (1 - δ) := hlog_le.trans hrpow_le
  have hM_lt : M < (t : ℝ) := by
    have h1 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
    have h2 : (⌈M⌉₊ : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast htM_nat
    linarith
  have hinv_nonneg : (0 : ℝ) ≤ 1 / Real.log 2 := div_nonneg zero_le_one hlog2.le
  have hM_nonneg : 0 ≤ M := Real.rpow_nonneg hinv_nonneg _
  have hpow_lt : M ^ δ < (t : ℝ) ^ δ := Real.rpow_lt_rpow hM_nonneg hM_lt hδ
  have hMpow : M ^ δ = 1 / Real.log 2 := by
    rw [hM_def, ← Real.rpow_mul hinv_nonneg, one_div_mul_cancel hδ.ne', Real.rpow_one]
  rw [hMpow] at hpow_lt
  have hmul_gt : 1 < (t : ℝ) ^ δ * Real.log 2 := by
    have := mul_lt_mul_of_pos_right hpow_lt hlog2
    rw [one_div_mul_cancel hlog2.ne'] at this
    exact this
  have hpos_rpow : 0 < (t : ℝ) ^ (1 - δ) := Real.rpow_pos_of_pos ht_pos (1 - δ)
  have hsplit : (t : ℝ) ^ (1 - δ) * (t : ℝ) ^ δ = (t : ℝ) := by
    rw [← Real.rpow_add ht_pos, sub_add_cancel, Real.rpow_one]
  have hstrict : (t : ℝ) ^ (1 - δ) < (t : ℝ) * Real.log 2 := by
    calc (t : ℝ) ^ (1 - δ) = (t : ℝ) ^ (1 - δ) * 1 := (mul_one _).symm
      _ < (t : ℝ) ^ (1 - δ) * ((t : ℝ) ^ δ * Real.log 2) :=
          mul_lt_mul_of_pos_left hmul_gt hpos_rpow
      _ = ((t : ℝ) ^ (1 - δ) * (t : ℝ) ^ δ) * Real.log 2 := by ring
      _ = (t : ℝ) * Real.log 2 := by rw [hsplit]
  linarith

/-- For real parameters `α` and `β` with `α + 2 * β < 1`, the divisor hypothesis `D(α, β)` is
unsatisfiable for every `prep`. -/
theorem not_divisorHyp_of_lt {α β : ℝ} (h : α + 2 * β < 1) (prep : ℕ → ℕ → ℝ) :
    ¬ DivisorHyp α β prep := fun ⟨D⟩ => (not_divisorData_of_lt h prep).false D

/-- For `α + 2 * β < 1`, no `prep` satisfies `DivisorHyp α β prep`, so the divisor-hypothesis
premise of `U05C2.corollary2` and `U05CM.corollary2` is unsatisfiable in this regime. -/
theorem corollary2_vacuous {α β : ℝ} (h : α + 2 * β < 1) :
    ¬ ∃ prep : ℕ → ℕ → ℝ, DivisorHyp α β prep := by
  rintro ⟨prep, hD⟩
  exact not_divisorHyp_of_lt h prep hD

/-- For `(α, β) = (1/3, 1/4)`, we have `α + 2 * β = 5/6 < 1`, so `D(1/3, 1/4)` is unsatisfiable
for every `prep`. -/
theorem not_divisorHyp_third_quarter (prep : ℕ → ℕ → ℝ) :
    ¬ DivisorHyp (1 / 3) (1 / 4) prep :=
  not_divisorHyp_of_lt (by norm_num) prep

/-- Existence above and unsatisfiability below the boundary: `D(2, 0)` holds
(`2 + 2 * 0 = 2 ≥ 1`), while `D(1/3, 1/4)` fails (`1/3 + 2 * (1/4) = 5/6 < 1`) for every
`prep`. -/
theorem divisorHyp_content (prep : ℕ → ℕ → ℝ) :
    DivisorHyp 2 0 (fun _ _ => 0) ∧ ¬ DivisorHyp (1 / 3) (1 / 4) prep :=
  ⟨divisorHyp_two_zero, not_divisorHyp_third_quarter prep⟩

end U05Q2
