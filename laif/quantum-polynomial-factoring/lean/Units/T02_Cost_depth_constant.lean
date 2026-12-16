import Mathlib
import Targets.Defs
import PolyFactorFix

/-!
# Unit T02: total cost with a depth constant

Mathematics. The cost bound of `total_costN` assumes at most `⌊log₂ n⌋ + 1` levels. The depth lemma used for the
recursion has depth `c * (⌊log₂ n⌋ + 1)` for a constant `c ≥ 1`. For `t = ⌈n^(1/(1+γ))⌉`, `n ≥ 2`, at most
`c * (⌊log₂ n⌋ + 1)` valid levels and the three cost hypotheses, the cost of the algorithm is at most
`lam n * n^(1 + γ/(1+γ)) * ((C_x 2^γ + C_o + C_f) * c * (⌊log₂ n⌋ + 2)^2)`.
Proof: as `total_costN` (one level costs at most `lam n * (C_o * ell n t * n + C_f * (n/t) * n)`, `ell n t ≤ (n/t)
(⌊log₂ n⌋+1) + 1`, `n/t ≤ n^(γ/(1+γ))`, extraction `≤ C_x lam n n t^γ`), with the number of levels `c (⌊log₂ n⌋+1)`
in place of `⌊log₂ n⌋ + 1`.

Proof: README, "Algorithm" steps 2 and 3, and the Lean files `PolyFactorFix.lean`
(`total_costN`, whose proof is to be adapted) and `PolyFactor.lean` (`level_cost_le`, `balance_left`, `balance_right`).
Depends on: no other unit.
-/

namespace Targets
open PolyFactor

/-- **Cost with depth constant `c`.** -/
theorem total_costN_depth {γ Cx Co Cf : ℝ} {lam : ℕ → ℝ} {ext : ℕ → ℕ → ℝ} {ordf : ℕ → ℕ → ℕ → ℝ}
    {fac : ℕ → ℝ} (hγ : 0 ≤ γ) (hCx : 0 ≤ Cx) (hCo : 0 ≤ Co) (hCf : 0 ≤ Cf) (hlam : ∀ n, 0 ≤ lam n)
    (hx : ExtractionBound γ Cx lam ext) (ho : OrderFindingBoundN Co lam ordf) (hf : FactorBound Cf lam fac)
    {n t c : ℕ} (hc : 1 ≤ c) (hn : 2 ≤ n) (ht : t = ⌈(n : ℝ) ^ (1 / (1 + γ))⌉₊)
    {levels : List (List (List ℕ))} (hD : levels.length ≤ c * (Nat.log 2 n + 1))
    (hv : ∀ lv ∈ levels, ValidLevel n t lv) :
    algCostN ext ordf fac n t levels ≤
      lam n * (n : ℝ) ^ (1 + γ / (1 + γ)) *
        ((Cx * 2 ^ γ + Co + Cf) * (c : ℝ) * ((Nat.log 2 n : ℝ) + 2) ^ 2) := by
  set N : ℝ := (n : ℝ) with hN
  have hN1 : 1 ≤ N := by rw [hN]; exact_mod_cast (by omega : 1 ≤ n)
  have hN0 : 0 < N := by linarith
  set a : ℝ := 1 / (1 + γ) with ha
  have h1γ : 0 < 1 + γ := by linarith
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := by rw [ha, div_le_one h1γ]; linarith
  have hNa1 : 1 ≤ N ^ a := Real.one_le_rpow hN1 ha0.le
  have hNaN : N ^ a ≤ N := by
    calc N ^ a ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 ha1
      _ = N := Real.rpow_one N
  have hNa0 : 0 < N ^ a := by linarith
  have htge : N ^ a ≤ t := by rw [ht]; exact Nat.le_ceil _
  have htle2 : (t : ℝ) ≤ 2 * N ^ a := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ N ^ a)
    rw [ht]; linarith
  have ht1 : 1 ≤ t := by
    have : (1 : ℝ) ≤ t := hNa1.trans htge
    exact_mod_cast this
  have htn : t ≤ n := by
    rw [ht]; exact Nat.ceil_le.2 hNaN
  have hmain := algCost_leN hCo hCf hlam hx ho hf ht1 htn hD hv
  have hP1 : N * (N ^ a) ^ γ = N ^ (1 + γ / (1 + γ)) := balance_left hN0 hγ
  have hP2 : N ^ (2 : ℝ) / N ^ a = N ^ (1 + γ / (1 + γ)) := balance_right hN0 hγ
  set P : ℝ := N ^ (1 + γ / (1 + γ)) with hP
  have hP0 : 0 ≤ P := by positivity
  have hq : N / N ^ a * N = P := by
    rw [← hP2]; rw [Real.rpow_two]; ring
  have hq1 : 1 ≤ N / N ^ a := by rw [le_div_iff₀ hNa0]; linarith
  have htpos : (0 : ℝ) < t := by linarith
  have hdiv : (((n / t : ℕ)) : ℝ) ≤ N / N ^ a :=
    (Nat.cast_div_le).trans (div_le_div_of_nonneg_left hN0.le hNa0 htge)
  have hLpos : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
  have hell : (ell n t : ℝ) ≤ N / N ^ a * ((Nat.log 2 n : ℝ) + 2) := by
    unfold ell
    push_cast
    have hd0 : (0 : ℝ) ≤ ((n / t : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have htg : (t : ℝ) ^ γ ≤ 2 ^ γ * (N ^ a) ^ γ := by
    rw [← Real.mul_rpow (by norm_num) hNa0.le]
    exact Real.rpow_le_rpow htpos.le htle2 hγ
  have hlamn := hlam n
  have hD' : (levels.length : ℝ) ≤ (c : ℝ) * ((Nat.log 2 n : ℝ) + 1) := by exact_mod_cast hD
  refine hmain.trans ?_
  have hT1 : Cx * lam n * N * (t : ℝ) ^ γ ≤ Cx * lam n * 2 ^ γ * P := by
    calc Cx * lam n * N * (t : ℝ) ^ γ ≤ Cx * lam n * N * (2 ^ γ * (N ^ a) ^ γ) :=
          mul_le_mul_of_nonneg_left htg (by positivity)
      _ = Cx * lam n * 2 ^ γ * (N * (N ^ a) ^ γ) := by ring
      _ = _ := by rw [hP1]
  have hT2 : Co * lam n * ell n t * N + Cf * lam n * ((n / t : ℕ) : ℝ) * N ≤
      lam n * P * (Co * ((Nat.log 2 n : ℝ) + 2) + Cf) := by
    have e1 : Co * lam n * (ell n t : ℝ) * N ≤ Co * lam n * (N / N ^ a * ((Nat.log 2 n : ℝ) + 2)) * N := by
      apply mul_le_mul_of_nonneg_right _ hN0.le
      exact mul_le_mul_of_nonneg_left hell (by positivity)
    have e2 : Cf * lam n * ((n / t : ℕ) : ℝ) * N ≤ Cf * lam n * (N / N ^ a) * N := by
      apply mul_le_mul_of_nonneg_right _ hN0.le
      exact mul_le_mul_of_nonneg_left hdiv (by positivity)
    have e3 : Co * lam n * (N / N ^ a * ((Nat.log 2 n : ℝ) + 2)) * N + Cf * lam n * (N / N ^ a) * N
        = lam n * P * (Co * ((Nat.log 2 n : ℝ) + 2) + Cf) := by
      rw [← hq]; ring
    linarith
  have hcc : 0 ≤ lam n * P * (Co * ((Nat.log 2 n : ℝ) + 2) + Cf) := by positivity
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hT3 : (((c * (Nat.log 2 n + 1) : ℕ)) : ℝ) * (Co * lam n * ell n t * N + Cf * lam n * ((n / t : ℕ) : ℝ) * N) ≤
      ((c : ℝ) * ((Nat.log 2 n : ℝ) + 1)) * (lam n * P * (Co * ((Nat.log 2 n : ℝ) + 2) + Cf)) := by
    push_cast
    refine mul_le_mul le_rfl hT2 ?_ (by positivity)
    have : 0 ≤ Co * lam n * (ell n t : ℝ) * N + Cf * lam n * ((n / t : ℕ) : ℝ) * N := by positivity
    exact this
  have h2γ : 0 ≤ Cx * 2 ^ γ := by positivity
  set L : ℝ := (Nat.log 2 n : ℝ) with hL
  set u : ℝ := lam n * P with hu
  have hu0 : 0 ≤ u := by positivity
  have k1 : (L + 1) * (Co * (L + 2) + Cf) ≤ (Co + Cf) * (L + 2) ^ 2 := by
    obtain ⟨a1, a2, -⟩ := aux_arith hLpos
    have b1 := mul_le_mul_of_nonneg_left a1 hCo
    have b2 := mul_le_mul_of_nonneg_left a2 hCf
    calc (L + 1) * (Co * (L + 2) + Cf) = Co * ((L + 1) * (L + 2)) + Cf * (L + 1) := by ring
      _ ≤ Co * (L + 2) ^ 2 + Cf * (L + 2) ^ 2 := add_le_add b1 b2
      _ = _ := by ring
  have k2 : Cx * 2 ^ γ ≤ Cx * 2 ^ γ * (c * (L + 2) ^ 2) := by
    have h2 : (1 : ℝ) ≤ (L + 2) ^ 2 := one_le_pow₀ (by linarith)
    have h3 : (1 : ℝ) ≤ c * (L + 2) ^ 2 := one_le_mul_of_one_le_of_one_le hcR h2
    have := mul_le_mul_of_nonneg_left h3 h2γ
    linarith
  push_cast at hT3
  calc _ ≤ Cx * lam n * 2 ^ γ * P + (c * (L + 1)) * (lam n * P * (Co * (L + 2) + Cf)) := by
        have := add_le_add hT1 hT3
        push_cast
        rw [← hN]
        linarith
    _ = u * (Cx * 2 ^ γ + c * ((L + 1) * (Co * (L + 2) + Cf))) := by rw [hu]; ring
    _ ≤ u * ((Cx * 2 ^ γ + Co + Cf) * c * (L + 2) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hu0
        have := mul_le_mul_of_nonneg_left k1 (by linarith : (0:ℝ) ≤ c)
        have h4 : (0 : ℝ) ≤ c * (L + 2) ^ 2 := by positivity
        nlinarith
    _ = _ := by rw [hu]



/-- Non-vacuity: the hypotheses hold together (`γ = 0`, all cost functions `0`, `n = 2`, `t = 2`, `c = 3`, no levels),
and the bound is attained with the value `0`. -/
theorem total_costN_depth_content :
    ∃ (n t c : ℕ) (levels : List (List (List ℕ))), 1 ≤ c ∧ 2 ≤ n ∧
      t = ⌈(n : ℝ) ^ (1 / (1 + (0 : ℝ)))⌉₊ ∧ levels.length ≤ c * (Nat.log 2 n + 1) ∧
      (∀ lv ∈ levels, ValidLevel n t lv) ∧
      algCostN (fun _ _ => 0) (fun _ _ _ => 0) (fun _ => 0) n t levels = 0 := by
  refine ⟨2, 2, 3, [], by norm_num, le_rfl, ?_, by simp, by simp, ?_⟩
  · norm_num
  · simp [algCostN]

/-- The bound needs the cost hypotheses: with an extraction cost larger than `C_x lam n n t^γ` the total cost exceeds
the right-hand side (here `lam = 1`, `C_x = C_o = C_f = 0`, `ext n t = n^2`, no levels). -/
theorem total_costN_depth_needs_extraction :
    ∃ (n t : ℕ), 2 ≤ n ∧ t = ⌈(n : ℝ) ^ (1 / (1 + (0 : ℝ)))⌉₊ ∧
      ¬ (algCostN (fun n _ => (n : ℝ) ^ 2) (fun _ _ _ => 0) (fun _ => 0) n t [] ≤
        (1 : ℝ) * (n : ℝ) ^ (1 + (0 : ℝ) / (1 + 0)) * ((0 * 2 ^ (0 : ℝ) + 0 + 0) * (1 : ℝ) * ((Nat.log 2 n : ℝ) + 2) ^ 2)) := by
  refine ⟨2, 2, le_rfl, by norm_num, ?_⟩
  simp [algCostN]

end Targets
