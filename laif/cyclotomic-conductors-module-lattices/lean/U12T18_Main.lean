import Mathlib
import CycC
import CycD
import CycG

/-!
# Theorem 18: Module-LWE, Module-SIS and NTRU over `Z[ζ_p]`

For every prime `p ≥ 5`: Theorems 10 and 11 hold for the conductor `p` with the algorithm of Theorem 15 and
`ν'_p = ν_p`. Explicit parts: `γ0 ν_p > 2`, the bound on `q` in Theorem 10(d), the range of `γ0`, the factor
`ν_p/ν'_p = 1`, and the constants `τ_p`, `ν_p`, `μ_p`, `c̃ = 2p`. The transfer of Theorems 10 and 11 from the
filtration algorithm is a named hypothesis (`CycD.FiltrationTransfer`).
-/

namespace U12T18

open CycD

/-- `ν_p = (p^{(p-2)/(p-1)}/(p-1))^{1/2}`. -/
noncomputable def nuP (p : ℕ) : ℝ := Real.sqrt (nu2 p)
/-- `τ_p = (p/(p-1))^{1/2}`. -/
noncomputable def tauP (p : ℕ) : ℝ := Real.sqrt (tau2 p)
/-- `μ_p = (2(p-1)/p)^{1/2}`. -/
noncomputable def muP (p : ℕ) : ℝ := Real.sqrt (mu2 p)

lemma nu2_pos (p : ℕ) (h : 2 ≤ p) : 0 < nu2 p := by
  have : (1 : ℝ) < p := by exact_mod_cast h
  unfold nu2
  have : (0:ℝ) < (p:ℝ) - 1 := by linarith
  positivity

lemma tau2_pos (p : ℕ) (h : 2 ≤ p) : 0 < tau2 p := by
  have : (1 : ℝ) < p := by exact_mod_cast h
  unfold tau2
  have : (0:ℝ) < (p:ℝ) - 1 := by linarith
  positivity

/-- `ν_p² ≤ 1`: `p^{(p-2)/(p-1)} ≤ p - 1`. -/
lemma nu2_le_one (p : ℕ) (h : 3 ≤ p) : nu2 p ≤ 1 := by
  have hp : (3 : ℝ) ≤ p := by exact_mod_cast h
  have h1 : (0:ℝ) < (p:ℝ) - 1 := by linarith
  have h0 : (0:ℝ) < p := by linarith
  unfold nu2
  rw [div_le_one h1]
  -- p^{(p-2)/(p-1)} = p / p^{1/(p-1)}
  have e : (p:ℝ) ^ (((p:ℝ) - 2) / ((p:ℝ) - 1)) = p / (p:ℝ) ^ (1 / ((p:ℝ) - 1)) := by
    rw [eq_div_iff (by positivity), ← Real.rpow_add h0]
    have : ((p:ℝ) - 2) / ((p:ℝ) - 1) + 1 / ((p:ℝ) - 1) = 1 - 0 := by field_simp; ring
    rw [this]; simp
  rw [e, div_le_iff₀ (by positivity)]
  -- need p ≤ (p-1) * p^{1/(p-1)}; i.e. p/(p-1) ≤ p^{1/(p-1)}
  set x := (p:ℝ) ^ (1 / ((p:ℝ) - 1)) with hx
  have hxn : x ^ (p - 1) = p := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul h0.le]
    have : (1 / ((p:ℝ) - 1)) * ((p - 1 : ℕ) : ℝ) = 1 := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ p)]
      field_simp
    rw [this, Real.rpow_one]
  have hx0 : 0 < x := by positivity
  -- (p/(p-1))^(p-1) ≤ e < 3 ≤ p = x^(p-1), so p/(p-1) ≤ x
  have hq : (p:ℝ) / ((p:ℝ) - 1) = 1 + 1 / (((p - 1 : ℕ) : ℝ)) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ p)]
    field_simp; ring
  have hexp : (1 + 1 / (((p - 1 : ℕ) : ℝ))) ^ (p - 1) ≤ Real.exp 1 := by
    have hn : (0:ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
    calc (1 + 1 / (((p - 1 : ℕ) : ℝ))) ^ (p - 1)
        ≤ (Real.exp (1 / (((p - 1 : ℕ) : ℝ)))) ^ (p - 1) :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (((p - 1 : ℕ) : ℝ)))]) _
      _ = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; congr 1; field_simp
  have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
  have hlt : (p:ℝ) / ((p:ℝ) - 1) ≤ x := by
    by_contra hc
    push_neg at hc
    have : x ^ (p - 1) < (1 + 1 / (((p - 1 : ℕ) : ℝ))) ^ (p - 1) := by
      rw [← hq]
      exact pow_lt_pow_left₀ hc hx0.le (by omega)
    rw [hxn] at this
    linarith
  rw [div_le_iff₀ h1] at hlt
  linarith

lemma nuP_pos (p : ℕ) (h : 2 ≤ p) : 0 < nuP p := Real.sqrt_pos.2 (nu2_pos p h)
lemma tauP_pos (p : ℕ) (h : 2 ≤ p) : 0 < tauP p := Real.sqrt_pos.2 (tau2_pos p h)

lemma nuP_le_one (p : ℕ) (h : 3 ≤ p) : nuP p ≤ 1 := by
  unfold nuP; rw [Real.sqrt_le_one]; exact nu2_le_one p h

/-- `τ_p / ν_p = p^{1/(2(p-1))}`. -/
lemma tauP_div_nuP (p : ℕ) (h : 2 ≤ p) :
    tauP p / nuP p = (p : ℝ) ^ (1 / (2 * ((p : ℝ) - 1))) := by
  unfold tauP nuP
  rw [← Real.sqrt_div (tau2_pos p h).le, tau2_div_nu2 p h, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  congr 1; field_simp

/-- **Theorem 18** (Module-LWE, Module-SIS and NTRU over `Z[ζ_p]`), `p ≥ 5` prime.
The filtration algorithm of Theorem 15 holds for `p` (from the named specifications `FamilyPrim` of the
primitives), Theorems 10 and 11 hold for `p` through the transfer hypothesis, and with `ν'_p = ν_p`:
(i) `τ_p² = p/(p-1)`, `ν_p² = p^{(p-2)/(p-1)}/(p-1) = rd_K/n`, `τ_p/ν_p = p^{1/(2(p-1))}`, `μ_p² = 2(p-1)/p`,
`μ_p τ_p = √2`; the power-basis Gram matrix is `(1+1/n) I - J/n` with top eigenvalue `τ_p²` and inverse
`(I+J) n/(n+1)` of diagonal `2n/(n+1)`;
(ii) `ν_p ≤ 1` and `ν_p/ν'_p = 1` for `ν'_p = ν_p`;
(iii) for `γ0 ∈ [2.1/ν_p, 2.12/ν_p]`: `γ0 ν_p > 2` and `√2 γ0 ν_p < 3`; and for `d = m`, `k = d + m`, `n = p-1`
and every modulus `q` with `4·10⁴ (ln n + 2)⁴ ≤ q` and `18 (τ_p/ν_p²)² d σ² n ≤ q`, the bound
`3 τ_p σ (kn)^{1/2}/ν_p² ≤ q^{m/k}` of Theorem 10(d) (and the large-modulus bound). -/
theorem theorem18_full (Tw : ℕ → ℕ → CycG.Tower) (C : ℝ) (C1 : ℕ) (hC : 1 ≤ C) (hC1 : 1 ≤ C1)
    (hF : CycG.FamilyPrim Tw C C1) (Thm1011 : ℕ → Prop)
    (hT : FiltrationTransfer (CycG.FiltAlg Tw C C1) Thm1011)
    (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) :
    CycG.FiltAlg Tw C C1 p ∧ Thm1011 p ∧
    (tauP p) ^ 2 = (p : ℝ) / ((p : ℝ) - 1) ∧
    (nuP p) ^ 2 = NumberField.rootDiscr (CyclotomicField p ℚ) / ((p : ℝ) - 1) ∧
    (nuP p) ^ 2 = (p : ℝ) ^ (((p : ℝ) - 2) / ((p : ℝ) - 1)) / ((p : ℝ) - 1) ∧
    tauP p / nuP p = (p : ℝ) ^ (1 / (2 * ((p : ℝ) - 1))) ∧
    (muP p) ^ 2 = 2 * ((p : ℝ) - 1) / p ∧ muP p * tauP p = Real.sqrt 2 ∧
    (∀ x : Fin (p - 1) → ℚ, x ⬝ᵥ (powGram (p - 1)).mulVec x ≤
      (1 + 1 / (((p - 1 : ℕ)) : ℚ)) * ∑ i, x i * x i) ∧
    (∃ x : Fin (p - 1) → ℚ, x ≠ 0 ∧ (powGram (p - 1)).mulVec x = (1 + 1 / (((p - 1 : ℕ)) : ℚ)) • x) ∧
    powGram (p - 1) * ((((p - 1 : ℕ) : ℚ) / ((p - 1 : ℕ) + 1)) • (1 + J (p - 1))) = 1 ∧
    (∀ i : Fin (p - 1), ((((p - 1 : ℕ) : ℚ) / ((p - 1 : ℕ) + 1)) • (1 + J (p - 1))) i i
      = 2 * ((p - 1 : ℕ) : ℚ) / (((p - 1 : ℕ) : ℚ) + 1)) ∧
    (0 < nuP p ∧ nuP p ≤ 1 ∧ nuP p / nuP p = 1) ∧
    (∀ γ0 : ℝ, 2.1 / nuP p ≤ γ0 → γ0 ≤ 2.12 / nuP p →
      2 < γ0 * nuP p ∧ Real.sqrt 2 * (γ0 * nuP p) < 3) ∧
    (∀ (d m : ℕ) (q σ : ℝ), 1 ≤ d → m = d → 0 ≤ σ →
      4 * 10 ^ 4 * (Real.log ((p - 1 : ℕ) : ℝ) + 2) ^ 4 ≤ q →
      18 * (tauP p / (nuP p * nuP p)) ^ 2 * d * σ ^ 2 * ((p - 1 : ℕ) : ℝ) ≤ q →
      2 * (10 * (Real.log ((p - 1 : ℕ) : ℝ) + 2)) ^ (d + m) ≤ q ^ (((d : ℝ) * m) / ((d + m : ℕ) : ℝ)) ∧
      3 * tauP p * σ * Real.sqrt (((d + m : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ)) / (nuP p * nuP p) ≤
        q ^ ((m : ℝ) / ((d + m : ℕ) : ℝ))) := by
  have h2 : 2 ≤ p := by omega
  have h3 : 3 ≤ p := by omega
  obtain ⟨hA, hT', htau, hnu, -, hmu⟩ := CycG.theorem18_algorithm Tw C C1 hC hC1 hF Thm1011 hT p h5
  have h18 := CycD.theorem18 (CycG.FiltAlg Tw C C1) Thm1011 hT
    (fun q hq h5q k => CycG.primeConductorAlgorithm_of_family Tw C C1 hC hC1 hF q k _ hq h5q le_rfl) p h5
  obtain ⟨-, -, hq1, hq2, hq3, hq4, -, -, -⟩ := h18
  have hnu0 := nuP_pos p h2
  have hnu1 := nuP_le_one p h3
  refine ⟨hA, hT', ?_, ?_, ?_, tauP_div_nuP p h2, ?_, ?_, hq1, hq2, hq3, hq4,
    ⟨hnu0, hnu1, div_self hnu0.ne'⟩, ?_, ?_⟩
  · unfold tauP; rw [Real.sq_sqrt (tau2_pos p h2).le]; rfl
  · unfold nuP; rw [Real.sq_sqrt (nu2_pos p h2).le]; exact hnu
  · unfold nuP; rw [Real.sq_sqrt (nu2_pos p h2).le]; rfl
  · unfold muP; rw [Real.sq_sqrt]; · rfl
    unfold mu2
    have : (1:ℝ) < p := by exact_mod_cast (by omega : 1 < p)
    apply div_nonneg <;> linarith
  · unfold muP tauP
    rw [← Real.sqrt_mul]; · rw [mu2_mul_tau2 p h2]
    unfold mu2
    have : (1:ℝ) < p := by exact_mod_cast (by omega : 1 < p)
    apply div_nonneg <;> linarith
  · intro γ0 h1 h2'
    have := CycC.theorem10d_numerics γ0 (nuP p) hnu0 h1 h2' 0 0 2 le_rfl
    exact ⟨this.1, this.2.1⟩
  · intro d m q σ hd hm hσ hq1 hq2
    have hn : 1 ≤ p - 1 := by omega
    exact CycC.theorem10d_q_conditions (p - 1) d m hn hd hm q σ (tauP p) (nuP p) (nuP p) hσ
      (tauP_pos p h2).le hnu0 hnu0 hq1 hq2

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- Non-vacuity of Theorem 18: the hypotheses hold for `p = 5` with the identity tower family and
`Thm1011 := FiltAlg`, so the full conclusion holds there; without the range of `γ0` the inequality `γ0 ν_p > 2`
fails (`γ0 = 0`); without the transfer hypothesis the conclusion `Thm1011 p` fails for `Thm1011 := False`. -/
theorem theorem18_full_content :
    (CycG.FiltAlg (fun _ _ => CycG.idTower) 1 1 5 ∧ (nuP 5 ≤ 1 ∧ nuP 5 / nuP 5 = 1)) ∧
    ¬ (2 < (0 : ℝ) * nuP 5) ∧
    ¬ FiltrationTransfer (CycG.FiltAlg (fun _ _ => CycG.idTower) 1 1) (fun _ => False) := by
  refine ⟨?_, by simp, ?_⟩
  · have h := theorem18_full (fun _ _ => CycG.idTower) 1 1 le_rfl le_rfl
      (CycG.content_familyPrim 1 le_rfl).1 (CycG.FiltAlg (fun _ _ => CycG.idTower) 1 1) (fun _ h => h) 5
      (by norm_num)
    exact ⟨h.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2⟩
  · intro h
    have h5 : CycG.FiltAlg (fun _ _ => CycG.idTower) 1 1 5 :=
      (CycG.content_theorem18).1.1
    exact h 5 h5

end U12T18

#print axioms U12T18.theorem18_full
#print axioms U12T18.theorem18_full_content
#print axioms U12T18.nu2_le_one
#print axioms U12T18.tauP_div_nuP
