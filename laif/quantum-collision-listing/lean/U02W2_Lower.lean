import U02W2_Model
import U02C9Q_Main

/-!
# The Corollary 2 lower bound for every quantum query algorithm

The lower bound of Corollary 2 holds in the standard model `QuantAdm`, given the published quantum lower
bound for finding collisions, in the form `U02C9Q.H_LZ_Q`.
-/

namespace U02W2

open Finset U02C2 U02C9Q

/-- `ZeroQuery` is preserved under restriction to the parameter regime. -/
theorem zeroQuery_regRestrict_model {Adm : AlgModel} (hZ : ZeroQuery Adm) :
    ZeroQuery (regRestrict Adm) :=
  U02C9Q.zeroQuery_regRestrict hZ

/-- On the Corollary 2 parameter restriction `regRestrict Adm`, the quantum lower bound `H_LZ_Q Adm` and
`ZeroQuery Adm` give the fixed-probability collision lower bound over `N ≥ 100000`, absorbing `M < M₀`
into the constant via `ZeroQuery`. -/
theorem fixedProb_regRestrict_model {Adm : AlgModel}
    (hQ : H_LZ_Q Adm) (hZ : ZeroQuery Adm) :
    ∃ c₀ : ℝ, LiuZhandry (regRestrict Adm) c₀ := by
  obtain ⟨c, hc, M₀, hbound⟩ := hQ
  set M₁ : ℕ := max M₀ 1
  have hM1 : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast le_max_right M₀ 1
  have hM1pos : (0 : ℝ) < (M₁ : ℝ) := lt_of_lt_of_le zero_lt_one hM1
  refine ⟨min c (1 / (4 * (M₁ : ℝ))), lt_min hc (by positivity), ?_⟩
  intro N M _ j T law hN hj hNM hjM hA hs
  have hX : 0 ≤ (j : ℝ) ^ ((2 : ℝ) / 3) * (M : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  by_cases hM : M₀ ≤ M
  · obtain ⟨K, hreg⟩ := hA.2 hN
    have hjsq : (j : ℝ) ≤ Real.sqrt (M : ℝ) := reg_le_sqrt_M_of_mul_le hreg hjM
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hX).trans
      (hbound N M j T law hM hj hjsq hA.1 hs)
  · push Not at hM
    have hT1 : 1 ≤ T := by
      by_contra hT
      have hT0 : T = 0 := by omega
      subst hT0
      have hcst := hZ N M law hA.1
      have heq : law = fun _ => law (fun _ => ⟨0, NeZero.pos M⟩) := funext fun g => hcst _ _
      rw [heq] at hs
      have hle := succProb_const_le (N := N) (M := M) hj (law (fun _ => ⟨0, NeZero.pos M⟩))
      have hNr : (100000 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hN.trans hNM
      have hinv : 1 / (M : ℝ) ≤ 1 / 100000 := one_div_le_one_div_of_le (by norm_num) hNr
      linarith
    have hMM1 : M ≤ M₁ := hM.le.trans (le_max_left M₀ 1)
    have hjM' : j * M ≤ (4 * M) * M := by
      have hsq : N ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hNM 2
      have h4 : 4 * N ^ 2 ≤ (4 * M) * M := by
        calc 4 * N ^ 2 ≤ 4 * M ^ 2 := Nat.mul_le_mul_left 4 hsq
          _ = (4 * M) * M := by ring
      exact hjM.trans h4
    have hj4M : j ≤ 4 * M := Nat.le_of_mul_le_mul_right hjM' (NeZero.pos M)
    have hj4M1 : j ≤ 4 * M₁ := by omega
    have hjr : (j : ℝ) ≤ 4 * (M₁ : ℝ) := by exact_mod_cast hj4M1
    have hMr : (M : ℝ) ≤ 4 * (M₁ : ℝ) := by
      have : (M : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hMM1
      linarith
    have h1 : (j : ℝ) ^ ((2 : ℝ) / 3) ≤ (4 * (M₁ : ℝ)) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hjr (by norm_num)
    have h2 : (M : ℝ) ^ ((1 : ℝ) / 3) ≤ (4 * (M₁ : ℝ)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hMr (by norm_num)
    have hprod : (j : ℝ) ^ ((2 : ℝ) / 3) * (M : ℝ) ^ ((1 : ℝ) / 3) ≤ 4 * (M₁ : ℝ) := by
      calc (j : ℝ) ^ ((2 : ℝ) / 3) * (M : ℝ) ^ ((1 : ℝ) / 3)
          ≤ (4 * (M₁ : ℝ)) ^ ((2 : ℝ) / 3) * (4 * (M₁ : ℝ)) ^ ((1 : ℝ) / 3) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (4 * (M₁ : ℝ)) ^ ((2 : ℝ) / 3 + (1 : ℝ) / 3) :=
            (Real.rpow_add (by positivity) _ _).symm
        _ = 4 * (M₁ : ℝ) := by
            rw [show ((2 : ℝ) / 3 + (1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one]
    have hT1r : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
    calc min c (1 / (4 * (M₁ : ℝ))) * ((j : ℝ) ^ ((2 : ℝ) / 3) * (M : ℝ) ^ ((1 : ℝ) / 3))
        ≤ (1 / (4 * (M₁ : ℝ))) * ((j : ℝ) ^ ((2 : ℝ) / 3) * (M : ℝ) ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hX
      _ ≤ (1 / (4 * (M₁ : ℝ))) * (4 * (M₁ : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = 1 := one_div_mul_cancel (by positivity : (0 : ℝ) < 4 * (M₁ : ℝ)).ne'
      _ ≤ (T : ℝ) := hT1r


/-- Corollary 2 lower bound for every algorithm of the standard quantum query model. -/
theorem cor2_lower_quantum (hQ : H_LZ_Q QuantAdm) : Cor2Lower QuantAdm := by
  obtain ⟨c₀, hLZ⟩ := fixedProb_regRestrict_model hQ quantAdm_zeroQuery
  obtain ⟨c₁, hc₁, hcor⟩ := cor2_lower_of (zeroQuery_regRestrict_model quantAdm_zeroQuery) hLZ
  refine ⟨c₁, hc₁, ?_⟩
  intro N M K T _ law hN hK hKN hM hA hcorr
  exact hcor N M K T law hN hK hKN hM
    ⟨hA, fun hNbig => ⟨K, reg_of_cor2_params hNbig hK hKN hM⟩⟩ hcorr

end U02W2
