import Mathlib
import U12A9_Final
import U12A1_Main
import U12A2_NonVac
import U12A8_NonVac
import U12Y5_NonVac

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# Non-vacuity and failing cases

Concrete non-vacuity instances and failing cases for the bridges, the five named statements,
`theorem10a_final`, `theorem10a_4dvd_final`, `theorem10c_final`, and `theorem18_final`.
-/

open scoped NumberField
open CycA U12A1 MeasureTheory

namespace U12A9

/-- Concrete conjunction showing that each of the five named statements of `U12A1_Hyp` is
individually non-vacuous at concrete lattices (`ℤ`, `ℤ²` with norms `1` and `16`). -/
theorem named_statements_instance :
    PoissonAt Z1 ∧ ReverseMinkowskiAt Z1 ∧ CanonSpecAt Z2d ∧ Cor112At Z2d C0 (3 / 2) ∧
    (∃ f : Z2d.Λ →ₗ[ℤ] Z1.Λ, (∀ x, Z1.B (f x) (f x) ≤ Z2d.B x x) ∧
      detSq Z1 (LinearMap.range f) ≤ detSq Z2d ⊤ / detSq Z2d (LinearMap.ker f) ∧
      IsPrim (LinearMap.ker f)) ∧
    (∃ W : Submodule ℤ Z1.Λ, rkL Z1 W = rkL Z1 ⊤ ∧ detSq Z1 ⊤ < detSq Z1 W) :=
  U12A1.named_statements_nonvacuous

private lemma one_le_rho_top (L : EucLat) (s : ℝ) : 1 ≤ rho L s ⊤ := by
  have h0 : ENNReal.ofReal (Real.exp (-Real.pi * (L.B 0 0 : ℝ) / s ^ 2)) ≤ rho L s ⊤ := by
    let x0 : (⊤ : Set L.Λ) := ⟨0, Set.mem_univ (0 : L.Λ)⟩
    exact ENNReal.le_tsum (f := fun x : (⊤ : Set L.Λ) =>
      ENNReal.ofReal (Real.exp (-Real.pi * (L.B x.1 x.1 : ℝ) / s ^ 2))) x0
  have hB0 : L.B 0 0 = 0 := map_zero (L.B 0)
  have h1 : ENNReal.ofReal (Real.exp (-Real.pi * (L.B 0 0 : ℝ) / s ^ 2)) = 1 := by
    rw [hB0, Rat.cast_zero, mul_zero, zero_div, Real.exp_zero, ENNReal.ofReal_one]
  rw [← h1]
  exact h0

/-- Concrete evaluation of the mass bridges and `nd_LamA_eq` at `c = 3`, `d = m = 1`, `q = 2`,
`A = 0`, `ω2 = 1`, `lam = 1`, showing both series agree and are at least `1`. -/
theorem bridges_nonvac_c3 :
    let A0 : Matrix (Fin 1) (Fin 1) (U12A4.Rq (Targets.Kc 3) 2) := 0
    U12A4.massA 3 (Targets.Kc 3) 2 A0 ((1 : ℚ) : ℝ) 1 =
      rho (concreteLatA 3 (Targets.Kc 3) 2 (1 : ℚ) one_pos A0) 1 ⊤ ∧
    1 ≤ U12A4.massA 3 (Targets.Kc 3) 2 A0 ((1 : ℚ) : ℝ) 1 ∧
    U12A4.massIdeal 3 (Targets.Kc 3) ⊤ 1 =
      rho (U12A2.idealLat 3 (Targets.Kc 3) ⊤ top_ne_bot) 1 ⊤ ∧
    1 ≤ U12A4.massIdeal 3 (Targets.Kc 3) ⊤ 1 ∧
    nd (concreteLatA 3 (Targets.Kc 3) 2 (1 : ℚ) one_pos A0) ⊤ =
      CycC.nu 3 * U12XT10.lamq (Real.sqrt ((1 : ℚ) : ℝ)) 2 1 1 (1 + 1) := by
  intro A0
  refine ⟨massA_eq_rho 3 (Targets.Kc 3) 2 A0 1 one_pos 1, ?_,
    massIdeal_eq_rho 3 (Targets.Kc 3) ⊤ top_ne_bot 1, ?_,
    nd_LamA_eq 3 (Targets.Kc 3) 2 (Nat.succ_pos 1) Nat.zero_lt_two A0 1 one_pos⟩
  · rw [massA_eq_rho 3 (Targets.Kc 3) 2 A0 1 one_pos 1]
    exact one_le_rho_top _ 1
  · rw [massIdeal_eq_rho 3 (Targets.Kc 3) ⊤ top_ne_bot 1]
    exact one_le_rho_top _ 1

/-- Non-vacuity of the numeric parameters of `theorem10a_final` (and `theorem10a_4dvd_final`) at
`c = 31`, `d = m = 1`, `q = 100000007` prime, `η = 1`, `B0 = 1`, `p0 = 0`, with failure bound
strictly below `1`. -/
theorem theorem10a_final_nonvac :
    ∃ q : ℕ, q.Prime ∧ ∃ _ : NeZero q, ∃ α σe : ℝ,
      2 ≤ (q : ℝ) ∧ 0 < σe ∧ 2 < 3 * (1 : ℝ) ∧ σe = α * q ∧
      α ≤ 1 * (q : ℝ) ^ (-((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) /
        ((2 : ℝ) ^ (1 : ℝ) * 3 * 1 * Real.sqrt (((2 * U12A8.nn 31 (CyclotomicField 31 ℚ) : ℕ) : ℝ))) ∧
      U12A8.LargeModulus 31 (CyclotomicField 31 ℚ) q (d := 1) (m := 1) 1 ∧
      0 ≤ 3 * Real.exp (2 * ((0 : ℕ) : ℝ)) * Real.log (2 * q) ∧
      ENNReal.ofReal (7 * Real.exp (2 * ((0 : ℕ) : ℝ)) * (3 / 2) ^ 2 * Real.log (2 * q) *
          Real.exp (-1 / 5 * (U12A8.nn 31 (CyclotomicField 31 ℚ) : ℝ)))
        + ENNReal.ofReal (Real.exp (-(1 ^ 2 * (((2 * U12A8.nn 31 (CyclotomicField 31 ℚ) : ℕ) : ℝ)) / 1 ^ 4)))
        + ENNReal.ofReal 0 < 1 :=
  U12A8.theorem10a_arith_instance

/-- Non-vacuity of the structure hypotheses of `theorem10c_final` at `c = 3`, `q = 5`, `d = m = 1`
with Rademacher coefficients. -/
theorem theorem10c_final_nonvac :
    Nat.Prime 5 ∧ 3 ≤ 3 ∧
    IsProbabilityMeasure (U12A8.mu 3 U12A8.K3 5 1 1 (fun _ _ => U12A8.rad) (fun _ _ => U12A8.rad)) ∧
    (U12A8.rad {x : ℤ | 1 * 1 < |((x : ℤ) : ℝ)|} = 0) ∧
    (1 : ℝ) * 1 ≤ (1 / Real.sqrt ((U12A8.nn 3 U12A8.K3 : ℕ) : ℝ)) *
      Real.sqrt (((5 : ℕ) : ℝ) / ((U12A8.nn 3 U12A8.K3 : ℕ) : ℝ)) ∧
    (∫ x : ℤ, ((x : ℤ) : ℝ) ^ 2 ∂U12A8.rad ≤ 1 ^ 2) ∧
    (∫ v : ℤ × ZMod 5, (((v.1 + (fun _ : ZMod 5 => (0 : ℤ)) v.2 : ℤ) : ℝ)) ^ 2
      ∂(U12A8.rad.prod (U12A8.uq 5)) ≤ 1 ^ 2) ∧
    (U12A8.rad {x : ℤ | ∃ y : ZMod 5, 1 * 1 < |(((x + (fun _ : ZMod 5 => (0 : ℤ)) y : ℤ)) : ℝ)|} = 0) ∧
    U12A8.NormBound1P 3 U12A8.K3 (Real.sqrt ((U12A8.nn 3 U12A8.K3 : ℕ) : ℝ)) ∧ (1 : ℝ) * 1 ≤ 1 :=
  U12A8.theorem10c_structure_instance

/-- Non-vacuity of `theorem18_final` at `p = 5`: `5` is prime, `5 ≥ 5`, `4 ∤ 5`, `ConstantsP 5`
holds, `U12Y5.inst5` is a concrete module-lattice instance of conductor `5`, and given the five
named statements an oracle satisfying `Spec (fun _ _ => 1)` exists and satisfies the conclusion of
`theorem18_final`. -/
theorem theorem18_final_nonvac :
    Nat.Prime 5 ∧ 5 ≤ 5 ∧ ¬ 4 ∣ 5 ∧ U12Y5.ConstantsP 5 ∧
    (U12Y5.inst5.r = 4) ∧
    (PoissonFacts → ReverseMinkowski → Cor112 → Lemma105 → CanonSpec →
      ∃ O : U12Y5.FiltOracle 5, O.Spec (fun _ _ => 1) ∧
        U12Y5.Thm1011 5 (thm1011Args_p 5 le_rfl) O (fun _ _ => 1) ∧
        ¬ 4 ∣ 5 ∧ U12Y5.ConstantsP 5) := by
  refine ⟨by norm_num, le_rfl, (U12Y5.p_not_dvd4 5 le_rfl).1, U12Y5.constants_p 5 le_rfl, rfl, ?_⟩
  intro hP hRM h112 h105 hcan
  obtain ⟨O, hO⟩ := U12Y5.spec_satisfiable (fun L => (hcan L).1) 5
  exact ⟨O, hO, theorem18_final 5 le_rfl O (fun _ _ => 1) hO hP hRM h112 h105 hcan⟩

/-- Failing case for canonical filtration: the chain `0 < ℤ²` on `Z2d` (norms `1` and `16`) is not
canonical, and produces a strictly different sublattice `Xle` at `λ = 3/2` than the canonical chain
`C0`, so the canonical-chain condition cannot be dropped. -/
theorem failing_noncanon_chain :
    let Cbad : Chain Z2d := ⟨1, fun i => if i = 0 then ⊥ else ⊤⟩
    ¬ IsCanonChain Z2d Cbad ∧ Xle Z2d Cbad (3 / 2) ≠ Xle Z2d C0 (3 / 2) := by
  intro Cbad
  refine ⟨U12A1.chain_not_canonical, ?_⟩
  have hC0 : Xle Z2d C0 (3 / 2) = U12A1.L1 :=
    U12A1.Xle_C0 (3 / 2) (by norm_num) (by norm_num)
  have hnd_top : nd Z2d ⊤ = 2 := by
    rw [nd, U12A1.detSq_Z2d_top, U12A1.rkL_Z2d_top]
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h16, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show ((4 : ℕ) : ℝ) * (1 / (2 * ((2 : ℕ) : ℝ))) = 1 by norm_num, Real.rpow_one]
  have hidx : XleIdx Z2d Cbad (3 / 2) = 0 := by
    have hle : XleIdx Z2d Cbad (3 / 2) ≤ 1 := XleIdx_le Z2d Cbad (3 / 2)
    rcases XleIdx_spec Z2d Cbad (3 / 2) with h0 | h1
    · exact h0
    · have hcases : XleIdx Z2d Cbad (3 / 2) = 0 ∨ XleIdx Z2d Cbad (3 / 2) = 1 := by omega
      rcases hcases with h0 | h1'
      · exact h0
      · rw [h1'] at h1
        have h1'' : ndQ Z2d ⊥ ⊤ ≤ 3 / 2 := h1
        rw [ndQ_bot, hnd_top] at h1''
        norm_num at h1''
  have hCbad : Xle Z2d Cbad (3 / 2) = ⊥ := by
    unfold Xle
    rw [hidx]
    rfl
  rw [hCbad, hC0]
  exact U12A1.bot_lt_L1.ne

/-- Failing cases for the numeric hypotheses: large modulus fails at `q = 2, d = m = 1`; for
`n = 2` the failure bound exceeds `1`; for Theorem 10(c) a coefficient at `2` violates the small
secret bound; and for Theorem 18 `p = 4` fails both primality and `4 ∤ p`. -/
theorem failing_numeric_hypotheses :
    (¬ U12A8.LargeModulus 31 (Targets.Kc 31) 2 (d := 1) (m := 1) 1) ∧
    (∀ k w : ℕ, 2 ≤ k → ∀ q η : ℝ, 2 ≤ q → 0 < η → η ≤ 1 →
      1 ≤ 7 * Real.exp (2 * w) * (3 / 2 : ℝ) ^ k * Real.log (2 * q) *
        Real.exp (-η / 5 * (2 : ℕ))) ∧
    (∀ X : ℝ, (Measure.dirac (2 : ℤ)) {x : ℤ | X < |((x : ℤ) : ℝ)|} = 0 →
      ¬ X ≤ (1 / Real.sqrt ((U12A8.nn 3 U12A8.K3 : ℕ) : ℝ)) *
        Real.sqrt (((5 : ℕ) : ℝ) / ((U12A8.nn 3 U12A8.K3 : ℕ) : ℝ))) ∧
    (¬ Nat.Prime 4 ∧ 4 ∣ 4) :=
  ⟨U12A8.theorem10a_needs_large_modulus 31 (Targets.Kc 31) 1 le_rfl,
   U12A8.bound_trivial_small_n,
   U12A8.theorem10c_needs_norm,
   ⟨by norm_num, dvd_refl 4⟩⟩

end U12A9
