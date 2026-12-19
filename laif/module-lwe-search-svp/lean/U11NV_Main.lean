import Mathlib
import U11NV_Lat
import U11N14_Main
import U11N4_NonVac

/-!
# Simultaneous satisfiability of the arithmetic hypotheses of `U11N14.ClosedInst'`

Bundles every numeric hypothesis of `U11N14.ClosedInst'` into `ClosedInstNumHyps` and certifies
the projection via `closedInst'_satisfies_numHyps`. A `ClosedInst'` itself is not constructed at
the parameters below.

Main results:

* `realParams_satisfy`: simultaneous satisfiability of all numeric hypotheses of
  `U11N14.ClosedInst' 1 1 32 par16` at real cyclotomic parameters (`c = 32`, `N = φ(32) = 16`,
  rank-one `d = 1`, `n = 16`, prime `q = 257`, `lat16 = ℤ^16`, `R = 2^15`), together with
  `MlweC.Cond`, the Theorem 5(a) bound `2 √n κ(2) ≤ α q`, accurate initial sampling on a
  nontrivial width interval, and the numeric bounds of `SlotConcLink`, `RoundLinkNP`, and
  `MoMLink`;
* `realParams_satisfy_c16`: simultaneous satisfiability at conductor `c = 16`, `N = φ(16) = 8`,
  rank-two `d = 2`, `n = 16` (`par16_c16`, `lat16_c16`);
* `par8_other_hyps_satisfy`: at `n = 8` (`c = 16`, `N = 8`, rank-one `d = 1`, `par8`, `lat8`),
  every numeric hypothesis of `U11N14.ClosedInst'` except the dimension floor `16 ≤ P.n` of
  `U11N12.H221` holds simultaneously;
* failing cases: `failing_hdim_at_n8` and `failing_ClosedInst'_n8` (`n = 8` violates `16 ≤ n`
  in `H221`), `failing_f0_gt_003` (`f0 > 0.003` violates `hf0_003`), `failing_hIB_violated`
  (`2.1 B d0 > 4^I` violates `hIB`), and `failing_hf0N_violated` (`f0 = 1/1000, N = 121`
  violates `hf0N`).
-/

noncomputable section

open Real

namespace U11NV

/-! ## Bundled numeric hypotheses of `U11N14.ClosedInst'` -/

/-- Conjunction of all numeric and arithmetic hypotheses of `U11N14.ClosedInst' C1 Ce c P`. -/
structure ClosedInstNumHyps (C1 Ce : ℝ) (P : MlweC.Par) [NeZero P.N]
    (X : U11M3.ModLat P) (R : ℕ)
    (r0 hi : ℝ) (N I N1 : ℕ) (θ0 d0 B q0 f0 ε0 ε1 : ℝ)
    (step sOf : ℝ → ℝ) (rMin : ℝ)
    (n_slot N_slot : ℕ) (m' ε' C_near : ℝ) : Prop where
  hR : 0 < R
  hr0 : 0 < r0
  hε1 : 0 ≤ ε1
  hε0_def : ε0 = ε1 / (4 * (U11N9.roundCount
    (MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ)) (P.q : ℝ) r0 : ℝ))
  hstep_eq : step = fun r => 1 / MlweC.sw C1 (MlweC.kappa Ce P) P (r / (P.q : ℝ))
  hrMin_eq : rMin = (P.q : ℝ)
  hθ0 : 0 < θ0
  hd0 : 0 < d0
  hB : 0 < B
  hf0 : 0 < f0
  hf0_003 : f0 ≤ 0.003
  hε0 : 0 < ε0
  hε1_bd : ε0 ≤ 1 / 4
  hIB : 2.1 * B * d0 ≤ 4 ^ I
  hN1 : 2 * Real.log (5 / ε0) / f0 ≤ (N1 : ℝ)
  hq0 : q0 ≤ f0 / 2
  hq0_ge : f0 / 10 ≤ q0
  hdim : U11N12.H221 P.n N f0
  hf0N : 3 * f0 * Real.sqrt (N : ℝ) ≤ 1 / 32
  hspos : ∀ r, rMin ≤ r → 0 < sOf r
  hlo : ∀ r, rMin ≤ r → 1 / sOf r ≤ (P.q : ℝ) * (step r / (P.q : ℝ))
  hDiscr_step : ∀ r, rMin ≤ r →
    ∀ σ, step r / (P.q : ℝ) ≤ σ → σ ≤ hi → U11M7.Discr X R ((P.q : ℝ) * σ)
  hDiscr_sqrt2 : ∀ r, rMin ≤ r → U11M7.Discr X R (Real.sqrt 2 / sOf r)
  hn_slot : 16 ≤ n_slot
  hN_slot : 2 ≤ N_slot
  h2N_slot : 2 * N_slot ≤ n_slot
  hm' : 0 < m'
  hε'pos : 0 < ε'
  hC_near : 100000 ≤ C_near

/-- Every `U11N14.ClosedInst' C1 Ce c P` satisfies `ClosedInstNumHyps`. -/
theorem closedInst'_satisfies_numHyps {C1 Ce : ℝ} {c : ℕ} {P : MlweC.Par}
    (i : U11N14.ClosedInst' C1 Ce c P) :
    letI := i.hN
    letI := i.hS_cnt
    ClosedInstNumHyps C1 Ce P i.X i.R i.r0 i.D.hi i.D.N i.D.I i.D.N1
      i.D.θ0 i.D.d0 i.D.B i.D.q0 i.D.f0 i.D.ε0 i.ε1 i.D.step i.D.sOf i.D.rMin
      i.n_slot i.N_slot i.m' i.ε' i.C_near :=
  letI := i.hN
  letI := i.hS_cnt
  { hR := i.hR
    hr0 := i.hr0
    hε1 := i.hε1
    hε0_def := i.hε0_def
    hstep_eq := i.hstep_eq
    hrMin_eq := i.hrMin_eq
    hθ0 := i.hθ0
    hd0 := i.hd0
    hB := i.hB
    hf0 := i.hf0
    hf0_003 := i.hf0_003
    hε0 := i.hε0
    hε1_bd := i.hε1_bd
    hIB := i.hIB
    hN1 := i.hN1
    hq0 := i.hq0
    hq0_ge := i.hq0_ge
    hdim := i.hdim
    hf0N := i.hf0N
    hspos := i.hspos
    hlo := i.hlo
    hDiscr_step := i.hDiscr_step
    hDiscr_sqrt2 := i.hDiscr_sqrt2
    hn_slot := i.hn_slot
    hN_slot := i.hN_slot
    h2N_slot := i.h2N_slot
    hm' := i.hm'
    hε'pos := i.hε'pos
    hC_near := i.hC_near }

/-- Numeric hypotheses of `U11N14.ClosedInst'` with the `16 ≤ P.n` floor of `H221` omitted,
retaining the two quantitative inequalities `(0.18)^n ≤ f0 / 2` and `N * 2^{-n} ≤ 1 / 32`. -/
structure ClosedInstNumHypsNoDimFloor (C1 Ce : ℝ) (P : MlweC.Par) [NeZero P.N]
    (X : U11M3.ModLat P) (R : ℕ)
    (r0 hi : ℝ) (N I N1 : ℕ) (θ0 d0 B q0 f0 ε0 ε1 : ℝ)
    (step sOf : ℝ → ℝ) (rMin : ℝ)
    (n_slot N_slot : ℕ) (m' ε' C_near : ℝ) : Prop where
  hR : 0 < R
  hr0 : 0 < r0
  hε1 : 0 ≤ ε1
  hε0_def : ε0 = ε1 / (4 * (U11N9.roundCount
    (MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ)) (P.q : ℝ) r0 : ℝ))
  hstep_eq : step = fun r => 1 / MlweC.sw C1 (MlweC.kappa Ce P) P (r / (P.q : ℝ))
  hrMin_eq : rMin = (P.q : ℝ)
  hθ0 : 0 < θ0
  hd0 : 0 < d0
  hB : 0 < B
  hf0 : 0 < f0
  hf0_003 : f0 ≤ 0.003
  hε0 : 0 < ε0
  hε1_bd : ε0 ≤ 1 / 4
  hIB : 2.1 * B * d0 ≤ 4 ^ I
  hN1 : 2 * Real.log (5 / ε0) / f0 ≤ (N1 : ℝ)
  hq0 : q0 ≤ f0 / 2
  hq0_ge : f0 / 10 ≤ q0
  hdim_018 : (0.18 : ℝ) ^ P.n ≤ f0 / 2
  hdim_pow2 : (N : ℝ) * ((1 : ℝ) / 2) ^ P.n ≤ 1 / 32
  hf0N : 3 * f0 * Real.sqrt (N : ℝ) ≤ 1 / 32
  hspos : ∀ r, rMin ≤ r → 0 < sOf r
  hlo : ∀ r, rMin ≤ r → 1 / sOf r ≤ (P.q : ℝ) * (step r / (P.q : ℝ))
  hDiscr_step : ∀ r, rMin ≤ r →
    ∀ σ, step r / (P.q : ℝ) ≤ σ → σ ≤ hi → U11M7.Discr X R ((P.q : ℝ) * σ)
  hDiscr_sqrt2 : ∀ r, rMin ≤ r → U11M7.Discr X R (Real.sqrt 2 / sOf r)
  hn_slot : 16 ≤ n_slot
  hN_slot : 2 ≤ N_slot
  h2N_slot : 2 * N_slot ≤ n_slot
  hm' : 0 < m'
  hε'pos : 0 < ε'
  hC_near : 100000 ≤ C_near

/-! ## Explicit numeric parameter values -/

/-- Explicit accuracy parameter `ε' = 1 / (100000 * 16^3 * 1 * hh 2)` matching `hε'` at `ϖ = 1`. -/
def epsPrimeVal : ℝ := 1 / (100000 * ((16 : ℕ) : ℝ) ^ 3 * 1 * U11G.hh 2)

lemma epsPrimeVal_pos : 0 < epsPrimeVal := by
  unfold epsPrimeVal
  have hhh : 0 < U11G.hh 2 := U11N14.hh_pos_of_two_le le_rfl
  positivity

/-- Shared numeric witness builder for any basic `P` with `P.n = 16`, `m = ℓ = 1`, `α = δ = 1/2`,
`q = 257`. -/
private lemma numHyps_of_n16 {P : MlweC.Par} [NeZero P.N] (hB : MlweC.Basic P)
    (hn : P.n = 16) (hm : P.m = 1) (hℓ : P.ℓ = 1) (hα : P.α = 1 / 2) (hδ : P.δ = 1 / 2)
    (hq : P.q = 257) :
    ClosedInstNumHyps 1 1 P (stdModLat P) R_val
      (2 * (P.q : ℝ)) 4 100 1 10000
      (U11G.theta0 2 1) 1 1 (1 / 5000) (1 / 1000) (1 / 16) (1 / 2)
      (stepOf 1 1 P) (sOfConst 1 1 P) (P.q : ℝ)
      16 2 1 epsPrimeVal 100000 := by
  have hnle : P.n ≤ 16 := hn.le
  obtain ⟨hspos, hlo, hDs, hDq⟩ := sOf_and_discr_of hB hnle hm hℓ hα hδ hq
  refine
    { hR := R_val_pos
      hr0 := by rw [hq]; norm_num
      hε1 := by norm_num
      hε0_def := by
        rw [roundCount_two_of hB hnle hm hℓ hα hδ hq]
        norm_num
      hstep_eq := rfl
      hrMin_eq := rfl
      hθ0 := U11N4.theta0_pos
      hd0 := one_pos
      hB := one_pos
      hf0 := by norm_num
      hf0_003 := by norm_num
      hε0 := by norm_num
      hε1_bd := by norm_num
      hIB := by norm_num
      hN1 := by
        have harg : (5 : ℝ) / (1 / 16 : ℝ) = 80 := by norm_num
        rw [harg]
        have hmul : 2 * Real.log 80 / (1 / 1000 : ℝ) = 2000 * Real.log 80 := by ring
        rw [hmul]
        have h10000 : ((10000 : ℕ) : ℝ) = 10000 := by norm_num
        rw [h10000]
        linarith [log_80_lt_five]
      hq0 := by norm_num
      hq0_ge := by norm_num
      hdim := by
        refine ⟨hn.ge, ?_, ?_⟩
        · rw [hn]; norm_num
        · rw [hn]; norm_num
      hf0N := by
        have hsq : Real.sqrt ((100 : ℕ) : ℝ) = 10 := by
          rw [show ((100 : ℕ) : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [hsq]
        norm_num
      hspos := hspos
      hlo := hlo
      hDiscr_step := hDs
      hDiscr_sqrt2 := hDq
      hn_slot := le_rfl
      hN_slot := le_rfl
      h2N_slot := by norm_num
      hm' := one_pos
      hε'pos := epsPrimeVal_pos
      hC_near := le_rfl }

/-! ## Main satisfiability theorems -/

/-- Simultaneous satisfiability of every numeric hypothesis of `U11N14.ClosedInst' 1 1 32 par16`
at concrete real cyclotomic parameters: conductor `c = 32`, `N = φ(32) = 16`, rank-one `d = 1`,
dimension `n = 16`, prime modulus `q = 257`, ring-of-integers lattice `lat16 = ℤ^16`, and
discretization modulus `R = 2^15`. Also verifies `MlweC.Cond 32 par16`, `Nat.Prime par16.q`,
the Theorem 5(a) bound `2 √n κ(2) ≤ α q`, accurate initial sampling on `[r0 / q, hi] = [2, 4]`,
and the numeric bounds of `SlotConcLink`, `RoundLinkNP`, `MoMLink`, and `hε'`. -/
theorem realParams_satisfy :
    MlweC.Cond 32 par16 ∧
    Nat.Prime par16.q ∧
    par16.d = 1 ∧
    par16.n = 16 ∧
    2 * Real.sqrt (par16.n : ℝ) * MlweC.kappa 2 par16 ≤ par16.α * (par16.q : ℝ) ∧
    ∃ (a : ℕ) (r0 hi : ℝ) (N I N1 : ℕ) (θ0 d0 B q0 f0 ε0 ε1 : ℝ)
      (step sOf : ℝ → ℝ) (rMin : ℝ) (n_slot N_slot : ℕ) (m' ε' C_near : ℝ),
      let R : ℕ := 2 ^ a
      ClosedInstNumHyps 1 1 par16 lat16 R r0 hi N I N1 θ0 d0 B q0 f0 ε0 ε1
        step sOf rMin n_slot N_slot m' ε' C_near ∧
      r0 / (par16.q : ℝ) ≤ hi ∧
      U11M3.Accurate lat16 (U11M3.exactS lat16) (r0 / (par16.q : ℝ)) hi N ∧
      θ0 = U11G.theta0 N_slot 1 ∧
      ε' ≤ 1 / (C_near * (n_slot : ℝ) ^ 3 * m' * U11G.hh N_slot) ∧
      (∃ m0 : ℝ, 0 < m0 ∧
        (∀ j : Fin lat16.r, m0 ≤ ‖InnerProductSpace.gramSchmidt ℝ lat16.b j‖) ∧
        Real.sqrt ((1 : ℕ) : ℝ) / m0 ≤ B) ∧
      (∃ (N_err d_err : ℕ) (C1_err κ_err : ℝ),
        2 ≤ N_err ∧ 1 ≤ d_err ∧ 2 ≤ C1_err ∧ 1 ≤ κ_err ∧
        Real.log (40 * (N_err : ℝ) / f0) ≤ κ_err ^ 2) ∧
      (∃ (v_mom ε_mom : ℝ),
        0 < v_mom ∧ 0 < ε_mom ∧
        0 < ε0 / (5 * ((I : ℝ) + 1) * (N1 : ℝ)) ∧
        ε0 / (5 * ((I : ℝ) + 1) * (N1 : ℝ)) < 1 ∧
        3 * ε_mom ≤ 1 * (θ0 / 400)) := by
  refine ⟨par16_cond, prime_257, rfl, par16_n,
    thm5a_hyp_of par16_cond.2.2 par16_n.le rfl rfl rfl rfl rfl, ?_⟩
  refine ⟨15, 2 * (par16.q : ℝ), 4, 100, 1, 10000,
    U11G.theta0 2 1, 1, 1, 1 / 5000, 1 / 1000, 1 / 16, 1 / 2,
    stepOf 1 1 par16, sOfConst 1 1 par16, (par16.q : ℝ),
    16, 2, 1, epsPrimeVal, 100000, ?_, ?_, ?_, rfl, le_rfl, ?_, ?_, ?_⟩
  · exact numHyps_of_n16 par16_cond.2.2 par16_n rfl rfl rfl rfl rfl
  · norm_num [par16]
  · exact U11M3.exactS_accurate lat16 _ _ _
  · refine ⟨1, one_pos, fun j => (norm_gramSchmidt_stdModLat par16 j).ge, by simp [Real.sqrt_one]⟩
  · refine ⟨2, 1, 2, 4, le_rfl, le_rfl, le_rfl, by norm_num, ?_⟩
    have harg : 40 * ((2 : ℕ) : ℝ) / (1 / 1000 : ℝ) = 80000 := by norm_num
    rw [harg]
    have h16 : (4 : ℝ) ^ 2 = 16 := by norm_num
    rw [h16]
    linarith [log_80000_lt_sixteen]
  · refine ⟨1, U11G.theta0 2 1 / 1200, one_pos, by have := U11N4.theta0_pos; positivity,
      by norm_num, by norm_num, by linarith⟩

/-- Simultaneous satisfiability of every numeric hypothesis of `U11N14.ClosedInst' 1 1 16 par16_c16`
at conductor `c = 16` (`N = φ(16) = 8`, rank `d = 2`, dimension `n = 16`, prime modulus `q = 257`,
lattice `lat16_c16 = ℤ^16`, `R = 2^15`). -/
theorem realParams_satisfy_c16 :
    MlweC.Cond 16 par16_c16 ∧
    Nat.Prime par16_c16.q ∧
    par16_c16.N = 8 ∧
    par16_c16.n = 16 ∧
    2 * Real.sqrt (par16_c16.n : ℝ) * MlweC.kappa 2 par16_c16 ≤ par16_c16.α * (par16_c16.q : ℝ) ∧
    ∃ (a : ℕ) (r0 hi : ℝ) (N I N1 : ℕ) (θ0 d0 B q0 f0 ε0 ε1 : ℝ)
      (step sOf : ℝ → ℝ) (rMin : ℝ) (n_slot N_slot : ℕ) (m' ε' C_near : ℝ),
      ClosedInstNumHyps 1 1 par16_c16 lat16_c16 (2 ^ a) r0 hi N I N1 θ0 d0 B q0 f0 ε0 ε1
        step sOf rMin n_slot N_slot m' ε' C_near := by
  refine ⟨par16_c16_cond, prime_257, rfl, par16_c16_n,
    thm5a_hyp_of par16_c16_cond.2.2 par16_c16_n.le rfl rfl rfl rfl rfl, ?_⟩
  exact ⟨15, 2 * (par16_c16.q : ℝ), 4, 100, 1, 10000,
    U11G.theta0 2 1, 1, 1, 1 / 5000, 1 / 1000, 1 / 16, 1 / 2,
    stepOf 1 1 par16_c16, sOfConst 1 1 par16_c16, (par16_c16.q : ℝ),
    16, 2, 1, epsPrimeVal, 100000,
    numHyps_of_n16 par16_c16_cond.2.2 par16_c16_n rfl rfl rfl rfl rfl⟩

/-- At `n = 8` (`par8`: conductor `c = 16`, `N = φ(16) = 8`, rank-one `d = 1`, prime `q = 257`,
`lat8 = ℤ^8`, `R = 2^15`), every numeric hypothesis of `U11N14.ClosedInst'` except the dimension
floor `16 ≤ P.n` in `U11N12.H221` holds simultaneously (including `(0.18)^8 ≤ f0 / 2` and
`N * 2^{-8} ≤ 1 / 32` at `N = 8`). -/
theorem par8_other_hyps_satisfy :
    MlweC.Cond 16 par8 ∧
    Nat.Prime par8.q ∧
    par8.d = 1 ∧
    par8.n = 8 ∧
    2 * Real.sqrt (par8.n : ℝ) * MlweC.kappa 2 par8 ≤ par8.α * (par8.q : ℝ) ∧
    ∃ (a : ℕ) (r0 hi : ℝ) (N I N1 : ℕ) (θ0 d0 B q0 f0 ε0 ε1 : ℝ)
      (step sOf : ℝ → ℝ) (rMin : ℝ) (n_slot N_slot : ℕ) (m' ε' C_near : ℝ),
      ClosedInstNumHypsNoDimFloor 1 1 par8 lat8 (2 ^ a) r0 hi N I N1 θ0 d0 B q0 f0 ε0 ε1
        step sOf rMin n_slot N_slot m' ε' C_near := by
  have hnle : par8.n ≤ 16 := by rw [par8_n]; norm_num
  obtain ⟨hspos, hlo, hDs, hDq⟩ := sOf_and_discr_of par8_cond.2.2 hnle rfl rfl rfl rfl rfl
  refine ⟨par8_cond, prime_257, rfl, par8_n,
    thm5a_hyp_of par8_cond.2.2 hnle rfl rfl rfl rfl rfl, ?_⟩
  refine ⟨15, 2 * (par8.q : ℝ), 4, 8, 1, 10000,
    U11G.theta0 2 1, 1, 1, 1 / 5000, 1 / 1000, 1 / 16, 1 / 2,
    stepOf 1 1 par8, sOfConst 1 1 par8, (par8.q : ℝ),
    16, 2, 1, epsPrimeVal, 100000, ?_⟩
  exact
    { hR := R_val_pos
      hr0 := by norm_num [par8]
      hε1 := by norm_num
      hε0_def := by
        rw [roundCount_two_of par8_cond.2.2 hnle rfl rfl rfl rfl rfl]
        norm_num
      hstep_eq := rfl
      hrMin_eq := rfl
      hθ0 := U11N4.theta0_pos
      hd0 := one_pos
      hB := one_pos
      hf0 := by norm_num
      hf0_003 := by norm_num
      hε0 := by norm_num
      hε1_bd := by norm_num
      hIB := by norm_num
      hN1 := by
        have harg : (5 : ℝ) / (1 / 16 : ℝ) = 80 := by norm_num
        rw [harg]
        have hmul : 2 * Real.log 80 / (1 / 1000 : ℝ) = 2000 * Real.log 80 := by ring
        rw [hmul]
        have h10000 : ((10000 : ℕ) : ℝ) = 10000 := by norm_num
        rw [h10000]
        linarith [log_80_lt_five]
      hq0 := by norm_num
      hq0_ge := by norm_num
      hdim_018 := by rw [par8_n]; norm_num
      hdim_pow2 := by rw [par8_n]; norm_num
      hf0N := by
        have hsq8 : Real.sqrt ((8 : ℕ) : ℝ) ≤ 3 := by
          calc Real.sqrt ((8 : ℕ) : ℝ)
              ≤ Real.sqrt (3 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
            _ = 3 := Real.sqrt_sq (by norm_num)
        calc 3 * (1 / 1000 : ℝ) * Real.sqrt ((8 : ℕ) : ℝ)
            ≤ 3 * (1 / 1000 : ℝ) * 3 := mul_le_mul_of_nonneg_left hsq8 (by norm_num)
          _ ≤ 1 / 32 := by norm_num
      hspos := hspos
      hlo := hlo
      hDiscr_step := hDs
      hDiscr_sqrt2 := hDq
      hn_slot := le_rfl
      hN_slot := le_rfl
      h2N_slot := by norm_num
      hm' := one_pos
      hε'pos := epsPrimeVal_pos
      hC_near := le_rfl }

/-! ## Failing cases -/

/-- At `n = 8`, `U11N12.H221` fails for every `N` and `f0` because its first conjunct requires
`16 ≤ n`. -/
theorem failing_hdim_at_n8 (N : ℕ) (f0 : ℝ) : ¬ U11N12.H221 par8.n N f0 := by
  intro h
  have h16 : 16 ≤ par8.n := h.1
  rw [par8_n] at h16
  omega

/-- No `U11N14.ClosedInst'` exists for any parameter set with `P.n = 8`. -/
theorem failing_ClosedInst'_n8 (C1 Ce : ℝ) (c : ℕ) (P : MlweC.Par) (hn : P.n = 8) :
    IsEmpty (U11N14.ClosedInst' C1 Ce c P) := by
  refine ⟨fun i => ?_⟩
  have h16 : 16 ≤ P.n := i.hdim.1
  omega

/-- Failing case for `hf0_003`: with `f0 = 1 / 100 > 0.003`, `f0 ≤ 0.003` fails, and no
`U11N14.ClosedInst'` has `0.003 < D.f0`. -/
theorem failing_f0_gt_003 :
    (0.003 : ℝ) < 1 / 100 ∧
    ¬ ((1 / 100 : ℝ) ≤ 0.003) ∧
    ∀ {C1 Ce : ℝ} {c : ℕ} {P : MlweC.Par} (i : U11N14.ClosedInst' C1 Ce c P),
      letI := i.hN
      letI := i.hS_cnt
      ¬ (0.003 < i.D.f0) :=
  ⟨by norm_num, by norm_num, fun i =>
    letI := i.hN
    letI := i.hS_cnt
    fun h => not_lt.2 i.hf0_003 h⟩

/-- Failing case for `hIB`: with `B = 1`, `d0 = 2`, `I = 1`, `2.1 * B * d0 ≤ 4^I` fails, and
no `U11N14.ClosedInst'` satisfies `4^I < 2.1 * B * d0`. -/
theorem failing_hIB_violated :
    ¬ (2.1 * (1 : ℝ) * 2 ≤ 4 ^ (1 : ℕ)) ∧
    ∀ {C1 Ce : ℝ} {c : ℕ} {P : MlweC.Par} (i : U11N14.ClosedInst' C1 Ce c P),
      letI := i.hN
      letI := i.hS_cnt
      ¬ ((4 : ℝ) ^ i.D.I < 2.1 * i.D.B * i.D.d0) :=
  ⟨by norm_num, fun i =>
    letI := i.hN
    letI := i.hS_cnt
    fun h => not_lt.2 i.hIB h⟩

/-- Failing case for `hf0N`: with `f0 = 1 / 1000` and `N = 121`, `3 * f0 * √N ≤ 1 / 32` fails. -/
theorem failing_hf0N_violated :
    ¬ (3 * (1 / 1000 : ℝ) * Real.sqrt ((121 : ℕ) : ℝ) ≤ 1 / 32) := by
  have hsq : Real.sqrt ((121 : ℕ) : ℝ) = 11 := by
    rw [show ((121 : ℕ) : ℝ) = 11 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq]
  norm_num

end U11NV

end
