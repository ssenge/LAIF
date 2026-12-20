import U02M2_Growth
import U02C11_Main
import U02NV_NegAssoc

/-!
# Collision listing with parameters chosen from the instance size

The tail parameters `mT, mC` and the tail probability `δ` of the listing algorithm are fixed in
advance as functions of the domain size `N`: `mT, mC = O(log N)` and `δ` of order `N ^ (-k)`.
The three tail conditions and the negative-association hypothesis of the final listing theorem
are then no longer assumptions: correctness holds with failure probability at most `1 / N`, and
the expected cost carries an explicit factor `log N + 1`.
-/

namespace U02M2

open QueryModel QueryModel.Prog CollList CollListMain CollListG U02C10
open scoped ENNReal

/-- The price vector `⟨1, 1, 1, 1⟩`. -/
def P0 : Prm := ⟨1, 1, 1, 1⟩

/-- **Collision listing with chosen parameters.** For every price vector `P` there is `a` such that,
for every `f : Fin N → Fin M` with `N ≥ 12`, there are `mT, mC ≤ a * ⌈log₂ N⌉` and `δ`, fixed
before the answer laws, such that for all radix price bound `R`, Grover cost bound `B₀`, level
law `aL` with `H_Level` at additive error `τ ≤ 1 / 20`, and Grover law `aG` with `H_BBHT`:
the failure probability of `listProg` is at most `1 / N`, the expected cost obeys the `I_Run`
bound, and for every promise `K ≤ N ^ (2 / 5)` the promise version is correct with failure
probability at most `1 / N` and has expected cost at most `4 * runConst * scale`. -/
theorem listing_main_params (P : Prm) : ∃ a : ℕ, ∀ (N M : ℕ) [NeZero M] (f : Fin N → Fin M),
    12 ≤ N → ∃ (mT mC : ℕ) (δ : ℝ≥0∞), mT ≤ a * Nat.clog 2 N ∧ mC ≤ a * Nat.clog 2 N ∧
      ∀ (R B₀ : ℕ) (aL : LQ (Fin N) → PMF (Option (Finset (Fin N))))
        (aG : Finset (Fin N) → Finset (Fin M) → PMF (Finset (Fin M × Finset (Fin N)))) (τ : ℝ),
        H_Level f aL τ levelNone → τ ≤ 1 / 20 → H_Radix P R → H_BBHT f aG P B₀ δ →
        (lawOut (ansG f aL aG (rN N) mT mC) (listProg f (Finset.univ : Finset (Fin N)))).toOuterMeasure
            {z | ¬ (z.fin = true ∧ z.out = table (Finset.univ : Finset (Fin N)) f)} ≤
          ENNReal.ofReal (1 / (N : ℝ)) ∧
        I_Run f (Finset.univ : Finset (Fin N)) aL aG P R B₀ mT mC
          ((1088 + 136 * (mC : ℝ)) * (P.κ : ℝ)) ∧
        (∀ K : ℕ, 1 ≤ K → (K : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 5) → U02C2.Promised K f →
          Targets.AllPairs f ∧
          U02CM.target f false true ≤ 4 * U02CM.scale N K ∧
          (lawOut (ansG f aL aG (rN N) mT mC)
              (listProgP f (Finset.univ : Finset (Fin N)))).toOuterMeasure
              {z | ¬ (z.fin = true ∧ z.out = table (Finset.univ : Finset (Fin N)) f)} ≤
            ENNReal.ofReal (1 / (N : ℝ)) ∧
          expCost (ansG f aL aG (rN N) mT mC) (gcost f P mT mC (rN N))
              (listProgP f (Finset.univ : Finset (Fin N))) ≤
            ENNReal.ofReal
              (4 * runConst R mT ((1088 + 136 * (mC : ℝ)) * (P.κ : ℝ)) * U02CM.scale N K)) := by
  obtain ⟨a, ha⟩ := params_exist P
  refine ⟨a, fun N M _ f hN => ?_⟩
  obtain ⟨mT, mC, δ, h1, h2, hfail, hT, hC, hδ⟩ := ha N hN
  refine ⟨mT, mC, δ, h1, h2, fun R B₀ aL aG τ hH hτ hRad hG => ?_⟩
  have hmain := U02C11.listing_main_final (E := U02C11.ofC9Env U02C9.revealEnv)
    (QAdm := U02C9Q.QAdm_reveal) f hN hH hτ (U02NV.negAssocSample_univ N) hRad hG hT hC hδ
    U02C9Q.H_LZ_Q_revealEnv U02C9Q.QSim_revealEnv
  refine ⟨hmain.1.trans hfail, hmain.2.1, fun K hK1 hKN hp => ?_⟩
  obtain ⟨hall, hps, hcorr, hcost⟩ := hmain.2.2.1 K hK1 hKN hp
  exact ⟨hall, hps, hcorr.trans hfail, hcost⟩

/-- Constant for the explicit polylogarithmic form of the cost. -/
noncomputable def costConst (P : Prm) (R a : ℕ) : ℝ :=
  56 * 96000 * ((a : ℝ) * R + R + 5 * ((1088 + 136 * (a : ℝ)) * (P.κ : ℝ))) + 4 * R + 6003

theorem runConst_le (P : Prm) (R a mT mC L : ℕ) (hT : mT ≤ a * L) (hC : mC ≤ a * L) :
    runConst R mT ((1088 + 136 * (mC : ℝ)) * (P.κ : ℝ)) ≤ costConst P R a * ((L : ℝ) + 1) := by
  have hT' : (mT : ℝ) ≤ a * L := by exact_mod_cast hT
  have hC' : (mC : ℝ) ≤ a * L := by exact_mod_cast hC
  have hR : (0 : ℝ) ≤ R := by positivity
  have hκ : (0 : ℝ) ≤ P.κ := by positivity
  have hL : (0 : ℝ) ≤ L := by positivity
  have ha : (0 : ℝ) ≤ a := by positivity
  unfold runConst stageConst costConst
  have e1 : (mT : ℝ) * R ≤ a * L * R := by gcongr
  have e2 : (1088 + 136 * (mC : ℝ)) * P.κ ≤ (1088 + 136 * (a * L)) * P.κ := by gcongr
  have e3 : (0 : ℝ) ≤ ((a : ℝ) * R + R + 5 * ((1088 + 136 * (a : ℝ)) * (P.κ : ℝ))) * L := by
    positivity
  nlinarith

/-- **Polylogarithmic form of the listing cost.** For every `P` and `R` there are `a` and `c`
such that for every `f : Fin N → Fin M` with `N ≥ 12` there are `mT, mC ≤ a * ⌈log₂ N⌉` and `δ`
with: the failure probability of `listProg` is at most `1 / N`, and the expected cost is at most
`c * (⌈log₂ N⌉ + 1) * (N ^ (2/3) * (K + 1) ^ (1/3) + √N * (K + 1) ^ (3/4))
  + 3 * B₀ * √N * ∑ √|class|` with `K = Kc f univ`. -/
theorem listing_main_tilde (P : Prm) (R : ℕ) : ∃ (a : ℕ) (c : ℝ), ∀ (N M : ℕ) [NeZero M]
    (f : Fin N → Fin M), 12 ≤ N → ∃ (mT mC : ℕ) (δ : ℝ≥0∞),
      mT ≤ a * Nat.clog 2 N ∧ mC ≤ a * Nat.clog 2 N ∧
      ∀ (B₀ : ℕ) (aL : LQ (Fin N) → PMF (Option (Finset (Fin N))))
        (aG : Finset (Fin N) → Finset (Fin M) → PMF (Finset (Fin M × Finset (Fin N)))) (τ : ℝ),
        H_Level f aL τ levelNone → τ ≤ 1 / 20 → H_Radix P R → H_BBHT f aG P B₀ δ →
        (lawOut (ansG f aL aG (rN N) mT mC) (listProg f (Finset.univ : Finset (Fin N)))).toOuterMeasure
            {z | ¬ (z.fin = true ∧ z.out = table (Finset.univ : Finset (Fin N)) f)} ≤
          ENNReal.ofReal (1 / (N : ℝ)) ∧
        expCost (ansG f aL aG (rN N) mT mC) (gcost f P mT mC (rN N))
            (listProg f (Finset.univ : Finset (Fin N))) ≤
          ENNReal.ofReal
            (c * ((Nat.clog 2 N : ℝ) + 1) *
                ((N : ℝ) ^ ((2 : ℝ) / 3) *
                    ((Kc f (Finset.univ : Finset (Fin N)) : ℝ) + 1) ^ ((1 : ℝ) / 3) +
                  Real.sqrt (N : ℝ) *
                    ((Kc f (Finset.univ : Finset (Fin N)) : ℝ) + 1) ^ ((3 : ℝ) / 4)) +
              3 * (B₀ : ℝ) * Real.sqrt (N : ℝ) *
                ∑ u ∈ classes (Finset.univ : Finset (Fin N)) f,
                  Real.sqrt ((cls (Finset.univ : Finset (Fin N)) f u).card : ℝ)) := by
  obtain ⟨a, ha⟩ := listing_main_params P
  refine ⟨a, costConst P R a, fun N M _ f hN => ?_⟩
  obtain ⟨mT, mC, δ, h1, h2, hall⟩ := ha N M f hN
  refine ⟨mT, mC, δ, h1, h2, fun B₀ aL aG τ hH hτ hRad hG => ?_⟩
  obtain ⟨hf, hRun, -⟩ := hall R B₀ aL aG τ hH hτ hRad hG
  unfold I_Run at hRun
  simp only [Finset.card_univ, Fintype.card_fin] at hRun
  refine ⟨hf, hRun.trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  have hrc := runConst_le P R a mT mC (Nat.clog 2 N) h1 h2
  have hS : (0 : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) *
        ((Kc f (Finset.univ : Finset (Fin N)) : ℝ) + 1) ^ ((1 : ℝ) / 3) +
      Real.sqrt (N : ℝ) * ((Kc f (Finset.univ : Finset (Fin N)) : ℝ) + 1) ^ ((3 : ℝ) / 4) := by
    positivity
  have := mul_le_mul_of_nonneg_right hrc hS
  linarith

/-! ### Non-vacuity -/

/-- The statement of `params_exist` for one price vector, one constant `a` and one size `N`. -/
def ParamSpec (P : Prm) (a N : ℕ) : Prop :=
  ∃ (mT mC : ℕ) (δ : ℝ≥0∞), mT ≤ a * Nat.clog 2 N ∧ mC ≤ a * Nat.clog 2 N ∧
    ((numStages N * stageBound N : ℕ) : ℝ≥0∞) * δ ≤ ENNReal.ofReal (1 / (N : ℝ)) ∧
    ENNReal.ofReal (Real.exp (-(mT : ℝ) / 24000)) ≤ δ ∧
    ENNReal.ofReal ((2 / 3 : ℝ) ^ mC) ≤ δ ∧
    ((badCoeff P N mT mC (glueWF P mC N) : ℕ) : ℝ≥0∞) * δ ≤ 1

/-- `params_exist` instantiated at `P = ⟨1, 1, 1, 1⟩`, `N = 12` and `N = 512`. -/
theorem params_exist_nonvac :
    ParamSpec P0 (params_exist P0).choose 12 ∧ ParamSpec P0 (params_exist P0).choose 512 :=
  ⟨(params_exist P0).choose_spec 12 (by norm_num), (params_exist P0).choose_spec 512 (by norm_num)⟩

theorem badCoeff_ge_two (P : Prm) {N mT mC : ℕ} (hN : 12 ≤ N) :
    2 ≤ badCoeff P N mT mC (glueWF P mC N) := by
  have hns : 1 ≤ numStages N := by unfold numStages; omega
  have hW : 24 ≤ glueWF P mC N := by
    unfold glueWF
    have hA : 24 ≤ 2 * N := by omega
    have hB : 1 ≤ 2 * (Nat.clog 2 (16 * N + 1) + 1) + 2 := by omega
    have hC : 1 ≤ 2 * N * stepWorst P N mC + (3 * P.B * (N * N) + 2 * P.C₁ * N) + 2 * N := by
      omega
    simpa using Nat.mul_le_mul (Nat.mul_le_mul hA hB) hC
  unfold badCoeff
  calc 2 ≤ 1 * 24 := by norm_num
    _ ≤ numStages N * glueWF P mC N := Nat.mul_le_mul hns hW
    _ ≤ _ := by
        rw [Nat.mul_add]
        exact Nat.le_add_right _ _

/-- Failing case: with `mT = mC = 0` the tail condition for `mT` forces `δ ≥ 1`, and then the
condition `badCoeff * δ ≤ 1` fails for every `N ≥ 12` and every price vector. -/
theorem hδ_fails_zero (P : Prm) {N : ℕ} (hN : 12 ≤ N) {δ : ℝ≥0∞}
    (hT : ENNReal.ofReal (Real.exp (-((0 : ℕ) : ℝ) / 24000)) ≤ δ) :
    ¬ (((badCoeff P N 0 0 (glueWF P 0 N) : ℕ) : ℝ≥0∞) * δ ≤ 1) := by
  intro h
  have h1 : (1 : ℝ≥0∞) ≤ δ := by simpa using hT
  have hb : (2 : ℝ≥0∞) ≤ ((badCoeff P N 0 0 (glueWF P 0 N) : ℕ) : ℝ≥0∞) := by
    exact_mod_cast badCoeff_ge_two P hN
  have : (2 : ℝ≥0∞) ≤ 1 := calc
    (2 : ℝ≥0∞) = 2 * 1 := by norm_num
    _ ≤ ((badCoeff P N 0 0 (glueWF P 0 N) : ℕ) : ℝ≥0∞) * δ := mul_le_mul' hb h1
    _ ≤ 1 := h
  norm_num at this

/-- The failing case at `P = ⟨1, 1, 1, 1⟩` for `N = 12` and `N = 512`. -/
theorem hδ_fails_zero_P0 :
    (∀ δ : ℝ≥0∞, ENNReal.ofReal (Real.exp (-((0 : ℕ) : ℝ) / 24000)) ≤ δ →
      ¬ (((badCoeff P0 12 0 0 (glueWF P0 0 12) : ℕ) : ℝ≥0∞) * δ ≤ 1)) ∧
    (∀ δ : ℝ≥0∞, ENNReal.ofReal (Real.exp (-((0 : ℕ) : ℝ) / 24000)) ≤ δ →
      ¬ (((badCoeff P0 512 0 0 (glueWF P0 0 512) : ℕ) : ℝ≥0∞) * δ ≤ 1)) :=
  ⟨fun _ hT => hδ_fails_zero P0 (by norm_num) hT, fun _ hT => hδ_fails_zero P0 (by norm_num) hT⟩

/-- `listing_main_params` applied at `N = 512` to the function `fOne512` with the exact level and
Grover laws `aL_fOne512`, `aG_fOne512`, with `R = B₀ = 1`, `τ = 1 / 20` and `P = ⟨1, 1, 1, 1⟩`. -/
theorem listing_main_params_nonvac_512 :
    ∃ (mT mC : ℕ) (δ : ℝ≥0∞),
      (lawOut (ansG fOne512 aL_fOne512 aG_fOne512 (rN 512) mT mC)
          (listProg fOne512 (Finset.univ : Finset (Fin 512)))).toOuterMeasure
          {z | ¬ (z.fin = true ∧ z.out = table (Finset.univ : Finset (Fin 512)) fOne512)} ≤
        ENNReal.ofReal (1 / ((512 : ℕ) : ℝ)) ∧
      I_Run fOne512 (Finset.univ : Finset (Fin 512)) aL_fOne512 aG_fOne512 P0 1 1 mT mC
        ((1088 + 136 * (mC : ℝ)) * (P0.κ : ℝ)) := by
  obtain ⟨a, ha⟩ := listing_main_params P0
  obtain ⟨mT, mC, δ, -, -, hall⟩ := ha 512 512 fOne512 (by norm_num)
  obtain ⟨hf, hRun, -⟩ := hall 1 1 aL_fOne512 aG_fOne512 (1 / 20)
    (U02C11.hLevel_aL_fOne512 (by norm_num)) le_rfl ⟨le_rfl, le_rfl⟩
    ⟨groverSpec_aG_fOne512 δ, le_rfl⟩
  exact ⟨mT, mC, δ, hf, hRun⟩

end U02M2
