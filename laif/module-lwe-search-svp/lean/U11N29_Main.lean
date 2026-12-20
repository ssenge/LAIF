import Mathlib
import U11N29_Spec
import U11N29_Mom
import U11N12_NonVac
import U11N25_Main

/-!
# Decoder side of the instance at `c = 32`: the round family on `ℤ^16`

For `par16` (`c = 32`, `N = 16`, `n = 16`, `q = 257`), the lattice `X = lat16 = ℤ^16`, `R = 2^15`,
`S_cnt = 1`, `n_slot = par16.n = 16`, `N_slot = 2`, `d_lat = par16.n`, the module builds the
concrete round family `F0SF hAll SF` with the explicit parameter choices

`f0 = f0Of 1`, `q0 = f0 / 2`, `ε0 = ε1 / (4 l) = 1/16` (`ε1 = 1/2`, `r0 = 2 q`, `l = 2`),
`N1 = ⌈2 ln(5/ε0)/f0⌉`, `I` with `2.1 B d0 ≤ 4^I`, `B = 1`, `d0 = 7/2`, `hi = 4`, `rMin = q`,
`step = stepOf 1 1 par16`, `sOf = sOfConst 1 1 par16`,

and proves the field types of the closed solver instance that concern the decoder side
(`FieldsOK`), namely `hr0, hε1, hε0_def, hS0, hstep_eq, hrMin_eq, hθ0, hd0, hB, hf0, hf0_003,
hε0, hε1_bd, hIB, hN1, hq0, hdim, hf0N, hspos, hlo, hDiscr_step, hDiscr_sqrt2, hSlotSpec,
hgs_lb, hMomSpec, hn_slot, hN_slot, h2N_slot`.

The family depends on a solver-experiment family `SF` only through the segment invariants
`Θs`, `As` (the stage estimates of the round are the invariants of the experiments). The quantum
interface `Q` of Theorem 19.6(b) enters as a parameter, the realization statement
`Lemma194All Q` ([1, Lemma 19.4]) and the Gaussian tail statement `Fact 2.3(b)` as hypotheses.
-/

noncomputable section

open MeasureTheory U11NV

namespace U11N29

/-- The segment invariants `Θ` of a solver-experiment family. -/
def Θfam (SF : U11N25.SFam2 lat16 1 par16.n 2) :
    ℝ → U11M3.Sampler lat16 → ℕ → Fin 1 → (Fin 1 → U11N7.En par16.n) → ℝ :=
  fun r S i j u => U11N19.expΘ (SF r S i j u).E

/-- The embedded segment vectors `slotEmb A` of a solver-experiment family. -/
def Afam (SF : U11N25.SFam2 lat16 1 par16.n 2) :
    ℝ → U11M3.Sampler lat16 → ℕ → Fin 1 → (Fin 1 → U11N7.En par16.n) → U11N7.En par16.n :=
  fun r S i j u => U11N19.expSlotA (SF r S i j u).E

/-- The round family built from a solver-experiment family. -/
def F0SF {Q : U11M7.QInterface lat16 R_val} (hAll : Lemma194All Q)
    (SF : U11N25.SFam2 lat16 1 par16.n 2) :
    U11N15.ConcreteRoundFamily par16 lat16 R_val Q 1 par16.n par16.n :=
  F0Of hAll (Θfam SF) (Afam SF)

/-- The decoder-side fields of the closed solver instance, for `n_slot = par16.n`, `N_slot = 2`,
`ε1`, `r0`, `S0` and a solver-experiment family `SF`. -/
structure FieldsOK {Q : U11M7.QInterface lat16 R_val}
    (F0 : U11N15.ConcreteRoundFamily par16 lat16 R_val Q 1 par16.n par16.n)
    (r0 ε1 : ℝ) (S0 : U11M3.Sampler lat16) (SF : U11N25.SFam2 lat16 1 par16.n 2) : Prop where
  hr0 : 0 < r0
  hε1 : 0 ≤ ε1
  hε0_def : F0.ε0 = ε1 / (4 * (U11N9.roundCount
    (MlweB.contr 1 (par16.n : ℝ) (MlweC.kappa 1 par16) par16.α (par16.q : ℝ))
    (par16.q : ℝ) r0 : ℝ))
  hS0 : U11M3.Accurate lat16 S0 (r0 / (par16.q : ℝ)) F0.hi F0.N
  hstep_eq : F0.step = fun r => 1 / MlweC.sw 1 (MlweC.kappa 1 par16) par16 (r / (par16.q : ℝ))
  hrMin_eq : F0.rMin = (par16.q : ℝ)
  hθ0 : 0 < F0.θ0
  hd0 : 0 < F0.d0
  hB : 0 < F0.B
  hf0 : 0 < F0.f0
  hf0_003 : F0.f0 ≤ 0.003
  hε0 : 0 < F0.ε0
  hε1_bd : F0.ε0 ≤ 1 / 4
  hIB : 2.1 * F0.B * F0.d0 ≤ 4 ^ F0.I
  hN1 : 2 * Real.log (5 / F0.ε0) / F0.f0 ≤ (F0.N1 : ℝ)
  hq0 : F0.q0 ≤ F0.f0 / 2
  hdim : U11N12.H221 par16.n F0.N F0.f0
  hf0N : 3 * F0.f0 * Real.sqrt (F0.N : ℝ) ≤ 1 / 32
  hspos : ∀ r, F0.rMin ≤ r → 0 < F0.sOf r
  hlo : ∀ r, F0.rMin ≤ r → 1 / F0.sOf r ≤ (par16.q : ℝ) * (F0.step r / (par16.q : ℝ))
  hDiscr_step : ∀ r, F0.rMin ≤ r →
    ∀ σ, F0.step r / (par16.q : ℝ) ≤ σ → σ ≤ F0.hi → U11M7.Discr lat16 R_val ((par16.q : ℝ) * σ)
  hDiscr_sqrt2 : ∀ r, F0.rMin ≤ r → U11M7.Discr lat16 R_val (Real.sqrt 2 / F0.sOf r)
  hSlotSpec : ∀ r, F0.rMin ≤ r → ∀ S, U11M3.Accurate lat16 S (r / (par16.q : ℝ)) F0.hi F0.N →
    ∃ _SS : U11N16.SlotConcSpec F0.hR (F0.spec r S) (F0.sOf r) F0.f0 F0.d0,
      F0.f0 / 10 +
        U11N15.truncWeights (U11M7.groupG lat16 R_val) (F0.sOf r)
          (U11N15.keptBall lat16 R_val F0.hR (F0.spec r S).ρ) none ≤ F0.q0
  hgs_lb : ∀ r, F0.rMin ≤ r → ∀ S, U11M3.Accurate lat16 S (r / (par16.q : ℝ)) F0.hi F0.N →
    ∃ m0 : ℝ, 0 < m0 ∧
      (∀ j : Fin par16.n, m0 ≤ ‖InnerProductSpace.gramSchmidt ℝ (F0.spec r S).b j‖) ∧
      Real.sqrt ((1 : ℕ) : ℝ) / m0 ≤ F0.B
  hMomSpec : ∀ r, F0.rMin ≤ r → ∀ S, U11M3.Accurate lat16 S (r / (par16.q : ℝ)) F0.hi F0.N →
    Nonempty (U11N16.MomSpec F0.hR (F0.spec r S) F0.θ0 F0.d0
      (F0.ε0 / (5 * ((F0.I : ℝ) + 1) * (F0.N1 : ℝ)))
      ((U11N19.roundFamilyOf F0 (U11N25.baseSF SF)).Θs r S)
      ((U11N19.roundFamilyOf F0 (U11N25.baseSF SF)).As r S) F0.I)
  hn_slot : 16 ≤ par16.n
  hN_slot : 2 ≤ 2
  h2N_slot : 2 * 2 ≤ par16.n

/-- **Decoder side of the instance at `c = 32`.** For every quantum interface `Q` of Theorem 19.6(b)
for `lat16` and `R = 2^15` satisfying the realization statement `Lemma194All Q`, and every family
`SF` of solver experiments, the round family `F0SF hAll SF` satisfies the decoder-side field types
of the closed solver instance, with `ε1 = 1/2`, `r0 = 2 q` and the exact sampler `S0`. -/
theorem roundFamily_fields {Q : U11M7.QInterface lat16 R_val} (hT : U11N12.Fact23bTail)
    (hAll : Lemma194All Q) (SF : U11N25.SFam2 lat16 1 par16.n 2) :
    FieldsOK (F0SF hAll SF) (2 * (par16.q : ℝ)) (1 / 2) (U11M3.exactS lat16) SF where
  hr0 := by norm_num [par16]
  hε1 := by norm_num
  hε0_def := eps0_par16.symm
  hS0 := U11M3.exactS_accurate lat16 _ _ _
  hstep_eq := rfl
  hrMin_eq := rfl
  hθ0 := U11N4.theta0_pos
  hd0 := by norm_num [F0SF, F0Of]
  hB := one_pos
  hf0 := U11N24.f0Of_pos le_rfl
  hf0_003 := U11N24.f0Of_le_003 1
  hε0 := by norm_num [F0SF, F0Of]
  hε1_bd := by norm_num [F0SF, F0Of]
  hIB := U11N24.IOf_spec 1 (7 / 2)
  hN1 := Nat.le_ceil _
  hq0 := le_rfl
  hdim := U11N24.H221_f0Of par16_n.ge le_rfl nsmp_one
  hf0N := U11N24.f0N_bound le_rfl
  hspos := (sOf_and_discr_of par16_cond.2.2 par16_n.le rfl rfl rfl rfl rfl).1
  hlo := (sOf_and_discr_of par16_cond.2.2 par16_n.le rfl rfl rfl rfl rfl).2.1
  hDiscr_step := (sOf_and_discr_of par16_cond.2.2 par16_n.le rfl rfl rfl rfl rfl).2.2.1
  hDiscr_sqrt2 := (sOf_and_discr_of par16_cond.2.2 par16_n.le rfl rfl rfl rfl rfl).2.2.2
  hSlotSpec := fun r _ S _ =>
    ⟨slotConcSpecOf (7 / 2) rho0 (Θfam SF r S) (Afam SF r S) (s := sOfConst 1 1 par16 r)
        s0_le_slot rfl, by
      change U11N24.f0Of 1 / 10 + U11N15.truncWeights (U11M7.groupG lat16 R_val)
        (sOfConst 1 1 par16 r) (U11N15.keptBall lat16 R_val R_val_pos rho0) none ≤
          U11N24.f0Of 1 / 2
      have h := tail_trunc hT
      have hs : sOfConst 1 1 par16 r = s0 := rfl
      rw [hs, f0Of_one]
      linarith⟩
  hgs_lb := fun r _ S _ =>
    ⟨1, one_pos, fun j => by
      change (1 : ℝ) ≤ ‖InnerProductSpace.gramSchmidt ℝ bvec j‖
      rw [gs_bvec, norm_bvec]
      exact one_le_cf j, by
      change Real.sqrt ((1 : ℕ) : ℝ) / 1 ≤ 1
      norm_num⟩
  hMomSpec := fun r _ S _ => ⟨momSpecOf (Θfam SF r S) (Afam SF r S)⟩
  hn_slot := par16_n.ge
  hN_slot := le_rfl
  h2N_slot := by
    rw [par16_n]
    norm_num

/-- The explicit parameter choices of the round family: `f0 = f0Of N`, `q0 = f0 / 2`,
`N1 = ⌈2 ln(5/ε0)/f0⌉` and `I` with `2.1 B d0 ≤ 4^I`, with `N = 1`. -/
theorem roundFamily_choices {Q : U11M7.QInterface lat16 R_val} (hAll : Lemma194All Q)
    (SF : U11N25.SFam2 lat16 1 par16.n 2) :
    (F0SF hAll SF).f0 = U11N24.f0Of (F0SF hAll SF).N ∧
    (F0SF hAll SF).q0 = (F0SF hAll SF).f0 / 2 ∧
    (F0SF hAll SF).N1 = U11N24.N1Of (F0SF hAll SF).ε0 (F0SF hAll SF).f0 ∧
    (F0SF hAll SF).I = U11N24.IOf (F0SF hAll SF).B (F0SF hAll SF).d0 ∧
    (F0SF hAll SF).N = 1 ∧ (F0SF hAll SF).ε0 = 1 / 16 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The realization statement holds for the ideal quantum interface. -/
theorem lemma194All_qIdeal : Lemma194All (U11N12.qIdeal lat16 R_val) :=
  fun _ _ => trivial

/-- Non-vacuity: for the ideal quantum interface the realization statement holds, and the fields of
`roundFamily_fields` are inhabited, for every solver-experiment family. -/
theorem roundFamily_fields_nonvac (hT : U11N12.Fact23bTail)
    (SF : U11N25.SFam2 lat16 1 par16.n 2) :
    ∃ (Q : U11M7.QInterface lat16 R_val) (hAll : Lemma194All Q),
      Nonempty (FieldsOK (F0SF hAll SF) (2 * (par16.q : ℝ)) (1 / 2) (U11M3.exactS lat16) SF) :=
  ⟨U11N12.qIdeal lat16 R_val, lemma194All_qIdeal, ⟨roundFamily_fields hT _ SF⟩⟩

end U11N29

end
