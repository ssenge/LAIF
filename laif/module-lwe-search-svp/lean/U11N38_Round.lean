import Mathlib
import U11N29_Main
import U11N25_Main

/-!
# The round family with an arbitrary threshold and the near-orthogonality probability

For a solver-experiment family `SF` and a threshold `θ`, `Fa hAll SF θ` is the round family
`U11N29.F0SF hAll SF` with threshold `θ0 = θ`. Its near-orthogonality probability `nearP` is replaced
by the segment probability of the Algorithm 21.11 models built from per-slot sampler data `sb`,
which gives `Fb`; the identification of `nearP` with `U11N13.segNearP` holds by definition
(`hnearP_Fb`).
-/

noncomputable section

open MeasureTheory U11NV U11N29

namespace U11N38

variable {Q : U11M7.QInterface lat16 R_val}

/-- The round family `F0SF hAll SF` with threshold `θ`. -/
def Fa (hAll : Lemma194All Q) (SF : U11N25.SFam2 lat16 1 par16.n 2) (θ : ℝ) :
    U11N15.ConcreteRoundFamily par16 lat16 R_val Q 1 par16.n par16.n :=
  { F0SF hAll SF with θ0 := θ }

lemma Fa_ε0_pos (hAll : Lemma194All Q) (SF : U11N25.SFam2 lat16 1 par16.n 2) (θ : ℝ) :
    0 < (Fa hAll SF θ).ε0 := by
  norm_num [Fa, F0SF, F0Of]

lemma Fa_ε0_le (hAll : Lemma194All Q) (SF : U11N25.SFam2 lat16 1 par16.n 2) (θ : ℝ) :
    (Fa hAll SF θ).ε0 ≤ 1 / 4 := by
  norm_num [Fa, F0SF, F0Of]

/-- Per-slot sampler data for the experiments of `SF` over `Fa hAll SF θ` with step-2 width
`σplus`. -/
abbrev SlotFn (hAll : Lemma194All Q) (SF : U11N25.SFam2 lat16 1 par16.n 2) (θ σplus : ℝ) : Type 1 :=
  ∀ (r : ℝ) (S : U11M3.Sampler lat16) (i : ℕ) (j : Fin 1) (u : Fin 1 → U11G.VS par16.n),
    i < (Fa hAll SF θ).I → U11Q.tn u ≤ 1 →
    U11N23.SlotData (SF r S i j u).E (U11N19.derivF_of_exp (SF r S i j u).E)
      (U11N19.ege_of_exp (SF r S i j u).E) (U11N22.kg_of_ext (SF r S i j u))
      θ σplus (Fa hAll SF θ).ε0

/-- The Algorithm 21.11 models of the experiments of `SF` over `Fa`. -/
def NMa (hAll : Lemma194All Q) (SF : U11N25.SFam2 lat16 1 par16.n 2) (θ : ℝ) (hθ : 0 < θ)
    (σplus : ℝ) (sb : SlotFn hAll SF θ σplus) :
    (r : ℝ) → (S : U11M3.Sampler lat16) → ℕ → Fin 1 → (Fin 1 → U11G.VS par16.n) →
      U11N4.NearOrthModel par16.n 2 :=
  fun r S i j u => U11N18.nearOrthModelOf (SF r S i j u).E (U11N19.derivF_of_exp (SF r S i j u).E)
    (U11N19.ege_of_exp (SF r S i j u).E) (U11N22.kg_of_ext (SF r S i j u))
    θ σplus (Fa hAll SF θ).ε0
    (U11N25.nbOf (Fa hAll SF θ) SF σplus par16_n.ge le_rfl hθ (Fa_ε0_pos hAll SF θ)
      (Fa_ε0_le hAll SF θ) sb r S i j u)

/-- The round family `Fa` with `nearP` the segment probability of the models `NMa`. -/
def Fb (hAll : Lemma194All Q) (SF : U11N25.SFam2 lat16 1 par16.n 2) (θ : ℝ) (hθ : 0 < θ)
    (σplus : ℝ) (sb : SlotFn hAll SF θ σplus) :
    U11N15.ConcreteRoundFamily par16 lat16 R_val Q 1 par16.n par16.n :=
  { Fa hAll SF θ with
    nearP := U11N13.segNearP
      (U11N15.decoderRoundData_concrete (U11N19.roundFamilyOf (Fa hAll SF θ) (U11N25.baseSF SF)))
      (NMa hAll SF θ hθ σplus sb)
    nearP_nonneg := U11N13.segNearP_nonneg
      (U11N15.decoderRoundData_concrete (U11N19.roundFamilyOf (Fa hAll SF θ) (U11N25.baseSF SF)))
      (NMa hAll SF θ hθ σplus sb)
    nearP_le_one := U11N13.segNearP_le_one
      (U11N15.decoderRoundData_concrete (U11N19.roundFamilyOf (Fa hAll SF θ) (U11N25.baseSF SF)))
      (NMa hAll SF θ hθ σplus sb) }

/-- The identification of `nearP` with the segment probability of the models built from the
sampler data, for the family `Fb`. -/
theorem hnearP_Fb (hAll : Lemma194All Q) (SF : U11N25.SFam2 lat16 1 par16.n 2) (θ : ℝ)
    (hθ : 0 < θ) (σplus : ℝ) (sb : SlotFn hAll SF θ σplus) :
    (U11N15.decoderRoundData_concrete
        (U11N19.roundFamilyOf (Fb hAll SF θ hθ σplus sb) (U11N25.baseSF SF))).nearP =
      U11N13.segNearP
        (U11N15.decoderRoundData_concrete
          (U11N19.roundFamilyOf (Fb hAll SF θ hθ σplus sb) (U11N25.baseSF SF)))
        (fun r S i j u => U11N18.nearOrthModelOf (SF r S i j u).E
          (U11N19.derivF_of_exp (SF r S i j u).E)
          (U11N19.ege_of_exp (SF r S i j u).E)
          (U11N22.kg_of_ext (SF r S i j u))
          (Fb hAll SF θ hθ σplus sb).θ0 σplus (Fb hAll SF θ hθ σplus sb).ε0
          (U11N25.nbOf (Fb hAll SF θ hθ σplus sb) SF σplus par16_n.ge le_rfl hθ
            (Fa_ε0_pos hAll SF θ) (Fa_ε0_le hAll SF θ) sb r S i j u)) :=
  rfl

end U11N38

end
