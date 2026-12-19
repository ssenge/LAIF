import Mathlib
import U12A1_Hyp
import U12A3_Hyp
import U12A5_Main
import U12A8_Args
import U12Y2_Hyp
import U12XT10_Thm10

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# Local copies and projections from the named statements

Proves the definitional equivalence of every local copy of a statement (`RTP127`,
`OneSidedTailP`, `CoefficientBoundP`, `DecoderSpecL`) with its original in `U12XT10`, and
projects the five named statements of `U12A1_Hyp` (`CanonSpec`, `PoissonFacts`,
`ReverseMinkowski`, `Cor112`, `Lemma105`) onto the fragments used in `U12A3`, `U12A5`, and
`U12Y2`. For `CanonSpec`, the invariance projection targets `U12A3.CanonIsoLe` (invariance for
chain indices `i ≤ C.s`), which matches the canonical chain definition.
-/

open CycA U12A1 MeasureTheory

namespace U12A9

section DefinitionalCopies

variable {Ω : Type*} [MeasurableSpace Ω]

theorem rtp127_A5_iff_XT10 (μ : Measure Ω) (E1 : Set Ω) (k n : ℕ) (η S : ℝ) :
    U12A5.RTP127 μ E1 k n η S ↔ U12XT10.RingTransferProp127 μ E1 k n η S :=
  Iff.rfl

theorem rtp127_A8_iff_XT10 (μ : Measure Ω) (E1 : Set Ω) (k n : ℕ) (η S : ℝ) :
    U12A8.RTP127 μ E1 k n η S ↔ U12XT10.RingTransferProp127 μ E1 k n η S :=
  Iff.rfl

theorem rtp127_A8_iff_A5 (μ : Measure Ω) (E1 : Set Ω) (k n : ℕ) (η S : ℝ) :
    U12A8.RTP127 μ E1 k n η S ↔ U12A5.RTP127 μ E1 k n η S :=
  Iff.rfl

theorem oneSidedTail_iff (μ : Measure Ω) (SX : Ω → ℝ) (ES t b : ℝ) (kn : ℕ) :
    U12A8.OneSidedTailP μ SX ES t b kn ↔ U12XT10.OneSidedTail μ SX ES t b kn :=
  Iff.rfl

theorem coefficientBound_iff (μ : Measure Ω) (E3 : Set Ω) (p0 : ℝ) :
    U12A8.CoefficientBoundP μ E3 p0 ↔ U12XT10.CoefficientBound μ E3 p0 :=
  Iff.rfl

theorem decoderSpec_iff {Ω' : Type*} (γ0 : ℝ) (nrm ndmin : Ω' → ℝ) (inList : Ω' → Prop) :
    U12A8.DecoderSpecL γ0 nrm ndmin inList ↔ U12XT10.DecoderSpec γ0 nrm ndmin inList :=
  Iff.rfl

end DefinitionalCopies

section Projections

/-- Pointwise projection of `CanonSpecAt` to the fragments `CanonIsoLeAt`, `CanonFirstAt`, and
`CanonExistsAt` of `U12A3`. -/
theorem canonSpecAt_frag {L : EucLat} (h : CanonSpecAt L) :
    U12A3.CanonIsoLeAt L ∧ U12A3.CanonFirstAt L ∧ U12A3.CanonExistsAt L :=
  ⟨fun C hC g hg i hi => h.2.2.1 C hC g hg i hi, h.2.2.2, h.1⟩

/-- Global projection of `CanonSpec` to the fragments of `U12A3` and `U12Y2`. -/
theorem canonSpec_frag (h : CanonSpec) :
    U12A3.CanonIsoLe ∧ U12A3.CanonFirst ∧ U12A3.CanonExists ∧ U12Y2.CanonUnique :=
  ⟨fun L => (canonSpecAt_frag (h L)).1,
   fun L => (canonSpecAt_frag (h L)).2.1,
   fun L => (canonSpecAt_frag (h L)).2.2,
   fun L C C' hC hC' => (h L).2.1 C C' hC hC'⟩

/-- Pointwise projection of `PoissonAt` to `U12A3.PoissonLowerAt`. -/
theorem poissonAt_lower {L : EucLat} (h : PoissonAt L) : U12A3.PoissonLowerAt L :=
  fun s hs => (h s hs).2.1

/-- For any Euclidean lattice `L`, `(nd L ⊤)^(rkL L ⊤) = sqrt(detSq L ⊤)`. -/
lemma nd_top_pow_rkL (L : EucLat) : (nd L ⊤) ^ rkL L ⊤ = Real.sqrt (detSq L ⊤) := by
  set r := rkL L ⊤ with hr_def
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · have hfin : Module.finrank ℤ L.Λ = 0 := by rw [← rkL_top L]; exact hr0
    have hsub : Subsingleton L.Λ := by
      let b := (Module.finBasis ℤ L.Λ).reindex (finCongr hfin)
      exact ⟨fun x y => by
        rw [← b.sum_repr x, ← b.sum_repr y]
        simp⟩
    have htop : (⊤ : Submodule ℤ L.Λ) = ⊥ :=
      Submodule.ext fun x => by simp [Subsingleton.elim x 0]
    rw [hr0, pow_zero, htop, detSq_bot, Real.sqrt_one]
  · have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrpos
    rw [nd, ← hr_def, ← Real.rpow_natCast, ← Real.rpow_mul (detSq_pos L ⊤).le, Real.sqrt_eq_rpow]
    congr 1
    field_simp [hrR.ne']

/-- Global projection of `PoissonFacts` to `U12A3.PoissonLower`, `U12A5.PoissonEq`, and
`U12A5.PoissonMono`. -/
theorem poissonFacts_frag (h : PoissonFacts) :
    U12A3.PoissonLower ∧ U12A5.PoissonEq ∧ U12A5.PoissonMono := by
  refine ⟨fun L => poissonAt_lower (h L), ?_, ?_⟩
  · intro L s hs
    have h1 := (h L s hs).1
    have hpow : (s / nd L ⊤) ^ rkL L ⊤ = s ^ rkL L ⊤ / Real.sqrt (detSq L ⊤) := by
      rw [div_pow, nd_top_pow_rkL L]
    rw [hpow]
    exact h1
  · intro L s s' hs hle
    obtain ⟨hmono, hscale⟩ := (h L s hs).2.2 s' hle
    refine ⟨hmono, ?_⟩
    have hs' : 0 < s' := lt_of_lt_of_le hs hle
    have hsr : 0 < s ^ rkL L ⊤ := pow_pos hs _
    have hs'r : 0 < s' ^ rkL L ⊤ := pow_pos hs' _
    have hmul :
        ENNReal.ofReal ((s' ^ rkL L ⊤)⁻¹) * rho L s' Set.univ *
            (ENNReal.ofReal (s ^ rkL L ⊤) * ENNReal.ofReal (s' ^ rkL L ⊤)) ≤
          ENNReal.ofReal ((s ^ rkL L ⊤)⁻¹) * rho L s Set.univ *
            (ENNReal.ofReal (s ^ rkL L ⊤) * ENNReal.ofReal (s' ^ rkL L ⊤)) := by
      gcongr
    have hcancel_s' :
        ENNReal.ofReal ((s' ^ rkL L ⊤)⁻¹) * ENNReal.ofReal (s' ^ rkL L ⊤) = 1 := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 hs'r.le), inv_mul_cancel₀ hs'r.ne', ENNReal.ofReal_one]
    have hcancel_s :
        ENNReal.ofReal ((s ^ rkL L ⊤)⁻¹) * ENNReal.ofReal (s ^ rkL L ⊤) = 1 := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 hsr.le), inv_mul_cancel₀ hsr.ne', ENNReal.ofReal_one]
    have hL :
        ENNReal.ofReal ((s' ^ rkL L ⊤)⁻¹) * rho L s' Set.univ *
            (ENNReal.ofReal (s ^ rkL L ⊤) * ENNReal.ofReal (s' ^ rkL L ⊤)) =
          rho L s' Set.univ * ENNReal.ofReal (s ^ rkL L ⊤) := by
      calc ENNReal.ofReal ((s' ^ rkL L ⊤)⁻¹) * rho L s' Set.univ *
              (ENNReal.ofReal (s ^ rkL L ⊤) * ENNReal.ofReal (s' ^ rkL L ⊤))
          = (ENNReal.ofReal ((s' ^ rkL L ⊤)⁻¹) * ENNReal.ofReal (s' ^ rkL L ⊤)) *
              (rho L s' Set.univ * ENNReal.ofReal (s ^ rkL L ⊤)) := by ring
        _ = rho L s' Set.univ * ENNReal.ofReal (s ^ rkL L ⊤) := by rw [hcancel_s', one_mul]
    have hR :
        ENNReal.ofReal ((s ^ rkL L ⊤)⁻¹) * rho L s Set.univ *
            (ENNReal.ofReal (s ^ rkL L ⊤) * ENNReal.ofReal (s' ^ rkL L ⊤)) =
          rho L s Set.univ * ENNReal.ofReal (s' ^ rkL L ⊤) := by
      calc ENNReal.ofReal ((s ^ rkL L ⊤)⁻¹) * rho L s Set.univ *
              (ENNReal.ofReal (s ^ rkL L ⊤) * ENNReal.ofReal (s' ^ rkL L ⊤))
          = (ENNReal.ofReal ((s ^ rkL L ⊤)⁻¹) * ENNReal.ofReal (s ^ rkL L ⊤)) *
              (rho L s Set.univ * ENNReal.ofReal (s' ^ rkL L ⊤)) := by ring
        _ = rho L s Set.univ * ENNReal.ofReal (s' ^ rkL L ⊤) := by rw [hcancel_s, one_mul]
    rw [hL, hR] at hmul
    exact hmul

/-- Global projection of `ReverseMinkowski` to `U12A5.RevMinkowski`. -/
theorem reverseMinkowski_frag (h : ReverseMinkowski) : U12A5.RevMinkowski := by
  intro L lam hlam hle
  by_cases hbot : (⊥ : Submodule ℤ L.Λ) = ⊤
  · have : IsEmpty {W : Submodule ℤ L.Λ // W ≠ ⊥} :=
      ⟨fun W => W.2 (le_bot_iff.mp (le_top.trans hbot.symm.le))⟩
    have h0 : ndmin L = 0 := by
      unfold ndmin
      exact Real.iInf_of_isEmpty _
    linarith
  · have hbound := h L hbot lam hlam hle
    rwa [← U12A5.three_half_eq] at hbound

/-- Global projection of `Cor112` to `U12Y2.Cor112a` and `U12Y2.Cor112aSemi`. -/
theorem cor112_frag (h : Cor112) : U12Y2.Cor112a ∧ U12Y2.Cor112aSemi :=
  ⟨fun L C hC lam hlam => (h L C hC lam hlam).2.1,
   fun L C hC lam hlam => (h L C hC lam hlam).2.2.1⟩

/-- Unconditional proof of `U12Y2.L105Idx` from `U12A1.lemma105_index`. -/
theorem l105Idx_uncond : U12Y2.L105Idx := by
  intro L W W' hle hrk
  have hdet := U12A1.lemma105_index L W W' hle hrk
  unfold nd
  rw [hrk]
  exact Real.rpow_le_rpow (detSq_pos L W').le hdet (by positivity)

/-- Global projection of `Lemma105` to `U12Y2.L105Idx`. -/
theorem lemma105_frag (h : Lemma105) : U12Y2.L105Idx := by
  intro L W W' hle hrk
  have hdet := h.2 L W W' hle hrk
  unfold nd
  rw [hrk]
  exact Real.rpow_le_rpow (detSq_pos L W').le hdet (by positivity)

end Projections

end U12A9
