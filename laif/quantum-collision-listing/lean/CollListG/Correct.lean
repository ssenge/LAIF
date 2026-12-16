import CollListG.StageSafe

/-!
# Correctness with high probability

Every answer of the run is good except with probability at most `δ`, and a run of all good answers lists exactly
the classes of the initial domain with all their preimages. Hence the run is correct with probability at least
`1 - n m δ`, where `n` is the number of stages and `m` the number of queries of a stage.
-/

namespace CollListG

open QueryModel QueryModel.Prog CollList CollListMain
open scoped ENNReal

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- The number of stages of the run. -/
def numStages (N : ℕ) : ℕ := Nat.clog 2 N + 1

/-- A bound on the number of queries of one stage. -/
def stageBound (N : ℕ) : ℕ := 2 + (2 * 2 ^ Nat.clog 2 N) * (2 * (Nat.clog 2 (16 * N + 1) + 1) + 4)

theorem stageCount_le {N i : ℕ} (hi : i ≤ Nat.clog 2 N) : stageCount N i ≤ stageBound N := by
  unfold stageCount stageBound
  have h1 : 2 ^ i ≤ 2 ^ Nat.clog 2 N := Nat.pow_le_pow_right (by norm_num) hi
  have h2 : Ist N (rN N i) ≤ Nat.clog 2 (16 * N + 1) + 1 := by
    unfold Ist
    have : 16 * N / rN N i + 1 ≤ 16 * N + 1 := by
      have := Nat.div_le_self (16 * N) (rN N i); omega
    have := Nat.clog_mono_right 2 this
    omega
  calc 2 + 2 * 2 ^ i * (2 * Ist N (rN N i) + 4)
      ≤ 2 + 2 * 2 ^ Nat.clog 2 N * (2 * (Nat.clog 2 (16 * N + 1) + 1) + 4) := by
        gcongr

theorem stageInv_init (f : α → β) (D₀ : Finset α) :
    StageInv f D₀ D₀.card 0 (St.init D₀ : St α β) :=
  ⟨satInv_init f D₀, fun _ => ⟨by simp [St.init]; omega, Or.inl rfl⟩, fun h => absurd h (lt_irrefl 0)⟩

theorem final_of_stageInv {f : α → β} {D₀ : Finset α} {z : St α β}
    (h : StageInv f D₀ D₀.card (numStages D₀.card) z) : z.fin = true ∧ z.out = table D₀ f := by
  have hfin : z.fin = true := by
    refine h.2.2 (by unfold numStages; omega) ?_
    unfold numStages
    rw [Nat.add_sub_cancel]
    by_cases h12 : D₀.card < 12
    · exact Or.inl h12
    · right
      have hc : D₀.card ≤ 2 ^ Nat.clog 2 D₀.card := Nat.le_pow_clog (by norm_num) _
      intro hlt
      have : D₀.card ^ 3 ≤ (2 ^ Nat.clog 2 D₀.card) ^ 3 := Nat.pow_le_pow_left hc 3
      have h2 : D₀.card ^ 2 ≤ D₀.card ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
  exact ⟨hfin, out_eq_of_fin h.1 hfin⟩

/-- **Correctness with high probability.** With answer laws such that every answer is good except with
probability at most `δ`, the run lists exactly the classes of `D₀` with all their preimages, except with
probability at most `n m δ`. -/
theorem listing_correct (f : α → β) (D₀ : Finset α) {aL : LQ α → PMF (Option (Finset α))}
    {aG : Finset α → Finset β → PMF (Finset (β × Finset α))} {mT mC : ℕ} {δ : ℝ≥0∞}
    (hna : ∀ D ⊆ D₀, ∀ r, NegAssocSample D r)
    (hlev : LevelSound f aL) (hph : PhaseSearchSpec f aL) (hG : GroverSpec f aG δ)
    (hT : ENNReal.ofReal (Real.exp (-(mT : ℝ) / 24000)) ≤ δ)
    (hC : ENNReal.ofReal ((2 / 3 : ℝ) ^ mC) ≤ δ) :
    (lawOut (ansG f aL aG (rN D₀.card) mT mC) (listProg f D₀)).toOuterMeasure
      {z | ¬ (z.fin = true ∧ z.out = table D₀ f)} ≤
      ((numStages D₀.card * stageBound D₀.card : ℕ) : ℝ≥0∞) * δ := by
  have hans := goodAnswers_ansG (N := D₀.card) (rr := rN D₀.card) (mT := mT) (mC := mC) hlev hph hG hT hC
  have hch := lawOut_chain_fail (ansG f aL aG (rN D₀.card) mT mC) hans
    (fun i y => stage f D₀.card i y) (fun i y => StageInv f D₀ D₀.card i y) (St.init D₀)
    (stageInv_init f D₀) (stageBound D₀.card) (numStages D₀.card) (fun i hi y hy => by
      refine SafeWithin.mono' (stage_safe rfl hna i y hy) (stageCount_le ?_)
      unfold numStages at hi; omega)
  refine le_trans (PMF.toOuterMeasure_mono _ (t := {z | ¬ StageInv f D₀ D₀.card (numStages D₀.card) z}) ?_) hch
  intro z hz
  exact fun hz' => hz.1 (final_of_stageInv hz')

end CollListG
