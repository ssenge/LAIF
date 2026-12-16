import U01C11_Main

/-!
# Non-vacuity of the generic cost theorem

A concrete run satisfies all hypotheses of `C11`: decoder reading the first register bit, one term
that is the constant `1`, a single partition, a single field value and a solution. Without the
completeness hypothesis the algorithm rejects with probability one; with a marked item it accepts.
-/

namespace U01C11

open MeasureTheory ENNReal

/-- Decoder: copies the first input bit. -/
def decC : BCircuit where
  u := 3
  gates := []
  outs := [0]
  wf := trivial
  outs_lt := by simp

/-- Term circuit computing the constant `1`. -/
def termC : BCircuit where
  u := 1
  gates := [BGate.xor 0 0, BGate.not 1]
  outs := [2]
  wf := by simp [WF, BGate.Below]
  outs_lt := by simp

/-- The concrete run data. -/
def runD : RunData where
  b := 3
  ρ := 1
  r := 1
  hr := le_rfl
  L := 0
  Dec := decC
  hDu := rfl
  hDw := rfl
  T := fun _ => termC
  hTu := fun _ => rfl
  hTw := fun _ => rfl
  st := 2

theorem runD_fval (S : ℕ → Bool) : runD.fval S = true := by
  simp [RunData.fval, RunData.termbit, runD, xsum, termC, BCircuit.eval, run, BGate.val,
    Function.update]

theorem runD_marked_ncard (b1 q : ℕ) :
    {x : Sp b1 q | runD.fval (embed b1 q x.1 x.2) = true}.ncard = Fintype.card (Sp b1 q) := by
  have : {x : Sp b1 q | runD.fval (embed b1 q x.1 x.2) = true} = Set.univ := by
    ext x; simp [runD_fval]
  rw [this, Set.ncard_univ, Nat.card_eq_fintype_card]

/-- All hypotheses of `C11` hold for the concrete run, so the theorem is not vacuous. -/
theorem C11_hypotheses_satisfiable : True := by
  have h := C11 runD 0 (by simp [runD, decC, BCircuit.size]) (fun m => by simp [runD, termC, BCircuit.size])
    2 1 1 rfl (by simp [runD]) (by norm_num) (by norm_num)
    (A := Fin 1 → Bool) (Equiv.refl _) (fun _ _ => true)
    (fun s1 s2 => by simpa using runD_fval _) True 1 (by norm_num) le_rfl
    (fun h => absurd trivial h)
    (fun _ => ⟨Finset.univ, by simp, fun π _ => by simp⟩) (1 / 2) (by norm_num)
    (Ω := Unit) (Measure.dirac ()) (fun _ => 1) (fun _ => 0)
    (fun _ => (fun _ => true, fun _ => true))
    (fun _ ω => by simpa using runD_fval _)
    (fun h => by
      rw [runD_marked_ncard] at h
      have : 0 < Fintype.card (Sp 2 1) := Fintype.card_pos
      omega)
  trivial

/-- Without a marked item the algorithm rejects with probability one, which exceeds `δ / 2`:
the completeness hypothesis cannot be dropped. -/
theorem completeness_needs_marked {K : ℕ} (δ : ℝ) (hδ : δ < 1)
    (ν : Measure ((Fin K → Sp 2 1) × (Fin K → Unit))) [IsProbabilityMeasure ν] :
    ν {p | ¬ Accept K 0 (fun _ : Sp 2 1 => false) (fun _ : Unit => 0) (fun _ => (fun _ => true, fun _ => true))
        p.1 p.2} = 1 ∧ ¬ ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (δ / 2)) := by
  refine ⟨reject_one_of_no_marked ν 0 _ _ _ (fun _ => rfl), ?_⟩
  intro h
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (by
    by_contra hneg; push_neg at hneg
    simp [ENNReal.ofReal_of_nonpos hneg.le] at h)] at this
  simp at this; linarith

/-- With a marked sampled item the algorithm accepts: the soundness hypothesis is needed. -/
theorem accepts_of_marked {K : ℕ} (hK : 0 < K) :
    Accept K 0 (fun _ : Sp 2 1 => true) (fun _ : Unit => 0) (fun _ => (fun _ => true, fun _ => true))
      (fun _ => (fun _ => true, fun _ => true)) (fun _ => ()) :=
  Or.inl ⟨⟨0, hK⟩, rfl⟩


/-- The two cited properties of the search are satisfiable for every `N` and `t`: a run that
always stops after one round without iterations satisfies both. -/
theorem bbht_hypotheses_satisfiable (N t : ℕ) :
    BBHT_L2 N t (Measure.dirac ()) (fun _ : Unit => 1) ∧
      BBHT_T3 N t (Measure.dirac ()) (fun _ : Unit => 0) := by
  refine ⟨fun s hs _ => ?_, by simp [BBHT_T3]⟩
  have : {ω : Unit | s + 1 ≤ 1} = ∅ := by ext; simp; omega
  have h0 : (Measure.dirac ()) {ω : Unit | s + 1 ≤ (fun _ : Unit => 1) ω} = 0 := by
    simp only [this]; exact measure_empty
  show (Measure.dirac ()) {ω : Unit | s + 1 ≤ (fun _ : Unit => 1) ω} ≤ _
  rw [h0]; exact zero_le

end U01C11
