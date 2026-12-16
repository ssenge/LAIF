import CollListG.Correct

/-!
# Non-vacuity of the correctness theorem

On a domain with one element and an injective function, every hypothesis of `listing_correct` holds for
every number of samples and trials, with `δ` the larger of the two error terms. A Grover answer that omits
a preimage violates the hypothesis on the Grover searches, and then the answers are not good with
probability `0`, so that hypothesis cannot be dropped from the theorem on good answers.
-/

namespace CollListG

open QueryModel QueryModel.Prog CollList CollListMain
open scoped ENNReal

/-- For a domain with at most one element the negative association holds for every subset size. -/
theorem negAssoc_card_le_one (D : Finset ℕ) (hD : D.card ≤ 1) (r : ℕ) : NegAssocSample D r := by
  intro A B _ g h _ _ _ _
  unfold avgSub
  rcases Nat.lt_or_ge D.card r with hr | hr
  · rw [Finset.powersetCard_eq_empty.2 hr]; simp
  · have hc : D.card.choose r = 1 := by
      interval_cases hcard : D.card <;> interval_cases r <;> simp_all
    have hcard : (D.powersetCard r).card = 1 := by rw [Finset.card_powersetCard, hc]
    obtain ⟨S, hS⟩ := Finset.card_eq_one.1 hcard
    rw [hS, hc]; simp

theorem markedFrac_id (D : Finset ℕ) (s : ℕ) : markedFrac (id : ℕ → ℕ) D s = 0 := by
  have h : markedCount D (id : ℕ → ℕ) s = 0 := by
    unfold markedCount
    simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S _ ⟨x, hx, y, hy, hxy, h⟩
    exact hxy h
  unfold markedFrac
  rw [h]; simp

/-- **Non-vacuity.** For the domain `{0}` and the identity, all hypotheses of the correctness theorem hold,
for every `mT`, `mC`, with `δ` the larger error term. -/
theorem listing_correct_instance (mT mC : ℕ) :
    let δ : ℝ≥0∞ := max (ENNReal.ofReal (Real.exp (-(mT : ℝ) / 24000))) (ENNReal.ofReal ((2 / 3 : ℝ) ^ mC))
    (lawOut (ansG (id : ℕ → ℕ) (fun _ => PMF.pure none)
        (fun D U => PMF.pure (groverAns D id U)) (rN ({0} : Finset ℕ).card) mT mC)
      (listProg id ({0} : Finset ℕ))).toOuterMeasure
      {z | ¬ (z.fin = true ∧ z.out = table ({0} : Finset ℕ) id)} ≤
      ((numStages ({0} : Finset ℕ).card * stageBound ({0} : Finset ℕ).card : ℕ) : ℝ≥0∞) * δ := by
  intro δ
  refine listing_correct id {0} (aL := fun _ => PMF.pure none) (aG := fun D U => PMF.pure (groverAns D id U))
    (fun D hD r => negAssoc_card_le_one D ?_ r) ?_ ?_ ?_ (le_max_left _ _) (le_max_right _ _)
  · simpa using Finset.card_le_card hD
  · intro q X hX; simp at hX
  · intro D s i h0; simp [markedFrac_id] at h0
  · intro D U
    have : (PMF.pure (groverAns D id U)).toOuterMeasure {T | T ≠ groverAns D id U} = 0 := by
      rw [PMF.toOuterMeasure_pure_apply]; simp
    rw [this]; exact zero_le

/-- The hypothesis on the Grover searches cannot be dropped from the statement on good answers: if the
search returns the empty table for the domain `{0}` and the value `0`, the answer is not good with
probability `1`. -/
theorem goodAnswers_needs_grover (mT mC N : ℕ) (rr : ℕ → ℕ) :
    ¬ GoodAnswers (ansG (id : ℕ → ℕ) (fun _ => PMF.pure none) (fun _ _ => PMF.pure ∅) rr mT mC)
      (goodG id N rr) 0 := by
  intro h
  have h1 := h (GQ.grover ({0} : Finset ℕ) {0})
  have h2 : (ansG (id : ℕ → ℕ) (fun _ => PMF.pure none) (fun _ _ => PMF.pure ∅) rr mT mC
      (GQ.grover ({0} : Finset ℕ) {0})).toOuterMeasure
      {r | ¬ goodG id N rr (GQ.grover ({0} : Finset ℕ) {0}) r} = 1 := by
    show (PMF.pure (∅ : Finset (ℕ × Finset ℕ))).toOuterMeasure
      {r | ¬ r = groverAns ({0} : Finset ℕ) id {0}} = 1
    rw [PMF.toOuterMeasure_pure_apply]
    have : (∅ : Finset (ℕ × Finset ℕ)) ≠ groverAns ({0} : Finset ℕ) id {0} := by
      intro he
      have : ((0 : ℕ), cls ({0} : Finset ℕ) id 0) ∈ groverAns ({0} : Finset ℕ) id {0} := by
        unfold groverAns; simp
      rw [← he] at this; simp at this
    simp [this]
  rw [h2] at h1
  simp at h1

end CollListG
