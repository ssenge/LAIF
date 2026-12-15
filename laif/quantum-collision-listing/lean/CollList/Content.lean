import CollList.Lemma3

/-!
# Non-vacuity of Lemmas 2, 3, 4

Concrete instances in which the hypotheses hold, and instances showing that the conclusions fail when a hypothesis
is dropped or the constant is improved.
-/

namespace CollList

open Finset

instance (f : ℕ → ℕ) : DecidablePred (Marked f) := fun S => by unfold Marked; infer_instance

/-- Two disjoint pairs among six elements. -/
def f6 : ℕ → ℕ := fun x => if x = 0 ∨ x = 1 then 0 else if x = 2 ∨ x = 3 then 1 else x

theorem markedCount_eq' {D : Finset ℕ} {f : ℕ → ℕ} {r : ℕ} [DecidablePred (Marked f)] :
    markedCount D f r = ((D.powersetCard r).filter (Marked f)).card := by
  unfold markedCount; convert rfl

theorem marked_count_f6 : markedCount (Finset.range 6) f6 4 = 11 := by
  rw [markedCount_eq']
  decide +kernel

theorem classes_f6 : (classes (Finset.range 6) f6).card = 2 := by
  decide +kernel

/-- Lemma 2 content: the hypotheses hold (`r = 4`, `|D| = 6`, two classes), the bound is `1/2 · min{1, 4/5} = 2/5`
and the marked fraction is `11/15`; the constant `1` in place of `1/2` would claim `4/5 > 11/15`, which is false. -/
theorem lemma2_content :
    min 1 (((classes (Finset.range 6) f6).card : ℝ) * pairProb 6 4) / 2 ≤
      (markedCount (Finset.range 6) f6 4 : ℝ) / ((Finset.range 6).card.choose 4 : ℝ) ∧
    ¬ (min 1 (((classes (Finset.range 6) f6).card : ℝ) * pairProb 6 4) ≤
      (markedCount (Finset.range 6) f6 4 : ℝ) / ((Finset.range 6).card.choose 4 : ℝ)) := by
  have hc := classes_f6
  have hm := marked_count_f6
  have hq : pairProb 6 4 = 2 / 5 := by unfold pairProb; norm_num
  rw [hc, hm, hq]
  simp only [Finset.card_range]
  norm_num [Nat.choose]

/-- Lemma 4 content: `D = {0,1,2,3}`, classes `{0,1}`, `{2,3}`, `X = {0,1}`, `r = 2`: both sides are `1`. -/
theorem lemma4_content :
    ((Finset.range 4).powersetCard 2).filter (fun S => Marked (fun x : ℕ => x / 2) S ∧ xset (fun x : ℕ => x / 2) S = {0, 1}) = {{0, 1}} := by
  decide +kernel

/-- Without admissibility the bijection fails: for `X = {0, 2}` the left side is `0` and the right side is `1`. -/
theorem lemma4_needs_admissible :
    (((Finset.range 4).powersetCard 2).filter
      (fun S => Marked (fun x : ℕ => x / 2) S ∧ xset (fun x : ℕ => x / 2) S = {0, 2})).card = 0 ∧
    ((((restrictDom (Finset.range 4) (fun x : ℕ => x / 2) {0, 2}).powersetCard (2 - ({0, 2} : Finset ℕ).card)).filter
      (fun T => ¬ Marked (fun x : ℕ => x / 2) T)).card = 1) := by
  constructor <;> decide +kernel

/-- Negative association needs monotone functions: with `D = {0, 1}`, `r = 1`, the monotone `g = 1[0 ∈ S]` and the
antitone `h = 1[1 ∉ S]` have `avg (g h) = 1/2 > 1/4 = avg g · avg h`. -/
theorem negAssoc_needs_monotone :
    avgSub ({0, 1} : Finset ℕ) 1 (fun S => (if 0 ∈ S then 1 else 0) * (if 1 ∈ S then 0 else 1)) = 1 / 2 ∧
    avgSub ({0, 1} : Finset ℕ) 1 (fun S => if 0 ∈ S then (1 : ℝ) else 0) *
      avgSub ({0, 1} : Finset ℕ) 1 (fun S => if 1 ∈ S then (0 : ℝ) else 1) = 1 / 4 := by
  have h : (({0, 1} : Finset ℕ).powersetCard 1) = {{0}, {1}} := by decide +kernel
  unfold avgSub
  rw [h]
  have hne : ({0} : Finset ℕ) ≠ {1} := by decide +kernel
  simp [Finset.sum_pair hne]
  norm_num

/-- `NegAssocSample D 0` holds (a single subset). -/
theorem negAssoc_zero (D : Finset ℕ) : NegAssocSample D 0 := by
  intro A B _ g h _ _ _ _
  unfold avgSub
  simp

/-- Lemma 3 fails without the marked-fraction hypothesis: six elements in one class, `r = 3`: the sum is `3 > 1/32`. -/
theorem lemma3_needs_marked :
    ¬ (∑ u ∈ (Finset.range 6).image (fun _ : ℕ => 0), ((cls (Finset.range 6) (fun _ : ℕ => 0) u).card.choose 2 : ℝ) *
      pairProb (Finset.range 6).card 3 ≤ 1 / 32) := by
  have : (Finset.range 6).image (fun _ : ℕ => 0) = {0} := by decide +kernel
  rw [this, Finset.sum_singleton]
  have hc : (cls (Finset.range 6) (fun _ : ℕ => 0) 0).card = 6 := by
    unfold cls; simp
  rw [hc]
  unfold pairProb
  norm_num [Nat.choose]

end CollList
