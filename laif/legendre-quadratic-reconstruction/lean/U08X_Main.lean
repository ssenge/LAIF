import U08X_Circuit

/-! # Reconstruction of a squarefree monic quadratic over a prime field

A round samples offsets, measures the coset registers, decodes a shift,
measures the hidden constant circuit and tests the resulting pair at fresh points.
The first accepted pair is the output. Below seventeen the full table is searched.
-/

open Finset LegG U08T2
open scoped Classical
noncomputable section
namespace U08X

variable {p N : ℕ} [Fact p.Prime]

abbrev Prefix (p N : ℕ) := Draw p (offsets p) × ShiftTrace p (offsets p) N
abbrev Trial (p N : ℕ) := Prefix p N × Step p
abbrev Round (p N : ℕ) := Trial p N × Draw p (numTests p)

def centre (z : Prefix p N) : ZMod p := z.2.2 * (2 : ZMod p)⁻¹

def prefixLaw (dec : Decoder p N) (s D : ZMod p) : Law (Prefix p N) :=
  (Law.uniform (Draw p (offsets p))).joint (shiftLaw dec s D)

def trialLaw (dec : Decoder p N) (s D : ZMod p) : Law (Trial p N) :=
  (prefixLaw dec s D).joint fun z => stepLaw s D (centre z)

/-- The joint law includes all rank and flag outcomes, even on rejected rounds. -/
def roundLaw (dec : Decoder p N) (s D : ZMod p) : Law (Round p N) :=
  (trialLaw dec s D).joint fun _ => Law.uniform (Draw p (numTests p))

def candidate (z : Trial p N) : ZMod p × ZMod p := (centre z.1, z.2.1)

def Accept (s D : ZMod p) (z : Round p N) : Prop :=
  z.1.2.2.1.2 = false ∧ z.1.2.2.2 = false ∧ z.1.2.1 ≠ 0 ∧
  Pass s D (centre z.1.1) z.1.2.1 z.2

def Correct (s D : ZMod p) (z : Round p N) : Prop := candidate z.1 = (s,D)

theorem centre_success (hw : QuarticBound p) (hp : 17 ≤ p) {dec : Decoder p N}
    (hd : Dihedral dec) (s : ZMod p) {D : ZMod p} (hD : D ≠ 0) :
    1 / 4 ≤ (prefixLaw dec s D).prob (fun z => centre z = s) := by
  have hp2 : p ≠ 2 := by omega
  unfold prefixLaw
  refine le_trans ?_ (Law.joint_ge (Law.uniform (Draw p (offsets p))) (shiftLaw dec s D)
    (fun z => centre z = s) (Good s D) (1 / 2) ?_)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (good_mass hw hp s hD)
      (by norm_num : (0 : ℝ) ≤ 1 / 2))
    norm_num
  · intro A hg
    refine (shift_success hp2 hd hg).trans ((shiftLaw dec s D A).mono ?_)
    intro z hz
    change z.2 * (2 : ZMod p)⁻¹ = s
    rw [hz, mul_comm (2 : ZMod p) s]
    exact mul_inv_cancel_right₀ (two_ne_zero_zmod hp2) s

def Ready (s D : ZMod p) (z : Trial p N) : Prop := centre z.1 = s ∧ Hit D z.2

theorem ready_mass (hw : QuarticBound p) (hp : 17 ≤ p) {dec : Decoder p N}
    (hd : Dihedral dec) (s : ZMod p) {D : ZMod p} (hD : D ≠ 0) :
    1 / 16 ≤ (trialLaw dec s D).prob (Ready s D) := by
  have hp3 : 3 ≤ p := by omega
  have ht : 1 / 4 ≤ theta s D := by
    have hr : (17 : ℝ) ≤ p := by exact_mod_cast hp
    have h2 : 2 / (p : ℝ) ≤ 2 / 17 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr
    refine le_trans ?_ (theta_ge hp3 s D)
    nlinarith only [h2, sq_nonneg (2 / (p : ℝ))]
  unfold trialLaw
  refine le_trans ?_ (Law.joint_ge (prefixLaw dec s D) (fun z => stepLaw s D (centre z))
    (Ready s D) (fun z => centre z = s) (1 / 4) ?_)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (centre_success hw hp hd s hD)
      (by norm_num : (0 : ℝ) ≤ 1 / 4))
    norm_num
  · intro z hz
    have hstep : 1 / 4 ≤ (stepLaw s D (centre z)).prob (Hit D) := by
      rw [hz, step_success hp3]
      exact ht
    exact hstep.trans ((stepLaw s D (centre z)).mono fun _ hb => ⟨hz, hb⟩)

theorem round_good (hw : QuarticBound p) (hp : 17 ≤ p) {dec : Decoder p N}
    (hd : Dihedral dec) (s : ZMod p) {D : ZMod p} (hD : D ≠ 0) :
    1 / 16 ≤ (roundLaw dec s D).prob (fun z => Accept s D z ∧ Correct s D z) := by
  unfold roundLaw
  refine le_trans ?_ (Law.joint_ge (trialLaw dec s D) (fun _ => Law.uniform (Draw p (numTests p)))
    (fun z => Accept s D z ∧ Correct s D z) (Ready s D) 1 ?_)
  · rw [mul_one]
    exact ready_mass hw hp hd s hD
  · intro z hz
    obtain ⟨hc, he, hf, hg⟩ := hz
    apply le_of_eq
    symm
    apply Law.certain
    intro X
    have hpass : Pass s D (centre z.1) z.2.1 X := by
      rw [hc, he]
      exact fun _ => rfl
    have hcorrect : candidate z = (s,D) := by rw [candidate, hc, he]
    exact ⟨⟨hf, hg, fun he0 => hD (he.symm.trans he0), hpass⟩, hcorrect⟩

/-- Conditioning on the full trial leaves the tests uniform for every candidate. -/
theorem round_bad (hw : QuarticBound p) (hp : 17 ≤ p) (dec : Decoder p N)
    (s : ZMod p) {D : ZMod p} (hD : D ≠ 0) :
    (roundLaw dec s D).prob (fun z => Accept s D z ∧ ¬ Correct s D z) ≤ 1 / (16 * p) := by
  unfold roundLaw
  apply Law.joint_le
  intro z
  by_cases hn : candidate z = (s,D)
  · refine le_trans (le_of_eq (Law.impossible _ ?_)) (by positivity : (0 : ℝ) ≤ 1 / (16 * p))
    intro X h
    exact h.2 hn
  · refine le_trans ?_ (pass_mass hw hp hD (a := centre z.1) (E := z.2.1) hn)
    exact Law.mono _ (fun X h => h.1.2.2.2)

/-- Exhaustive search among squarefree candidates against an observed table. -/
def search (f : ZMod p → ℤ) : Option (ZMod p × ZMod p) :=
  if h : ∃ q : ZMod p × ZMod p, q.2 ≠ 0 ∧ ∀ x, f x = table q.1 q.2 x
  then some h.choose else none

theorem search_correct (hp : p ≠ 2) (s : ZMod p) {D : ZMod p} (hD : D ≠ 0) :
    search (table s D) = some (s,D) := by
  unfold search
  split
  · rename_i h
    exact congrArg some (table_unique hp hD h.choose_spec.2).symm
  · rename_i h
    exact (h ⟨(s,D), hD, fun _ => rfl⟩).elim

def outputProb (dec : Decoder p N) (s D : ZMod p) : ℝ :=
  if 17 ≤ p then (roundLaw dec s D).firstAccept (Accept s D) (Correct s D)
  else if search (table s D) = some (s,D) then 1 else 0

/-- Theorem 2. A correct acceptance has probability at least 1/16 per round
for p at least seventeen. Independent restarts terminate with probability one.
For every odd prime the output equals the hidden pair with probability at least 1 − 1/p. -/
theorem theorem2 (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (s D : ZMod p) (hD : D ≠ 0)
    {N : ℕ} (dec : Decoder p N) (hw : QuarticBound p) (hd : Dihedral dec) :
    1 - 1 / (p : ℝ) ≤ outputProb dec s D ∧
    (p < 17 → search (table s D) = some (s,D) ∧ outputProb dec s D = 1) ∧
    (17 ≤ p →
      (∀ (A : Draw p (offsets p)) z u, (shiftLaw dec s D A).mass (z,u) = bornMass dec s D A z u) ∧
      (∀ z, 0 ≤ (roundLaw dec s D).mass z) ∧
      (∑ z, (roundLaw dec s D).mass z) = 1 ∧
      1 / 16 ≤ (roundLaw dec s D).prob (fun z => Accept s D z ∧ Correct s D z) ∧
      (roundLaw dec s D).prob (fun z => Accept s D z ∧ ¬ Correct s D z) ≤ 1 / (16 * p) ∧
      (roundLaw dec s D).firstAccept (Accept s D) (fun _ => True) = 1 ∧
      (roundLaw dec s D).firstAccept (Accept s D) (fun z => ¬ Correct s D z) ≤ 1 / p ∧
      1 - 1 / (p : ℝ) ≤ (roundLaw dec s D).firstAccept (Accept s D) (Correct s D)) := by
  by_cases h : 17 ≤ p
  · have hg := round_good hw h hd s hD
    have hb := round_bad hw h dec s hD
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    have hr := Law.restart (roundLaw dec s D) (Accept s D) (Correct s D) hp0 hg hb
    exact ⟨by rw [outputProb, if_pos h]; exact hr.2.2, fun hl => (not_lt_of_ge h hl).elim,
      fun _ => ⟨shift_born dec s D, (roundLaw dec s D).nn, (roundLaw dec s D).total, hg, hb, hr⟩⟩
  · have hs := search_correct hp s hD
    have ho : outputProb dec s D = 1 := by rw [outputProb, if_neg h, if_pos hs]
    exact ⟨by rw [ho]; exact sub_le_self _ (by positivity), fun _ => ⟨hs,ho⟩, fun hh => (h hh).elim⟩

/-- Over the field of three elements the quartic estimate follows from the trivial bound. -/
theorem quartic_three : QuarticBound 3 := by
  intro f _ _ _
  have hs : (1 : ℝ) ≤ Real.sqrt 3 := by
    exact (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 3)).2 (by norm_num)
  calc
    _ ≤ ∑ x : ZMod 3, |(quadraticChar (ZMod 3) (f.eval x) : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : ZMod 3, (1 : ℝ) := by
      refine sum_le_sum fun x _ => ?_
      rcases chi_cases (f.eval x) with h | h | h <;> rw [h] <;> norm_num
    _ ≤ _ := by
      simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
      norm_num <;> linarith

/-- At p = 3 the one qubit measurement and the quartic estimate hold together.
A zero discriminant parameter is excluded from all outputs. -/
theorem theorem2_content :
    (3 : ℕ).Prime ∧ (3 : ℕ) ≠ 2 ∧ (1 : ZMod 3) ≠ 0 ∧ QuarticBound 3 ∧ Dihedral trineDecoder ∧
    1 - 1 / (3 : ℝ) ≤ outputProb trineDecoder 0 1 ∧
    ¬ (1 - 1 / (3 : ℝ) ≤ outputProb trineDecoder 0 0) := by
  have h := theorem2 3 (by decide) 0 1 one_ne_zero trineDecoder quartic_three trine_success
  refine ⟨by norm_num, by decide, one_ne_zero, quartic_three, trine_success, ?_, ?_⟩
  · simpa using h.1
  · have hs : search (table (0 : ZMod 3) 0) ≠ some (0,0) := by
      unfold search
      split
      · rename_i hq
        intro he
        exact hq.choose_spec.1 (congrArg Prod.snd (Option.some.inj he))
      · simp
    rw [outputProb, if_neg (by decide : ¬17 ≤ 3), if_neg hs]
    norm_num

end U08X
