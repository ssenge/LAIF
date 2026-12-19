import Mathlib
import U11N2_Main
import U11G_NonVac

/-!
# Non-vacuity and failing cases

Part 1: a decoder model with one slot and a law with two error points satisfies every hypothesis
of `fact23b_of_slot_concentration`; a law with tail mass above `f₀/10` violates the moment bound.
Part 2: the segment of a smooth slot model is decodable; without smoothness it is not.
-/

noncomputable section

open Real

namespace U11N2

/-- The decoder model with one slot in `ℝ`, the error law `ν` on the finite type `Er`, errors
`ev`; all other data are trivial. -/
def mkModel (Er : Type) [Fintype Er] (ν : Er → ℝ) (hν : ∀ e, 0 ≤ ν e) (hs : ∑ e, ν e = 1)
    (ev : Er → ℝ) : U11Q.DecoderModel 1 ℝ where
  W := Unit
  T := Unit
  Err := Er
  μ := fun _ => 1
  ν := ν
  lam := fun _ _ _ => 1
  ev := fun e _ => ev e
  th := fun _ _ _ _ _ => 1
  A := fun _ _ _ _ _ => 0
  dec := fun _ _ => 0
  μ_nonneg := fun _ => zero_le_one
  μ_sum := by simp
  ν_nonneg := hν
  ν_sum := hs
  lam_nonneg := fun _ _ _ => zero_le_one
  lam_sum := by simp

lemma lineSlot_slotSq (x : ℝ) : U11E.slotSq 2 U11E.lineSlot x = x ^ 2 := by
  unfold U11E.slotSq
  rw [U11E.Slot.norm_proj_sq]
  change ((2 : ℕ) : ℝ) / 2 * ∑ i : Fin 1, (inner ℝ (1 : ℝ) x) ^ 2 = x ^ 2
  simp

lemma tn_const {a : ℝ} (ha : 0 ≤ a) : U11Q.tn (fun _ : Fin 1 => a) = a := by
  apply le_antisymm
  · rw [U11Q.tn_le_iff]; intro j; simp [abs_of_nonneg ha]
  · exact U11Q.norm_le_tn (fun _ : Fin 1 => a) 0 |>.trans' (by simp [abs_of_nonneg ha])

lemma tn_le_line (a : ℝ) :
    U11Q.tn (fun _ : Fin 1 => a) ≤
      U11E.tripleNorm 2 (fun _ : Fin (2 / 2) => U11E.lineSlot) a := by
  refine tn_le_tripleNorm (S := 1) (N := 2) (d := 1) (by norm_num) _ _ a ?_
  intro j
  rw [lineSlot_slotSq, Real.sqrt_sq_eq_abs]
  simp

/-- The model with the two-point error law of width `instS/3`. -/
def M1 : U11Q.DecoderModel 1 ℝ :=
  mkModel Bool U11E.half (fun _ => by simp [U11E.half]) (by simp [U11E.half])
    (U11E.twoPoint (U11E.instS / 3))

/-- **Non-vacuity of `fact23b_of_slot_concentration`.**  One slot, a nonconstant law with two error
points, `N = 2`, `d = 1`, `C₁ = 2`, `κ = 9`, `f₀ = d₀ = 1`: all hypotheses hold and the
conclusion follows. -/
theorem fact23b_instance : M1.Fact23b 1 (1 / 10) := by
  refine fact23b_of_slot_concentration M1 (E := ℝ) (U11E.twoPoint (U11E.instS / 3)) 2 1
    le_rfl le_rfl 2 9 1 1 U11E.instS le_rfl (by norm_num) one_pos le_rfl one_pos ?_ rfl
    (fun _ => U11E.lineSlot) (fun e => tn_le_line _) (U11E.twoPoint_fact23c U11E.instS_pos)
  have : Real.log (40 * ((2 : ℕ) : ℝ) / 1) ≤ 80 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 40 * ((2 : ℕ) : ℝ) / 1 by norm_num)
    norm_num at this ⊢; linarith
  nlinarith

/-- The law of `M1` is not constant: the two error points have different values. -/
theorem M1_nonconstant : M1.ev true 0 ≠ M1.ev false 0 := by
  have := U11E.instS_pos
  simp only [M1, mkModel, U11E.twoPoint, if_true, Bool.false_eq_true, if_false]
  intro h
  linarith

/-- The model with the error `100` with probability one. -/
def M2 : U11Q.DecoderModel 1 ℝ :=
  mkModel Unit (fun _ => 1) (fun _ => zero_le_one) (by simp) (fun _ => 100)

/-- **Failing case of part 1.**  The law of `M2` has tail mass `1 > f₀/10 = 1/10` above `d₀ = 1`,
so the conclusion fails; every other hypothesis holds (the slot norms of the state are those of the
error vector), and the moment bound is violated at the width `1`. -/
theorem fact23b_fails :
    ¬ M2.Fact23b 1 (1 / 10) ∧
    (∀ e, U11Q.tn (M2.ev e) ≤
      U11E.tripleNorm 2 (fun _ : Fin (2 / 2) => U11E.lineSlot) ((fun _ : Unit => (100 : ℝ)) e)) ∧
    ¬ U11E.Fact23c M2.ν (fun _ : Unit => (100 : ℝ)) 1 := by
  refine ⟨?_, fun e => tn_le_line _, U11E.fails_without_fact23c.2⟩
  intro h
  have h1 : (1 : ℝ) < U11Q.tn (fun _ : Fin 1 => (100 : ℝ)) := by
    rw [tn_const (by norm_num)]; norm_num
  unfold U11Q.DecoderModel.Fact23b at h
  change ∑ _e : Unit, (1 : ℝ) * U11Q.ind ((1 : ℝ) < U11Q.tn (fun _ : Fin 1 => (100 : ℝ))) ≤ 1 / 10
    at h
  rw [Finset.univ_unique, Finset.sum_singleton] at h
  have h2 : U11Q.ind ((1 : ℝ) < U11Q.tn (fun _ : Fin 1 => (100 : ℝ))) = 1 := by
    unfold U11Q.ind; rw [if_pos h1]
  rw [show U11Q.ind ((1 : ℝ) < U11Q.tn (fun _ : Fin 1 => (100 : ℝ))) = 1 from h2] at h
  norm_num at h

/-! ### Part 2 -/

open U11G in
/-- **Non-vacuity of `dec_of_5e` and `lemma213e_of_5e`.**  The segment of the slot model
`exModel (1/h) 1` satisfies every hypothesis of step 5(e); its invariants give the single-slot
decodability, and the segment is the one of the data `Θs`, `As` below. -/
theorem dec_instance :
    ∃ (M : SlotModel 16 2) (ϖ : ℝ),
      U11D.Dec (theta0 2 ϖ) M.Θ (U11AD.slotEmb M M.A) (U11AD.slotEmb M (M.Pi M.u0)) := by
  have h := hh2_ge
  have hε := epsEx_pos
  have hb : (exModel (1 / hh 2) 1).Prop209b 1 epsEx := exModel_b _ _ _ _ zero_le_one hε.le
  have hc : (exModel (1 / hh 2) 1).Prop209c 1 epsEx := by
    intro _ μ _
    simp only [exModel]
    rw [show 1 / hh 2 * μ - 1 / hh 2 * μ = 0 by ring, abs_zero]; positivity
  have hne : hh 2 ≠ 0 := by positivity
  have hgap : (1 : ℝ) ≤ |(exModel (1 / hh 2) 1).lnF0 (hh 2) - (exModel (1 / hh 2) 1).lnF0 0| := by
    simp only [exModel]
    rw [show 1 / hh 2 * hh 2 - 1 / hh 2 * 0 = 1 by field_simp; ring]; simp
  exact ⟨exModel (1 / hh 2) 1, 1, U11N2.dec_of_5e _ (by norm_num) (by norm_num) le_rfl one_pos
    (by norm_num : (12 : ℝ) ≤ 12) one_pos hε le_rfl hb hc trivial rfl hgap⟩

open U11G in
/-- The segment data of the model `exModel (1/h) 1` as a family indexed by `(i, j, u)` for the
single slot, and the matching hypothesis of `lemma213e_of_5e` at the offset `0`. -/
theorem lemma213e_instance_segment :
    U11D.Dec (theta0 2 1) (exModel (1 / hh 2) 1).Θ
      (U11AD.slotEmb (exModel (1 / hh 2) 1) (exModel (1 / hh 2) 1).A)
      (0 : VS 16) := by
  obtain ⟨M, ϖ, h⟩ := dec_instance
  have h1 := hh2_ge
  have hε := epsEx_pos
  have hb : (exModel (1 / hh 2) 1).Prop209b 1 epsEx := exModel_b _ _ _ _ zero_le_one hε.le
  have hc : (exModel (1 / hh 2) 1).Prop209c 1 epsEx := by
    intro _ μ _
    simp only [exModel]
    rw [show 1 / hh 2 * μ - 1 / hh 2 * μ = 0 by ring, abs_zero]; positivity
  have hne : hh 2 ≠ 0 := by positivity
  have hgap : (1 : ℝ) ≤ |(exModel (1 / hh 2) 1).lnF0 (hh 2) - (exModel (1 / hh 2) 1).lnF0 0| := by
    simp only [exModel]
    rw [show 1 / hh 2 * hh 2 - 1 / hh 2 * 0 = 1 by field_simp; ring]; simp
  have := U11N2.dec_of_5e (exModel (1 / hh 2) 1) (by norm_num) (by norm_num) le_rfl one_pos
    (by norm_num : (12 : ℝ) ≤ 12) one_pos hε le_rfl hb hc trivial rfl hgap
  convert this using 2
  simp [exModel]

open U11G in
/-- The model `exModel 0 1` without smoothness (`Smooth := False`). -/
def exModelNS : SlotModel 16 2 := { exModel 0 1 with Smooth := False }

open U11G in
/-- **Failing case of part 2.**  Without smoothness the conclusion fails: the model `exModelNS` has
`Prop209b`, `Prop209c` (vacuously), full span and the gap, but its segment is not decodable, in
the slot form and in the single-slot form. -/
theorem lemma213e_fails_without_smooth :
    exModelNS.Prop209b 1 epsEx ∧ exModelNS.Prop209c 1 epsEx ∧ exModelNS.spanX = ⊤ ∧
    (1 : ℝ) ≤ |exModelNS.lnF0 (hh 2) - exModelNS.lnF0 0| ∧ ¬ exModelNS.Smooth ∧
    ¬ exModelNS.Decodable 1 ∧
    ¬ U11D.Dec (theta0 2 1) exModelNS.Θ (U11AD.slotEmb exModelNS exModelNS.A)
      (U11AD.slotEmb exModelNS (exModelNS.Pi exModelNS.u0)) := by
  have h := hh2_ge
  have hε := epsEx_pos
  have hne : hh 2 ≠ 0 := by positivity
  have hnd : ¬ exModelNS.Decodable 1 := by
    rintro ⟨h1, -⟩
    have hΘ : exModelNS.Θ = 0 ^ 2 := exModel_Θ 0 1
    rw [hΘ] at h1
    have : 0 < theta0 2 1 := by unfold theta0; positivity
    norm_num at h1
    linarith
  refine ⟨fun μ hμ w hw => exModel_b 0 1 1 epsEx zero_le_one hε.le μ hμ w hw, fun hs => by intro; exact hs.elim, rfl, ?_, (by intro h; exact h), hnd, ?_⟩
  · simp only [exModelNS, exModel]
    rw [show 1 / hh 2 * hh 2 - 1 / hh 2 * 0 = 1 by field_simp; ring]; simp
  · intro hd; exact hnd ((U11AD.decodable_iff_dec exModelNS 1).2 hd)

end U11N2
