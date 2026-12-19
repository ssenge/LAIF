import Mathlib
import U11N8_NonVac

/-!
# Instances of the one-round statements, and the event with `¬ SegND`

The model `M0` of the test with the ideal oracle and the decoder returning its input satisfies
all hypotheses of the one-round statements. A second model has failure probability `1`, and every
run returns a segment that is not decodable: the one-round event holds there by its second
alternative, while the event with the alternative `∃ k, Ret ∧ ¬ SegND` has probability `0`.
-/

open MeasureTheory U11M2 U11M3 MlweC U11Q
open scoped ENNReal

namespace U11N8

lemma fail_nonneg {S : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NeZero S]
    (M : DecoderModel S F) (d0 : ℝ) (I : ℕ) (a : M.W) : 0 ≤ M.fail d0 I a :=
  Finset.sum_nonneg (fun z _ => mul_nonneg (M.kap_nonneg a z) (ind_nonneg _))

lemma pow_neg6 : ((1 : ℕ) : ℝ) * 2 ^ (-((P1.n : ℕ) : ℝ)) ≤ 1 / 32 := by
  have h6 : (P1.n : ℝ) = 6 := by norm_num [P1, Par.n]
  have h64 : (2 : ℝ) ^ (-(6 : ℝ)) = 1 / 64 := by
    rw [Real.rpow_neg (by norm_num), show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [h6, h64]; norm_num

lemma N1_ok : (2 * Real.log (5 / (1 / 4 : ℝ)) / (1 / 3072 : ℝ)) ≤ ((18432 : ℕ) : ℝ) := by
  have := U11Q.log20
  have h : (5 : ℝ) / (1 / 4) = 20 := by norm_num
  rw [h]
  push_cast
  rw [div_le_iff₀ (by norm_num)]
  linarith

/-- R1 on the model `M0`: all hypotheses hold and the conclusion follows. -/
theorem nonvac_R1 (hsd : I_sd_map) :
    ∃ R : ℝ, I_Thm196b stdLat1 R (⊥ : AddSubgroup (Eu 1)) (qsIdeal (Gd := ⊥) stdLat1) ∧
    1 - 1 / 4 ≤ prob (M0.space 18432) (fun x =>
      (M0.fail 1 3 x.1 ≤ 1 / 3072 ∧
        Accurate stdLat1 (next (qsIdeal (Gd := ⊥) stdLat1) (idDec 1) 1) (1 / 2) (1 / 2) 1) ∨
      ∃ k, M0.Ret 1 3 x.1 (x.2 k) ∧ M0.SegND 1 1 3 Θ0 A0 x.1 (x.2 k)) := by
  obtain ⟨R, hR⟩ := discr_exists stdLat1 (P1.q : ℝ) (1 / 2) (by positivity)
  refine ⟨R, ideal_thm196b stdLat1 R _, ?_⟩
  have hf : (idDec 1).f ⊥ 1 = 0 := by unfold Decoder.f; rw [idDec_S one_pos]; norm_num
  exact R1 M0 stdLat1 R (⊥ : AddSubgroup (Eu 1)) (qsIdeal (Gd := ⊥) stdLat1) (fun _ => idDec 1)
    hsd (ideal_thm196b stdLat1 R _) (θ0 := 1) (d0 := 1) (B := 1) (q0 := 0.18 ^ 16)
    (f0 := 1 / 3072) (ε0 := 1 / 4) (s := 1) (lo := 1 / 2) (hi := 1 / 2) (I := 3) (N1 := 18432)
    (N := 1) (Θs := Θ0) (As := A0)
    (fun a => by rw [hf]; exact fail_nonneg M0 1 3 a) one_pos one_pos one_pos (by norm_num)
    (by norm_num) (by norm_num) le_rfl (by norm_num) N1_ok M0_fact (by norm_num) M0_babai
    (M0_mom _ (by positivity) _) one_pos (by norm_num [P1]) (by norm_num) le_rfl pow_neg6
    (by norm_num [P1]) (fun σ h1 h2 => hR σ (by linarith) h2)

/-- R3 on the model `M0`. -/
theorem nonvac_R3 (hsd : I_sd_map) :
    ∃ R : ℝ, I_Thm196b stdLat1 R (⊥ : AddSubgroup (Eu 1)) (qsIdeal (Gd := ⊥) stdLat1) ∧
    1 - 1 / 4 ≤ prob (M0.space 18432) (fun x =>
      (M0.fail 1 3 x.1 ≤ 1 / 3072 ∧
        Accurate stdLat1 (next (qsIdeal (Gd := ⊥) stdLat1) (idDec 1) 1) (1 / 2) (1 / 2) 1) ∧
      ∀ k, ¬ M0.Ret 1 3 x.1 (x.2 k)) := by
  obtain ⟨R, hR⟩ := discr_exists stdLat1 (P1.q : ℝ) (1 / 2) (by positivity)
  refine ⟨R, ideal_thm196b stdLat1 R _, ?_⟩
  have hf : (idDec 1).f ⊥ 1 = 0 := by unfold Decoder.f; rw [idDec_S one_pos]; norm_num
  exact R3 M0 stdLat1 R (⊥ : AddSubgroup (Eu 1)) (qsIdeal (Gd := ⊥) stdLat1) (fun _ => idDec 1)
    hsd (ideal_thm196b stdLat1 R _) (θ0 := 1) (d0 := 1) (B := 1) (q0 := 0.18 ^ 16)
    (f0 := 1 / 3072) (ε0 := 1 / 4) (s := 1) (lo := 1 / 2) (hi := 1 / 2) (I := 3) (N1 := 18432)
    (N := 1) (Θs := Θ0) (As := A0)
    (fun a => by rw [hf]; exact fail_nonneg M0 1 3 a) one_pos one_pos one_pos (by norm_num)
    (by norm_num) (by norm_num) le_rfl (by norm_num) N1_ok M0_fact (by norm_num) M0_babai
    (M0_mom _ (by positivity) _) M0_smooth one_pos (by norm_num [P1]) (by norm_num) le_rfl
    pow_neg6 (by norm_num [P1]) (fun σ h1 h2 => hR σ (by linarith) h2)

/-! ### A model in which every run returns a nondecodable segment -/

/-- One slot, one random choice, the error `0`; the estimates are `Θ' = 1`, `A' = 1`, and the
rounding returns `0` only for states of Euclidean norm below `2`. -/
noncomputable def Mx : DecoderModel 1 ℝ :=
  { M0 with
    th := fun _ _ _ _ _ => 1
    A := fun _ _ _ _ _ => 1
    dec := fun _ x => if en ((0 : Fin 1 → ℝ) - x) < 2 then 0 else 1 }

/-- The invariants of the segments: all zero. -/
def Θz : ℕ → Fin 1 → (Fin 1 → ℝ) → ℝ := fun _ _ _ => 0
def Az : ℕ → Fin 1 → (Fin 1 → ℝ) → ℝ := fun _ _ _ => 0

lemma Mx_babai : Mx.Babai (1 / 4) := by
  intro e x h
  have h2 : en ((0 : Fin 1 → ℝ) - x) < 2 := by
    have : (1 : ℝ) / (2 * (1 / 4)) = 2 := by norm_num
    rw [this] at h
    exact h
  show (if en ((0 : Fin 1 → ℝ) - x) < 2 then (0 : Fin 1 → ℝ) else 1) = 0
  rw [if_pos h2]

lemma Mx_fact : Mx.Fact23b 1 (0.18 ^ 16) := M0_fact

lemma xi_Mx (a : Mx.W) (z : Mx.Err × Mx.T) :
    Mx.xi 1 a z 1 = fun _ => 2 := by
  funext j
  simp [DecoderModel.xi, xiSeq, Mx, dd]

lemma Mx_mom (p : ℝ) (hp : 0 ≤ p) (I : ℕ) : Mx.MoMFailAll 400 1 p Θz Az I := by
  intro e _ i _ x _
  have hclose : ∀ ω : Mx.W × Mx.T, ∀ j, CloseO 400 1 Θz Az (Mx.ev e)
      (fun i j y => Mx.th i j y.1 e y.2) (fun i j y => Mx.A i j y.1 e y.2) ω i j := by
    intro ω j
    unfold CloseO Close
    simp [Mx, Θz, Az]
  have h0 : prob (fun y : Mx.W × Mx.T => Mx.μ y.1 * Mx.lam y.1 e y.2)
      (fun ω => xiO (1 : ℝ) (fun i j y => Mx.th i j y.1 e y.2)
        (fun i j y => Mx.A i j y.1 e y.2) ω i = x ∧ ∃ j, ¬ CloseO 400 1 Θz Az (Mx.ev e)
          (fun i j y => Mx.th i j y.1 e y.2) (fun i j y => Mx.A i j y.1 e y.2) ω i j) = 0 := by
    unfold prob
    refine Finset.sum_eq_zero (fun ω _ => ?_)
    have : ¬ (xiO (1 : ℝ) (fun i j y => Mx.th i j y.1 e y.2)
        (fun i j y => Mx.A i j y.1 e y.2) ω i = x ∧ ∃ j, ¬ CloseO 400 1 Θz Az (Mx.ev e)
          (fun i j y => Mx.th i j y.1 e y.2) (fun i j y => Mx.A i j y.1 e y.2) ω i j) := by
      rintro ⟨-, j, hj⟩; exact hj (hclose ω j)
    rw [ind_of_not this, mul_zero]
  rw [h0]
  exact mul_nonneg hp (prob_nonneg (fun ω => by simp [Mx, M0]) _)

lemma Mx_ret_segND (a : Mx.W) (z : Mx.Err × Mx.T) :
    Mx.Ret 1 1 a z ∧ Mx.SegND 400 1 1 Θz Az a z := by
  have hxi : Mx.xi 1 a z 1 = fun _ => 2 := xi_Mx a z
  have hx1 : xiSeq (S := 1) (F := ℝ) 1 (fun i j => Mx.th i j a z.1 z.2)
      (fun i j => Mx.A i j a z.1 z.2) 1 = fun _ => 2 := hxi
  have hx0 : xiSeq (S := 1) (F := ℝ) 1 (fun i j => Mx.th i j a z.1 z.2)
      (fun i j => Mx.A i j a z.1 z.2) 0 = 0 := rfl
  have hFl : Mx.Fl 1 1 a z := by
    unfold DecoderModel.Fl
    rw [hxi]
    show (if en ((0 : Fin 1 → ℝ) - fun _ => 2) < 2 then (0 : Fin 1 → ℝ) else 1) ≠ 0
    have : ¬ en ((0 : Fin 1 → ℝ) - fun _ => (2 : ℝ)) < 2 := by
      simp [en]
    rw [if_neg this]
    intro h
    have := congrFun h 0
    simp at this
  have hBig : ¬ Mx.Big 1 z := by
    unfold DecoderModel.Big
    have : tn (Mx.ev z.1) ≤ 1 := (tn_le_iff _).2 (fun j => by simp [Mx, M0])
    exact not_lt.2 this
  refine ⟨⟨hFl, hBig⟩, ?_⟩
  unfold DecoderModel.SegND CaseII
  refine ⟨0, by norm_num, ?_, ?_, fun i' h => absurd h (Nat.not_lt_zero _), 0, ?_, ?_⟩
  · rw [hx0]
    exact (tn_le_iff _).2 (fun j => by simp [Mx, M0, dd])
  · rw [hx1]
    exact (lt_tn_iff _).2 ⟨0, by simp [Mx, M0, dd]; norm_num⟩
  · rw [hx1]
    simp [Mx, M0, dd]; norm_num
  · intro h
    have := h.1
    simp [Θz] at this
    norm_num at this

/-- The statement R1 applies to this model: the test returns a nondecodable segment with
probability at least `3/4`. -/
theorem R1_on_Mx (hsd : I_sd_map) :
    ∃ R : ℝ, I_Thm196b stdLat1 R (⊥ : AddSubgroup (Eu 1)) (qsIdeal (Gd := ⊥) stdLat1) ∧
    1 - 1 / 4 ≤ prob (Mx.space 18432) (fun x =>
      (Mx.fail 1 1 x.1 ≤ 1 / 3072 ∧
        Accurate stdLat1 (next (qsIdeal (Gd := ⊥) stdLat1) (idDec 1) 1) (1 / 2) (1 / 2) 1) ∨
      ∃ k, Mx.Ret 1 1 x.1 (x.2 k) ∧ Mx.SegND 400 1 1 Θz Az x.1 (x.2 k)) := by
  obtain ⟨R, hR⟩ := discr_exists stdLat1 (P1.q : ℝ) (1 / 2) (by positivity)
  refine ⟨R, ideal_thm196b stdLat1 R _, ?_⟩
  have hf : (idDec 1).f ⊥ 1 = 0 := by unfold Decoder.f; rw [idDec_S one_pos]; norm_num
  exact R1 Mx stdLat1 R (⊥ : AddSubgroup (Eu 1)) (qsIdeal (Gd := ⊥) stdLat1) (fun _ => idDec 1)
    hsd (ideal_thm196b stdLat1 R _) (θ0 := 400) (d0 := 1) (B := 1 / 4) (q0 := 0.18 ^ 16)
    (f0 := 1 / 3072) (ε0 := 1 / 4) (s := 1) (lo := 1 / 2) (hi := 1 / 2) (I := 1) (N1 := 18432)
    (N := 1) (Θs := Θz) (As := Az)
    (fun a => by rw [hf]; exact fail_nonneg Mx 1 1 a) (by norm_num) one_pos (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) N1_ok Mx_fact (by norm_num)
    Mx_babai (Mx_mom _ (by positivity) _) one_pos (by norm_num [P1]) (by norm_num) le_rfl pow_neg6
    (by norm_num [P1]) (fun σ h1 h2 => hR σ (by linarith) h2)

/-- The literal event with the alternative `∃ k, Ret ∧ ¬ SegND` has probability `0` on the same
model, so the bound `1 - ε0` fails for it although every hypothesis of `R1` holds. -/
theorem R1_neg_event_false :
    ¬ (1 - 1 / 4 ≤ prob (Mx.space 18432) (fun x =>
      (Mx.fail 1 1 x.1 ≤ 1 / 3072 ∧
        Accurate stdLat1 (next (qsIdeal (Gd := ⊥) stdLat1) (idDec 1) 1) (1 / 2) (1 / 2) 1) ∨
      ∃ k, Mx.Ret 1 1 x.1 (x.2 k) ∧ ¬ Mx.SegND 400 1 1 Θz Az x.1 (x.2 k))) := by
  intro h
  have hfail : ∀ a : Mx.W, Mx.fail 1 1 a = 1 := by
    intro a
    unfold DecoderModel.fail
    have : ∀ z, ind (Mx.Fl 1 1 a z) = 1 := fun z => by
      simp [ind, (Mx_ret_segND a z).1.1]
    simp_rw [this, mul_one]
    exact Mx.kap_sum a
  have h0 : prob (Mx.space 18432) (fun x =>
      (Mx.fail 1 1 x.1 ≤ 1 / 3072 ∧
        Accurate stdLat1 (next (qsIdeal (Gd := ⊥) stdLat1) (idDec 1) 1) (1 / 2) (1 / 2) 1) ∨
      ∃ k, Mx.Ret 1 1 x.1 (x.2 k) ∧ ¬ Mx.SegND 400 1 1 Θz Az x.1 (x.2 k)) = 0 := by
    unfold prob
    refine Finset.sum_eq_zero (fun x _ => ?_)
    have : ¬ ((Mx.fail 1 1 x.1 ≤ 1 / 3072 ∧
        Accurate stdLat1 (next (qsIdeal (Gd := ⊥) stdLat1) (idDec 1) 1) (1 / 2) (1 / 2) 1) ∨
      ∃ k, Mx.Ret 1 1 x.1 (x.2 k) ∧ ¬ Mx.SegND 400 1 1 Θz Az x.1 (x.2 k)) := by
      rintro (⟨h1, -⟩ | ⟨k, -, hk⟩)
      · rw [hfail] at h1; norm_num at h1
      · exact hk (Mx_ret_segND _ _).2
    rw [ind_of_not this, mul_zero]
  rw [h0] at h
  norm_num at h

end U11N8
