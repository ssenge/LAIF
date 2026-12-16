import Mathlib
import CycB
import U12L6_Core
import U12L6_Lemma6
import U12L6_Main
import U12L6_Model

/-!
# Non-vacuity of Lemma 6

In the model of `U12L6_Model` every hypothesis of `U12L6.lemma6` holds, with `D0 = 5` above the
threshold of (b) and `μ(Y1) = 5` above the threshold of (c). Without the bound on `μ(Y1)` the
conclusion of (c) fails: for `κ = 10` no line has degree above `10`.
-/

open Module

namespace U12L6
namespace Model

lemma sp_le {T : AddSubgroup V} {M : Submodule ℤ V} (h : T ≤ M.toAddSubgroup) :
    Submodule.span ℚ (T : Set V) ≤ Submodule.span ℚ (M : Set V) :=
  Submodule.span_mono (fun x hx => h hx)

theorem lemma4c_model : Lemma4c (F' := ℚ) (F := ℚ) (O := ℤ) (V := V) dO dR 1 := by
  intro M Z hZM hsat hrk T hZT hTM hlt
  have hsp := sp_le hTM
  have hle := Submodule.finrank_mono hsp
  rw [rk_eq, rk_eq] at hlt
  have hlt' : finrank ℚ (Submodule.span ℚ (Z : Set V)) < finrank ℚ (Submodule.span ℚ (T : Set V)) :=
    hlt
  have h1 : finrank ℚ (Submodule.span ℚ (T : Set V)) = finrank ℚ (Submodule.span ℚ (M : Set V)) := by
    omega
  have heq := Submodule.eq_of_le_of_finrank_eq hsp h1
  have hT : dR T = dO M := by
    unfold dO dR
    show G (Submodule.span ℚ (T : Set V)) = G (Submodule.span ℚ (M : Set V))
    rw [heq]
  have hr : (rk' (F' := ℚ) T : ℝ) = (rk' (F' := ℚ) Z.toAddSubgroup : ℝ) + 1 := by
    rw [rk_eq, rk_eq]
    have : finrank ℚ (Submodule.span ℚ (T : Set V)) =
        finrank ℚ (Submodule.span ℚ (Z : Set V)) + 1 := by omega
    exact_mod_cast this
  have e : dR Z.toAddSubgroup = dO Z := rfl
  simp only [Nat.cast_one, Real.log_one, zero_div, add_zero]
  rw [hT, hr, e]
  ring_nf
  exact le_refl _

theorem lemma4d_model : Lemma4d (F' := ℚ) (F := ℚ) (O := ℤ) (V := V) dO dR 1 := by
  intro L hL T hTL hlt
  have hL' : rk' (F' := ℚ) L.toAddSubgroup = 1 := by rw [rk_eq]; exact hL
  rw [hL'] at hlt
  have h0 : rk' (F' := ℚ) T = 0 := by omega
  have hb : Submodule.span ℚ (T : Set V) = ⊥ := by
    rw [rk_eq] at h0; exact eq_bot_of_rank _ h0
  have : dR T = 0 := by unfold dR; rw [hb, G_bot]
  rw [this, hL', h0]
  have e : dR L.toAddSubgroup = dO L := rfl
  rw [e]
  simp

/-- The terms of the canonical filtration in the model. -/
noncomputable def Xm (i : ℕ) : AddSubgroup V :=
  if i = 0 then ⊥ else if i = 1 then l1.toAddSubgroup else Mlat.toAddSubgroup

lemma dR_l1 : dR l1.toAddSubgroup = 5 := dO_l1
lemma dR_M : dR Mlat.toAddSubgroup = 0 := dO_M

lemma l1_ne_bot : l1.toAddSubgroup ≠ ⊥ := by
  intro h
  have : e1 ∈ l1 := Submodule.subset_span (by simp)
  have h2 : e1 ∈ l1.toAddSubgroup := this
  rw [h] at h2
  exact e1_ne (by simpa using h2)

lemma l1_lt_M' : l1.toAddSubgroup < Mlat.toAddSubgroup := by
  refine lt_of_le_of_ne (fun x hx => l1_le_M hx) ?_
  intro h
  exact l1_lt_M.ne (by ext x; exact AddSubgroup.ext_iff.mp h x)

theorem semistable0 : MuMaxLE (F' := ℚ) dR l1.toAddSubgroup ⊥ 5 := by
  intro T _ hTl hlt
  have hsp := sp_le hTl
  have hle := Submodule.finrank_mono hsp
  have hl : finrank ℚ (Submodule.span ℚ (l1 : Set V)) = 1 := l1_line
  rw [rk_bot] at hlt
  rw [rk_eq] at hlt
  have h1 : finrank ℚ (Submodule.span ℚ (T : Set V)) = finrank ℚ (Submodule.span ℚ (l1 : Set V)) := by
    omega
  have heq := Submodule.eq_of_le_of_finrank_eq hsp h1
  have : dR T = 5 := by
    unfold dR; rw [heq, span_l1, G_L1]
  rw [this, dR_bot, rk_bot, rk_eq]
  have : (finrank ℚ (Submodule.span ℚ (T : Set V)) : ℝ) = 1 := by
    rw [h1, hl]; norm_num
  rw [this]; norm_num

theorem semistable1 : MuMaxLE (F' := ℚ) dR Mlat.toAddSubgroup l1.toAddSubgroup (-5) := by
  intro T hlT hTM hlt
  rw [rk_l1] at hlt
  have h2 : rk' (F' := ℚ) T = 2 := by
    have := finrank_le_two (Submodule.span ℚ (T : Set V))
    rw [rk_eq] at hlt ⊢; omega
  have : dR T = 0 := by
    unfold dR
    rw [eq_top_of_rank (Submodule.span ℚ (T : Set V)) (by rw [rk_eq] at h2; exact h2), G_top]
  rw [this, dR_l1, rk_l1, h2]; norm_num

/-- The canonical filtration `⊥ < ℤ e₁ < M` of the model. -/
noncomputable def CFm : CanFilt ℚ dR Mlat.toAddSubgroup where
  k := 2
  X := Xm
  X_zero := by simp [Xm]
  X_top := by simp [Xm]
  strict := by
    intro i hi
    interval_cases i
    · simpa [Xm] using bot_lt_iff_ne_bot.mpr l1_ne_bot
    · simpa [Xm] using l1_lt_M'
  rank_strict := by
    intro i hi
    interval_cases i
    · simp [Xm, rk_bot, rk_l1]
    · simp [Xm, rk_l1, rk_M]
  slope := fun i => if i = 0 then 5 else -5
  slope_eq := by
    intro i hi
    interval_cases i
    · simp [Xm, dR_l1, dR_bot, rk_bot, rk_l1]
    · simp [Xm, dR_l1, dR_M, rk_M, rk_l1]
      try norm_num
  slope_dec := by
    intro i hi
    have : i = 0 := by omega
    subst this
    simp
  semistable := by
    intro i hi
    interval_cases i
    · simpa [Xm] using semistable0
    · simpa [Xm] using semistable1


theorem thm107_model : Thm107 (F' := ℚ) ℚ dR Mlat CFm := by
  intro ℓ hle hsat a b hba hmin hmax
  have hr2 := finrank_le_two (Submodule.span ℚ (ℓ : Set V))
  have hrk : rk' (F' := ℚ) ℓ.toAddSubgroup = finrank ℚ (Submodule.span ℚ (ℓ : Set V)) := rfl
  have hdR : dR ℓ.toAddSubgroup = G (Submodule.span ℚ (ℓ : Set V)) := rfl
  by_cases h0 : finrank ℚ (Submodule.span ℚ (ℓ : Set V)) = 0
  · refine ⟨0, by simp [CFm], ?_⟩
    have hb := eq_bot_of_rank _ h0
    show ⊥ = ℓ.toAddSubgroup
    symm
    rw [AddSubgroup.eq_bot_iff_forall]
    intro x hx
    have : x ∈ Submodule.span ℚ (ℓ : Set V) := Submodule.subset_span hx
    rw [hb] at this
    simpa using this
  by_cases h2 : finrank ℚ (Submodule.span ℚ (ℓ : Set V)) = 2
  · refine ⟨2, by simp [CFm], ?_⟩
    have ht := eq_top_of_rank _ h2
    have : (ℓ : Set V) = (Mlat : Set V) := by
      have hs : (ℓ : Set V) = (Mlat : Set V) ∩ (Submodule.span ℚ (ℓ : Set V) : Set V) := hsat
      rw [hs, ht]; simp
    show Mlat.toAddSubgroup = ℓ.toAddSubgroup
    ext x
    exact (Set.ext_iff.mp this x).symm
  have h1 : finrank ℚ (Submodule.span ℚ (ℓ : Set V)) = 1 := by omega
  by_cases hL : Submodule.span ℚ (ℓ : Set V) = L1
  · refine ⟨1, by simp [CFm], ?_⟩
    have hs : (ℓ : Set V) = (Mlat : Set V) ∩ (Submodule.span ℚ (ℓ : Set V) : Set V) := hsat
    have hs2 : (l1 : Set V) = (Mlat : Set V) ∩ (Submodule.span ℚ (l1 : Set V) : Set V) := l1_sat
    rw [hL] at hs
    rw [span_l1] at hs2
    show l1.toAddSubgroup = ℓ.toAddSubgroup
    ext x
    have := Set.ext_iff.mp (hs2.trans hs.symm) x
    exact this
  · exfalso
    have hv : dR ℓ.toAddSubgroup = -5 := by rw [hdR]; exact G_line h1 hL
    have hm1 := hmin ⊥ bot_le (by rw [rk_bot, hrk, h1]; norm_num)
    have hm2 := hmax Mlat.toAddSubgroup (fun x hx => hx |> fun h => by
        exact (hle h)) le_rfl (by rw [rk_M, hrk, h1]; norm_num)
    rw [rk_bot, hrk, h1, dR_bot, hv] at hm1
    rw [rk_M, hrk, h1, dR_M, hv] at hm2
    norm_num at hm1 hm2
    linarith

lemma sat_line_eq {ℓ : Submodule ℤ V} (hle : ℓ ≤ Mlat) (hsat : CycB.Saturated ℚ Mlat ℓ)
    (hline : CycB.IsLine ℚ (ℓ : Set V)) :
    (Submodule.span ℚ (ℓ : Set V) = L1 → l1 ≤ ℓ) := by
  intro hL
  have hs : (ℓ : Set V) = (Mlat : Set V) ∩ (Submodule.span ℚ (ℓ : Set V) : Set V) := hsat
  have he : e1 ∈ ℓ := by
    have : e1 ∈ (Mlat : Set V) ∩ (Submodule.span ℚ (ℓ : Set V) : Set V) := by
      refine ⟨mem_M.mpr ⟨1, 0, by simp [e1]⟩, ?_⟩
      rw [hL]; exact Submodule.subset_span (by simp)
    rw [← hs] at this
    exact this
  exact (Submodule.span_le.mpr (by simpa using he))

theorem firstterm_model :
    FirstTermIneq ℚ dO Mlat (CFm.X 1) (CFm.slope 0) (Real.log ((1 : ℕ) : ℝ) / 2) := by
  have hX1 : CFm.X 1 = l1.toAddSubgroup := by simp [CFm, Xm]
  have hs0 : CFm.slope 0 = 5 := by simp [CFm]
  rw [hX1, hs0]
  simp only [Nat.cast_one, Real.log_one, zero_div, sub_zero]
  refine ⟨fun _ => ⟨l1, l1_le_M, l1_sat, l1_line, by rw [dO_l1]; norm_num⟩, ?_, ?_⟩
  · intro ℓ hle hsat hline hn
    have h1 : finrank ℚ (Submodule.span ℚ (ℓ : Set V)) = 1 := hline
    have hL : Submodule.span ℚ (ℓ : Set V) ≠ L1 := by
      intro hL
      exact hn (fun x hx => sat_line_eq hle hsat hline hL (by simpa using hx))
    have : dO ℓ = -5 := by
      show G (Submodule.span ℚ (ℓ : Set V)) = -5
      exact G_line h1 hL
    rw [this]; norm_num
  · intro ℓ hle hsat hline hsub
    have h1 : finrank ℚ (Submodule.span ℚ (ℓ : Set V)) = 1 := hline
    have he : e1 ∈ ℓ := hsub (Submodule.subset_span (by simp))
    have hL1 : L1 ≤ Submodule.span ℚ (ℓ : Set V) := by
      unfold L1
      rw [Submodule.span_le]
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact Submodule.subset_span he
    have hL : Submodule.span ℚ (ℓ : Set V) = L1 :=
      (Submodule.eq_of_le_of_finrank_eq hL1 (by rw [finrank_L1, h1])).symm
    have : dO ℓ = 5 := by
      show G (Submodule.span ℚ (ℓ : Set V)) = 5
      rw [hL, G_L1]
    rw [this]; norm_num

end Model

open Model in
/-- Non-vacuity of Lemma 6: all hypotheses of `lemma6` hold in the model, the threshold of (b) is met by
`ℓ0 = ℤ e₁` with `D0 = 5`, and the hypotheses of (c) hold with `W = {ℤ e₁}`, `Y1 = ℤ e₁`, `κ = 0`. -/
theorem lemma6_nonvacuous :
    (∀ ℓ0 : Submodule ℤ V, ℓ0 ≤ Mlat → CycB.Saturated ℚ Mlat ℓ0 → CycB.IsLine ℚ (ℓ0 : Set V) →
      (MuMaxLE (F' := ℚ) dR Mlat.toAddSubgroup ℓ0.toAddSubgroup
          (-dO ℓ0 + Real.log ((1 : ℕ) : ℝ) / 2) ∧
        MuMinGE (F' := ℚ) dR ℓ0.toAddSubgroup (dO ℓ0 - Real.log ((1 : ℕ) : ℝ))) ∧
      (Real.log ((1 : ℕ) : ℝ) / 2 + Real.log ((1 : ℕ) : ℝ) / 4 + 3 / 16 < dO ℓ0 →
        ∃ j, j + 1 < CFm.k ∧ CFm.X (j + 1) = ℓ0.toAddSubgroup ∧
          3 / 8 < CFm.slope j - CFm.slope (j + 1))) ∧
    (3 / 16 < dO l1) ∧
    (∃ ℓ : Submodule ℤ V, ℓ ≤ Mlat ∧ CycB.Saturated ℚ Mlat ℓ ∧ CycB.IsLine ℚ (ℓ : Set V) ∧
        (ℓ : Set V) = (Mlat : Set V) ∩ (Submodule.span ℚ (l1 : Set V) : Set V) ∧ (0 : ℝ) < dO ℓ) := by
  have hmain := lemma6 (O := ℤ) (F' := ℚ) (F := ℚ) (V := V) (r' := 1) (n := 1) le_rfl le_rfl
    lemma4c_model lemma4d_model Mlat (by rw [span_M]; simp [finrank_V]) dO_M dR_bot CFm thm107_model
  refine ⟨hmain.1, by rw [dO_l1]; norm_num, ?_⟩
  have hX1 : CFm.X 1 = l1.toAddSubgroup := by simp [CFm, Xm]
  refine hmain.2 (by simp [CFm]) firstterm_model {l1.toAddSubgroup} ?_ ?_ ?_ l1.toAddSubgroup rfl
    l1_ne_bot ?_ l1_lt_M'.ne 0 le_rfl ?_
  · intro a ha b hb hab
    exact absurd ((Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm) hab
  · intro T hT
    rw [Set.mem_singleton_iff] at hT
    exact ⟨1, by simp [CFm], by rw [hT]; simp [CFm, Xm]⟩
  · intro j hj _
    have : j = 0 := by simp [CFm] at hj; omega
    subst this
    simpa [CFm, Xm] using rfl
  · intro T hT _
    rw [Set.mem_singleton_iff] at hT
    rw [hT]
  · rw [dR_l1, rk_l1]; simp

/-- Without the bound on `μ(Y1)` the conclusion of (c) fails: no line has degree above `10`. -/
theorem lemma6c_conclusion_fails_without_bound :
    ¬ ∃ ℓ : Submodule ℤ Model.V, ℓ ≤ Model.Mlat ∧ CycB.Saturated ℚ Model.Mlat ℓ ∧
      CycB.IsLine ℚ (ℓ : Set Model.V) ∧ (10 : ℝ) < Model.dO ℓ := by
  rintro ⟨ℓ, -, -, -, h⟩
  have h' : (10 : ℝ) < Model.G (Submodule.span ℚ (ℓ : Set Model.V)) := h
  linarith [Model.G_le (Submodule.span ℚ (ℓ : Set Model.V))]

end U12L6
