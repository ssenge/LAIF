import Mathlib
import CycB
import U12L6_Core

/-!
# Lemma 6 (the rank-one branch): proof from the named hypotheses

Parts (a), (b), (c) of Lemma 6 for a lattice `M` of `F`-rank two and degree zero, with the slope
bounds of Lemma 4, the slope inequality for the first term, and [1, Theorem 10.7] as hypotheses
(`Lemma4c`, `Lemma4d`, `FirstTermIneq`, `Thm107` of `U12L6_Core`).
-/

open Module

namespace U12L6

section Proofs
variable {O F' F V : Type*} [CommRing O] [Field F'] [Field F] [Algebra F' F] [Algebra O F]
  [AddCommGroup V] [Module O V] [Module F V] [Module F' V] [IsScalarTower O F V]
  [IsScalarTower F' F V]

lemma CanFilt.mono {d : AddSubgroup V → ℝ} {M : AddSubgroup V} (CF : CanFilt F' d M) {i j : ℕ}
    (h : i ≤ j) (hj : j ≤ CF.k) : CF.X i ≤ CF.X j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (CF.strict j (by omega)).le

lemma rk'_bot : rk' (F' := F') (⊥ : AddSubgroup V) = 0 := by
  unfold rk'
  simp

lemma CanFilt.rk_pos {d : AddSubgroup V → ℝ} {M : AddSubgroup V} (CF : CanFilt F' d M) {i : ℕ}
    (h1 : 1 ≤ i) (hi : i ≤ CF.k) : 0 < rk' (F' := F') (CF.X i) := by
  induction i, h1 using Nat.le_induction with
  | base =>
    have := CF.rank_strict 0 (by omega)
    rwa [CF.X_zero, rk'_bot] at this
  | succ i hi1 ih => exact (ih (by omega)).trans (CF.rank_strict i (by omega))

lemma CanFilt.slope_le {d : AddSubgroup V → ℝ} {M : AddSubgroup V} (CF : CanFilt F' d M) {i : ℕ}
    (hi : i < CF.k) : CF.slope i ≤ CF.slope 0 := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact (CF.slope_dec i hi).le.trans (ih (by omega))

/-- Degrees of the terms are bounded by the first slope times the rank. -/
lemma CanFilt.deg_le {d : AddSubgroup V → ℝ} {M : AddSubgroup V} (CF : CanFilt F' d M)
    (hd0 : d ⊥ = 0) {i : ℕ} (hi : i ≤ CF.k) :
    d (CF.X i) ≤ CF.slope 0 * (rk' (F' := F') (CF.X i) : ℝ) := by
  induction i with
  | zero => simp [CF.X_zero, hd0, rk'_bot]
  | succ i ih =>
    have hik : i < CF.k := by omega
    have hpos : (0 : ℝ) < (rk' (F' := F') (CF.X (i + 1)) : ℝ) - rk' (F' := F') (CF.X i) := by
      have := CF.rank_strict i hik
      have : (rk' (F' := F') (CF.X i) : ℝ) < rk' (F' := F') (CF.X (i + 1)) := by exact_mod_cast this
      linarith
    have he := CF.slope_eq i hik
    rw [eq_div_iff hpos.ne'] at he
    have hs := CF.slope_le hik
    have := ih (by omega)
    nlinarith

/-- **Lemma 6(a).** `μmax(Res(M/ℓ0)) ≤ -D0 + ½ ln r'` and `μmin(Res ℓ0) ≥ D0 - ln n`, where
`D0 = deg ℓ0` and `deg M = 0`. -/
theorem lemma6a {dO : Submodule O V → ℝ} {dR : AddSubgroup V → ℝ} {r' n : ℕ}
    (h4c : Lemma4c (F' := F') (F := F) dO dR r') (h4d : Lemma4d (F' := F') (F := F) dO dR n)
    (M ℓ0 : Submodule O V) (hM2 : finrank F (Submodule.span F (M : Set V)) = 2)
    (hdM : dO M = 0) (hle : ℓ0 ≤ M) (hsat : CycB.Saturated F M ℓ0)
    (hline : CycB.IsLine F (ℓ0 : Set V)) :
    MuMaxLE (F' := F') dR M.toAddSubgroup ℓ0.toAddSubgroup (-dO ℓ0 + Real.log r' / 2) ∧
    MuMinGE (F' := F') dR ℓ0.toAddSubgroup (dO ℓ0 - Real.log n) := by
  refine ⟨?_, h4d ℓ0 hline⟩
  have h := h4c M ℓ0 hle hsat (by rw [hM2]; unfold CycB.IsLine at hline; rw [hline])
  have e : dO M - dO ℓ0 + Real.log r' / 2 = -dO ℓ0 + Real.log r' / 2 := by rw [hdM]; ring
  rwa [e] at h

lemma line_ne_bot (ℓ0 : Submodule O V) (hline : CycB.IsLine F (ℓ0 : Set V)) :
    ℓ0.toAddSubgroup ≠ ⊥ := by
  intro h
  have hs : Submodule.span F (ℓ0 : Set V) = ⊥ := by
    rw [Submodule.span_eq_bot]
    intro x hx
    have : x ∈ ℓ0.toAddSubgroup := hx
    rw [h] at this
    simpa using this
  unfold CycB.IsLine at hline
  rw [hs] at hline
  simp at hline

lemma line_ne_top (M ℓ0 : Submodule O V) (hM2 : finrank F (Submodule.span F (M : Set V)) = 2)
    (hline : CycB.IsLine F (ℓ0 : Set V)) : ℓ0.toAddSubgroup ≠ M.toAddSubgroup := by
  intro h
  have : (ℓ0 : Set V) = (M : Set V) := by
    ext x
    exact (AddSubgroup.ext_iff.mp h x)
  unfold CycB.IsLine at hline
  rw [this, hM2] at hline
  omega

/-- **Lemma 6(b).** If `D0 > ½ ln n + ¼ ln r' + 3/16`, then `Res ℓ0` is a term `X (j+1)` of the canonical
filtration of `Res M` and the slopes `slope j`, `slope (j+1)` of the polygon on the two sides of its
rank differ by more than `3/8`. -/
theorem lemma6b {dO : Submodule O V → ℝ} {dR : AddSubgroup V → ℝ} {r' n : ℕ}
    (h4c : Lemma4c (F' := F') (F := F) dO dR r') (h4d : Lemma4d (F' := F') (F := F) dO dR n)
    (M ℓ0 : Submodule O V) (hM2 : finrank F (Submodule.span F (M : Set V)) = 2)
    (hdM : dO M = 0) (hle : ℓ0 ≤ M) (hsat : CycB.Saturated F M ℓ0)
    (hline : CycB.IsLine F (ℓ0 : Set V))
    (CF : CanFilt F' dR M.toAddSubgroup) (h107 : Thm107 (F' := F') F dR M CF)
    (hD0 : Real.log n / 2 + Real.log r' / 4 + 3 / 16 < dO ℓ0) :
    ∃ j, j + 1 < CF.k ∧ CF.X (j + 1) = ℓ0.toAddSubgroup ∧ 3 / 8 < CF.slope j - CF.slope (j + 1) := by
  obtain ⟨hmax, hmin⟩ := lemma6a h4c h4d M ℓ0 hM2 hdM hle hsat hline
  obtain ⟨i, hik, hXi⟩ := h107 ℓ0 hle hsat (dO ℓ0 - Real.log n) (-dO ℓ0 + Real.log r' / 2)
    (by linarith) hmin hmax
  have hbot := line_ne_bot (F := F) ℓ0 hline
  have htop := line_ne_top M ℓ0 hM2 hline
  have hi0 : i ≠ 0 := by
    rintro rfl
    exact hbot (by rw [← hXi, CF.X_zero])
  have hik' : i ≠ CF.k := by
    rintro rfl
    exact htop (by rw [← hXi, CF.X_top])
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hj1 : j + 1 < CF.k := by omega
  have hj : j < CF.k := by omega
  refine ⟨j, hj1, hXi, ?_⟩
  have h1 := hmin (CF.X j) (hXi ▸ (CF.strict j hj).le) (hXi ▸ CF.rank_strict j hj)
  have hT : CF.X (j + 1 + 1) ≤ M.toAddSubgroup := by
    have := CF.mono (i := j + 1 + 1) (j := CF.k) (by omega) le_rfl
    rwa [CF.X_top] at this
  have h2 := hmax (CF.X (j + 1 + 1)) (hXi ▸ (CF.strict (j + 1) hj1).le) hT
    (hXi ▸ CF.rank_strict (j + 1) hj1)
  have hp1 : (0 : ℝ) < (rk' (F' := F') (CF.X (j + 1)) : ℝ) - rk' (F' := F') (CF.X j) := by
    have := CF.rank_strict j hj
    have : (rk' (F' := F') (CF.X j) : ℝ) < rk' (F' := F') (CF.X (j + 1)) := by exact_mod_cast this
    linarith
  have hp2 : (0 : ℝ) < (rk' (F' := F') (CF.X (j + 1 + 1)) : ℝ) - rk' (F' := F') (CF.X (j + 1)) := by
    have := CF.rank_strict (j + 1) hj1
    have : (rk' (F' := F') (CF.X (j + 1)) : ℝ) < rk' (F' := F') (CF.X (j + 1 + 1)) := by
      exact_mod_cast this
    linarith
  have hs1 : dO ℓ0 - Real.log n ≤ CF.slope j := by
    rw [CF.slope_eq j hj, le_div_iff₀ hp1]
    rw [hXi] at hp1 ⊢
    linarith
  have hs2 : CF.slope (j + 1) ≤ -dO ℓ0 + Real.log r' / 2 := by
    rw [CF.slope_eq (j + 1) hj1, div_le_iff₀ hp2]
    rw [hXi] at hp2 ⊢
    linarith
  linarith

/-- **Lemma 6(c).** `W` is a chain of terms of the canonical filtration containing every term at which
the slopes differ by more than `3/8`; `Y1` is its least nonzero element, `κ ≥ 0`, `Y1 ≠ Res M` and
`μ(Y1) > κ + ½ ln n + ln r' + 1`. Then `ℓ = M ∩ F·Y1` is a saturated submodule of rank one with
`deg ℓ > κ`. -/
theorem lemma6c {dO : Submodule O V → ℝ} {dR : AddSubgroup V → ℝ} {r' n : ℕ}
    (hr' : 1 ≤ r') (hn : 1 ≤ n)
    (h4c : Lemma4c (F' := F') (F := F) dO dR r') (h4d : Lemma4d (F' := F') (F := F) dO dR n)
    (M : Submodule O V) (hM2 : finrank F (Submodule.span F (M : Set V)) = 2)
    (hdM : dO M = 0) (hd0 : dR ⊥ = 0)
    (CF : CanFilt F' dR M.toAddSubgroup) (hk : 0 < CF.k) (h107 : Thm107 (F' := F') F dR M CF)
    (hFT : FirstTermIneq F dO M (CF.X 1) (CF.slope 0) (Real.log r' / 2))
    (W : Set (AddSubgroup V)) (_hWchain : IsChain (· ≤ ·) W)
    (hWterm : ∀ T ∈ W, ∃ i, i ≤ CF.k ∧ CF.X i = T)
    (hWall : ∀ j, j + 1 < CF.k → 3 / 8 < CF.slope j - CF.slope (j + 1) → CF.X (j + 1) ∈ W)
    (Y1 : AddSubgroup V) (hY1W : Y1 ∈ W) (hY1ne : Y1 ≠ ⊥)
    (hY1min : ∀ T ∈ W, T ≠ ⊥ → Y1 ≤ T) (_hY1M : Y1 ≠ M.toAddSubgroup)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hYbig : κ + Real.log n / 2 + Real.log r' + 1 < dR Y1 / (rk' (F' := F') Y1 : ℝ)) :
    ∃ ℓ : Submodule O V, ℓ ≤ M ∧ CycB.Saturated F M ℓ ∧ CycB.IsLine F (ℓ : Set V) ∧
      (ℓ : Set V) = (M : Set V) ∩ (Submodule.span F (Y1 : Set V) : Set V) ∧ κ < dO ℓ := by
  have hln : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hlr : 0 ≤ Real.log r' := Real.log_nonneg (by exact_mod_cast hr')
  -- μ(Y1) ≤ μ(X1) = slope 0
  obtain ⟨i, hik, hXi⟩ := hWterm Y1 hY1W
  have hi0 : i ≠ 0 := by
    rintro rfl
    exact hY1ne (by rw [← hXi, CF.X_zero])
  have hrk := CF.rk_pos (by omega : 1 ≤ i) hik
  rw [hXi] at hrk
  have hdle := CF.deg_le hd0 hik
  rw [hXi] at hdle
  have hμY : dR Y1 / (rk' (F' := F') Y1 : ℝ) ≤ CF.slope 0 := by
    rw [div_le_iff₀ (by exact_mod_cast hrk)]
    exact hdle
  have hμ : Real.log r' / 2 < CF.slope 0 := by linarith
  have hX1M : ((CF.X 1 : AddSubgroup V) : Set V) ⊆ M := by
    have : CF.X 1 ≤ M.toAddSubgroup := by
      have := CF.mono (i := 1) (j := CF.k) (by omega) le_rfl
      rwa [CF.X_top] at this
    exact fun x hx => this hx
  have hX1ne : CF.X 1 ≠ ⊥ := by
    have := CF.strict 0 hk
    rw [CF.X_zero] at this
    exact this.ne'
  obtain ⟨-, ℓ0, h0M, hsat, hline, -, -, hD0⟩ :=
    CycB.lemma5 F M (CF.X 1) hX1M hX1ne dO (CF.slope 0) (Real.log r' / 2) hμ (hFT.1 hμ) hFT.2.1
      hFT.2.2
  have hDbig : Real.log n / 2 + Real.log r' / 4 + 3 / 16 < dO ℓ0 := by linarith
  obtain ⟨j, hj1, hXj, hgap⟩ := lemma6b h4c h4d M ℓ0 hM2 hdM h0M hsat hline CF h107 hDbig
  have hℓW : ℓ0.toAddSubgroup ∈ W := by
    have := hWall j hj1 hgap
    rwa [hXj] at this
  have hYℓ : Y1 ≤ ℓ0.toAddSubgroup := hY1min _ hℓW (line_ne_bot (F := F) ℓ0 hline)
  have hY1x : ∃ x ∈ (Y1 : Set V), x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hY1ne ((AddSubgroup.eq_bot_iff_forall _).mpr fun x hx => hcon x hx)
  have heq := CycB.span_eq_of_line F (Submodule.span_mono (show (Y1 : Set V) ⊆ ℓ0 from hYℓ))
    hline hY1x
  refine ⟨ℓ0, h0M, hsat, hline, ?_, by linarith⟩
  rw [heq]
  exact hsat

end Proofs
end U12L6
