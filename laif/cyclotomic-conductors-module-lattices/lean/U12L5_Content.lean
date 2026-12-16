import Mathlib
import U12L5_Lemma5

/-!
# Lemma 5: non-vacuity

An instance with `O' = O = Z`, `F = Q`, `V = Q^2`, `M = Z^2`, `X1 = Z e1`, `r' = 1`, in which all hypotheses
of `U12L5.lemma5` hold and the conclusion holds; and an instance with `μ(X1) = ½ ln r'` in which all
hypotheses except `½ ln r' < μ(X1)` hold and `F · X1` is not a line.
-/

open TensorProduct

namespace U12L5

abbrev V2 := ℚ × ℚ

def e1 : V2 := (1, 0)
def e2 : V2 := (0, 1)

lemma finrank_V2 : Module.finrank ℚ V2 = 2 := by simp

lemma span_e12 : Submodule.span ℚ ({e1, e2} : Set V2) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨a, b⟩ -
  have : ((a, b) : V2) = a • e1 + b • e2 := by simp [e1, e2]
  rw [this]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

def Mz : Submodule ℤ V2 := Submodule.span ℤ {e1, e2}
def Xz : Submodule ℤ V2 := Submodule.span ℤ {e1}
def Lq : Submodule ℚ V2 := Submodule.span ℚ {e1}

lemma span_Mz : Submodule.span ℚ (Mz : Set V2) = ⊤ := by
  unfold Mz; rw [Submodule.span_span_of_tower ℤ ℚ]; exact span_e12

lemma span_Xz : Submodule.span ℚ (Xz : Set V2) = Lq := by
  unfold Xz Lq; rw [Submodule.span_span_of_tower ℤ ℚ]

lemma e1_ne : e1 ≠ 0 := by simp [e1]

lemma e2_not_mem_Lq : e2 ∉ Lq := by
  unfold Lq e2
  rw [Submodule.mem_span_singleton]
  rintro ⟨a, ha⟩
  have := congrArg Prod.snd ha
  simp [e1] at this

lemma Lq_ne_top : Lq ≠ ⊤ := fun h => e2_not_mem_Lq (h ▸ Submodule.mem_top)

lemma X_le_M : ∀ y ∈ Xz, y ∈ Mz := fun y hy =>
  Submodule.span_mono (by intro x hx; simp at hx; simp [hx]) hy

lemma e1_mem_X : e1 ∈ Xz := Submodule.subset_span (by simp)

lemma finrank_Lq : Module.finrank ℚ Lq = 1 := by
  unfold Lq; exact finrank_span_singleton e1_ne

/-- A toy degree depending only on the `Q`-span. -/
noncomputable def degT (N : Submodule ℤ V2) : ℝ :=
  open Classical in
  if Submodule.span ℚ (N : Set V2) = Lq then 1
  else if Submodule.span ℚ (N : Set V2) = ⊤ then 0 else -1

lemma indexMono_T : IndexMono (F := ℚ) Mz degT := by
  intro N N' _ _ h
  simp [degT, h]

lemma degT_M : degT Mz = 0 := by
  unfold degT
  rw [span_Mz]
  have : (⊤ : Submodule ℚ V2) ≠ Lq := fun h => Lq_ne_top h.symm
  simp [this]

lemma degT_X : degT Xz = 1 := by simp [degT, span_Xz]

lemma rk_X : rk ℚ Xz = 1 := by unfold rk; rw [span_Xz]; exact finrank_Lq

lemma slopeMax_T : SlopeMax (F := ℚ) Xz Mz degT 1 0 := by
  intro _
  refine ⟨Xz, X_le_M, ?_, ?_⟩
  · intro h; exact e1_ne (by simpa using (h ▸ e1_mem_X : e1 ∈ (⊥ : Submodule ℤ V2)))
  · rw [degT_X, rk_X]; norm_num

lemma slopeQuot_T : SlopeQuot (F := ℚ) Xz Mz X_le_M degT 1 0 := by
  intro ℓ hℓM hsat hline hq
  have hn : ¬ ∀ y ∈ Xz, y ∈ ℓ := fun h => hq (toQuot_eq_zero_of_subset _ _ _ _ h)
  have h1 : Submodule.span ℚ (ℓ : Set V2) ≠ Lq := by
    intro heq
    apply hn
    intro y hy
    have hy' : y ∈ Submodule.span ℤ ({e1} : Set V2) := hy
    rw [Submodule.mem_span_singleton] at hy'
    obtain ⟨k, rfl⟩ := hy'
    have he : e1 ∈ (ℓ : Set V2) := by
      have h2 : e1 ∈ (Mz : Set V2) ∩ (Submodule.span ℚ (ℓ : Set V2) : Set V2) := by
        refine ⟨e1_mem_X |> X_le_M e1, ?_⟩
        rw [heq]; exact Submodule.subset_span (by simp)
      rwa [← hsat] at h2
    exact ℓ.smul_mem k he
  have h2 : Submodule.span ℚ (ℓ : Set V2) ≠ ⊤ := by
    intro htop
    have : Module.finrank ℚ (Submodule.span ℚ (ℓ : Set V2)) = 1 := hline
    rw [htop, finrank_top, finrank_V2] at this
    omega
  have : degT ℓ = -1 := by simp [degT, h1, h2]
  rw [this]; norm_num

lemma slopeSub_T : SlopeSub (F := ℚ) Xz Mz degT 1 0 := by
  intro ℓ hℓM hsat hline _ hX
  have hsp : Submodule.span ℚ ({e1} : Set V2) = Submodule.span ℚ (ℓ : Set V2) := by
    refine CycB.span_eq_of_line ℚ ?_ hline ⟨e1, by simp, e1_ne⟩
    apply Submodule.span_le.mpr
    intro x hx
    simp at hx; subst hx
    exact Submodule.subset_span (hX e1 e1_mem_X)
  have : degT ℓ = 1 := by
    have : Submodule.span ℚ (ℓ : Set V2) = Lq := hsp.symm
    simp [degT, this]
  rw [this]; norm_num

/-- Non-vacuity of Lemma 5: all hypotheses hold in this instance (`r' = 1`), and the conclusion holds. -/
theorem lemma5_instance :
    CycB.IsLine ℚ (Xz.toAddSubgroup : Set V2) ∧
    ∃ ℓ0 : Submodule ℤ V2, ℓ0 ≤ Mz ∧ CycB.Saturated ℚ Mz ℓ0 ∧ CycB.IsLine ℚ (ℓ0 : Set V2) ∧
      (Xz.toAddSubgroup : Set V2) ⊆ ℓ0 ∧
      (ℓ0 : Set V2) = (Mz : Set V2) ∩ (Submodule.span ℚ (Xz.toAddSubgroup : Set V2) : Set V2) ∧
      1 - Real.log (1 : ℕ) / 2 ≤ degT ℓ0 := by
  have := lemma5 (O' := ℤ) (O := ℤ) (F := ℚ) (V := V2) 1 finrank_V2 Mz span_Mz Xz X_le_M
    (fun h => e1_ne (by simpa using (h ▸ e1_mem_X : e1 ∈ (⊥ : Submodule ℤ V2))))
    degT degT_M 1 0 (by simp) (by simp) indexMono_T slopeMax_T slopeQuot_T slopeSub_T
  simpa using this

/-- Necessity of `½ ln r' < μ(X1)`: with `μ(X1) = ½ ln r' = 0` and `deg ≡ 0`, `F · X1` need not be a line. -/
theorem lemma5_needs_gap :
    ∃ (M X1 : Submodule ℤ V2) (hX : ∀ y ∈ X1, y ∈ M) (deg : Submodule ℤ V2 → ℝ),
      Submodule.span ℚ (M : Set V2) = ⊤ ∧ X1 ≠ ⊥ ∧ deg M = 0 ∧ IndexMono (F := ℚ) M deg ∧
      SlopeMax (F := ℚ) X1 M deg 0 0 ∧ SlopeQuot (F := ℚ) X1 M hX deg 0 0 ∧
      SlopeSub (F := ℚ) X1 M deg 0 0 ∧ (0 : ℝ) ≤ Real.log (1 : ℕ) / 2 ∧
      ¬ CycB.IsLine ℚ (X1.toAddSubgroup : Set V2) := by
  refine ⟨Mz, Mz, fun _ h => h, fun _ => 0, span_Mz, ?_, rfl, ?_, ?_, ?_, ?_, by simp, ?_⟩
  · intro h; exact e1_ne (by simpa using (h ▸ X_le_M e1 e1_mem_X : e1 ∈ (⊥ : Submodule ℤ V2)))
  · intro N N' _ _ _; exact le_rfl
  · intro _
    refine ⟨Mz, le_rfl, ?_, by simp⟩
    intro h; exact e1_ne (by simpa using (h ▸ X_le_M e1 e1_mem_X : e1 ∈ (⊥ : Submodule ℤ V2)))
  · intro ℓ _ _ _ _; simp
  · intro ℓ _ _ _ _ _; simp
  · intro h
    have h' : Module.finrank ℚ (Submodule.span ℚ (Mz : Set V2)) = 1 := h
    rw [span_Mz, finrank_top, finrank_V2] at h'
    omega

end U12L5
