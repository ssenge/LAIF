import Mathlib
import CycB
import U12L6_Core
import U12L6_Lemma6

/-!
# A concrete model for Lemma 6

`F = F' = ℚ`, `O = ℤ`, `V = ℚ × ℚ`, `M = ℤ e₁ + ℤ e₂`. The degree of a subgroup depends only on its
`ℚ`-span `S`: it is `5` if `S = ℚ e₁`, `-5` for every other line, and `0` for `0` and `V`. This is a
degree theory in which `ℤ e₁` is the destabilizing line of degree `5` in a lattice of degree `0`.
-/

open Module

namespace U12L6
namespace Model

abbrev V := ℚ × ℚ

def e1 : V := (1, 0)
def e2 : V := (0, 1)

/-- The line `ℚ e₁`. -/
def L1 : Submodule ℚ V := Submodule.span ℚ {e1}

open Classical in
/-- Degree attached to a `ℚ`-subspace. -/
noncomputable def G (S : Submodule ℚ V) : ℝ :=
  if S = L1 then 5 else if finrank ℚ S = 1 then -5 else 0

noncomputable def dR (Y : AddSubgroup V) : ℝ := G (Submodule.span ℚ (Y : Set V))
noncomputable def dO (Z : Submodule ℤ V) : ℝ := dR Z.toAddSubgroup

/-- The lattice `ℤ e₁ + ℤ e₂`. -/
def Mlat : Submodule ℤ V := Submodule.span ℤ {e1, e2}
/-- The line `ℤ e₁`. -/
def l1 : Submodule ℤ V := Submodule.span ℤ {e1}

lemma e1_ne : e1 ≠ 0 := by simp [e1]

lemma finrank_V : finrank ℚ V = 2 := by simp [finrank_prod]

lemma finrank_L1 : finrank ℚ L1 = 1 := finrank_span_singleton e1_ne

lemma G_L1 : G L1 = 5 := by simp [G]

lemma G_bot : G ⊥ = 0 := by
  have h : (⊥ : Submodule ℚ V) ≠ L1 := by
    intro h; have := finrank_L1; rw [← h] at this; simp at this
  simp [G, h]

lemma G_top : G ⊤ = 0 := by
  have h : (⊤ : Submodule ℚ V) ≠ L1 := by
    intro h; have := finrank_L1; rw [← h] at this; simp [finrank_V] at this
  have h2 : finrank ℚ (⊤ : Submodule ℚ V) ≠ 1 := by simp [finrank_V]
  simp [G, h, h2]

lemma G_line {S : Submodule ℚ V} (h : finrank ℚ S = 1) (h2 : S ≠ L1) : G S = -5 := by
  simp [G, h, h2]

lemma G_le (S : Submodule ℚ V) : G S ≤ 5 := by
  unfold G; split_ifs <;> norm_num

lemma finrank_le_two (S : Submodule ℚ V) : finrank ℚ S ≤ 2 := by
  have := Submodule.finrank_le S; rwa [finrank_V] at this

lemma eq_bot_of_rank (S : Submodule ℚ V) (h : finrank ℚ S = 0) : S = ⊥ :=
  Submodule.finrank_eq_zero.mp h

lemma eq_top_of_rank (S : Submodule ℚ V) (h : finrank ℚ S = 2) : S = ⊤ :=
  Submodule.eq_top_of_finrank_eq (by rw [h, finrank_V])

lemma rk_eq (Y : AddSubgroup V) :
    rk' (F' := ℚ) Y = finrank ℚ (Submodule.span ℚ (Y : Set V)) := rfl

lemma span_int (s : Set V) :
    Submodule.span ℚ ((Submodule.span ℤ s : Submodule ℤ V) : Set V) = Submodule.span ℚ s := by
  apply le_antisymm
  · rw [Submodule.span_le]
    exact Submodule.span_le_restrictScalars ℤ ℚ s
  · exact Submodule.span_mono Submodule.subset_span

lemma span_l1 : Submodule.span ℚ (l1 : Set V) = L1 := by
  unfold l1 L1
  exact span_int _

lemma span_M : Submodule.span ℚ (Mlat : Set V) = ⊤ := by
  unfold Mlat
  rw [span_int]
  rw [eq_top_iff]
  intro x _
  have : x = x.1 • e1 + x.2 • e2 := by ext <;> simp [e1, e2]
  rw [this]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

lemma mem_M {x : V} : x ∈ Mlat ↔ ∃ a b : ℤ, x = ((a : ℚ), (b : ℚ)) := by
  unfold Mlat
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨a, b, by ext <;> simp [e1, e2]⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨a, b, by ext <;> simp [e1, e2]⟩

lemma mem_l1 {x : V} : x ∈ l1 ↔ ∃ a : ℤ, x = ((a : ℚ), 0) := by
  unfold l1
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, by ext <;> simp [e1]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, by ext <;> simp [e1]⟩

lemma mem_L1 {x : V} : x ∈ L1 ↔ ∃ q : ℚ, x = (q, 0) := by
  unfold L1
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, by ext <;> simp [e1]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, by ext <;> simp [e1]⟩

lemma l1_le_M : l1 ≤ Mlat := by
  intro x hx
  obtain ⟨a, rfl⟩ := mem_l1.mp hx
  exact mem_M.mpr ⟨a, 0, by simp⟩

lemma l1_sat : CycB.Saturated ℚ Mlat l1 := by
  unfold CycB.Saturated
  rw [span_l1]
  ext x
  simp only [Set.mem_inter_iff, SetLike.mem_coe]
  constructor
  · intro hx; exact ⟨l1_le_M hx, by
      obtain ⟨a, rfl⟩ := mem_l1.mp hx; exact mem_L1.mpr ⟨a, rfl⟩⟩
  · rintro ⟨hM, hL⟩
    obtain ⟨a, b, rfl⟩ := mem_M.mp hM
    obtain ⟨q, hq⟩ := mem_L1.mp hL
    have : (b : ℚ) = 0 := by simpa using congrArg Prod.snd hq
    exact mem_l1.mpr ⟨a, by simp [this]⟩

lemma l1_line : CycB.IsLine ℚ (l1 : Set V) := by
  unfold CycB.IsLine
  rw [span_l1]; exact finrank_L1

lemma dO_l1 : dO l1 = 5 := by
  unfold dO dR
  show G (Submodule.span ℚ (l1 : Set V)) = 5
  rw [span_l1, G_L1]

lemma dO_M : dO Mlat = 0 := by
  unfold dO dR
  show G (Submodule.span ℚ (Mlat : Set V)) = 0
  rw [span_M, G_top]

lemma dR_bot : dR ⊥ = 0 := by
  unfold dR
  have : Submodule.span ℚ (((⊥ : AddSubgroup V)) : Set V) = ⊥ := by simp
  rw [this, G_bot]

lemma rk_bot : rk' (F' := ℚ) (⊥ : AddSubgroup V) = 0 := rk'_bot

lemma rk_l1 : rk' (F' := ℚ) l1.toAddSubgroup = 1 := by
  rw [rk_eq]; exact l1_line

lemma rk_M : rk' (F' := ℚ) Mlat.toAddSubgroup = 2 := by
  rw [rk_eq]
  show finrank ℚ (Submodule.span ℚ (Mlat : Set V)) = 2
  rw [span_M]; simp [finrank_V]

lemma l1_lt_M : l1 < Mlat := by
  refine lt_of_le_of_ne l1_le_M ?_
  intro h
  have : e2 ∈ l1 := by rw [h]; exact Submodule.subset_span (by simp)
  obtain ⟨a, ha⟩ := mem_l1.mp this
  have := congrArg Prod.snd ha
  simp [e2] at this

end Model
end U12L6
