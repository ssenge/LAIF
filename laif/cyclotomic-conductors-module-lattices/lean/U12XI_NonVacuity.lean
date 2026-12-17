import Mathlib
import CycB
import U12XI_Interface
import U12XI_Lemma5
open CycB

/-!
# Non-vacuity of the slope interface

Concrete instance: `O = ℤ`, `F = ℚ`, `V = ℚ × ℚ`, `M = ℤ²`, first term `X1 = ℤ·(1,0)`. All hypotheses of
`lemma5_of_slopes` hold, and the conclusion fails when the slope hypothesis is dropped.
-/

namespace U12XI

abbrev V2 := ℚ × ℚ

/-- the lattice `ℤ²`. -/
def Mq : Submodule ℤ V2 := Submodule.span ℤ {((1 : ℚ), (0 : ℚ)), ((0 : ℚ), (1 : ℚ))}

/-- the line `ℤ·(1,0)`. -/
def L0 : Submodule ℤ V2 := Submodule.span ℤ {((1 : ℚ), (0 : ℚ))}

theorem mem_Mq (p : V2) : p ∈ Mq ↔ ∃ a b : ℤ, p = ((a : ℚ), (b : ℚ)) := by
  unfold Mq
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨a, b, by rw [← h]; simp⟩
  · rintro ⟨a, b, h⟩
    exact ⟨a, b, by rw [h]; simp⟩

theorem mem_L0 (p : V2) : p ∈ L0 ↔ ∃ a : ℤ, p = ((a : ℚ), 0) := by
  unfold L0
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, h⟩
    exact ⟨a, by rw [← h]; simp⟩
  · rintro ⟨a, h⟩
    exact ⟨a, by rw [h]; simp⟩

theorem L0_le : L0 ≤ Mq := by
  intro p hp
  obtain ⟨a, rfl⟩ := (mem_L0 p).1 hp
  exact (mem_Mq _).2 ⟨a, 0, by simp⟩

theorem L0_ne_bot : L0 ≠ ⊥ := by
  intro h
  have : ((1 : ℚ), (0 : ℚ)) ∈ L0 := (mem_L0 _).2 ⟨1, by simp⟩
  rw [h] at this
  simp at this

theorem L0_sat : Saturated ℚ Mq L0 := by
  unfold Saturated
  ext p
  constructor
  · intro hp
    exact ⟨L0_le hp, Submodule.subset_span hp⟩
  · rintro ⟨hM, hs⟩
    have hker : Submodule.span ℚ (L0 : Set V2) ≤ LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) := by
      rw [Submodule.span_le]
      intro q hq
      obtain ⟨a, rfl⟩ := (mem_L0 q).1 hq
      simp
    have h2 : p.2 = 0 := by simpa using hker hs
    obtain ⟨a, b, rfl⟩ := (mem_Mq p).1 hM
    refine (mem_L0 _).2 ⟨a, ?_⟩
    simp at h2
    simp [h2]

theorem span_Mq : Submodule.span ℚ (Mq : Set V2) = ⊤ := by
  rw [eq_top_iff]
  intro p _
  have h1 : ((1 : ℚ), (0 : ℚ)) ∈ Submodule.span ℚ (Mq : Set V2) :=
    Submodule.subset_span ((mem_Mq _).2 ⟨1, 0, by simp⟩)
  have h2 : ((0 : ℚ), (1 : ℚ)) ∈ Submodule.span ℚ (Mq : Set V2) :=
    Submodule.subset_span ((mem_Mq _).2 ⟨0, 1, by simp⟩)
  have : p = p.1 • ((1 : ℚ), (0 : ℚ)) + p.2 • ((0 : ℚ), (1 : ℚ)) := by ext <;> simp
  rw [this]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)

theorem finrank_Mq : Module.finrank ℚ (Submodule.span ℚ (Mq : Set V2)) = 2 := by
  rw [span_Mq, finrank_top]; simp

theorem line_ne_Mq (ℓ : Submodule ℤ V2) (h : IsLine ℚ (ℓ : Set V2)) (hl : ℓ = Mq) : False := by
  subst hl
  unfold IsLine at h
  have := finrank_Mq
  omega


open Classical in
/-- degree: `1` on submodules containing `ℤ·(1,0)` other than `ℤ²`, `0` on `ℤ²`, `-1` elsewhere. -/
noncomputable def degf (N : Submodule ℤ V2) : ℝ :=
  if (L0 : Set V2) ⊆ N then (if N = Mq then 0 else 1) else -1

open Classical in
/-- the lattice system of the instance: pairs (degree, rank). -/
noncomputable def Sys : LatSystem ℤ V2 where
  L := ℝ × ℕ
  deg := Prod.fst
  rank := Prod.snd
  semistable := fun _ => True
  sub := fun N => (degf N, if N = Mq then 2 else 1)
  quot := fun M ℓ => (degf M - degf ℓ, 1)
  base := fun _ => (1, 1)
  Mapped := fun A B ν => A.1 / (A.2 : ℝ) - ν ≤ (if B.2 = 2 then 1 else B.1 / (B.2 : ℝ))

open Classical in
theorem mu_sub_le (N : Submodule ℤ V2) : Sys.mu (Sys.sub N) ≤ 1 := by
  unfold LatSystem.mu Sys degf
  by_cases h1 : (L0 : Set V2) ⊆ N <;> by_cases h2 : N = Mq <;> simp [h1, h2, L0_le]

theorem muMax_Mq : 1 ≤ Sys.muMax ℚ Mq := by
  unfold LatSystem.muMax
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro x ⟨N, -, -, -, rfl⟩
    exact mu_sub_le N
  · refine ⟨L0, L0_le, L0_sat, L0_ne_bot, ?_⟩
    have hne : L0 ≠ Mq := by
      intro h
      have : ((0 : ℚ), (1 : ℚ)) ∈ Mq := (mem_Mq _).2 ⟨0, 1, by simp⟩
      rw [← h] at this
      obtain ⟨a, ha⟩ := (mem_L0 _).1 this
      simp at ha
    unfold LatSystem.mu Sys degf
    simp [hne]

theorem slope106_inst : Slope106 ℚ Sys Mq := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ra⟩ ν hA -
    have h := muMax_Mq
    have hd : degf Mq = 0 := by
      unfold degf; simp [L0_le]
    simp only [Sys, hd] at hA
    simp at hA
    show a / (ra : ℝ) - ν ≤ Sys.muMax ℚ Mq
    linarith
  · rintro ⟨a, ra⟩ ⟨b, rb⟩ ν hAB - hB
    simp only [Sys] at hAB hB
    simp [hB] at hAB
    show a / (ra : ℝ) - ν ≤ b / (rb : ℝ)
    rw [hB]; simpa using hAB

theorem degAdd_inst : DegAdd Sys := by
  intro M ℓ _
  rfl


theorem degf_Mq : degf Mq = 0 := by unfold degf; simp [L0_le]

theorem degf_line (ℓ : Submodule ℤ V2) (h : IsLine ℚ (ℓ : Set V2)) :
    ℓ ≠ Mq ∧ ((L0 : Set V2) ⊆ ℓ → degf ℓ = 1) ∧ (¬ (L0 : Set V2) ⊆ ℓ → degf ℓ = -1) := by
  have hne : ℓ ≠ Mq := fun hl => line_ne_Mq ℓ h hl
  refine ⟨hne, fun hs => ?_, fun hs => ?_⟩ <;> unfold degf <;> simp_all

/-- All hypotheses of `lemma5_of_slopes` hold in the instance (`μ1 = 1`, `ρ = 0`), and the conclusion
follows: `ℤ·(1,0)` is a saturated line of degree `1 ≥ μ1 - ρ`. -/
theorem lemma5_instance :
    IsLine ℚ ((L0.toAddSubgroup : AddSubgroup V2) : Set V2) ∧
    ∃ ℓ0 : Submodule ℤ V2, ℓ0 ≤ Mq ∧ Saturated ℚ Mq ℓ0 ∧ IsLine ℚ (ℓ0 : Set V2) ∧
      ((L0.toAddSubgroup : AddSubgroup V2) : Set V2) ⊆ ℓ0 ∧
      (ℓ0 : Set V2) = (Mq : Set V2) ∩ (Submodule.span ℚ ((L0.toAddSubgroup : AddSubgroup V2) : Set V2) : Set V2) ∧
      (1 : ℝ) - 0 ≤ Sys.deg (Sys.sub ℓ0) := by
  refine lemma5_of_slopes ℚ Sys Mq slope106_inst degAdd_inst (X1 := L0.toAddSubgroup) L0_le ?_ ?_
    finrank_Mq ?_ 1 0 le_rfl (by norm_num) trivial ?_ ?_ ?_ ?_
  · intro h
    exact L0_ne_bot (by
      rw [eq_bot_iff]; intro x hx
      have : x ∈ L0.toAddSubgroup := hx
      rw [h] at this; simpa using this)
  · show degf Mq = 0
    exact degf_Mq
  · intro ℓ _ _ h
    obtain ⟨hne, -, -⟩ := degf_line ℓ h
    simp [Sys, hne]
  · simp [LatSystem.mu, Sys]
  · show (1 : ℝ) / ((1 : ℕ) : ℝ) - 0 ≤ if (if Mq = Mq then 2 else 1) = 2 then 1 else _
    simp
  · intro ℓ _ _ h hn
    obtain ⟨hne, -, hd⟩ := degf_line ℓ h
    have := hd hn
    simp [Sys, this, degf_Mq]
  · intro ℓ _ _ h hs
    obtain ⟨hne, hd, -⟩ := degf_line ℓ h
    have := hd hs
    simp [Sys, hne, this]

/-- Without the norm bound on the map into `ℓ` the lower bound for `deg ℓ0` fails: the instance has
`deg ℓ0 = 1`, so the bound `μ1 - ρ ≤ deg ℓ0` is false for `μ1 - ρ = 2`. -/
theorem lemma5_conclusion_fails : ¬ ((2 : ℝ) ≤ Sys.deg (Sys.sub L0)) := by
  have hne : L0 ≠ Mq := by
    intro h
    have : ((0 : ℚ), (1 : ℚ)) ∈ Mq := (mem_Mq _).2 ⟨0, 1, by simp⟩
    rw [← h] at this
    obtain ⟨a, ha⟩ := (mem_L0 _).1 this
    simp at ha
  show ¬ ((2 : ℝ) ≤ degf L0)
  unfold degf; simp [hne]

end U12XI
