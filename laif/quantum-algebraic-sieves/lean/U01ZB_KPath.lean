import Mathlib
import QuantumSieveRun
import U01Q3_Main

/-!
# Colourings of a path with a prescribed number of vertices of colour 1 and of
# edges inside colour 2

A colouring of the `k` vertices of a path is a function `Fin k → Bool` (`true` is colour 1).
The number of colourings with `a` vertices of colour 1 and `ℓ` edges with both ends of
colour 2 is `C(a + 1, z - ℓ) C(z - 1, ℓ)` where `z = k - a`, proved by a recursion on the
first vertex.
-/

namespace U01ZB

open Finset
noncomputable section

/-- Number of consecutive pairs of colour 2 (`false`) in the list `l`, where `c` is the colour
of the vertex before the list. -/
def ffC : Bool → List Bool → ℕ
  | _, [] => 0
  | c, y :: r => (if c = false ∧ y = false then 1 else 0) + ffC y r

/-- The number of colourings of `k` path vertices with `a` vertices of colour 1 and `ℓ` edges
inside colour 2, the vertex before the path having colour `c`. -/
def nStr (k : ℕ) (c : Bool) (a ℓ : ℕ) : ℕ :=
  (Finset.univ.filter (fun σ : Fin k → Bool =>
    (List.ofFn σ).count true = a ∧ ffC c (List.ofFn σ) = ℓ)).card

theorem nStr_zero (c : Bool) (a ℓ : ℕ) : nStr 0 c a ℓ = if a = 0 ∧ ℓ = 0 then 1 else 0 := by
  unfold nStr
  split_ifs with h
  · rw [Finset.card_eq_one]
    refine ⟨fun i => i.elim0, ?_⟩
    ext σ
    simp [h.1, h.2, ffC]
    exact iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ _
    simp only [List.ofFn_zero, List.count_nil, ffC]
    tauto

theorem nStr_succ (k : ℕ) (c : Bool) (a ℓ : ℕ) :
    nStr (k + 1) c a ℓ =
      ∑ d : Bool, (Finset.univ.filter (fun ρ : Fin k → Bool =>
        (List.ofFn ρ).count true + (if d = true then 1 else 0) = a ∧
        (if c = false ∧ d = false then 1 else 0) + ffC d (List.ofFn ρ) = ℓ)).card := by
  unfold nStr
  rw [Finset.card_filter, ← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => Bool))
    (fun p : Bool × (Fin k → Bool) => if (List.ofFn (Fin.cons p.1 p.2 : Fin (k + 1) → Bool)).count true = a ∧
      ffC c (List.ofFn (Fin.cons p.1 p.2 : Fin (k + 1) → Bool)) = ℓ then 1 else 0) _ ?_]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.count_cons, ffC]
    simp
  · intro p; rfl

theorem nStr_succ_true (k a ℓ : ℕ) :
    nStr (k + 1) true a ℓ = (if 1 ≤ a then nStr k true (a - 1) ℓ else 0) + nStr k false a ℓ := by
  rw [nStr_succ, Fintype.sum_bool]
  congr 1
  · unfold nStr
    by_cases ha : 1 ≤ a
    · rw [if_pos ha]
      congr 1
      refine Finset.filter_congr fun ρ _ => ?_
      simp <;> omega
    · rw [if_neg ha, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ρ _
      simp <;> omega
  · unfold nStr
    congr 1
    refine Finset.filter_congr fun ρ _ => ?_
    simp

theorem nStr_succ_false (k a ℓ : ℕ) :
    nStr (k + 1) false a ℓ =
      (if 1 ≤ a then nStr k true (a - 1) ℓ else 0) + (if 1 ≤ ℓ then nStr k false a (ℓ - 1) else 0) := by
  rw [nStr_succ, Fintype.sum_bool]
  congr 1
  · unfold nStr
    by_cases ha : 1 ≤ a
    · rw [if_pos ha]
      congr 1
      refine Finset.filter_congr fun ρ _ => ?_
      simp <;> omega
    · rw [if_neg ha, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ρ _
      simp <;> omega
  · unfold nStr
    by_cases hl : 1 ≤ ℓ
    · rw [if_pos hl]
      congr 1
      refine Finset.filter_congr fun ρ _ => ?_
      simp <;> omega
    · rw [if_neg hl, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ρ _
      simp <;> omega

theorem nStr_eq_zero_of_lt (k : ℕ) (c : Bool) (a ℓ : ℕ) (h : k < a) : nStr k c a ℓ = 0 := by
  unfold nStr
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _ hc
  have := List.count_le_length (a := true) (l := List.ofFn σ)
  simp only [List.length_ofFn] at this
  omega

/-- Closed form for colourings whose predecessor has colour 1. -/
def PT (a z ℓ : ℕ) : ℕ := (a + 1).choose (z - ℓ) * (z - 1).choose ℓ

/-- Closed form for colourings whose predecessor has colour 2. -/
def PF (a z ℓ : ℕ) : ℕ := a.choose (z - ℓ) * z.choose ℓ

theorem PT_step_A (a z ℓ : ℕ) :
    PT (a + 1) (z + 1) ℓ = PT a (z + 1) ℓ + PF (a + 1) z ℓ := by
  unfold PT PF
  by_cases h : ℓ ≤ z
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    have e1 : ℓ + m + 1 - ℓ = m + 1 := by omega
    have e2 : ℓ + m - ℓ = m := by omega
    rw [e1, e2, Nat.add_sub_cancel, Nat.choose_succ_succ (a + 1) m]
    ring
  · have : z.choose ℓ = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [this]

theorem PT_step_C (z ℓ : ℕ) : PT 0 (z + 1) ℓ = PF 0 z ℓ := by
  unfold PT PF
  by_cases h : ℓ ≤ z
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    have e1 : ℓ + m + 1 - ℓ = m + 1 := by omega
    have e2 : ℓ + m - ℓ = m := by omega
    rw [e1, e2, Nat.add_sub_cancel]
    cases m with
    | zero => simp
    | succ m => simp [Nat.choose_eq_zero_of_lt]
  · have : z.choose ℓ = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [this]

theorem PF_step_D (a z ℓ : ℕ) :
    PF (a + 1) (z + 1) (ℓ + 1) = PT a (z + 1) (ℓ + 1) + PF (a + 1) z ℓ := by
  unfold PT PF
  have e : z + 1 - (ℓ + 1) = z - ℓ := by omega
  rw [e, Nat.add_sub_cancel, Nat.choose_succ_succ z ℓ]
  ring

theorem PF_step_F (z ℓ : ℕ) : PF 0 (z + 1) (ℓ + 1) = PF 0 z ℓ := by
  unfold PF
  have e : z + 1 - (ℓ + 1) = z - ℓ := by omega
  rw [e, Nat.choose_succ_succ z ℓ]
  by_cases h : ℓ ≤ z
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    have e2 : ℓ + m - ℓ = m := by omega
    rw [e2]
    cases m with
    | zero => simp
    | succ m => simp [Nat.choose_eq_zero_of_lt]
  · have h1 : z.choose ℓ = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : z.choose (ℓ + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]

theorem PF_zero_zero (z : ℕ) : PF 0 (z + 1) 0 = 0 := by
  simp [PF]

theorem nStr_closed (k : ℕ) : ∀ a z ℓ : ℕ, a + z = k →
    nStr k true a ℓ = PT a z ℓ ∧ nStr k false a ℓ = PF a z ℓ := by
  induction k with
  | zero =>
    intro a z ℓ h
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ z = 0 := by omega
    rw [nStr_zero, nStr_zero]
    cases ℓ <;> simp [PT, PF]
  | succ k ih =>
    intro a z ℓ h
    rw [nStr_succ_true, nStr_succ_false]
    rcases a with _ | a
    · -- no vertex of colour 1
      obtain rfl : z = k + 1 := by omega
      have h0 := (ih 0 k ℓ (by omega)).2
      refine ⟨by simp [h0, PT_step_C], ?_⟩
      cases ℓ with
      | zero => simp [PF_zero_zero]
      | succ ℓ =>
        have h1 := (ih 0 k ℓ (by omega)).2
        simp [h1, PF_step_F]
    · rcases z with _ | z
      · -- no vertex of colour 2
        have hk : k < a + 1 := by omega
        have e1 := (ih a 0 ℓ (by omega)).1
        simp only [Nat.le_add_left, if_true, Nat.add_sub_cancel, nStr_eq_zero_of_lt k _ _ _ hk]
        refine ⟨by simp [e1, PT], ?_⟩
        rw [e1]
        cases ℓ <;> simp [PT, PF]
      · have e1 := (ih a (z + 1) ℓ (by omega)).1
        have e2 := (ih (a + 1) z ℓ (by omega)).2
        simp only [Nat.le_add_left, if_true, Nat.add_sub_cancel]
        refine ⟨by rw [e1, e2, PT_step_A], ?_⟩
        cases ℓ with
        | zero =>
          rw [e1]
          simp [PT, PF]
        | succ ℓ =>
          have e3 := (ih (a + 1) z ℓ (by omega)).2
          simp only [Nat.le_add_left, if_true, Nat.add_sub_cancel]
          rw [e1, e3, ← PF_step_D]

/-- Admissible colourings of the `6 t` vertices of a path for the probability bound with
`k = 6 t`, `k₁ = 3 t`, `ℓ₂ = t`: exactly `3 t` vertices have colour 1 (`true`) and exactly
`t` edges of the path have both ends of colour 2 (`false`). -/
def kpAdm (t : ℕ) (π : Fin (6 * t) → Bool) : Prop :=
  (List.ofFn π).count true = 3 * t ∧ ffC true (List.ofFn π) = t

open scoped Classical in
/-- Counting the admissible colourings: `C(3 t + 1, 2 t) C(3 t - 1, t)`. -/
theorem kpAdm_card (t : ℕ) :
    ((Finset.univ : Finset (Fin (6 * t) → Bool)).filter (kpAdm t)).card =
      (3 * t + 1).choose (2 * t) * (3 * t - 1).choose t := by
  classical
  have h := (nStr_closed (6 * t) (3 * t) (3 * t) t (by omega)).1
  unfold PT at h
  have e : 3 * t - t = 2 * t := by omega
  rw [e] at h
  rw [← h]
  unfold nStr kpAdm
  congr 1
  ext σ
  simp

open QuantumSieveRun
open scoped Classical

/-- The fixed-point free involution of `{1, 2}` that fixes `0`. -/
def swap12 (w : Fin 3) : Fin 3 := if w = 1 then 2 else if w = 2 then 1 else w

theorem swap12_ne : ∀ w : Fin 3, w ≠ 0 → swap12 w ≠ w := by decide

theorem swap12_inv : ∀ w : Fin 3, swap12 (swap12 w) = w := by decide

theorem eq_one_or_two : ∀ w : Fin 3, w ≠ 0 → w = 1 ∨ w = 2 := by decide

/-- A run model over the colourings of `n` vertices with `L` labels in which a colouring is
admissible for the solution exactly when it satisfies `A`: for admissible colourings the
solution walk uses every label once, the other two walks repeat a label and are paired,
and for the remaining colourings no walk uses every label. -/
def predModel (n L : ℕ) (hL : 0 < L) (A : (Fin n → Bool) → Prop) :
    RunModel (Fin n → Bool) (Fin 3) L 0 0 where
  items π w := if A π then (if w = 0 then List.finRange L else [⟨0, hL⟩, ⟨0, hL⟩]) else []
  mono _ _ := 0
  Sol w := w = 0
  Adm π _ := A π
  bij_iff := by
    intro π w
    by_cases hA : A π <;> by_cases hw : w = 0
    · subst hw; simp [hA, List.nodup_finRange]
    · simp [hA, hw]
    · simp only [hA, if_false, List.nodup_nil, List.toFinset_nil, true_and, hw, and_self, iff_false]
      intro h
      have := Finset.eq_univ_iff_forall.mp h (⟨0, hL⟩ : Fin L)
      simp at this
    · simp only [hA, if_false, List.nodup_nil, List.toFinset_nil, true_and, hw, and_self, iff_false, false_and]
      intro h
      have := Finset.eq_univ_iff_forall.mp h (⟨0, hL⟩ : Fin L)
      simp at this
  partner _ w := swap12 w
  partner_ne := by
    intro π w h
    by_cases hA : A π
    · by_cases hw : w = 0
      · subst hw; simp [hA, List.nodup_finRange] at h
      · exact swap12_ne w hw
    · simp [hA] at h
  partner_inv := by
    intro π w _
    exact swap12_inv w
  partner_mono := by intro _ _ _; rfl
  partner_items := by
    intro π w h
    by_cases hA : A π
    · by_cases hw : w = 0
      · subst hw; simp [hA, List.nodup_finRange] at h
      · have h1 := eq_one_or_two w hw
        rcases h1 with rfl | rfl <;> simp [hA, swap12]
    · simp [hA] at h
  mono_inj := by
    intro π w w' hw _ hw' _ _
    exact (show w = 0 from hw).trans (show w' = 0 from hw').symm
  deg_le := by intro π w; simp

/-- The model of the `6 t`-vertex path: the partitions are the two-colourings of the vertices and
a colouring is admissible for the solution path exactly when it has `3 t` vertices of colour 1
and `t` edges inside colour 2. -/
def kpathRunModel (t : ℕ) (ht : 1 ≤ t) : RunModel (Fin (6 * t) → Bool) (Fin 3) (4 * t) 0 0 :=
  predModel (6 * t) (4 * t) (by omega) (kpAdm t)

theorem kpathP_eq (t : ℕ) :
    QuantumSieveRun.kpathP t * (Fintype.card (Fin (6 * t) → Bool) : ℝ) =
      (((3 * t + 1).choose (2 * t) * (3 * t - 1).choose t : ℕ) : ℝ) := by
  unfold QuantumSieveRun.kpathP
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  rw [div_mul_cancel₀]
  positivity

/-- **Counting form of the probability bound.** If a solution `w₀` of a run model over the
colourings of the `6 t` path vertices is admissible for exactly the colourings with `3 t`
vertices of colour 1 and `t` edges inside colour 2, then a fraction `kpathP t` of the
colourings is admissible. -/
theorem kpath_adm_frac {W : Type} [Fintype W] {M d : ℕ} (t : ℕ)
    (R : RunModel (Fin (6 * t) → Bool) W (4 * t) M d) (w₀ : W) (h₀ : R.Sol w₀)
    (hadm : ∀ π, R.Adm π w₀ ↔ kpAdm t π) :
    QuantumSieveRun.KPathLemma7 R t := by
  unfold QuantumSieveRun.KPathLemma7 QuantumSieveRun.AdmFrac
  rw [kpathP_eq, ← kpAdm_card t]
  have hsub : (Finset.univ : Finset (Fin (6 * t) → Bool)).filter (kpAdm t) ⊆
      (Finset.univ : Finset (Fin (6 * t) → Bool)).filter (fun π => ∃ w, R.Sol w ∧ R.Adm π w) := by
    intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    exact ⟨w₀, h₀, (hadm π).2 hπ⟩
  exact_mod_cast Finset.card_le_card hsub

/-- **The probability hypothesis of the k-path run cost is proved for the model of the path.** -/
theorem kpath_lemma7_proved (t : ℕ) (ht : 1 ≤ t) :
    QuantumSieveRun.KPathLemma7 (kpathRunModel t ht) t :=
  kpath_adm_frac t (kpathRunModel t ht) 0 rfl (fun _ => Iff.rfl)

/-- Non-vacuity: the model has a solution. -/
theorem kpathRunModel_sol (t : ℕ) (ht : 1 ≤ t) : ∃ w, (kpathRunModel t ht).Sol w := ⟨0, rfl⟩

/-- Non-vacuity, concrete count: for `t = 1` exactly `12` of the `64` colourings are admissible,
and `12 / 64 = 3 / 16 = kpathP 1`. -/
theorem kpAdm_card_one :
    ((Finset.univ : Finset (Fin (6 * 1) → Bool)).filter (kpAdm 1)).card = 12 := by
  rw [kpAdm_card]; decide

/-- Failing case: when no colouring is admissible the fraction bound fails, so the counting
hypothesis of `kpath_adm_frac` cannot be dropped. -/
theorem not_lemma7_of_no_adm (t : ℕ) (ht : 1 ≤ t) :
    ¬ QuantumSieveRun.KPathLemma7 (predModel (6 * t) (4 * t) (by omega) (fun _ => False)) t := by
  unfold QuantumSieveRun.KPathLemma7 QuantumSieveRun.AdmFrac
  intro h
  have hp := QuantumSieveRun.kpathP_pos t ht
  have hc : (0 : ℝ) < (Fintype.card (Fin (6 * t) → Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  simp [predModel] at h
  have := mul_pos hp (show (0 : ℝ) < 2 ^ (6 * t) by positivity)
  linarith

end

end U01ZB
