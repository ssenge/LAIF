import Mathlib
namespace U04T1

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

/-- Probability weight of a tuple of independent outcomes drawn from the weights `q`. -/
noncomputable def runW {ι : Type*} {m : ℕ} (q : ι → ℝ) (ω : Fin m → ι) : ℝ := ∏ j, q (ω j)

/-- Probability of an event for `m` independent draws from the weights `q`. -/
noncomputable def runProb {ι : Type*} [Fintype ι] (m : ℕ) (q : ι → ℝ) (A : (Fin m → ι) → Prop) : ℝ :=
  ∑ ω : Fin m → ι, if A ω then runW q ω else 0

lemma sum_prod_eq {ι : Type*} [Fintype ι] {m : ℕ} (f : Fin m → ι → ℝ) :
    ∑ ω : Fin m → ι, ∏ j, f j (ω j) = ∏ j, ∑ p, f j p := by
  have := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset ι)) f
  rw [this, Fintype.piFinset_univ]

lemma runW_sum {ι : Type*} [Fintype ι] {m : ℕ} (q : ι → ℝ) (hq : ∑ p, q p = 1) :
    ∑ ω : Fin m → ι, runW q ω = 1 := by
  unfold runW
  rw [sum_prod_eq (fun _ => q)]
  simp [hq]

lemma runProb_nonneg {ι : Type*} [Fintype ι] {m : ℕ} (q : ι → ℝ) (hq : ∀ p, 0 ≤ q p)
    (A : (Fin m → ι) → Prop) : 0 ≤ runProb m q A :=
  Finset.sum_nonneg fun ω _ => by
    split_ifs
    · exact Finset.prod_nonneg fun j _ => hq _
    · exact le_rfl

lemma runProb_mono {ι : Type*} [Fintype ι] {m : ℕ} (q : ι → ℝ) (hq : ∀ p, 0 ≤ q p)
    {A B : (Fin m → ι) → Prop} (h : ∀ ω, A ω → B ω) : runProb m q A ≤ runProb m q B := by
  unfold runProb
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hA : A ω
  · rw [if_pos hA, if_pos (h ω hA)]
  · rw [if_neg hA]; split_ifs
    · exact Finset.prod_nonneg fun j _ => hq _
    · exact le_rfl

/-- Probability of a single coordinate event. -/
lemma runProb_coord {ι : Type*} [Fintype ι] {m : ℕ} (q : ι → ℝ) (hq : ∀ p, 0 ≤ q p)
    (hq1 : ∑ p, q p = 1) (j : Fin m) (B : ι → Prop) :
    runProb m q (fun ω => B (ω j)) = ∑ p, if B p then q p else 0 := by
  unfold runProb runW
  have h1 : ∀ ω : Fin m → ι, (if B (ω j) then ∏ i, q (ω i) else 0) =
      ∏ i, (if i = j then (if B (ω i) then q (ω i) else 0) else q (ω i)) := by
    intro ω
    by_cases hB : B (ω j)
    · rw [if_pos hB]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i = j
      · subst hi; simp [hB]
      · simp [hi]
    · rw [if_neg hB]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [hB]
  simp_rw [h1]
  rw [sum_prod_eq (fun i p => if i = j then (if B p then q p else 0) else q p)]
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hi; simp [hi, hq1]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Union bound over the `m` runs. -/
lemma runProb_exists_bad {ι : Type*} [Fintype ι] {m : ℕ} (q : ι → ℝ) (hq : ∀ p, 0 ≤ q p)
    (hq1 : ∑ p, q p = 1) (B : ι → Prop) :
    runProb m q (fun ω => ∃ j, B (ω j)) ≤ m * ∑ p, if B p then q p else 0 := by
  have hle : ∀ ω : Fin m → ι, (if (∃ j, B (ω j)) then runW q ω else 0) ≤
      ∑ j, (if B (ω j) then runW q ω else 0) := by
    intro ω
    have hW : 0 ≤ runW q ω := Finset.prod_nonneg fun j _ => hq _
    by_cases h : ∃ j, B (ω j)
    · rw [if_pos h]
      obtain ⟨j0, hj0⟩ := h
      calc runW q ω = (if B (ω j0) then runW q ω else 0) := by rw [if_pos hj0]
        _ ≤ ∑ j, (if B (ω j) then runW q ω else 0) :=
            Finset.single_le_sum (f := fun j => if B (ω j) then runW q ω else 0)
              (fun j _ => by split_ifs <;> simp [hW]) (Finset.mem_univ j0)
    · rw [if_neg h]
      exact Finset.sum_nonneg fun j _ => by split_ifs <;> simp [hW]
  calc runProb m q (fun ω => ∃ j, B (ω j)) ≤ ∑ ω : Fin m → ι, ∑ j, (if B (ω j) then runW q ω else 0) :=
        Finset.sum_le_sum fun ω _ => by convert hle ω
    _ = ∑ j, runProb m q (fun ω => B (ω j)) := by
        rw [Finset.sum_comm]; rfl
    _ = ∑ j : Fin m, ∑ p, (if B p then q p else 0) := by
        refine Finset.sum_congr rfl fun j _ => runProb_coord q hq hq1 j B
    _ = m * ∑ p, if B p then q p else 0 := by simp

end U04T1
