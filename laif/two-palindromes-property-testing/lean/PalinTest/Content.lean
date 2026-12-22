import PalinTest.Upper

/-!
# Instances of the hypotheses of the two tester theorems

On `n = 4` with `ε = 1/4` the word `0000` is in `L_REV` and `0101` is `ε`-far from it; a tester that always
accepts, or always rejects, does not satisfy both conclusions. For cyclic shifts, `(0000, 0000)` is a yes
instance and `(0000, 1111)` is far.
-/

namespace PalinTest

open Finset QueryModel
open scoped ENNReal

/-- The word `0000`. -/
def zeros : ZMod 4 → Bool := fun _ => false

/-- The word `0101`. -/
def alt : ZMod 4 → Bool := fun i => decide (i.val % 2 = 1)

lemma zeros_member : Member zeros := ⟨1, 1, by norm_num, by norm_num, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

lemma alt_far : Far (1 / 4) alt := by
  intro y hy
  have hne : alt ≠ y := by
    rintro rfl
    obtain ⟨p, q, hp, hq, h, h1, -⟩ := hy
    have hp1 : p = 1 := by omega
    subst hp1
    have := h1 0 (by norm_num)
    revert this
    decide
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have : 0 < (univ.filter fun i => alt i ≠ y i).card := card_pos.2 ⟨i, by simpa using hi⟩
  have h1 : (1 : ℝ) ≤ (univ.filter fun i => alt i ≠ y i).card := by exact_mod_cast this
  norm_num at h1 ⊢
  exact h1

/-- A program that always answers `b` outputs `b` surely, hence never the other value. -/
lemma constant_fails (b : Bool) (f : ZMod 4 → Bool → Bool) (r : Bool → ZMod 4 → Bool) :
    ¬ (2 / 3 : ℝ≥0∞) ≤ out f r (Prog.pure b) (!b) := by
  rw [out_pure, PMF.pure_apply, if_neg (by cases b <;> simp)]
  simp [ENNReal.div_eq_zero_iff]

/-- Theorem 1 on the instance: both cases occur, the tester answers them correctly, and no constant program
does. -/
theorem content_two_palindrome :
    Member zeros ∧ Far (1 / 4) alt ∧
    (2 / 3 : ℝ≥0∞) ≤ palLaw zeros (1 / 4) true ∧ (2 / 3 : ℝ≥0∞) ≤ palLaw alt (1 / 4) false ∧
    (¬ (2 / 3 : ℝ≥0∞) ≤ out (oracle1 alt) (fun _ => alt) (Prog.pure true) false) ∧
    (¬ (2 / 3 : ℝ≥0∞) ≤ out (oracle1 zeros) (fun _ => zeros) (Prog.pure false) true) := by
  have h := two_palindrome_tester (n := 4) (α := Bool) (1 / 4) (by norm_num)
  exact ⟨zeros_member, alt_far, h.1 _ zeros_member, h.2.1 _ alt_far, constant_fails true _ _,
    constant_fails false _ _⟩

/-- The word `1111`. -/
def ones : ZMod 4 → Bool := fun _ => true

lemma ones_far (s : ZMod 4) : (1 : ℝ) * (4 : ℕ) ≤ (univ.filter fun i => ones i ≠ zeros (i + s)).card := by
  have : (univ.filter fun i => ones i ≠ zeros (i + s)) = univ :=
    filter_true_of_mem fun i _ => by simp [ones, zeros]
  rw [this, card_univ, ZMod.card]
  norm_num

/-- Theorem 2 on the instance. -/
theorem content_cyclic_shift :
    (∃ s : ZMod 4, ∀ i, zeros i = zeros (i + s)) ∧
    (∀ s, (1 : ℝ) * (4 : ℕ) ≤ (univ.filter fun i => ones i ≠ zeros (i + s)).card) ∧
    (2 / 3 : ℝ≥0∞) ≤ shiftLaw zeros zeros 1 true ∧ (2 / 3 : ℝ≥0∞) ≤ shiftLaw zeros ones 1 false ∧
    (¬ (2 / 3 : ℝ≥0∞) ≤ out (oracle2 zeros ones) (fun b i => oracle2 zeros ones i b) (Prog.pure true) false) ∧
    (¬ (2 / 3 : ℝ≥0∞) ≤ out (oracle2 zeros zeros) (fun b i => oracle2 zeros zeros i b) (Prog.pure false) true) := by
  have h := cyclic_shift_tester (n := 4) (α := Bool) 1 (by norm_num)
  have hy : ∃ s : ZMod 4, ∀ i, zeros i = zeros (i + s) := ⟨0, fun _ => rfl⟩
  exact ⟨hy, ones_far, h.1 _ _ hy, h.2.1 _ _ ones_far, constant_fails true _ _, constant_fails false _ _⟩

end PalinTest
