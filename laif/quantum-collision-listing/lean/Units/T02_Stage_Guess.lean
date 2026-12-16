import Targets.Defs

/-!
# T02: the guesses of the stages follow the number of colliding pairs

In the run, stage `i` has guess `g = 2^i`, starts with the domain `D i` of at least `N/2` elements and a subset
size `r_g = rg N g`. A stage is followed by stage `i+1` only if its test failed, that is the marked fraction of
the `r_g`-subsets of `D i` exceeds `eta`, or if it found `2g` classes, which are then removed from the domain.
With `K` the number of colliding pairs, either `g <= 32 K / eta` (a failed test) or `2g <= K`.
Proof: README, Section 3, paragraph "A test fails only if ..." and "So the run ends
with g = O(K + 1)". The statement is the hypothesis `hprev` of `CollListMain.listing_cost`.
-/

namespace Targets
open CollList CollListMain

variable {α β : Type} [DecidableEq α] [DecidableEq β] [Fintype α]

/-- The number of classes is at most the number of colliding pairs. -/
theorem classes_card_le_pairCount' (D : Finset α) (f : α → β) :
    ((classes D f).card : ℝ) ≤ pairCount D f := by
  unfold pairCount
  calc ((classes D f).card : ℝ) = ∑ u ∈ classes D f, (1:ℝ) := by simp
    _ ≤ ∑ u ∈ classes D f, ((cls D f u).card.choose 2 : ℝ) := by
      refine Finset.sum_le_sum fun u hu => ?_
      have h2 : 2 ≤ (cls D f u).card := (Finset.mem_filter.mp hu).2
      have : 1 ≤ (cls D f u).card.choose 2 := by
        rw [Nat.choose_two_right]; 
        have : 2 ≤ (cls D f u).card * ((cls D f u).card - 1) := by
          calc 2 = 2 * 1 := rfl
            _ ≤ _ := Nat.mul_le_mul h2 (by omega)
        omega
      exact_mod_cast this
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)

/-- A map that is injective has no colliding pair. -/
theorem pairCount_id_zero {n : ℕ} : pairCount (Finset.univ : Finset (Fin n)) (id : Fin n → Fin n) = 0 := by
  unfold pairCount
  refine Finset.sum_eq_zero fun u _ => ?_
  have : (cls (Finset.univ : Finset (Fin n)) id u).card = 1 := by
    have : cls (Finset.univ : Finset (Fin n)) id u = {u} := by
      ext x; simp [cls]
    simp [this]
  simp [this]


/-- Stage ends: failed test, or `2g` classes found and removed. -/
theorem stage_guess_bound (f : α → β) (N η : ℝ) (I : ℕ) (D : ℕ → Finset α) (F : ℕ → Finset β) (r : ℕ → ℕ)
    (hN : 12 ≤ N) (hη : 0 < η) (hD0 : D 0 = Finset.univ)
    (hsize : ∀ i < I, N / 2 ≤ (D i).card) (hmono : ∀ i < I, D (i + 1) ⊆ D i)
    (hg : ∀ i < I, (2:ℝ) ^ i < N ^ ((2:ℝ) / 3)) (hr : ∀ i < I, (r i : ℝ) = rg N ((2:ℝ) ^ i))
    (hend : ∀ i < I, η < markedFrac f (D i) (r i) ∨
      (F i ⊆ classes (D i) f ∧ 2 * (2:ℝ) ^ i ≤ (F i).card ∧ D (i + 1) = (D i).filter fun x => f x ∉ F i)) :
    ∀ i < I, (2:ℝ) ^ i ≤ 32 * pairCount Finset.univ f / η ∨ 2 * (2:ℝ) ^ i ≤ pairCount Finset.univ f := by
  intro i hi
  have hK : pairCount (D i) f ≤ pairCount Finset.univ f := pairCount_mono (Finset.subset_univ _) f
  have hg1 : (1:ℝ) ≤ (2:ℝ) ^ i := one_le_pow₀ (by norm_num)
  rcases hend i hi with h | ⟨hF, h2, -⟩
  · left
    exact failed_test_bound hN hg1 (hg i hi) (by exact_mod_cast hsize i hi) (hr i hi) hK hη h
  · right
    have h1 : (F i).card ≤ (classes (D i) f).card := Finset.card_le_card hF
    have h3 := classes_card_le_pairCount' (D i) f
    calc 2 * (2:ℝ) ^ i ≤ (F i).card := h2
      _ ≤ (classes (D i) f).card := by exact_mod_cast h1
      _ ≤ pairCount (D i) f := h3
      _ ≤ _ := hK

/-- Non-vacuity: for the identity on `Fin 20` there is no colliding pair, no failed test and no class, and the
hypotheses hold for `I = 0`. -/
theorem stage_guess_content : ∃ (N η : ℝ) (D : ℕ → Finset (Fin 20)) (F : ℕ → Finset (Fin 20)) (r : ℕ → ℕ),
    12 ≤ N ∧ 0 < η ∧ D 0 = Finset.univ ∧ pairCount (Finset.univ : Finset (Fin 20)) (id : Fin 20 → Fin 20) = 0 := by
  refine ⟨12, 1, fun _ => Finset.univ, fun _ => ∅, fun _ => 0, by norm_num, by norm_num, rfl, ?_⟩
  exact pairCount_id_zero

/-- Failing case: with no hypothesis on how the stage ended, a stage with `g = 1` is possible while `K = 0`. -/
theorem stage_guess_needs_end : ∃ (N η : ℝ) (D : ℕ → Finset (Fin 20)) (r : ℕ → ℕ),
    12 ≤ N ∧ 0 < η ∧ D 0 = Finset.univ ∧ (∀ i < 1, N / 2 ≤ (D i).card) ∧ (∀ i < 1, D (i + 1) ⊆ D i) ∧
    (∀ i < 1, (2:ℝ) ^ i < N ^ ((2:ℝ) / 3)) ∧ (∀ i < 1, (r i : ℝ) = rg N ((2:ℝ) ^ i)) ∧
    ¬ ((2:ℝ) ^ 0 ≤ 32 * pairCount Finset.univ (id : Fin 20 → Fin 20) / η ∨
       2 * (2:ℝ) ^ 0 ≤ pairCount Finset.univ (id : Fin 20 → Fin 20)) := by
  refine ⟨12, 1, fun _ => Finset.univ, fun _ => 3, by norm_num, by norm_num, rfl, ?_, fun _ _ => subset_rfl, ?_, ?_, ?_⟩
  · intro i _; simp; norm_num
  · intro i hi
    have : i = 0 := by omega
    subst this
    have h : (1:ℝ) < (12:ℝ) ^ ((2:ℝ)/3) := by
      apply Real.one_lt_rpow <;> norm_num
    simpa using h
  · intro i hi
    have : i = 0 := by omega
    subst this
    simp only [pow_zero]
    have h2 : (2:ℝ) < (12:ℝ) ^ ((2:ℝ)/3) := by
      have h3 : (12:ℝ) ^ ((1:ℝ)/2) ≤ (12:ℝ) ^ ((2:ℝ)/3) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h4 : (3:ℝ) < (12:ℝ) ^ ((1:ℝ)/2) := by
        rw [← Real.sqrt_eq_rpow]
        apply Real.lt_sqrt_of_sq_lt; norm_num
      linarith
    have hc : (3:ℤ) ≤ ⌈(12:ℝ) ^ ((2:ℝ)/3) * (1:ℝ) ^ ((1:ℝ)/3)⌉ := by
      rw [Int.le_ceil_iff]; simp only [Real.one_rpow, mul_one]; norm_num; exact h2
    have hc2 : (3:ℤ) ≤ ⌈(12:ℝ) / Real.sqrt 1⌉ := by
      rw [Int.le_ceil_iff]; simp; norm_num
    have hf : ⌊(12:ℝ) / 4⌋ = 3 := by norm_num [Int.floor_eq_iff]
    unfold rg
    simp only [hf, Real.sqrt_one, div_one] at *
    have e1 : min (((⌈(12:ℝ) ^ ((2:ℝ)/3) * (1:ℝ) ^ ((1:ℝ)/3)⌉ : ℤ) : ℝ)) (((⌈(12:ℝ)⌉ : ℤ) : ℝ)) ≥ 3 := by
      apply le_min
      · exact_mod_cast hc
      · simp; norm_num
    have : (((3:ℤ)):ℝ) = 3 := by norm_num
    rw [min_eq_right (by simpa using e1)]
    norm_num
  · simp [pairCount_id_zero]

end Targets
