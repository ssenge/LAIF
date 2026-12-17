import CollList.Lemma4

/-!
# Lemma 4 as a statement on quantum states

A state of the walk on subsets of a finite set `α` is an amplitude function on subsets, with basis vector `|S⟩`.
The uniform superposition over a family `F` has amplitude `1/√|F|` on each member of `F` and `0` elsewhere.
Measuring `X(S)` is the projective measurement with the outcomes `X`, the projector onto the subsets `S` with
`X(S) = X`. For an outcome of positive probability, the post-measurement state is the normalised projection.
Deleting the entries of `X` from the registers sends `|S⟩` with `X ⊆ S` to `|S \ X⟩`.

**Lemma 4.** Let `ψ` be the uniform superposition over the marked `r`-subsets of `D`. Measuring `X(S)` gives some `X`
with the probability `|{S marked : X(S) = X}| / |marked|`, and after deleting the entries of `X` the state is the
uniform superposition over the unmarked `(r - |X|)`-subsets of `D'`.
-/

namespace CollList

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The uniform superposition over a family `F` of subsets: amplitude `1/√|F|` on each member of `F`. -/
noncomputable def uniformState (F : Finset (Finset α)) : Finset α → ℂ :=
  fun S => if S ∈ F then ((Real.sqrt (F.card : ℝ))⁻¹ : ℝ) else 0

/-- The probability that measuring `X(S)` on the state `ψ` gives the outcome `X`. -/
noncomputable def measureProb [Fintype α] (f : α → β) (ψ : Finset α → ℂ) (X : Finset α) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Finset α)).filter (fun S => xset f S = X), ‖ψ S‖ ^ 2

/-- The state after measuring `X(S)` with the outcome `X`: the projection onto `X(S) = X`, normalised. -/
noncomputable def postState [Fintype α] (f : α → β) (ψ : Finset α → ℂ) (X : Finset α) : Finset α → ℂ :=
  fun S => if xset f S = X then ψ S / ((Real.sqrt (measureProb f ψ X) : ℝ) : ℂ) else 0

/-- Deleting the entries of `X` from the registers: `|S⟩` with `X ⊆ S` becomes `|S \ X⟩`. The amplitude at `T`
is the amplitude at `T ∪ X`, for `T` disjoint from `X`. -/
noncomputable def dropEntries (X : Finset α) (ψ : Finset α → ℂ) : Finset α → ℂ :=
  fun T => if Disjoint T X then ψ (T ∪ X) else 0

section
open Classical

/-- The marked `r`-subsets of `D`. -/
noncomputable def markedFamily (D : Finset α) (f : α → β) (r : ℕ) : Finset (Finset α) :=
  (D.powersetCard r).filter (fun S => Marked f S)

/-- The marked `r`-subsets of `D` with extraction `X`. -/
noncomputable def classFamily (D : Finset α) (f : α → β) (r : ℕ) (X : Finset α) : Finset (Finset α) :=
  (D.powersetCard r).filter (fun S => Marked f S ∧ xset f S = X)

/-- The unmarked `(r - |X|)`-subsets of `D'`. -/
noncomputable def reducedFamily (D : Finset α) (f : α → β) (r : ℕ) (X : Finset α) : Finset (Finset α) :=
  ((restrictDom D f X).powersetCard (r - X.card)).filter (fun T => ¬ Marked f T)

theorem classFamily_card {D X : Finset α} {f : α → β} (hX : Admissible f X) (hXD : X ⊆ D) {r : ℕ}
    (hr : X.card ≤ r) : (classFamily D f r X).card = (reducedFamily D f r X).card :=
  lemma4 hX hXD hr

theorem sdiff_mem_reduced {D X : Finset α} {f : α → β} {r : ℕ} {S : Finset α}
    (hS : S ∈ classFamily D f r X) : S \ X ∈ reducedFamily D f r X := by
  simp only [classFamily, reducedFamily, mem_filter, mem_powersetCard] at hS ⊢
  obtain ⟨⟨hSD, hSc⟩, hM, hSX⟩ := hS
  have hXS : X ⊆ S := by rw [← hSX]; exact filter_subset _ _
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro z hz
    rw [mem_sdiff] at hz
    simp only [restrictDom, mem_filter, Finset.mem_image]
    refine ⟨hSD hz.1, ?_⟩
    rintro ⟨x, hx, hfx⟩
    apply hz.2
    rw [← hSX]
    simp only [xset, mem_filter]
    exact ⟨hz.1, x, hXS hx, fun h => hz.2 (h ▸ hx), hfx⟩
  · rw [Finset.card_sdiff_of_subset hXS]; omega
  · rintro ⟨x, hx, y, hy, hxy, hf⟩
    rw [mem_sdiff] at hx hy
    apply hx.2
    rw [← hSX]
    simp only [xset, mem_filter]
    exact ⟨hx.1, y, hy.1, fun h => hxy h.symm, hf.symm⟩

theorem reduced_disjoint {D X : Finset α} {f : α → β} {r : ℕ} {T : Finset α}
    (hT : T ∈ reducedFamily D f r X) : Disjoint T X := by
  simp only [reducedFamily, mem_filter, mem_powersetCard] at hT
  rw [Finset.disjoint_left]
  intro z hzT hzX
  have := hT.1.1 hzT
  simp only [restrictDom, mem_filter, Finset.mem_image] at this
  exact this.2 ⟨z, hzX, rfl⟩

theorem union_mem_class {D X : Finset α} {f : α → β} (hX : Admissible f X) (hXD : X ⊆ D) {r : ℕ}
    (hr : X.card ≤ r) {T : Finset α} (hT : T ∈ reducedFamily D f r X) :
    T ∪ X ∈ classFamily D f r X := by
  have hdisj := reduced_disjoint hT
  simp only [reducedFamily, classFamily, mem_filter, mem_powersetCard] at hT ⊢
  obtain ⟨⟨hTD, hTc⟩, hTM⟩ := hT
  have hTD' : T ⊆ D := fun z hz => (mem_filter.1 (hTD hz)).1
  refine ⟨⟨Finset.union_subset hTD' hXD, ?_⟩, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj]; omega
  · obtain ⟨x, hx⟩ := hX.1
    obtain ⟨y, hy, hyx, hf⟩ := hX.2 x hx
    exact ⟨x, mem_union_right _ hx, y, mem_union_right _ hy, hyx.symm, hf.symm⟩
  · ext z
    simp only [xset, mem_filter, mem_union]
    constructor
    · rintro ⟨hz, y, hy, hyz, hf⟩
      rcases hz with hz | hz
      · exfalso
        rcases hy with hy | hy
        · exact hTM ⟨z, hz, y, hy, fun h => hyz h.symm, hf.symm⟩
        · have := hTD hz
          simp only [restrictDom, mem_filter, Finset.mem_image] at this
          exact this.2 ⟨y, hy, hf⟩
      · exact hz
    · intro hz
      obtain ⟨y, hy, hyz, hf⟩ := hX.2 z hz
      exact ⟨Or.inr hz, y, Or.inr hy, hyz, hf⟩

/-- Membership in the reduced family: `T` is disjoint from `X` and `T ∪ X` is a marked `r`-subset with
extraction `X`. -/
theorem mem_reduced_iff {D X : Finset α} {f : α → β} (hX : Admissible f X) (hXD : X ⊆ D) {r : ℕ}
    (hr : X.card ≤ r) {T : Finset α} :
    T ∈ reducedFamily D f r X ↔ Disjoint T X ∧ T ∪ X ∈ classFamily D f r X := by
  constructor
  · intro hT
    exact ⟨reduced_disjoint hT, union_mem_class hX hXD hr hT⟩
  · rintro ⟨hd, hS⟩
    have := sdiff_mem_reduced hS
    rwa [Finset.union_sdiff_cancel_right hd] at this

theorem class_subset_marked {D X : Finset α} {f : α → β} {r : ℕ} :
    classFamily D f r X ⊆ markedFamily D f r := by
  intro S hS
  simp only [classFamily, markedFamily, mem_filter] at hS ⊢
  exact ⟨hS.1, hS.2.1⟩

/-- Squared amplitudes of the uniform state. -/
theorem uniform_sq (F : Finset (Finset α)) (S : Finset α) :
    ‖uniformState F S‖ ^ 2 = if S ∈ F then (F.card : ℝ)⁻¹ else 0 := by
  unfold uniformState
  split_ifs with h
  · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  · simp

/-- The probability of the outcome `X`. -/
theorem measureProb_uniform [Fintype α] {D : Finset α} {f : α → β} {r : ℕ} (X : Finset α) :
    measureProb f (uniformState (markedFamily D f r)) X =
      ((markedFamily D f r).filter (fun S => xset f S = X)).card /
        ((markedFamily D f r).card : ℝ) := by
  unfold measureProb
  simp_rw [uniform_sq]
  rw [← Finset.sum_filter]
  rw [Finset.filter_filter]
  have : ((Finset.univ : Finset (Finset α)).filter
      (fun S => xset f S = X ∧ S ∈ markedFamily D f r)) =
      (markedFamily D f r).filter (fun S => xset f S = X) := by
    ext S; simp [and_comm]
  rw [this, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

theorem marked_filter_eq_class {D X : Finset α} {f : α → β} {r : ℕ} :
    (markedFamily D f r).filter (fun S => xset f S = X) = classFamily D f r X := by
  ext S
  simp only [markedFamily, classFamily, mem_filter]
  tauto

/-- The outcome probability is `|{S marked : X(S) = X}| / |marked|`, which equals the size of the reduced family
over `|marked|`. -/
theorem lemma4_prob [Fintype α] {D X : Finset α} {f : α → β} (hX : Admissible f X) (hXD : X ⊆ D) {r : ℕ}
    (hr : X.card ≤ r) :
    measureProb f (uniformState (markedFamily D f r)) X =
      (reducedFamily D f r X).card / ((markedFamily D f r).card : ℝ) := by
  rw [measureProb_uniform, marked_filter_eq_class, classFamily_card hX hXD hr]

/-- An outcome of positive probability is an admissible subset of `D` with at most `r` elements. -/
theorem outcome_valid [Fintype α] {D X : Finset α} {f : α → β} {r : ℕ}
    (hpos : 0 < measureProb f (uniformState (markedFamily D f r)) X) :
    Admissible f X ∧ X ⊆ D ∧ X.card ≤ r := by
  rw [measureProb_uniform, marked_filter_eq_class] at hpos
  have hne : (classFamily D f r X).Nonempty := by
    rw [← Finset.card_pos]
    by_contra h
    have h0 : (classFamily D f r X).card = 0 := Nat.eq_zero_of_not_pos h
    rw [h0] at hpos; simp at hpos
  obtain ⟨S, hS⟩ := hne
  simp only [classFamily, mem_filter, mem_powersetCard] at hS
  obtain ⟨⟨hSD, hSc⟩, hM, hSX⟩ := hS
  subst hSX
  refine ⟨xset_admissible hM, ?_, ?_⟩
  · exact (filter_subset _ _).trans hSD
  · rw [← hSc]; exact card_le_card (filter_subset _ _)

/-- **Lemma 4 on quantum states.** Let `ψ` be the uniform superposition over the marked `r`-subsets of `D`.
Measuring `X(S)` gives an outcome `X` of positive probability exactly when the reduced family is nonempty, the
outcome is an admissible subset of `D` of size at most `r`, and the state after deleting the entries of `X` is the
uniform superposition over the unmarked `(r - |X|)`-subsets of `D'`. -/
theorem lemma4_state [Fintype α] {D X : Finset α} {f : α → β} {r : ℕ}
    (hpos : 0 < measureProb f (uniformState (markedFamily D f r)) X) :
    (Admissible f X ∧ X ⊆ D ∧ X.card ≤ r) ∧
      dropEntries X (postState f (uniformState (markedFamily D f r)) X) =
        uniformState (reducedFamily D f r X) := by
  have hv := outcome_valid hpos
  obtain ⟨hX, hXD, hr⟩ := hv
  refine ⟨⟨hX, hXD, hr⟩, ?_⟩
  have hp := lemma4_prob hX hXD hr
  have hcard := classFamily_card hX hXD hr
  set M := markedFamily D f r with hM
  set B := reducedFamily D f r X with hB
  have hBpos : (0 : ℝ) < B.card := by
    rw [hp] at hpos
    by_contra h
    have : (B.card : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [this] at hpos; simp at hpos
  have hMpos : (0 : ℝ) < M.card := by
    by_contra h
    have : (M.card : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [hp, this] at hpos; simp at hpos
  funext T
  simp only [dropEntries, postState]
  by_cases hT : T ∈ B
  · obtain ⟨hd, hS⟩ := (mem_reduced_iff hX hXD hr).1 hT
    have hSM : T ∪ X ∈ M := class_subset_marked hS
    have hxs : xset f (T ∪ X) = X := by
      simp only [classFamily, mem_filter] at hS; exact hS.2.2
    rw [if_pos hd, if_pos hxs, hp]
    simp only [uniformState, if_pos hSM, if_pos hT]
    have h1 : (0 : ℝ) < Real.sqrt (M.card) := Real.sqrt_pos.2 hMpos
    have h2 : (0 : ℝ) < Real.sqrt (B.card) := Real.sqrt_pos.2 hBpos
    have h3 : Real.sqrt ((B.card : ℝ) / M.card) = Real.sqrt B.card / Real.sqrt M.card :=
      Real.sqrt_div (Nat.cast_nonneg _) _
    rw [h3]
    have c1 : ((Real.sqrt (M.card) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
    have c2 : ((Real.sqrt (B.card) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
    push_cast
    field_simp
  · simp only [uniformState, if_neg hT]
    by_cases hd : Disjoint T X
    · rw [if_pos hd]
      have : ¬ (xset f (T ∪ X) = X ∧ T ∪ X ∈ M) := by
        rintro ⟨h1, h2⟩
        apply hT
        refine (mem_reduced_iff hX hXD hr).2 ⟨hd, ?_⟩
        rw [hM] at h2
        simp only [classFamily, markedFamily, mem_filter] at h2 ⊢
        exact ⟨h2.1, h2.2, h1⟩
      by_cases hxs : xset f (T ∪ X) = X
      · rw [if_pos hxs]; simp only [uniformState, if_neg (fun h => this ⟨hxs, h⟩)]; simp
      · rw [if_neg hxs]
    · rw [if_neg hd]

end

end CollList
