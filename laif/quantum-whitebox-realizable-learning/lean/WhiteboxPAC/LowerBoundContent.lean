import WhiteboxPAC.LowerBound

/-!
# Content of the learning notions behind `multiclass_lower_bound`

* `exists_admissible`: for every distribution and target there is an admissible oracle, so `Learns` is not
  vacuous.
* `zero_calls_fail`: a learner without calls does not learn the binary cube for `ε < 1` and `δ < 1/2`, so `Learns`
  is not trivially met and `CubeLowerBound` is consistent with learners of cost zero.
* `nshatters_example`: the hypotheses on the class can hold.
-/

namespace WhiteboxLB

open Matrix QCircuit

/-- Every unit vector is a column of a unitary. -/
theorem exists_unitary_column {ι : Type} [Fintype ι] [DecidableEq ι] (ψ : ι → ℂ)
    (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1) (i0 : ι) :
    ∃ U ∈ Matrix.unitaryGroup ι ℂ, ∀ i, U i i0 = ψ i := by
  let v : EuclideanSpace ℂ ι := WithLp.toLp 2 ψ
  have hv1 : ‖v‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [v, hψ]
  have hon : Orthonormal ℂ (({i0} : Set ι).domRestrict fun _ => v) := by
    classical
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have : i = j := by simp_all
    subst this
    simp [inner_self_eq_norm_sq_to_K, hv1]
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨(EuclideanSpace.basisFun ι ℂ).toBasis.toMatrix b,
    OrthonormalBasis.toMatrix_orthonormalBasis_mem_unitary _ _, fun i => ?_⟩
  rw [Module.Basis.toMatrix_apply, hb i0 rfl]
  simp [v]

theorem norm_sq_stateOf {Y Λ : Type} [Fintype Y] [DecidableEq Y] [Fintype Λ] [DecidableEq Λ]
    {D : Y → ℝ} (hD : IsDist D) (c : Y → Λ) : ∑ p, ‖stateOf D c p‖ ^ 2 = 1 := by
  rw [Fintype.sum_prod_type, ← hD.2]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (c y)]
  · simp [stateOf, Complex.norm_real, Real.sq_sqrt (hD.1 y)]
  · intro l _ hl; simp [stateOf, hl]
  · simp

/-- An admissible oracle exists for every distribution and target. -/
theorem exists_admissible {Y Λ : Type} [Fintype Y] [DecidableEq Y] [Fintype Λ] [DecidableEq Λ]
    {D : Y → ℝ} (hD : IsDist D) (c : Y → Λ) (a0 : Y × Λ) :
    ∃ U : Matrix ((Y × Λ) × Unit) ((Y × Λ) × Unit) ℂ, Admissible a0 (stateOf D c) () U := by
  obtain ⟨U, hU, hcol⟩ := exists_unitary_column (fun p : (Y × Λ) × Unit => stateOf D c p.1)
    (by rw [Fintype.sum_prod_type]; simpa using norm_sq_stateOf hD c) (a0, ())
  exact ⟨U, hU, fun a n => by simp [hcol]⟩

theorem evolve_indep {A W N : Type} [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W] [Fintype N]
    [DecidableEq N] (U U' : Matrix (A × N) (A × N) ℂ) (l : List (Step A W)) (hl : calls l = 0)
    (ψ : ((A × N) × W) → ℂ) : evolve U l ψ = evolve U' l ψ := by
  induction l generalizing ψ with
  | nil => rfl
  | cons s l ih =>
    rcases s with V | ⟨_ | _, c⟩
    · exact ih (by simpa [calls] using hl) _
    · simp [calls] at hl
    · simp [calls] at hl

/-- A learner without calls does not learn the binary cube with `ε < 1` and `δ < 1/2`. -/
theorem zero_calls_fail {Y W : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W] [Nonempty Y]
    (a0 : Y × Bool) (L : Learner (Y × Bool) W (Y → Bool)) (h0 : calls L.steps = 0) {ε δ : ℝ} (hε : ε < 1)
    (hδ : δ < 1 / 2) : ¬ Learns L a0 Set.univ ε δ := by
  intro hL
  obtain ⟨y⟩ := ‹Nonempty Y›
  let D : Y → ℝ := fun y' => if y' = y then 1 else 0
  have hD : IsDist D := ⟨fun y' => by by_cases h : y' = y <;> simp [D, h], by simp [D]⟩
  have herr : ∀ h c : Y → Bool, err D h c = if h y ≠ c y then 1 else 0 := by
    intro h c
    unfold err
    rw [Finset.sum_eq_single y]
    · simp [D]
    · intro y' _ hy'; simp [D, hy']
    · simp
  obtain ⟨U, hU⟩ := exists_admissible hD (fun _ => true) a0
  obtain ⟨U', hU'⟩ := exists_admissible hD (fun _ => false) a0
  have h1 := hL _ trivial D hD Unit () U hU
  have h2 := hL _ trivial D hD Unit () U' hU'
  unfold succ at h1 h2
  rw [evolve_indep U' U _ h0] at h2
  have hdis : Disjoint {i : ((Y × Bool) × Unit) × W | err D (L.out (i.1.1, i.2)) (fun _ => true) ≤ ε}
      {i | err D (L.out (i.1.1, i.2)) (fun _ => false) ≤ ε} := by
    rw [Set.disjoint_left]
    intro i hi hi'
    simp only [Set.mem_setOf_eq, herr] at hi hi'
    cases h : L.out (i.1.1, i.2) y <;> simp [h] at hi hi' <;> linarith
  have hsum := prob_add_le (evolve U L.steps (Pi.single ((a0, ()), L.w0) 1)) hdis
  rw [evolve_norm hU.1] at hsum
  have hone : ∑ i, ‖(Pi.single ((a0, ()), L.w0) (1 : ℂ) : ((Y × Bool) × Unit) × W → ℂ) i‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single ((a0, ()), L.w0)]
    · simp
    · intro i _ hi; simp [Pi.single_apply, hi]
    · simp
  linarith

/-- The hypotheses on the class of `multiclass_lower_bound` can hold: all functions from a two-point set to two
labels. -/
theorem nshatters_example :
    NShatters (Set.univ : Set (Fin 2 → Fin 2)) Finset.univ (fun _ => 0) (fun _ => 1) ∧
      2 ≤ (Finset.univ : Finset (Fin 2)).card :=
  ⟨⟨fun _ _ => by simp, fun b => ⟨fun x => if b x then 1 else 0, trivial, fun _ _ => rfl⟩⟩, by simp⟩

end WhiteboxLB
