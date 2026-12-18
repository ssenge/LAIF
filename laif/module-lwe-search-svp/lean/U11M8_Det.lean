import Mathlib

/-!
# Median of means: definitions, measurability, and deterministic bound

This module defines the multivariate median-of-means estimator in `EuclideanSpace ℝ (Fin d)`
[1, Definition 21.4], proves measurability of the batch mean and median-of-means maps, and
establishes the deterministic accuracy guarantee [1, Lemma 21.5].
-/

noncomputable section

open MeasureTheory Set Finset Classical

namespace U11M8

/-- The `d`-dimensional real Euclidean space `ℝ^d` with the `ℓ^2` norm. -/
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Batch size `⌈5 v / ε^2⌉` for the median-of-means estimator [1, Definition 21.4]. -/
def momBatchSize (v ε : ℝ) : ℕ :=
  Nat.ceil (5 * v / ε ^ 2)

/-- Number of batches `⌈32 ln(1 / p)⌉` for the median-of-means estimator [1, Definition 21.4]. -/
def momNumBatches (p : ℝ) : ℕ :=
  Nat.ceil (32 * Real.log (1 / p))

/-- Arithmetic mean of a batch of `b` vectors in `Euc d`. -/
def batchMean {d b : ℕ} (x : Fin b → Euc d) : Euc d :=
  (b : ℝ)⁻¹ • ∑ i : Fin b, x i

/-- Coordinate formula for `batchMean`. -/
lemma batchMean_apply {d b : ℕ} (x : Fin b → Euc d) (r : Fin d) :
    batchMean x r = (b : ℝ)⁻¹ * ∑ i : Fin b, x i r := by
  change (EuclideanSpace.proj r) ((b : ℝ)⁻¹ • ∑ i : Fin b, x i) = _
  rw [map_smul, map_sum, smul_eq_mul]
  rfl

/-- Continuity of the batch mean map. -/
lemma continuous_batchMean {d b : ℕ} : Continuous (@batchMean d b) := by
  unfold batchMean
  exact (continuous_const_smul ((b : ℝ)⁻¹)).comp
    (continuous_finsetSum (Finset.univ : Finset (Fin b)) fun i _ =>
      continuous_apply (A := fun _ : Fin b => Euc d) i)

/-- Measurability of the batch mean map. -/
lemma measurable_batchMean {d b : ℕ} : Measurable (@batchMean d b) :=
  continuous_batchMean.measurable

/-- Index `k` is a candidate for the median of means of `a` at parameter `ε` if strictly more than
half of the entries of `a` lie within distance `2 ε` of `a k` [1, Definition 21.4]. -/
def isMoMCandidate {d m : ℕ} (ε : ℝ) (a : Fin m → Euc d) (k : Fin m) : Prop :=
  m < 2 * (Finset.univ.filter (fun j : Fin m => ‖a k - a j‖ ≤ 2 * ε)).card

/-- The median of means of `m` vectors in `Euc d` at parameter `ε`: the first entry `a k` that is
within distance `2 ε` of strictly more than half of the entries of `a`, or `0` if none exists
[1, Definition 21.4]. -/
def medOfMeans {d m : ℕ} (ε : ℝ) (a : Fin m → Euc d) : Euc d :=
  if h : ∃ k : Fin m, isMoMCandidate ε a k then
    a (Fin.find (isMoMCandidate ε a) h)
  else
    0

/-- For each index `k`, the set of tuples `a` for which `k` is a candidate is measurable. -/
lemma measurableSet_isMoMCandidate {d m : ℕ} (ε : ℝ) (k : Fin m) :
    MeasurableSet {a : Fin m → Euc d | isMoMCandidate ε a k} := by
  have hEq :
      {a : Fin m → Euc d | isMoMCandidate ε a k} =
        ⋃ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => m < 2 * S.card),
          ⋂ j ∈ S, {a : Fin m → Euc d | ‖a k - a j‖ ≤ 2 * ε} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Finset.mem_filter,
      Finset.mem_univ, true_and, isMoMCandidate]
    constructor
    · intro h
      refine ⟨Finset.univ.filter (fun j : Fin m => ‖a k - a j‖ ≤ 2 * ε), h, ?_⟩
      intro j hj
      exact (Finset.mem_filter.mp hj).2
    · rintro ⟨S, hS, hmem⟩
      have hsub : S ⊆ Finset.univ.filter (fun j : Fin m => ‖a k - a j‖ ≤ 2 * ε) := by
        intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmem j hj⟩
      have hcard := Finset.card_le_card hsub
      omega
  rw [hEq]
  refine Finset.measurableSet_biUnion _ fun S _ => ?_
  refine Finset.measurableSet_biInter _ fun j _ => ?_
  have hcont : Continuous (fun a : Fin m → Euc d => ‖a k - a j‖) :=
    ((continuous_apply k).sub (continuous_apply j)).norm
  exact measurableSet_Iic.preimage hcont.measurable

/-- Measurability of the median-of-means map `medOfMeans ε`. -/
lemma measurable_medOfMeans {d m : ℕ} (ε : ℝ) : Measurable (@medOfMeans d m ε) := by
  let A : Fin m → Set (Fin m → Euc d) := fun k =>
    {a | isMoMCandidate ε a k} ∩
      ⋂ j ∈ Finset.univ.filter (fun j : Fin m => j < k), {a | isMoMCandidate ε a j}ᶜ
  have hA : ∀ k : Fin m, MeasurableSet (A k) := fun k =>
    (measurableSet_isMoMCandidate ε k).inter
      (Finset.measurableSet_biInter _ fun j _ => (measurableSet_isMoMCandidate ε j).compl)
  have hEq : @medOfMeans d m ε = fun a => ∑ k : Fin m, (A k).indicator (fun a => a k) a := by
    funext a
    unfold medOfMeans
    by_cases h : ∃ k : Fin m, isMoMCandidate ε a k
    · rw [dite_eq_left h]
      set k₀ : Fin m := Fin.find (isMoMCandidate ε a) h
      symm
      rw [Finset.sum_eq_single k₀]
      · have hk₀ : a ∈ A k₀ := by
          refine ⟨Fin.find_spec h, ?_⟩
          simp only [Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and,
            Set.mem_compl_iff, Set.mem_ofPred_eq]
          intro j hj
          exact Fin.find_min h hj
        rw [Set.indicator_of_mem hk₀]
      · intro k _ hne
        have hk : a ∉ A k := by
          intro hmem
          have h1 : isMoMCandidate ε a k := hmem.1
          have h2 : ∀ j : Fin m, j < k → ¬ isMoMCandidate ε a j := by
            intro j hj
            have hmem2 := hmem.2
            simp only [Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and,
              Set.mem_compl_iff, Set.mem_ofPred_eq] at hmem2
            exact hmem2 j hj
          have hfind : Fin.find (isMoMCandidate ε a) h = k :=
            (Fin.find_eq_iff h).mpr ⟨h1, h2⟩
          exact hne hfind.symm
        rw [Set.indicator_of_notMem hk]
      · intro hmem
        exact absurd (Finset.mem_univ k₀) hmem
    · rw [dite_eq_right h]
      symm
      apply Finset.sum_eq_zero
      intro k _
      have hk : a ∉ A k := fun hmem => h ⟨k, hmem.1⟩
      exact Set.indicator_of_notMem hk _
  rw [hEq]
  exact Finset.measurable_sum (Finset.univ : Finset (Fin m)) fun k _ =>
    (continuous_apply (A := fun _ : Fin m => Euc d) k).measurable.indicator (hA k)

/-- Deterministic guarantee for the median of means [1, Lemma 21.5]: if strictly more than half of
the vectors `a 0, ..., a (m - 1)` lie within distance `(9 / 10) * ε` of `z`, then `medOfMeans ε a`
lies within distance `3 * ε` of `z`. -/
theorem mom_deterministic {d m : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (a : Fin m → Euc d) (z : Euc d)
    (hgood : m < 2 * (Finset.univ.filter (fun j : Fin m => ‖a j - z‖ ≤ (9 / 10 : ℝ) * ε)).card) :
    ‖medOfMeans ε a - z‖ ≤ 3 * ε := by
  set G : Finset (Fin m) :=
    Finset.univ.filter (fun j : Fin m => ‖a j - z‖ ≤ (9 / 10 : ℝ) * ε)
  have hG_pos : 0 < G.card := by omega
  obtain ⟨g, hg⟩ := Finset.card_pos.mp hG_pos
  have hex : ∃ k : Fin m, isMoMCandidate ε a k := by
    refine ⟨g, ?_⟩
    have hsub : G ⊆ Finset.univ.filter (fun j : Fin m => ‖a g - a j‖ ≤ 2 * ε) := by
      intro j hj
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hg hj ⊢
      have hdiff : a g - a j = (a g - z) - (a j - z) := by abel
      rw [hdiff]
      have htri : ‖(a g - z) - (a j - z)‖ ≤ ‖a g - z‖ + ‖a j - z‖ := norm_sub_le _ _
      linarith
    have hcard := Finset.card_le_card hsub
    unfold isMoMCandidate
    omega
  rw [medOfMeans, dite_eq_left hex]
  set k₀ : Fin m := Fin.find (isMoMCandidate ε a) hex
  have hk₀ : isMoMCandidate ε a k₀ := Fin.find_spec hex
  set B : Finset (Fin m) :=
    Finset.univ.filter (fun j : Fin m => ‖a k₀ - a j‖ ≤ 2 * ε)
  have hinter : (B ∩ G).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hdisj : Disjoint B G := Finset.disjoint_iff_inter_eq_empty.mpr hempty
    have hunion : (B ∪ G).card ≤ m := by
      calc (B ∪ G).card ≤ (Finset.univ : Finset (Fin m)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = m := by simp
    rw [Finset.card_union_of_disjoint hdisj] at hunion
    have hB : m < 2 * B.card := hk₀
    omega
  obtain ⟨j, hj⟩ := hinter
  rw [Finset.mem_inter] at hj
  have hjB : ‖a k₀ - a j‖ ≤ 2 * ε := (Finset.mem_filter.mp hj.1).2
  have hjG : ‖a j - z‖ ≤ (9 / 10 : ℝ) * ε := (Finset.mem_filter.mp hj.2).2
  have hsplit : a k₀ - z = (a k₀ - a j) + (a j - z) := by abel
  rw [hsplit]
  have htri : ‖(a k₀ - a j) + (a j - z)‖ ≤ ‖a k₀ - a j‖ + ‖a j - z‖ := norm_add_le _ _
  linarith

end U11M8
