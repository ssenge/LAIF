import Mathlib

/-!
# Averages of continuous curves as finite convex combinations

In a finite-dimensional real normed space, the average of a continuous curve over `[0, h]` is a
convex combination of finitely many points of the curve:

* `hull_param`: every point of the convex hull of a nonempty set is a convex combination of
  `finrank + 1` points of the set (Carathéodory);
* `isClosed_convexHull_of_isCompact`: the convex hull of a compact set is closed;
* `exists_finite_avg`: for `g` continuous on `[0, h]` there are finitely many weights `p a` and points
  `μ a ∈ [0, h]` with `∑ p a • g (μ a) = (1 / h) • ∫ x in 0..h, g x`.
-/

noncomputable section

open MeasureTheory Set

namespace U11N38

/-- Sums over `Fin m` that vanish off the range of an embedding. -/
theorem sum_via_emb {ι : Type*} [Fintype ι] {m : ℕ} (e : ι ↪ Fin m) {W : Type*}
    [AddCommMonoid W] (F : Fin m → W) (hF : ∀ i, i ∉ Set.range e → F i = 0) :
    ∑ i, F i = ∑ a, F (e a) := by
  classical
  rw [← Finset.sum_map Finset.univ e F]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  apply hF
  rintro ⟨a, ha⟩
  exact hi (Finset.mem_map.2 ⟨a, Finset.mem_univ _, ha⟩)

section Hull

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Every point of the convex hull of a nonempty set is a convex combination of `finrank + 1`
points of the set. -/
theorem hull_param {K : Set V} (hK : K.Nonempty) {x : V} (hx : x ∈ convexHull ℝ K) :
    ∃ (w : Fin (Module.finrank ℝ V + 1) → ℝ) (z : Fin (Module.finrank ℝ V + 1) → V),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, z i ∈ K) ∧ ∑ i, w i • z i = x := by
  classical
  obtain ⟨ι, hι, z, w, hzK, hai, hwpos, hw1, hwx⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hcard : Fintype.card ι ≤ Module.finrank ℝ V + 1 := by
    have h1 := hai.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
    omega
  obtain ⟨e⟩ : Nonempty (ι ↪ Fin (Module.finrank ℝ V + 1)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hcard)
  obtain ⟨z0, hz0⟩ := hK
  have hw' : ∀ a, Function.extend e w 0 (e a) = w a := fun a => e.injective.extend_apply w 0 a
  have hz' : ∀ a, Function.extend e z (fun _ => z0) (e a) = z a :=
    fun a => e.injective.extend_apply z (fun _ => z0) a
  have hwn : ∀ i, i ∉ Set.range e → Function.extend e w 0 i = 0 := by
    intro i hi
    have : ¬ ∃ a, e a = i := fun ⟨a, ha⟩ => hi ⟨a, ha⟩
    rw [Function.extend_apply' _ _ _ this]
    rfl
  have hzn : ∀ i, i ∉ Set.range e → Function.extend e z (fun _ => z0) i = z0 := by
    intro i hi
    have : ¬ ∃ a, e a = i := fun ⟨a, ha⟩ => hi ⟨a, ha⟩
    rw [Function.extend_apply' _ _ _ this]
  refine ⟨Function.extend e w 0, Function.extend e z (fun _ => z0), ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨a, rfl⟩ := hi
      rw [hw']
      exact (hwpos a).le
    · rw [hwn i hi]
  · rw [sum_via_emb e (fun i => Function.extend e w 0 i) (fun i hi => hwn i hi)]
    simpa [hw'] using hw1
  · intro i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨a, rfl⟩ := hi
      rw [hz']
      exact hzK ⟨a, rfl⟩
    · rw [hzn i hi]
      exact hz0
  · rw [sum_via_emb e (fun i => Function.extend e w 0 i • Function.extend e z (fun _ => z0) i)
      (fun i hi => by rw [hwn i hi, zero_smul])]
    simpa [hw', hz'] using hwx

/-- The nonnegative weight vectors on `Fin m` with sum `1`. -/
abbrev Wset (m : ℕ) : Set (Fin m → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

theorem isCompact_Wset (m : ℕ) : IsCompact (Wset m) := by
  have hc : IsClosed (Wset m) := by
    have : Wset m = (⋂ i, {w : Fin m → ℝ | 0 ≤ w i}) ∩ {w : Fin m → ℝ | ∑ i, w i = 1} := by
      ext w
      simp [Wset]
    rw [this]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : Fin m => (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1))) hc ?_
  intro w hw i _
  refine ⟨hw.1 i, ?_⟩
  calc w i ≤ ∑ j, w j := Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
    _ = 1 := hw.2

/-- The convex hull of a compact set in a finite-dimensional space is closed. -/
theorem isClosed_convexHull_of_isCompact {K : Set V} (hK : IsCompact K) :
    IsClosed (convexHull ℝ K) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  have hT : IsCompact (Wset (Module.finrank ℝ V + 1) ×ˢ
      (Set.pi Set.univ fun _ : Fin (Module.finrank ℝ V + 1) => K)) :=
    (isCompact_Wset _).prod (isCompact_univ_pi fun _ => hK)
  have hΨ : Continuous (fun p : (Fin (Module.finrank ℝ V + 1) → ℝ) ×
      (Fin (Module.finrank ℝ V + 1) → V) => ∑ i, p.1 i • p.2 i) :=
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
  have heq : convexHull ℝ K = (fun p : (Fin (Module.finrank ℝ V + 1) → ℝ) ×
      (Fin (Module.finrank ℝ V + 1) → V) => ∑ i, p.1 i • p.2 i) ''
      (Wset (Module.finrank ℝ V + 1) ×ˢ
        (Set.pi Set.univ fun _ : Fin (Module.finrank ℝ V + 1) => K)) := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨w, z, hw0, hw1, hz, hsum⟩ := hull_param hne hx
      exact ⟨(w, z), ⟨⟨hw0, hw1⟩, fun i _ => hz i⟩, hsum⟩
    · rintro x ⟨⟨w, z⟩, ⟨⟨hw0, hw1⟩, hz⟩, rfl⟩
      exact (convex_convexHull ℝ K).sum_mem (fun i _ => hw0 i) hw1
        (fun i _ => subset_convexHull ℝ K (hz i (Set.mem_univ i)))
  rw [heq]
  exact (hT.image hΨ).isClosed

/-- The average of a continuous curve on `[0, h]` is a finite convex combination of points of the
curve. -/
theorem exists_finite_avg {g : ℝ → V} {h : ℝ} (hh : 0 < h) (hg : ContinuousOn g (Icc 0 h)) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (μ : ι → ℝ), (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 ∧
      (∀ a, μ a ∈ Icc 0 h) ∧
      ∑ a, p a • g (μ a) = (1 / h) • ∫ x in (0 : ℝ)..h, g x := by
  classical
  haveI : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hKc : IsCompact (g '' Icc 0 h) := isCompact_Icc.image_of_continuousOn hg
  have hne : (g '' Icc 0 h).Nonempty := ⟨g 0, 0, ⟨le_rfl, hh.le⟩, rfl⟩
  have hcl := isClosed_convexHull_of_isCompact hKc
  have hint : IntegrableOn g (Ioc 0 h) volume :=
    (hg.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hmem : (⨍ x in Ioc 0 h, g x) ∈ convexHull ℝ (g '' Icc 0 h) := by
    refine (convex_convexHull ℝ _).set_average_mem hcl ?_ ?_ ?_ hint
    · simp [Real.volume_Ioc, hh]
    · simp [Real.volume_Ioc]
    · rw [ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall fun x hx =>
        subset_convexHull ℝ _ ⟨x, Ioc_subset_Icc_self hx, rfl⟩
  have havg : (⨍ x in Ioc 0 h, g x) = (1 / h) • ∫ x in (0 : ℝ)..h, g x := by
    rw [setAverage_eq, Real.volume_real_Ioc, ← intervalIntegral.integral_of_le hh.le]
    simp [max_eq_left hh.le, one_div]
  obtain ⟨w, z, hw0, hw1, hz, hsum⟩ := hull_param hne hmem
  have hz' : ∀ i, ∃ x, x ∈ Icc 0 h ∧ g x = z i := fun i => hz i
  choose μ hμ hgz using hz'
  refine ⟨Fin (Module.finrank ℝ V + 1), inferInstance, w, μ, hw0, hw1, hμ, ?_⟩
  calc ∑ a, w a • g (μ a) = ∑ a, w a • z a := by simp_rw [hgz]
    _ = ⨍ x in Ioc 0 h, g x := hsum
    _ = _ := havg

end Hull

end U11N38

end
