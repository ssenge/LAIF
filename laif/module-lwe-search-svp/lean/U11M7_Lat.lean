import Mathlib
import U11M2_Main
import U11M3_Main

/-!
# Dual lattice, the group `G = R⁻¹ X*`, and scaling of lattices

For a lattice `L` in `ℝ^n` (the `ℤ`-span of a linearly independent family) the dual lattice
`L*` is the set of vectors of the real span of `L` that have integral inner product with every
vector of `L`.  Both `L*` and `G = R⁻¹ L*` are discrete subgroups.  Scaling a lattice by a
positive real number scales its dual by the inverse and transports the discrete Gaussian law.
-/

open MeasureTheory Real
open scoped RealInnerProductSpace ENNReal

namespace U11M7

open U11M3

/-- The dual lattice `L*`: vectors of the real span of `L` with integral inner product against
every vector of `L`. -/
def dualSub {n : ℕ} (L : Submodule ℤ (En n)) : AddSubgroup (En n) where
  carrier := {y | y ∈ Submodule.span ℝ (L : Set (En n)) ∧ ∀ x ∈ L, ∃ z : ℤ, inner ℝ y x = (z : ℝ)}
  zero_mem' := ⟨Submodule.zero_mem _, fun x _ => ⟨0, by simp⟩⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨Submodule.add_mem _ ha hb, fun x hx => ?_⟩
    obtain ⟨z, hz⟩ := ha' x hx
    obtain ⟨w, hw⟩ := hb' x hx
    exact ⟨z + w, by rw [inner_add_left, hz, hw]; push_cast; ring⟩
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨Submodule.neg_mem _ ha, fun x hx => ?_⟩
    obtain ⟨z, hz⟩ := ha' x hx
    exact ⟨-z, by rw [inner_neg_left, hz]; push_cast; ring⟩

lemma mem_dualSub {n : ℕ} {L : Submodule ℤ (En n)} {y : En n} :
    y ∈ dualSub L ↔ y ∈ Submodule.span ℝ (L : Set (En n)) ∧
      ∀ x ∈ L, ∃ z : ℤ, inner ℝ y x = (z : ℝ) := Iff.rfl

/-- The group `G = R⁻¹ L*`. -/
def scaledDual {n : ℕ} (L : Submodule ℤ (En n)) (R : ℕ) : AddSubgroup (En n) where
  carrier := {y | ((R : ℝ) • y) ∈ dualSub L}
  zero_mem' := by simpa using (dualSub L).zero_mem
  add_mem' := by
    intro a b ha hb
    simpa [smul_add] using (dualSub L).add_mem ha hb
  neg_mem' := by
    intro a ha
    simpa using (dualSub L).neg_mem ha

lemma mem_scaledDual {n : ℕ} {L : Submodule ℤ (En n)} {R : ℕ} {y : En n} :
    y ∈ scaledDual L R ↔ ((R : ℝ) • y) ∈ dualSub L := Iff.rfl

lemma dualSub_le_scaledDual {n : ℕ} (L : Submodule ℤ (En n)) (R : ℕ) :
    dualSub L ≤ scaledDual L R := by
  intro y hy
  rw [mem_scaledDual]
  have := (dualSub L).nsmul_mem hy R
  simpa [Nat.cast_smul_eq_nsmul] using this

/-- A subgroup with a positive lower bound on the norms of its nonzero elements is discrete. -/
lemma discrete_of_lowerBound {n : ℕ} (H : AddSubgroup (En n)) (ε : ℝ) (hε : 0 < ε)
    (h : ∀ y ∈ H, y ≠ 0 → ε ≤ ‖y‖) : DiscreteTopology H := by
  rw [discreteTopology_iff_isOpen_singleton_zero, Metric.isOpen_singleton_iff]
  refine ⟨ε, hε, fun y hy => ?_⟩
  by_contra hne
  have h0 : (y : En n) ≠ 0 := fun h0 => hne (Subtype.ext h0)
  have := h y y.2 h0
  rw [dist_zero_right] at hy
  simp only [AddSubgroup.coe_norm] at hy
  linarith

/-- The dual of a lattice has a positive lower bound on the norms of its nonzero vectors. -/
lemma dualSub_lowerBound {n : ℕ} {L : Submodule ℤ (En n)} (hL : IsLat L) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ dualSub L, y ≠ 0 → ε ≤ ‖y‖ := by
  obtain ⟨r, b, hb, rfl⟩ := hL
  set M : ℝ := ∑ j, ‖b j‖ + 1 with hM
  have hMpos : 0 < M := by
    have : 0 ≤ ∑ j, ‖b j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
    linarith
  refine ⟨M⁻¹, by positivity, fun y hy hy0 => ?_⟩
  obtain ⟨hyV, hyint⟩ := hy
  have hex : ∃ i, inner ℝ y (b i) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hyy : inner ℝ y y = 0 := by
      have hmem : y ∈ Submodule.span ℝ (Set.range b) := by
        simpa [MlweJ.lat, Submodule.span_span_of_tower] using hyV
      refine Submodule.span_induction (p := fun v _ => inner ℝ y v = 0) ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨i, rfl⟩; exact hcon i
      · simp
      · intro a c _ _ ha hc; rw [inner_add_right, ha, hc]; simp
      · intro c a _ ha; rw [inner_smul_right, ha]; simp
    exact hy0 (inner_self_eq_zero.1 hyy)
  obtain ⟨i, hi⟩ := hex
  obtain ⟨z, hz⟩ := hyint (b i) (Submodule.subset_span ⟨i, rfl⟩)
  have hz0 : z ≠ 0 := fun h0 => hi (by rw [hz, h0]; simp)
  have h1 : (1 : ℝ) ≤ |inner ℝ y (b i)| := by
    rw [hz]; exact_mod_cast Int.one_le_abs hz0
  have h2 : |inner ℝ y (b i)| ≤ ‖y‖ * ‖b i‖ := abs_real_inner_le_norm _ _
  have h3 : ‖b i‖ ≤ ∑ j, ‖b j‖ :=
    Finset.single_le_sum (f := fun j => ‖b j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
  have h4 : ‖b i‖ < M := by linarith
  have hnb : 0 ≤ ‖b i‖ := norm_nonneg _
  rw [inv_le_iff_one_le_mul₀' hMpos]
  nlinarith [norm_nonneg y]

lemma dualSub_discrete {n : ℕ} {L : Submodule ℤ (En n)} (hL : IsLat L) :
    DiscreteTopology (dualSub L) := by
  obtain ⟨ε, hε, h⟩ := dualSub_lowerBound hL
  exact discrete_of_lowerBound _ ε hε h

lemma scaledDual_discrete {n : ℕ} {L : Submodule ℤ (En n)} (hL : IsLat L) (R : ℕ) (hR : 0 < R) :
    DiscreteTopology (scaledDual L R) := by
  obtain ⟨ε, hε, h⟩ := dualSub_lowerBound hL
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  refine discrete_of_lowerBound _ (ε / R) (by positivity) fun y hy hy0 => ?_
  have := h _ hy (smul_ne_zero hRpos.ne' hy0)
  rw [norm_smul, Real.norm_of_nonneg hRpos.le] at this
  rw [div_le_iff₀ hRpos]; linarith

/-- The lattice `a L = {a x | x ∈ L}`. -/
def smulSub {n : ℕ} (a : ℝ) (L : Submodule ℤ (En n)) : Submodule ℤ (En n) :=
  Submodule.map ((a • (LinearMap.id : En n →ₗ[ℝ] En n)).restrictScalars ℤ) L

lemma mem_smulSub {n : ℕ} {a : ℝ} (ha : a ≠ 0) {L : Submodule ℤ (En n)} {z : En n} :
    z ∈ smulSub a L ↔ a⁻¹ • z ∈ L := by
  unfold smulSub
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [smul_smul, ha] using hx
  · intro h
    exact ⟨a⁻¹ • z, h, by simp [smul_smul, ha]⟩

lemma isLat_smulSub {n : ℕ} {a : ℝ} (ha : a ≠ 0) {L : Submodule ℤ (En n)} (hL : IsLat L) :
    IsLat (smulSub a L) := by
  obtain ⟨r, b, hb, rfl⟩ := hL
  refine ⟨r, fun i => a • b i, ?_, ?_⟩
  · exact hb.map' (a • (LinearMap.id : En n →ₗ[ℝ] En n)) (by
      rw [LinearMap.ker_eq_bot']
      intro v hv
      simpa [ha] using hv)
  · unfold smulSub MlweJ.lat
    rw [Submodule.map_span]
    congr 1
    ext x
    simp [Set.range]

lemma span_smulSub {n : ℕ} {a : ℝ} (ha : a ≠ 0) (L : Submodule ℤ (En n)) :
    Submodule.span ℝ (smulSub a L : Set (En n)) = Submodule.span ℝ (L : Set (En n)) := by
  apply le_antisymm
  · apply Submodule.span_le.2
    intro z hz
    have : a⁻¹ • z ∈ L := (mem_smulSub ha).1 hz
    have h2 : a • (a⁻¹ • z) ∈ Submodule.span ℝ (L : Set (En n)) :=
      Submodule.smul_mem _ _ (Submodule.subset_span this)
    simpa [smul_smul, ha] using h2
  · apply Submodule.span_le.2
    intro x hx
    have : a • x ∈ smulSub a L := (mem_smulSub ha).2 (by simpa [smul_smul, ha] using hx)
    have h2 := Submodule.subset_span (R := ℝ) this
    have h3 : a⁻¹ • (a • x) ∈ Submodule.span ℝ (smulSub a L : Set (En n)) :=
      Submodule.smul_mem _ _ h2
    simpa [smul_smul, ha] using h3

/-- The dual of `a L` consists of the `y` with `a y ∈ L*`. -/
lemma mem_dualSub_smulSub {n : ℕ} {a : ℝ} (ha : a ≠ 0) {L : Submodule ℤ (En n)} {y : En n} :
    y ∈ dualSub (smulSub a L) ↔ a • y ∈ dualSub L := by
  rw [mem_dualSub, mem_dualSub, span_smulSub ha]
  have hspan : y ∈ Submodule.span ℝ (L : Set (En n)) ↔
      a • y ∈ Submodule.span ℝ (L : Set (En n)) := by
    constructor
    · exact fun h => Submodule.smul_mem _ _ h
    · intro h
      simpa [smul_smul, ha] using Submodule.smul_mem _ a⁻¹ h
  refine and_congr hspan ?_
  constructor
  · intro h x hx
    obtain ⟨z, hz⟩ := h (a • x) ((mem_smulSub ha).2 (by simpa [smul_smul, ha] using hx))
    exact ⟨z, by rw [inner_smul_left, inner_smul_right] at *; simpa [inner_smul_left, inner_smul_right] using hz⟩
  · intro h x hx
    obtain ⟨z, hz⟩ := h (a⁻¹ • x) ((mem_smulSub ha).1 hx)
    exact ⟨z, by
      have := hz
      simp only [inner_smul_left, inner_smul_right, conj_trivial] at this
      simpa [inner_smul_left, inner_smul_right, ha] using this⟩

/-- Reindexing equivalence `L ≃ a L`. -/
noncomputable def smulEquiv {n : ℕ} {a : ℝ} (ha : a ≠ 0) (L : Submodule ℤ (En n)) : L ≃ smulSub a L where
  toFun x := ⟨a • (x : En n), (mem_smulSub ha).2 (by simp [smul_smul, ha])⟩
  invFun y := ⟨a⁻¹ • (y : En n), (mem_smulSub ha).1 y.2⟩
  left_inv x := by ext1; simp [smul_smul, ha]
  right_inv y := by ext1; simp [smul_smul, ha]

lemma gw_smul {n : ℕ} {a : ℝ} (ha : 0 < a) (σ : ℝ) (x : En n) :
    gw (a * σ) (a • x) = gw σ x := by
  unfold gw
  congr 2
  rw [norm_smul, Real.norm_of_nonneg ha.le]
  by_cases hσ : σ = 0
  · simp [hσ]
  · field_simp

/-- Transport of the unnormalised Gaussian measure under scaling, on measurable sets. -/
lemma dgRaw_smul {n : ℕ} {a : ℝ} (ha : 0 < a) (L : Submodule ℤ (En n)) (σ : ℝ)
    {A B : Set (En n)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : ∀ x, a • x ∈ B ↔ x ∈ A) :
    dgRaw (smulSub a L) (a * σ) 0 B = dgRaw L σ 0 A := by
  unfold dgRaw
  rw [Measure.sum_apply _ hB, Measure.sum_apply _ hA]
  simp only [Measure.smul_apply, smul_eq_mul, add_zero]
  rw [← (smulEquiv ha.ne' L).tsum_eq]
  refine tsum_congr fun x => ?_
  simp only [smulEquiv, Equiv.coe_fn_mk]
  rw [gw_smul ha, Measure.dirac_apply' _ hB, Measure.dirac_apply' _ hA]
  have : (a • (x : En n)) ∈ B ↔ (x : En n) ∈ A := hAB _
  by_cases hx : (x : En n) ∈ A
  · simp [Set.indicator, hx, this.2 hx]
  · simp [Set.indicator, hx, mt this.1 hx]

/-- Transport of the normalised discrete Gaussian under scaling, on measurable sets. -/
lemma dgM_smul {n : ℕ} {a : ℝ} (ha : 0 < a) (L : Submodule ℤ (En n)) (σ : ℝ)
    {A B : Set (En n)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : ∀ x, a • x ∈ B ↔ x ∈ A) :
    dgM (smulSub a L) (a * σ) 0 B = dgM L σ 0 A := by
  unfold dgM
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [dgRaw_smul ha L σ hA hB hAB,
    dgRaw_smul ha L σ MeasurableSet.univ MeasurableSet.univ (fun x => by simp)]

end U11M7
