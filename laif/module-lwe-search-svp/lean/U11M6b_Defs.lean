import U11M6a_Exp

/-!
# Sample space integrals, norm inequalities, and sigma-finiteness

Definitions of the normalization integral `Fden` and unnormalized acceptance integral `Fnum` for
the Gaussian weight `wt Ei a` on `νm b N m`, norm comparisons between `VS n × RN N` and `ES n N`,
and sigma-finiteness of the lattice counting measure `νY b`, the single-sample measure `ν1 b N`,
and the `m`-sample product measure `νm b N m`.
-/

noncomputable section

open Real MeasureTheory Set
open scoped RealInnerProductSpace ENNReal

namespace U11M6

open U11G U11H3

/-- Normalization integral of the Gaussian weight `wt Ei a`. -/
def Fden {n N : ℕ} (b : Fin n → VS n) (Ei : ES n N →L[ℝ] ES n N) (m : ℕ) (a : ℝ) : ℝ :=
  ∫ y, wt Ei a y ∂(νm b N m)

/-- Unnormalized acceptance integral of `Φ0` against the Gaussian weight `wt Ei a`. -/
def Fnum {n N m : ℕ} (b : Fin n → VS n) (Ei : ES n N →L[ℝ] ES n N)
    (Φ0 : (Fin m → VS n × RN N) → ℝ) (a : ℝ) : ℝ :=
  ∫ y, Φ0 y * wt Ei a y ∂(νm b N m)

theorem toES_apply {n N : ℕ} (g : VS n × RN N) : toES n N g = WithLp.toLp 2 g := rfl

theorem norm_toES_sq {n N : ℕ} (g : VS n × RN N) :
    ‖toES n N g‖ ^ 2 = ‖g.1‖ ^ 2 + ‖g.2‖ ^ 2 := by
  rw [toES_apply, WithLp.prod_norm_sq_eq_of_L2]
  rfl

theorem prod_norm_sq_le {n N : ℕ} (g : VS n × RN N) :
    ‖g‖ ^ 2 ≤ ‖g.1‖ ^ 2 + ‖g.2‖ ^ 2 := by
  rw [Prod.norm_def]
  rcases le_total ‖g.1‖ ‖g.2‖ with h | h
  · rw [max_eq_right h]
    linarith [sq_nonneg ‖g.1‖]
  · rw [max_eq_left h]
    linarith [sq_nonneg ‖g.2‖]

theorem sum_sq_le_two_prod_norm_sq {n N : ℕ} (g : VS n × RN N) :
    ‖g.1‖ ^ 2 + ‖g.2‖ ^ 2 ≤ 2 * ‖g‖ ^ 2 := by
  have h1 : ‖g.1‖ ^ 2 ≤ ‖g‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le g) 2
  have h2 : ‖g.2‖ ^ 2 ≤ ‖g‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le g) 2
  linarith

theorem inner_sub_proj_proj {n N : ℕ} {Ei : ES n N →L[ℝ] ES n N}
    (hsa : IsSelfAdjoint Ei) (hidem : Ei ∘L Ei = Ei) (y : ES n N) :
    ⟪y - Ei y, Ei y⟫ = 0 :=
  inner_sub_Ei_Ei hsa hidem y

/-- Linear independence of the basis implies injectivity of `latPt b`. -/
theorem latPt_injective {n : ℕ} {b : Fin n → VS n} (hb : LinearIndependent ℝ b) :
    Function.Injective (latPt b) := by
  intro z₁ z₂ h
  have h0 : ∑ i, ((z₁ i : ℝ) - (z₂ i : ℝ)) • b i = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 h
  ext i
  have hi : (z₁ i : ℝ) - (z₂ i : ℝ) = 0 :=
    linearIndependent_iff'.1 hb Finset.univ (fun j => (z₁ j : ℝ) - (z₂ j : ℝ)) h0 i (Finset.mem_univ i)
  exact Int.cast_injective (sub_eq_zero.1 hi)

/-- For a linearly independent basis `b`, the lattice counting measure `νY b` is sigma-finite. -/
theorem sigmaFinite_νY {n : ℕ} {b : Fin n → VS n} (hb : LinearIndependent ℝ b) :
    SigmaFinite (νY b) := by
  have hinj := latPt_injective hb
  obtain ⟨e, he⟩ := exists_surjective_nat (Fin n → ℤ)
  let S : ℕ → Set (VS n) := fun k =>
    match k with
    | 0 => (Set.range (latPt b))ᶜ
    | k + 1 => {latPt b (e k)}
  have hrange_eq : Set.range (latPt b) = ⋃ z : Fin n → ℤ, {latPt b z} := by
    ext x
    simp [eq_comm]
  have hrange_meas : MeasurableSet (Set.range (latPt b)) := by
    rw [hrange_eq]
    exact MeasurableSet.iUnion fun z => measurableSet_singleton (latPt b z)
  refine ⟨⟨{
    set := S
    set_mem := fun _ => trivial
    finite := fun k => by
      cases k with
      | zero =>
        change νY b (Set.range (latPt b))ᶜ < ⊤
        rw [νY, Measure.sum_apply _ hrange_meas.compl]
        have hterm : ∀ z : Fin n → ℤ, Measure.dirac (latPt b z) (Set.range (latPt b))ᶜ = 0 := by
          intro z
          rw [Measure.dirac_apply' _ hrange_meas.compl]
          exact Set.indicator_of_notMem (by simp) _
        simp [hterm]
      | succ k =>
        change νY b {latPt b (e k)} < ⊤
        rw [νY, Measure.sum_apply _ (measurableSet_singleton _)]
        have hterm : ∀ z : Fin n → ℤ,
            Measure.dirac (latPt b z) {latPt b (e k)} = if z = e k then (1 : ℝ≥0∞) else 0 := by
          intro z
          rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
          by_cases hz : z = e k
          · subst hz; simp
          · have hne : latPt b z ≠ latPt b (e k) := fun h => hz (hinj h)
            simp [hz, hne]
        simp [hterm]
    spanning := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hx : x ∈ Set.range (latPt b)
      · obtain ⟨z, rfl⟩ := hx
        obtain ⟨k, rfl⟩ := he z
        exact ⟨k + 1, rfl⟩
      · exact ⟨0, hx⟩
  }⟩⟩

/-- For a linearly independent basis `b`, the single-sample measure `ν1 b N` is sigma-finite. -/
theorem sigmaFinite_ν1 {n N : ℕ} {b : Fin n → VS n} (hb : LinearIndependent ℝ b) :
    SigmaFinite (ν1 b N) := by
  have : SigmaFinite (νY b) := sigmaFinite_νY hb
  unfold ν1
  infer_instance

/-- For a linearly independent basis `b`, the `m`-sample product measure `νm b N m` is
sigma-finite. -/
theorem sigmaFinite_νm {n N m : ℕ} {b : Fin n → VS n} (hb : LinearIndependent ℝ b) :
    SigmaFinite (νm b N m) := by
  have : SigmaFinite (ν1 b N) := sigmaFinite_ν1 hb
  unfold νm
  infer_instance

end U11M6

end
