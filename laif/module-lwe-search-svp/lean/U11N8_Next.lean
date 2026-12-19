import Mathlib
import U11N8_Iface
import MlweC

/-!
# The sampler after a decoder, and its accuracy
-/

open MeasureTheory

namespace U11N8

open U11M3 in
/-- The sampler after a decoder: the output law of `qs` at widths `q σ`, scaled by `q⁻¹`. -/
noncomputable def next {P : MlweC.Par} [NeZero P.N] {X : ModLat P}
    {m : ℕ} {Gd : AddSubgroup (U11M2.Eu m)}
    (qs : ∀ (_ : U11M2.Decoder Gd) (_ : ℝ) (N : ℕ), (Fin N → ℝ) → Measure (Fin N → En P.n))
    (D : U11M2.Decoder Gd) (s : ℝ) : Sampler X :=
  ⟨fun N σ => (qs D s N (fun j => (P.q : ℝ) * σ j)).map (fun v : Fin N → En P.n => (P.q : ℝ)⁻¹ • v)⟩

open U11M3 in
lemma gw_scale {P : MlweC.Par} (hq : 0 < P.q) {σ : ℝ} (x : En P.n) :
    gw ((P.q : ℝ) * σ) x = gw σ ((P.q : ℝ)⁻¹ • x) := by
  unfold gw
  congr 2
  have hq' : (0 : ℝ) < P.q := by exact_mod_cast hq
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hq'.le), mul_pow, mul_pow]
  field_simp

open U11M3 in
lemma dgRaw_map {P : MlweC.Par} [NeZero P.N] (X : ModLat P) (hq : 0 < P.q) (σ : ℝ) :
    (dgRaw X.L ((P.q : ℝ) * σ) 0).map (fun v : En P.n => (P.q : ℝ)⁻¹ • v) = dgRaw X.Y σ 0 := by
  have hq' : (0 : ℝ) < P.q := by exact_mod_cast hq
  have hmeas : Measurable (fun v : En P.n => (P.q : ℝ)⁻¹ • v) := measurable_const_smul _
  let e : X.L ≃ X.Y := Equiv.ofBijective
    (fun x => ⟨(P.q : ℝ)⁻¹ • (x : En P.n), Submodule.mem_map.2 ⟨x, x.2, by simp⟩⟩)
    ⟨fun x y h => by
      have := congrArg Subtype.val h
      simp only [smul_right_inj (inv_ne_zero hq'.ne')] at this
      exact Subtype.ext this,
     fun y => by
      obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.1 y.2
      exact ⟨⟨x, hx⟩, Subtype.ext (by simpa using hxy)⟩⟩
  ext A hA
  rw [Measure.map_apply hmeas hA]
  simp only [dgRaw, Measure.sum_apply _ (hmeas hA), Measure.sum_apply _ hA, Measure.smul_apply,
    smul_eq_mul, add_zero, Measure.dirac_apply' _ (hmeas hA), Measure.dirac_apply' _ hA]
  rw [← e.tsum_eq]
  refine tsum_congr (fun x => ?_)
  rw [gw_scale hq]
  have : (e x : En P.n) = (P.q : ℝ)⁻¹ • (x : En P.n) := rfl
  rw [this]
  rfl

open U11M3 in
/-- Scaling the Gaussian on `X.L` of width `q σ` by `q⁻¹` gives the Gaussian on `Y` of width `σ`. -/
theorem map_dgM_inv {P : MlweC.Par} [NeZero P.N] (X : ModLat P) (hq : 0 < P.q) {σ : ℝ} (hσ : 0 < σ) :
    (dgM X.L ((P.q : ℝ) * σ) 0).map (fun v : En P.n => (P.q : ℝ)⁻¹ • v) = dgM X.Y σ 0 := by
  have hmeas : Measurable (fun v : En P.n => (P.q : ℝ)⁻¹ • v) := measurable_const_smul _
  have hq' : (0 : ℝ) < P.q := by exact_mod_cast hq
  have hraw := dgRaw_map X hq σ
  have hu : dgRaw X.L ((P.q : ℝ) * σ) 0 Set.univ = dgRaw X.Y σ 0 Set.univ := by
    rw [← hraw, Measure.map_apply hmeas MeasurableSet.univ]; rfl
  unfold dgM
  rw [Measure.map_smul, hraw, hu]
  exact hmeas.aemeasurable

/-- The numerical budget of a round. -/
theorem sd_budget {f0 N n : ℝ} (hf : f0 ≤ 1 / (3072 * N)) (hN1 : 1 ≤ N)
    (hn : N * 2 ^ (-n) ≤ 1 / 32) :
    3 * f0 * Real.sqrt N + N * 2 ^ (-n) ≤ 1 / 16 := by
  have hs1 : 1 ≤ Real.sqrt N := by rw [Real.one_le_sqrt]; exact hN1
  have hs2 : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (by linarith)
  have hNp : 0 < N := by linarith
  have h1 : f0 * N ≤ 1 / 3072 := by
    calc f0 * N ≤ 1 / (3072 * N) * N := mul_le_mul_of_nonneg_right hf hNp.le
      _ = 1 / 3072 := by field_simp
  rcases le_or_gt 0 f0 with hf0 | hf0
  · have h2 : f0 * Real.sqrt N ≤ f0 * N := by
      apply mul_le_mul_of_nonneg_left _ hf0
      nlinarith
    nlinarith
  · nlinarith

open U11M3 in
/-- Accuracy of the sampler after a decoder with failure probability at most `f0`. -/
theorem accurate_next {P : MlweC.Par} [NeZero P.N] (X : ModLat P) (R : ℝ)
    {m : ℕ} {Gd : AddSubgroup (U11M2.Eu m)} (G : AddSubgroup (U11M2.Eu m))
    (qs : ∀ (_ : U11M2.Decoder Gd) (_ : ℝ) (N : ℕ), (Fin N → ℝ) → Measure (Fin N → En P.n))
    (hsd : I_sd_map) (h196 : I_Thm196b X R G qs)
    (D : U11M2.Decoder Gd) {s f0 lo hi : ℝ} {N : ℕ} (hs : 0 < s) (hq : 0 < P.q)
    (hf : D.f G s ≤ f0) (hf0 : f0 ≤ 1 / (3072 * (N : ℝ))) (hN : 1 ≤ N)
    (hn : (N : ℝ) * 2 ^ (-(P.n : ℝ)) ≤ 1 / 32) (hS : 0 < D.S G s)
    (hlo : 1 / s ≤ (P.q : ℝ) * lo)
    (hDisc : ∀ σ, lo ≤ σ → σ ≤ hi → Discr X R ((P.q : ℝ) * σ)) :
    Accurate X (next qs D s) lo hi N := by
  intro σ hσ
  have hq' : (0 : ℝ) < P.q := by exact_mod_cast hq
  have hlo0 : 0 < lo := by
    have : 0 < (P.q : ℝ) * lo := lt_of_lt_of_le (by positivity) hlo
    exact (pos_of_mul_pos_right this hq'.le)
  have hσpos : ∀ j, 0 < σ j := fun j => lt_of_lt_of_le hlo0 (hσ j).1
  have hr1 : ∀ j, 1 / s ≤ (P.q : ℝ) * σ j := fun j =>
    hlo.trans (mul_le_mul_of_nonneg_left (hσ j).1 hq'.le)
  have hrD : ∀ j, Discr X R ((P.q : ℝ) * σ j) := fun j => hDisc _ (hσ j).1 (hσ j).2
  obtain ⟨hprob, hbound⟩ := h196 D s N (fun j => (P.q : ℝ) * σ j) hs hS hr1 hrD
  have hν : ∀ j, IsProbabilityMeasure (dgM X.L ((P.q : ℝ) * σ j) 0) := fun j =>
    dgM_prob X.isLat_L (by have := hσpos j; positivity) 0
  have hmeas : Measurable (fun v : Fin N → En P.n => (P.q : ℝ)⁻¹ • v) := measurable_const_smul _
  have hmeas1 : Measurable (fun v : En P.n => (P.q : ℝ)⁻¹ • v) := measurable_const_smul _
  have hpi : (Measure.pi fun j => dgM X.Y (σ j) 0) =
      (Measure.pi fun j => dgM X.L ((P.q : ℝ) * σ j) 0).map
        (fun v : Fin N → En P.n => (P.q : ℝ)⁻¹ • v) := by
    have := Measure.pi_map_pi (μ := fun j => dgM X.L ((P.q : ℝ) * σ j) 0)
      (f := fun _ v => (P.q : ℝ)⁻¹ • v) (fun _ => hmeas1.aemeasurable)
    refine Eq.trans ?_ this.symm
    congr 1
    funext j
    exact (map_dgM_inv X hq (hσpos j)).symm
  haveI : IsProbabilityMeasure (Measure.pi fun j => dgM X.L ((P.q : ℝ) * σ j) 0) :=
    ⟨by simp [Measure.pi_univ]⟩
  haveI := hprob
  show sdM ((qs D s N (fun j => (P.q : ℝ) * σ j)).map _) _ ≤ _
  rw [hpi]
  refine (hsd _ hmeas _ _).trans ?_
  refine hbound.trans ?_
  have hfs : 3 * D.f G s * Real.sqrt N + N * 2 ^ (-(P.n : ℝ)) ≤
      3 * f0 * Real.sqrt N + N * 2 ^ (-(P.n : ℝ)) := by
    have := Real.sqrt_nonneg (N : ℝ)
    nlinarith
  exact hfs.trans (sd_budget hf0 (by exact_mod_cast hN) hn)

end U11N8
