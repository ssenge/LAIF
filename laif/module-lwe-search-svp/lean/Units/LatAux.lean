import Mathlib
import MlweJ
import Units.GaussTail

/-!
# Auxiliary facts on full-rank lattices in Euclidean space

Minimum distance of a full-rank lattice, monotonicity of the smoothing parameter under
sublattices, and finiteness of the smoothing parameter.
-/
open MlweJ Filter Topology

noncomputable section
namespace MlweUnits

/-- A basis of `E n` from `n` independent vectors. -/
def bas {n : ℕ} (b : Fin n → E n) (hb : LinearIndependent ℝ b) : Module.Basis (Fin n) ℝ (E n) :=
  Module.Basis.mk hb (by rw [hb.span_eq_top_of_card_eq_finrank' (by simp)])

lemma bas_coe {n : ℕ} (b : Fin n → E n) (hb : LinearIndependent ℝ b) : ⇑(bas b hb) = b := by
  simp [bas]

lemma lat_eq_span {n : ℕ} (b : Fin n → E n) (hb : LinearIndependent ℝ b) :
    lat b = Submodule.span ℤ (Set.range (bas b hb)) := by
  rw [bas_coe]; rfl

/-- Nonzero vectors of a full-rank lattice have norm bounded below. -/
lemma lat_min {n : ℕ} (b : Fin n → E n) (hb : LinearIndependent ℝ b) :
    ∃ l : ℝ, 0 < l ∧ ∀ x ∈ lat b, x ≠ 0 → l ≤ ‖x‖ := by
  have hd : DiscreteTopology (Submodule.span ℤ (Set.range (bas b hb))) := inferInstance
  have h1 : IsOpen ({0} : Set (Submodule.span ℤ (Set.range (bas b hb)))) :=
    isOpen_discrete _
  obtain ⟨l, hl, h⟩ := Metric.isOpen_singleton_iff.1 h1
  refine ⟨l, hl, fun x hx hx0 => ?_⟩
  rw [lat_eq_span b hb] at hx
  by_contra hlt
  push_neg at hlt
  have := h ⟨x, hx⟩ (by simpa [dist_eq_norm] using hlt)
  exact hx0 (by simpa using congrArg Subtype.val this)

/-- The integer lattice `ℤ^n` in `E n`. -/
abbrev L0 (n : ℕ) : Submodule ℤ (E n) :=
  Submodule.span ℤ (Set.range (⇑((EuclideanSpace.basisFun (Fin n) ℝ).toBasis)))

lemma mem_L0 {n : ℕ} (x : E n) (h : ∀ i, ∃ z : ℤ, x i = z) : x ∈ L0 n := by
  choose z hz using h
  have : x = ∑ i, z i • (EuclideanSpace.basisFun (Fin n) ℝ).toBasis i := by
    ext j; simp [hz, Finset.sum_apply, EuclideanSpace.basisFun_apply, Pi.single_apply]
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

lemma dual_eq_zero {n : ℕ} (b : Fin n → E n) (hb : LinearIndependent ℝ b) (v : E n)
    (h : ∀ i, inner ℝ v (b i) = 0) : v = 0 := by
  have h0 : (innerSL ℝ v).toLinearMap = 0 := (bas b hb).ext fun i => by
    simp [bas_coe, h i]
  have := LinearMap.congr_fun h0 v
  simpa using this

/-- The dual Gaussian mass of a full-rank lattice is arbitrarily small at large scales. -/
lemma dualG_small {n : ℕ} (b : Fin n → E n) (hb : LinearIndependent ℝ b) (ε : ℝ) (hε : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ dualG (lat b) s ≤ ENNReal.ofReal ε := by
  obtain ⟨hsum1, htend⟩ := gw_tendsto (L0 n)
  obtain ⟨a, ha1, haε⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (htend.eventually (gt_mem_nhds hε))).exists
  have ha0 : 0 < a := by linarith
  set M : ℝ := ∑ i, ‖b i‖ ^ 2 + 1 with hM
  have hMpos : 0 < M := by
    have : 0 ≤ ∑ i, ‖b i‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
    linarith
  refine ⟨Real.sqrt (a * M / Real.pi), by positivity, ?_⟩
  have hs2 : Real.pi * Real.sqrt (a * M / Real.pi) ^ 2 = a * M := by
    rw [Real.sq_sqrt (by positivity)]; field_simp
  -- the map to the integer lattice
  have hmem : ∀ y : {y : E n // y ∈ dualSet (lat b) ∧ y ≠ 0},
      (WithLp.toLp 2 (fun i => inner ℝ y.1 (b i)) : E n) ∈ L0 n := by
    intro y
    apply mem_L0
    intro i
    obtain ⟨z, hz⟩ := y.2.1 (b i) (Submodule.subset_span ⟨i, rfl⟩)
    exact ⟨z, by simpa [real_inner_comm] using hz⟩
  let F : {y : E n // y ∈ dualSet (lat b) ∧ y ≠ 0} → L0 n := fun y => ⟨_, hmem y⟩
  have hFinj : Function.Injective F := by
    intro y y' h
    have h' : ∀ i, inner ℝ (y.1 - y'.1) (b i) = 0 := by
      intro i
      have := congrFun (congrArg (fun x : L0 n => (x : E n).ofLp) h) i
      simp only [F] at this
      rw [inner_sub_left]; simp at this; linarith
    exact Subtype.ext (sub_eq_zero.1 (dual_eq_zero b hb _ h'))
  have hF0 : ∀ y, F y ≠ 0 := by
    intro y h0
    apply y.2.2
    apply dual_eq_zero b hb
    intro i
    have := congrFun (congrArg (fun x : L0 n => (x : E n).ofLp) h0) i
    simpa [F] using this
  have hnorm : ∀ y, ‖((F y : L0 n) : E n)‖ ^ 2 ≤ M * ‖y.1‖ ^ 2 := by
    intro y
    simp only [F]
    rw [EuclideanSpace.norm_sq_eq]
    have : ∀ i, ‖inner ℝ y.1 (b i)‖ ^ 2 ≤ ‖y.1‖ ^ 2 * ‖b i‖ ^ 2 := by
      intro i
      have := norm_inner_le_norm (𝕜 := ℝ) y.1 (b i)
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) this 2
    calc _ ≤ ∑ i, ‖y.1‖ ^ 2 * ‖b i‖ ^ 2 := Finset.sum_le_sum fun i _ => this i
      _ = ‖y.1‖ ^ 2 * ∑ i, ‖b i‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ M * ‖y.1‖ ^ 2 := by
        have : 0 ≤ ‖y.1‖ ^ 2 := by positivity
        rw [hM]; nlinarith
  have hgs : Summable (gw (L0 n) a) :=
    Summable.of_nonneg_of_le (gw_nonneg _ a) (fun x => by
      unfold gw; split_ifs
      · exact le_rfl
      · exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg ‖(x : E n)‖])) hsum1
  unfold dualG
  calc ∑' y : {y : E n // y ∈ dualSet (lat b) ∧ y ≠ 0},
        ENNReal.ofReal (Real.exp (-Real.pi * Real.sqrt (a * M / Real.pi) ^ 2 * ‖y.1‖ ^ 2))
      ≤ ∑' y : {y : E n // y ∈ dualSet (lat b) ∧ y ≠ 0}, ENNReal.ofReal (gw (L0 n) a (F y)) := by
        refine ENNReal.tsum_le_tsum fun y => ENNReal.ofReal_le_ofReal ?_
        unfold gw
        rw [if_neg (hF0 y)]
        apply Real.exp_le_exp.2
        have h1 : -Real.pi * Real.sqrt (a * M / Real.pi) ^ 2 * ‖y.1‖ ^ 2 = -(a * (M * ‖y.1‖ ^ 2)) := by
          rw [neg_mul, hs2]; ring
        rw [h1]
        have := hnorm y
        nlinarith
    _ ≤ ∑' x : L0 n, ENNReal.ofReal (gw (L0 n) a x) :=
        ENNReal.tsum_comp_le_tsum_of_injective hFinj (fun x => ENNReal.ofReal (gw (L0 n) a x))
    _ = ENNReal.ofReal (∑' x : L0 n, gw (L0 n) a x) :=
        (ENNReal.ofReal_tsum_of_nonneg (gw_nonneg _ a) hgs).symm
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal haε.le

end MlweUnits
end
