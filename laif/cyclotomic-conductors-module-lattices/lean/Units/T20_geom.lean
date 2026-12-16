import Mathlib
import Targets.Common
import Targets.Common2

/-!
# Euclidean realisation of the weighted form on `K^k`

The form `hipW c 1` on `K^k` is the real inner product of the images under the canonical embedding
(scaled by `1/√n`) in a complex Euclidean space.
-/

open scoped NumberField ComplexConjugate

namespace Targets

/-- Canonical embedding of `K^k` into a complex Euclidean space, scaled so that the real inner
product reproduces `hipW c 1`. -/
noncomputable def psi (c : ℕ) [NeZero c] {k : ℕ} (x : Fin k → Kc c) :
    EuclideanSpace ℂ (Fin k × (Kc c →+* ℂ)) :=
  WithLp.toLp 2 (fun p => (((1 / Real.sqrt (c.totient : ℝ) : ℝ)) : ℂ) * p.2 (x p.1))

theorem psi_sub (c : ℕ) [NeZero c] {k : ℕ} (x y : Fin k → Kc c) :
    psi c (fun i => x i - y i) = psi c x - psi c y := by
  ext p
  simp [psi, mul_sub]

theorem hipW_eq_inner (c : ℕ) [NeZero c] {k : ℕ} (x y : Fin k → Kc c) :
    hipW c (fun _ => 1) x y = inner ℝ (psi c y) (psi c x) := by
  have hn : (0 : ℝ) < c.totient := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne c))
  simp only [hipW, hip, psi, PiLp.inner_apply, one_pow, one_mul, Complex.inner]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.re_sum, mul_comm]
  have h : ∀ σ : Kc c →+* ℂ, (((1 / Real.sqrt (c.totient : ℝ) : ℝ) : ℂ)) * σ (x i) *
      (starRingEnd ℂ) ((((1 / Real.sqrt (c.totient : ℝ) : ℝ) : ℂ)) * σ (y i)) =
      (((1 / (c.totient : ℝ) : ℝ) : ℂ)) * (σ (x i) * (starRingEnd ℂ) (σ (y i))) := by
    intro σ
    have : (((1 / Real.sqrt (c.totient : ℝ) : ℝ) : ℂ)) * (((1 / Real.sqrt (c.totient : ℝ) : ℝ) : ℂ)) =
        (((1 / (c.totient : ℝ) : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_mul]; congr 1
      have := Real.mul_self_sqrt hn.le
      field_simp
      linarith
    simp only [map_mul, Complex.conj_ofReal]
    rw [← this]; ring
  simp only [h, ← Finset.mul_sum, Complex.re_ofReal_mul]
  ring


theorem inner_sub_sub_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b c : E) :
    inner ℝ (a - c) (b - c) = (‖a - c‖ ^ 2 + ‖b - c‖ ^ 2 - ‖a - b‖ ^ 2) / 2 := by
  have : a - b = (a - c) - (b - c) := by abel
  rw [this, norm_sub_sq_real (a - c) (b - c)]; ring

/-- A quadratic expansion for combinations of vectors with the same Gram matrix. -/
theorem norm_sq_sum_eq {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {ι : Type*} [Fintype ι] (A : ι → V) (B : ι → W)
    (h : ∀ i j, inner ℝ (A i) (A j) = inner ℝ (B i) (B j)) (a : ι → ℝ) :
    ‖∑ i, a i • A i‖ ^ 2 = ‖∑ i, a i • B i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, h]

/-- If the points `p x` (`x ∈ S`) lie within `ϱ` of `t` and `g` preserves their mutual distances
into `R^D`, then the images lie within `ϱ` of a common point of `R^D`. -/
theorem exists_center {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {D : ℕ}
    {α : Type*} (S : Finset α) (p : α → V) (g : α → EuclideanSpace ℝ (Fin D)) (t : V) (ϱ : ℝ)
    (hdist : ∀ x ∈ S, ∀ y ∈ S, dist (g x) (g y) = dist (p x) (p y))
    (hb : ∀ x ∈ S, dist (p x) t ≤ ϱ) :
    ∃ t' : EuclideanSpace ℝ (Fin D), ∀ x ∈ S, dist (g x) t' ≤ ϱ := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · exact ⟨0, by simp⟩
  let A : S → V := fun y => p y - p x0
  let B : S → EuclideanSpace ℝ (Fin D) := fun y => g y - g x0
  have hgram : ∀ i j, inner ℝ (A i) (A j) = inner ℝ (B i) (B j) := by
    intro i j
    have hi := i.2; have hj := j.2
    simp only [A, B]
    rw [inner_sub_sub_eq, inner_sub_sub_eq, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm,
      ← dist_eq_norm, hdist _ i.2 _ hx0, hdist _ j.2 _ hx0, hdist _ i.2 _ j.2]
  set U : Submodule ℝ V := Submodule.span ℝ (Set.range A) with hU
  haveI : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (Set.finite_range A)
  haveI : U.HasOrthogonalProjection := inferInstance
  set y : V := t - p x0 with hy
  set π : V := U.starProjection y with hπ
  have hπU : π ∈ U := U.starProjection_apply_mem y
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hπU
  refine ⟨g x0 + ∑ i, a i • B i, fun q hq => ?_⟩
  let cq : S → ℝ := fun i => (if i = ⟨q, hq⟩ then 1 else 0) - a i
  have hAq : A ⟨q, hq⟩ - π = ∑ i, cq i • A i := by
    simp only [cq, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, ha]
  have hBq : g q - (g x0 + ∑ i, a i • B i) = ∑ i, cq i • B i := by
    simp only [cq, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, B]
    abel
  have hn : ‖g q - (g x0 + ∑ i, a i • B i)‖ ^ 2 = ‖A ⟨q, hq⟩ - π‖ ^ 2 := by
    rw [hBq, hAq, norm_sq_sum_eq A B hgram cq]
  have hperp : inner ℝ (A ⟨q, hq⟩ - π) (π - y) = 0 := by
    have hAU : A ⟨q, hq⟩ - π ∈ U := U.sub_mem (Submodule.subset_span ⟨_, rfl⟩) hπU
    have h1 : inner ℝ (y - π) (A ⟨q, hq⟩ - π) = 0 := U.starProjection_inner_eq_zero y _ hAU
    rw [real_inner_comm, ← neg_sub y π, inner_neg_left, h1, neg_zero]
  have hle : ‖A ⟨q, hq⟩ - π‖ ≤ ‖A ⟨q, hq⟩ - y‖ := by
    have : A ⟨q, hq⟩ - y = (A ⟨q, hq⟩ - π) + (π - y) := by abel
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [this, norm_add_sq_real, hperp]
    nlinarith [sq_nonneg ‖π - y‖]
  have hAy : A ⟨q, hq⟩ - y = p q - t := by simp only [A, hy]; abel
  rw [dist_eq_norm]
  have h2 : ‖g q - (g x0 + ∑ i, a i • B i)‖ ≤ ϱ := by
    have : ‖g q - (g x0 + ∑ i, a i • B i)‖ = ‖A ⟨q, hq⟩ - π‖ := by
      have := hn
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
    rw [this]
    refine hle.trans ?_
    rw [hAy, ← dist_eq_norm]; exact hb q hq
  exact h2

end Targets
