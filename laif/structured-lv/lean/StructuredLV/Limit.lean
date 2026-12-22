import StructuredLV.Basic

/-!
# Uniqueness for the complementarity problem and rigidity of the scaling limit
-/

namespace StructuredLV

open Filter Topology MeasureTheory

variable {n : Type*} [Fintype n]

/-- Two solutions of the complementarity problem of a Volterra-Lyapunov stable matrix agree. -/
theorem lcp_unique {A : Matrix n n ℝ} {θ γ x x' : n → ℝ} (hA : IsVL A θ) (hx : IsLCP A γ x) (hx' : IsLCP A γ x') :
    x = x' := by
  by_contra hne
  have h := hA.neg (x - x') (sub_ne_zero.2 hne)
  refine absurd h (not_lt.2 (Finset.sum_nonneg fun i _ => ?_))
  rw [mul_assoc, Matrix.mulVec_sub]
  refine mul_nonneg (hA.pos i).le ?_
  simp only [Pi.sub_apply]
  nlinarith [hx.compl i, hx'.compl i, mul_nonpos_of_nonneg_of_nonpos (hx.nonneg i) (hx'.rate i),
    mul_nonpos_of_nonneg_of_nonpos (hx'.nonneg i) (hx.rate i)]

/-- Rigidity of the scaling limit (L1). -/
theorem limit_rigid {A : Matrix n n ℝ} {θ γ x : n → ℝ} (hA : IsVL A θ) (hx : IsLCP A γ x) {m : ℝ → n → ℝ} {B : NNReal}
    (hlip : LipschitzWith B m) (hmono : ∀ i, Monotone fun u => m u i) (h0 : m 0 = 0)
    (hy : ∀ u, 0 ≤ u → ∀ i, u * γ i + (A.mulVec (m u)) i ≤ 0)
    (hconst : ∀ i a b, 0 < a → a ≤ b → (∀ u ∈ Set.Icc a b, u * γ i + (A.mulVec (m u)) i < 0) → m a i = m b i) :
    ∀ u, 0 ≤ u → m u = u • x := by
  intro T hT
  have hli : ∀ i, LipschitzWith B fun u => m u i := fun i => by
    have := (LipschitzWith.eval (α := fun _ : n => ℝ) i).comp hlip
    rwa [one_mul] at this
  have hac : ∀ i, AbsolutelyContinuousOnInterval (fun u => m u i) 0 T := fun i =>
    ((hli i).lipschitzOnWith).absolutelyContinuousOnInterval
  set ν : ℝ → n → ℝ := fun u i => deriv (fun u => m u i) u with hν
  have hint : ∀ i, IntervalIntegrable (fun u => ν u i) volume 0 T := fun i => (hac i).intervalIntegrable_deriv
  have hFTC : ∀ i, ∫ u in (0:ℝ)..T, ν u i = m T i := fun i => by
    rw [(hac i).integral_deriv_eq_sub]; simp [h0]
  set D : ℝ → ℝ := fun u => -∑ i, θ i * x i * (γ i + ∑ j, A i j * ν u j) with hD
  have hDint : IntervalIntegrable D volume 0 T := by
    have : IntervalIntegrable (∑ i, fun u => θ i * x i * (γ i + ∑ j, A i j * ν u j)) volume 0 T := by
      refine IntervalIntegrable.sum _ fun i _ => ?_
      refine (intervalIntegrable_const.add ?_).const_mul _
      have : IntervalIntegrable (∑ j, fun u => A i j * ν u j) volume 0 T :=
        IntervalIntegrable.sum _ fun j _ => (hint j).const_mul _
      simpa only [Finset.sum_fn] using this
    simpa only [Finset.sum_fn, Pi.neg_def] using this.neg
  have hDI : ∫ u in (0:ℝ)..T, D u = -∑ i, θ i * x i * (T * γ i + (A.mulVec (m T)) i) := by
    have hi : ∀ i, IntervalIntegrable (fun u => ∑ j, A i j * ν u j) volume 0 T := fun i => by
      have : IntervalIntegrable (∑ j, fun u => A i j * ν u j) volume 0 T :=
        IntervalIntegrable.sum _ fun j _ => (hint j).const_mul _
      simpa only [Finset.sum_fn] using this
    simp only [hD]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_finsetSum
      (fun i _ => (intervalIntegrable_const.add (hi i)).const_mul _)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const (hi i),
      intervalIntegral.integral_finsetSum (fun j _ => (hint j).const_mul _)]
    simp [Matrix.mulVec, dotProduct, intervalIntegral.integral_const_mul, hFTC]
  have hdiff : ∀ᵐ u : ℝ, ∀ i, DifferentiableAt ℝ (fun u => m u i) u :=
    ae_all_iff.2 fun i => (hli i).ae_differentiableAt_real
  have key : ∀ u, 0 < u → (∀ i, DifferentiableAt ℝ (fun u => m u i) u) →
      D u ≤ 0 ∧ (D u = 0 → ν u = x) := by
    intro u hu hd
    have hyd : ∀ i, HasDerivAt (fun v => v * γ i + (A.mulVec (m v)) i) (γ i + ∑ j, A i j * ν u j) u := by
      intro i
      have h1 := (hasDerivAt_id u).mul_const (γ i)
      have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => ((hd j).hasDerivAt).const_mul (A i j)
      simpa [Matrix.mulVec, dotProduct] using h1.fun_add h2
    have hcompl : ∀ i, ν u i * (γ i + ∑ j, A i j * ν u j) = 0 := by
      intro i
      rcases (hy u hu.le i).lt_or_eq with hlt | heq
      · have hev : ∀ᶠ v in 𝓝 u, v * γ i + (A.mulVec (m v)) i < 0 ∧ 0 < v :=
          ((hyd i).continuousAt.eventually_lt_const hlt).and (lt_mem_nhds hu)
        obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
        have hmem : ∀ v ∈ Set.Icc (u - ε/2) (u + ε/2), v * γ i + (A.mulVec (m v)) i < 0 ∧ 0 < v := by
          intro v hv
          refine hball ?_
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hv.1, hv.2]
        have ha : 0 < u - ε/2 := (hmem _ ⟨le_rfl, by linarith⟩).2
        have hc : ∀ v ∈ Set.Icc (u - ε/2) (u + ε/2), m v i = m (u - ε/2) i := by
          intro v hv
          exact (hconst i _ v ha hv.1 fun w hw => (hmem w ⟨hw.1, hw.2.trans hv.2⟩).1).symm
        have : (fun v => m v i) =ᶠ[𝓝 u] fun _ => m (u - ε/2) i := by
          filter_upwards [Icc_mem_nhds (by linarith : u - ε/2 < u) (by linarith : u < u + ε/2)] with v hv
          exact hc v hv
        have : ν u i = 0 := by simp only [hν]; rw [this.deriv_eq]; simp
        rw [this, zero_mul]
      · have hmax : IsLocalMax (fun v => v * γ i + (A.mulVec (m v)) i) u := by
          filter_upwards [lt_mem_nhds hu] with v hv
          rw [heq]; exact hy v hv.le i
        rw [hmax.hasDerivAt_eq_zero (hyd i), mul_zero]
    set z := ν u - x with hz
    have hsplit : ∀ i, γ i + ∑ j, A i j * ν u j = (γ i + (A.mulVec x) i) + (A.mulVec z) i := by
      intro i
      rw [hz, Matrix.mulVec_sub]; simp [Matrix.mulVec, dotProduct]
    have hDz : D u = ∑ i, θ i * z i * (A.mulVec z) i + ∑ i, θ i * (ν u i * (γ i + (A.mulVec x) i)) := by
      rw [← Finset.sum_add_distrib]; simp only [hD]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e1 := hcompl i
      have e2 := hx.compl i
      rw [hsplit i] at e1 ⊢
      have : z i = ν u i - x i := rfl
      rw [this]
      linear_combination (-(θ i)) * e1 + (-(θ i)) * e2
    have hsecond : ∑ i, θ i * (ν u i * (γ i + (A.mulVec x) i)) ≤ 0 :=
      Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hA.pos i).le
        (mul_nonpos_of_nonneg_of_nonpos (hmono i).deriv_nonneg (hx.rate i))
    by_cases h : z = 0
    · have : ∑ i, θ i * z i * (A.mulVec z) i = 0 := by simp [h]
      exact ⟨by linarith, fun _ => sub_eq_zero.1 h⟩
    · have := hA.neg z h
      exact ⟨by linarith, fun h' => by linarith⟩
  have hae : ∀ᵐ u ∂volume.restrict (Set.Ioc 0 T), D u ≤ 0 ∧ (D u = 0 → ν u = x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hdiff] with u hu hd
    exact key u hu.1 hd
  have hIle : ∫ u in Set.Ioc 0 T, -D u = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae (hae.mono fun u h => neg_nonneg.2 h.1))
    rw [integral_neg, ← intervalIntegral.integral_of_le hT, hDI, neg_neg]
    exact Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hA.pos i).le (hx.nonneg i)) (hy T hT i)
  have hD0 : (fun u => -D u) =ᵐ[volume.restrict (Set.Ioc 0 T)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (hae.mono fun u h => neg_nonneg.2 h.1) hDint.1.neg).1 hIle
  funext i
  rw [← hFTC i, intervalIntegral.integral_of_le hT]
  have : (fun u => ν u i) =ᵐ[volume.restrict (Set.Ioc 0 T)] fun _ => x i := by
    filter_upwards [hae, hD0] with u h1 h2
    rw [h1.2 (neg_eq_zero.1 h2)]
  rw [integral_congr_ae this]
  simp [hT]

end StructuredLV
