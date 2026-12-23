import LejepaDyn.Ident
import LejepaDyn.Batch
import SigregDim.Collapse

/-!
# Global minimizers and early phase of linear LeJEPA

* `cor3_ratio`: on an interval with `tr M ≤ ε` the relative growth of feature `n` exceeds that of feature `s`
  at least by the factor `exp (4 (σₙ (κ - cₙ - η) - σₛ (κ - cₛ)) t)`.
* `cor9_exists`: the loss has a global minimizer.
* `cor9_cheapest`: at a global minimizer every learned feature costs less than every feature not learned.
* `cor9_reduced`: for a rotation invariant direction law the learned variances of the `K` cheapest features
  minimize the reduced objective, the two minima agree, and the learned variances are ordered by the costs.
* `cor9_general`: the same for general `Σ` and `Δ` through `Y = W Σ^{1/2}`.
* `prop4_bound`: bounds on `R = G - h'(0) I / K` and the closeness of the flow to the linear flow.
* `uniLaw`, `rotInv_uniLaw`: the uniform law on the sphere, as the image of the standard normal law.
-/

open MeasureTheory Finset Set Real Filter Topology ProbabilityTheory

namespace LejepaDyn

variable {K d : ℕ}

/-! ## Rotation invariant direction laws -/

/-- A probability law on the unit sphere of `ℝ^K` that is invariant under every orthogonal matrix. -/
structure RotInv (K : ℕ) (ν : Measure (Fin K → ℝ)) : Prop where
  prob : IsProbabilityMeasure ν
  sphere : ∀ᵐ a ∂ν, nsq a = 1
  rot : ∀ Q : Fin K → Fin K → ℝ, (∀ i j, ∑ k, Q k i * Q k j = if i = j then 1 else 0) →
    ν.map (fun a k => ∑ l, Q k l * a l) = ν

/-- Orthonormal rows indexed by a set extend to an orthogonal matrix. -/
lemma exists_orth_ext (v : Fin K → Fin K → ℝ) (s : Set (Fin K))
    (hv : ∀ i ∈ s, ∀ j ∈ s, dot (v i) (v j) = if i = j then 1 else 0) :
    ∃ Q : Fin K → Fin K → ℝ, (∀ i ∈ s, Q i = v i) ∧ (∀ i j, dot (Q i) (Q j) = if i = j then 1 else 0) ∧
      (∀ i j, ∑ k, Q k i * Q k j = if i = j then 1 else 0) := by
  have inner_eq : ∀ x y : EuclideanSpace ℝ (Fin K), inner ℝ x y = dot x.ofLp y.ofLp := by
    intro x y
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dot]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hon : Orthonormal ℝ (s.domRestrict fun i => (WithLp.toLp 2 (v i) : EuclideanSpace ℝ (Fin K))) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.domRestrict_apply, inner_eq, Subtype.mk.injEq]
    exact hv i hi j hj
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hrow : ∀ i j, dot (b i).ofLp (b j).ofLp = if i = j then 1 else 0 := by
    intro i j
    rw [← inner_eq]; exact orthonormal_iff_ite.1 b.orthonormal i j
  refine ⟨fun i => (b i).ofLp, fun i hi => by simp [hb i hi], hrow, fun i j => ?_⟩
  set A : Matrix (Fin K) (Fin K) ℝ := Matrix.of fun i => (b i).ofLp
  have h1 : A * A.transpose = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hrow i j
  have h2 := Matrix.ext_iff.2 (mul_eq_one_comm.1 h1) i j
  rw [Matrix.mul_apply, Matrix.one_apply] at h2
  exact h2

lemma RotInv.integral_rot {ν : Measure (Fin K → ℝ)} (h : RotInv K ν) {Q : Fin K → Fin K → ℝ}
    (hQ : ∀ i j, ∑ k, Q k i * Q k j = if i = j then 1 else 0) {f : (Fin K → ℝ) → ℝ} (hf : Continuous f) :
    ∫ a, f (fun k => dot (Q k) a) ∂ν = ∫ a, f a ∂ν := by
  have hm : Measurable fun (a : Fin K → ℝ) k => ∑ l, Q k l * a l := by fun_prop
  conv_rhs => rw [← h.rot Q hQ]
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]
  rfl

/-- The law of two orthonormal projections does not depend on the pair. -/
lemma RotInv.pair {ν : Measure (Fin K → ℝ)} (h : RotInv K ν) {i₀ i₁ : Fin K} (hi : i₀ ≠ i₁)
    {p q : Fin K → ℝ} (hp : nsq p = 1) (hq : nsq q = 1) (hpq : dot p q = 0) {g : ℝ → ℝ → ℝ}
    (hg : Continuous fun z : ℝ × ℝ => g z.1 z.2) :
    ∫ a, g (dot p a) (dot q a) ∂ν = ∫ a, g (a i₀) (a i₁) ∂ν := by
  have self : ∀ u : Fin K → ℝ, dot u u = nsq u := fun u => by
    simp only [dot, nsq, sq]
  obtain ⟨Q, hQ, -, hcol⟩ := exists_orth_ext (fun i => if i = i₀ then p else q) {i₀, i₁} (by
    rintro i (rfl | rfl) j (rfl | rfl)
    · simp [self, hp]
    · simp [hi, hi.symm, hpq]
    · simp [hi, hi.symm, dot_comm q p, hpq]
    · simp [hi.symm, self, hq])
  have e0 : Q i₀ = p := by rw [hQ i₀ (Set.mem_insert _ _)]; simp
  have e1 : Q i₁ = q := by rw [hQ i₁ (Set.mem_insert_of_mem _ rfl)]; simp [hi.symm]
  have c : Continuous fun a : Fin K → ℝ => (fun z : ℝ × ℝ => g z.1 z.2) (a i₀, a i₁) :=
    hg.comp (Continuous.prodMk (continuous_apply i₀) (continuous_apply i₁))
  have := h.integral_rot hcol c
  simpa [e0, e1] using this

/-- The unit vector `eₖ`. -/
def unit (k : Fin K) : Fin K → ℝ := fun l => if k = l then 1 else 0

lemma dot_unit (k : Fin K) (a : Fin K → ℝ) : dot (unit k) a = a k := by
  simp [dot, unit]

lemma nsq_unit (k : Fin K) : nsq (unit k) = 1 := by
  simp [nsq, unit, ite_pow]

lemma dot_unit_unit (k l : Fin K) : dot (unit k) (unit l) = if k = l then 1 else 0 := by
  rw [dot_unit]; simp only [unit, eq_comm]

lemma dot_smul_left (c : ℝ) (u a : Fin K → ℝ) : dot (c • u) a = c * dot u a := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma dot_add_left (u v a : Fin K → ℝ) : dot (u + v) a = dot u a + dot v a := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma nsq_smul (c : ℝ) (u : Fin K → ℝ) : nsq (c • u) = c ^ 2 * nsq u := by
  simp only [nsq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

lemma eq_zero_of_nsq {u : Fin K → ℝ} (h : nsq u = 0) : u = 0 := by
  funext k
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (u i)).1 h k (Finset.mem_univ _)
  simpa using this

/-- The moments of a rotation invariant law on the sphere, `K ≥ 2`. -/
lemma RotInv.coord {ν : Measure (Fin K → ℝ)} (h : RotInv K ν) {i₀ i₁ : Fin K} (hi : i₀ ≠ i₁) :
    (∀ k, ∫ a, a k ^ 2 ∂ν = 1 / K) ∧ (∀ k, ∫ a, a k ^ 4 ∂ν = 3 / (K * (K + 2))) ∧
      (∀ k l, k ≠ l → ∫ a, a k ^ 2 * a l ^ 2 ∂ν = 1 / (K * (K + 2))) ∧
      ∫ a, a i₀ ^ 3 * a i₁ ∂ν = 0 := by
  have := h.prob
  have hK : (0 : ℝ) < K := by exact_mod_cast i₀.pos
  have int : ∀ {f : (Fin K → ℝ) → ℝ}, Continuous f → Integrable f ν := fun hf => integrable_cont h.sphere hf
  have pairk : ∀ k l, k ≠ l → ∀ g : ℝ → ℝ → ℝ, (Continuous fun z : ℝ × ℝ => g z.1 z.2) →
      ∫ a, g (a k) (a l) ∂ν = ∫ a, g (a i₀) (a i₁) ∂ν := by
    intro k l hkl g hg
    have := h.pair hi (nsq_unit k) (nsq_unit l) (by rw [dot_unit_unit, if_neg hkl]) hg
    simpa only [dot_unit] using this
  have other : ∀ k : Fin K, ∃ l, k ≠ l := fun k => by
    rcases eq_or_ne k i₀ with rfl | hk
    exacts [⟨i₁, hi⟩, ⟨i₀, hk⟩]
  have single : ∀ n : ℕ, ∀ k, ∫ a, a k ^ n ∂ν = ∫ a, a i₀ ^ n ∂ν := by
    intro n k
    obtain ⟨l, hl⟩ := other k
    exact pairk k l hl (fun x _ => x ^ n) (by fun_prop)
  have m2 : ∀ k, ∫ a, a k ^ 2 ∂ν = 1 / K := by
    have hs : ∑ k, ∫ a, a k ^ 2 ∂ν = 1 := by
      rw [← integral_finsetSum _ fun k _ => int (by fun_prop),
        integral_congr_ae (g := fun _ => (1 : ℝ)) (h.sphere.mono fun a (ha : ∑ k, a k ^ 2 = 1) => ha)]
      simp
    simp only [single 2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    intro k
    rw [single 2 k, eq_div_iff hK.ne', mul_comm]; exact hs
  set m4 := ∫ a, a i₀ ^ 4 ∂ν with hm4
  set m22 := ∫ a, a i₀ ^ 2 * a i₁ ^ 2 ∂ν with hm22
  set o1 := ∫ a, a i₀ ^ 3 * a i₁ ∂ν with ho1
  set o3 := ∫ a, a i₀ * a i₁ ^ 3 ∂ν with ho3
  have hne : (unit i₀ : Fin K → ℝ) ≠ unit i₁ := fun e => by
    simpa [unit, hi.symm] using congrFun e i₀
  have flip1 : o1 = 0 ∧ o3 = 0 := by
    have hq : nsq (-(unit i₁ : Fin K → ℝ)) = 1 := by
      simpa [nsq] using nsq_unit i₁
    have hpq : dot (unit i₀) (-(unit i₁)) = 0 := by
      have : dot (unit i₀) (-(unit i₁ : Fin K → ℝ)) = -dot (unit i₀) (unit i₁) := by
        simp [dot]
      rw [this, dot_unit_unit, if_neg hi, neg_zero]
    have neg : ∀ a : Fin K → ℝ, dot (-(unit i₁)) a = -a i₁ := fun a => by
      rw [← neg_one_smul ℝ (unit i₁), dot_smul_left, dot_unit, neg_one_mul]
    have a1 := h.pair hi (nsq_unit i₀) hq hpq (g := fun x y => x ^ 3 * y) (by fun_prop)
    have a3 := h.pair hi (nsq_unit i₀) hq hpq (g := fun x y => x * y ^ 3) (by fun_prop)
    simp only [dot_unit, neg] at a1 a3
    have e1 : ∫ a, a i₀ ^ 3 * -a i₁ ∂ν = -o1 := by
      rw [ho1, ← integral_neg]; congr 1; funext a; ring
    have e3 : ∫ a, a i₀ * (-a i₁) ^ 3 ∂ν = -o3 := by
      rw [ho3, ← integral_neg]; congr 1; funext a; ring
    rw [e1] at a1; rw [e3] at a3
    constructor <;> linarith
  have rot45 : m22 = m4 / 3 := by
    set c : ℝ := (√2)⁻¹ with hc
    have hc2 : c ^ 2 = 1 / 2 := by rw [hc, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hc4 : c ^ 4 = 1 / 4 := by rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, hc2]; norm_num
    set p : Fin K → ℝ := c • (unit i₀ + unit i₁) with hp
    set q : Fin K → ℝ := c • (unit i₀ + (-1 : ℝ) • unit i₁) with hq
    have dp : ∀ a, dot p a = c * (a i₀ + a i₁) := fun a => by
      rw [hp, dot_smul_left, dot_add_left, dot_unit, dot_unit]
    have dq : ∀ a, dot q a = c * (a i₀ - a i₁) := fun a => by
      rw [hq, dot_smul_left, dot_add_left, dot_smul_left, dot_unit, dot_unit]; ring
    have self : ∀ u : Fin K → ℝ, nsq u = dot u u := fun u => by simp only [dot, nsq, sq]
    have u0 : ∀ l, (unit i₀ : Fin K → ℝ) i₀ = 1 ∧ (unit l : Fin K → ℝ) l = 1 := fun l => by simp [unit]
    have v01 : (unit i₀ : Fin K → ℝ) i₁ = 0 := by simp [unit, hi]
    have v10 : (unit i₁ : Fin K → ℝ) i₀ = 0 := by simp [unit, hi.symm]
    have v11 : (unit i₁ : Fin K → ℝ) i₁ = 1 := by simp [unit]
    have v00 : (unit i₀ : Fin K → ℝ) i₀ = 1 := by simp [unit]
    have np : nsq p = 1 := by
      rw [self, dp]
      simp only [hp, Pi.smul_apply, Pi.add_apply, smul_eq_mul, v00, v01, v10, v11]
      linear_combination 2 * hc2
    have nq : nsq q = 1 := by
      rw [self, dq]
      simp only [hq, Pi.smul_apply, Pi.add_apply, smul_eq_mul, v00, v01, v10, v11]
      linear_combination 2 * hc2
    have pq : dot p q = 0 := by
      rw [dp]
      simp only [hq, Pi.smul_apply, Pi.add_apply, smul_eq_mul, v00, v01, v10, v11]
      ring
    have a := h.pair hi np nq pq (g := fun x _ => x ^ 4) (by fun_prop)
    simp only [dp] at a
    have e : ∫ a, (c * (a i₀ + a i₁)) ^ 4 ∂ν = 1 / 4 * (m4 + 4 * o1 + 6 * m22 + 4 * o3 + ∫ a, a i₁ ^ 4 ∂ν) := by
      have : ∀ a : Fin K → ℝ, (c * (a i₀ + a i₁)) ^ 4 = 1 / 4 * (a i₀ ^ 4 + 4 * (a i₀ ^ 3 * a i₁) +
          6 * (a i₀ ^ 2 * a i₁ ^ 2) + 4 * (a i₀ * a i₁ ^ 3) + a i₁ ^ 4) := fun a => by
        rw [mul_pow, hc4]; ring
      simp only [this]
      rw [integral_const_mul, integral_add, integral_add, integral_add, integral_add, integral_const_mul,
        integral_const_mul, integral_const_mul]
      all_goals exact int (by fun_prop)
    rw [e, single 4 i₁, ← hm4, flip1.1, flip1.2] at a
    linarith
  have h22 : ∀ k l, k ≠ l → ∫ a, a k ^ 2 * a l ^ 2 ∂ν = m22 := fun k l hkl =>
    pairk k l hkl (fun x y => x ^ 2 * y ^ 2) (by fun_prop)
  have htot : ∑ k, ∑ l, ∫ a, a k ^ 2 * a l ^ 2 ∂ν = 1 := by
    have sw : ∀ k : Fin K, ∑ l, ∫ a, a k ^ 2 * a l ^ 2 ∂ν = ∫ a, ∑ l, a k ^ 2 * a l ^ 2 ∂ν := fun k =>
      (integral_finsetSum _ fun l _ => int (by fun_prop)).symm
    simp only [sw]
    rw [← integral_finsetSum _ fun k _ => int (by fun_prop),
      integral_congr_ae (g := fun _ => (1 : ℝ)) (h.sphere.mono fun a ha => by
        dsimp only
        rw [← Finset.sum_mul_sum, show ∑ k, a k ^ 2 = 1 from ha, one_mul])]
    simp
  have hrow : ∀ k, ∑ l, ∫ a, a k ^ 2 * a l ^ 2 ∂ν = m4 + (K - 1) * m22 := by
    intro k
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have e1 : ∫ a, a k ^ 2 * a k ^ 2 ∂ν = m4 := by
      rw [hm4, ← single 4 k]; congr 1; funext a; ring
    rw [e1, Finset.sum_congr rfl fun l hl => h22 k l (Finset.ne_of_mem_erase hl).symm, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (by have := i₀.pos; omega), Nat.cast_one]
  simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
  have hm4v : m4 = 3 / (K * (K + 2)) := by
    rw [eq_div_iff (by positivity)]
    rw [rot45] at htot
    linear_combination 3 * htot
  refine ⟨m2, fun k => by rw [single 4 k, ← hm4, hm4v], fun k l hkl => ?_, flip1.1⟩
  rw [h22 k l hkl, rot45, hm4v]; ring

/-- For `K = 1` the direction is a sign. -/
lemma sq_one_of_one {a : Fin 1 → ℝ} (h : nsq a = 1) : a 0 ^ 2 = 1 := by
  simpa [nsq] using h

lemma fin_two_distinct (hK : 2 ≤ K) : ∃ i₀ i₁ : Fin K, i₀ ≠ i₁ :=
  ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩

/-- A rotation invariant law on the sphere has the moments of the uniform law. -/
theorem RotInv.iso4 {ν : Measure (Fin K → ℝ)} (h : RotInv K ν) (hK : 0 < K) : Iso4 K ν := by
  have := h.prob
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.2 hK.ne') with h1 | h2
  · subst h1
    have d1 : ∀ u a : Fin 1 → ℝ, dot u a = u 0 * a 0 := fun u a => by simp [dot]
    have n1 : ∀ u : Fin 1 → ℝ, nsq u = u 0 ^ 2 := fun u => by simp [nsq]
    refine ⟨h.prob, h.sphere, fun u => ?_, fun u v => ?_⟩
    · rw [integral_congr_ae (g := fun _ => u 0 ^ 2) (h.sphere.mono fun a ha => by
        simp only [d1, mul_pow, sq_one_of_one ha, mul_one])]
      simp [n1]
    · rw [integral_congr_ae (g := fun _ => u 0 ^ 2 * v 0 ^ 2) (h.sphere.mono fun a ha => by
        simp only [d1, mul_pow, sq_one_of_one ha, mul_one])]
      simp only [integral_const, probReal_univ, one_smul, n1, d1]
      push_cast; ring
  · obtain ⟨i₀, i₁, hi⟩ := fin_two_distinct (K := K) h2
    obtain ⟨m2, m4, m22, odd⟩ := h.coord hi
    have int : ∀ {f : (Fin K → ℝ) → ℝ}, Continuous f → Integrable f ν := fun hf => integrable_cont h.sphere hf
    have self : ∀ u : Fin K → ℝ, dot u u = nsq u := fun u => by simp only [dot, nsq, sq]
    -- every vector is a multiple of a unit vector
    have dir : ∀ u : Fin K → ℝ, ∃ p, nsq p = 1 ∧ u = √(nsq u) • p := by
      intro u
      by_cases hu : nsq u = 0
      · exact ⟨unit i₀, nsq_unit _, by rw [hu, Real.sqrt_zero, zero_smul]; exact eq_zero_of_nsq hu⟩
      · have hpos : 0 < nsq u := lt_of_le_of_ne (nsq_nonneg u) (Ne.symm hu)
        have hs := Real.sqrt_pos.2 hpos
        refine ⟨(√(nsq u))⁻¹ • u, ?_, by rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]⟩
        rw [nsq_smul, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hu]
    have one : ∀ p : Fin K → ℝ, nsq p = 1 → ∀ g : ℝ → ℝ, Continuous g →
        ∫ a, g (dot p a) ∂ν = ∫ a, g (a i₀) ∂ν := by
      intro p hp g hg
      obtain ⟨Q, hQ, -, hcol⟩ := exists_orth_ext (fun _ => p) {i₀} (by
        rintro i rfl j rfl; simp [self, hp])
      have e := h.integral_rot hcol (f := fun a => g (a i₀)) (hg.comp (continuous_apply i₀))
      simpa [hQ i₀ rfl] using e
    refine ⟨h.prob, h.sphere, fun u => ?_, fun u v => ?_⟩
    · obtain ⟨p, hp, hu⟩ := dir u
      have : ∀ a, dot u a ^ 2 = nsq u * dot p a ^ 2 := fun a => by
        conv_lhs => rw [hu]
        rw [dot_smul_left, mul_pow, Real.sq_sqrt (nsq_nonneg _)]
      simp only [this, integral_const_mul]
      rw [one p hp (fun x => x ^ 2) (by fun_prop), m2 i₀]; ring
    · obtain ⟨p, hp, hu⟩ := dir u
      set α := dot p v with hα
      set w : Fin K → ℝ := v + (-α) • p with hw
      have hpw : dot p w = 0 := by
        rw [dot_comm, hw, dot_add_left, dot_smul_left, self, hp, dot_comm v p, ← hα]; ring
      have hv : v = α • p + w := by
        rw [hw]; funext k; simp
      -- a unit vector orthogonal to `p` carrying `w`
      have : ∃ q, nsq q = 1 ∧ dot p q = 0 ∧ w = √(nsq w) • q := by
        by_cases h0 : nsq w = 0
        · obtain ⟨Q, hQ, hrow, -⟩ := exists_orth_ext (fun _ => p) {i₀} (by
            rintro i rfl j rfl; simp [self, hp])
          refine ⟨Q i₁, ?_, ?_, by rw [h0, Real.sqrt_zero, zero_smul]; exact eq_zero_of_nsq h0⟩
          · rw [← self, hrow, if_pos rfl]
          · rw [← hQ i₀ rfl, hrow, if_neg hi]
        · obtain ⟨q, hq, hwq⟩ := dir w
          refine ⟨q, hq, ?_, hwq⟩
          have hs : √(nsq w) ≠ 0 :=
            (Real.sqrt_pos.2 (lt_of_le_of_ne (nsq_nonneg w) (Ne.symm h0))).ne'
          have : dot w p = √(nsq w) * dot q p := by
            conv_lhs => rw [hwq]
            rw [dot_smul_left]
          rw [dot_comm, hpw] at this
          rw [dot_comm]
          exact (mul_eq_zero.1 this.symm).resolve_left hs
      obtain ⟨q, hq, hpq, hwq⟩ := this
      set β := √(nsq w) with hβ
      have du : ∀ a, dot u a = √(nsq u) * dot p a := fun a => by
        conv_lhs => rw [hu]
        rw [dot_smul_left]
      have dv : ∀ a, dot v a = α * dot p a + β * dot q a := fun a => by
        conv_lhs => rw [hv, hwq]
        rw [dot_add_left, dot_smul_left, dot_smul_left]
      have huv : dot u v = √(nsq u) * α := by rw [du]
      have hnv : nsq v = α ^ 2 + β ^ 2 := by
        rw [← self, dv, dot_comm p v, dot_comm q v, dv p, dv q, self, self, hp, hq, dot_comm q p, hpq]; ring
      have e : ∀ a, dot u a ^ 2 * dot v a ^ 2 = nsq u * (α ^ 2 * dot p a ^ 4 +
          2 * α * β * (dot p a ^ 3 * dot q a) + β ^ 2 * (dot p a ^ 2 * dot q a ^ 2)) := fun a => by
        rw [du, dv, mul_pow, Real.sq_sqrt (nsq_nonneg _)]; ring
      have i4 := one p hp (fun x => x ^ 4) (by fun_prop)
      have i31 := h.pair hi hp hq hpq (g := fun x y => x ^ 3 * y) (by fun_prop)
      have i22 := h.pair hi hp hq hpq (g := fun x y => x ^ 2 * y ^ 2) (by fun_prop)
      have cp := continuous_dot p
      have cq := continuous_dot q
      simp only [e, integral_const_mul]
      rw [integral_add, integral_add, integral_const_mul, integral_const_mul, integral_const_mul,
        i4, i31, i22, m4 i₀, odd, m22 i₀ i₁ hi, hnv, huv, mul_pow, Real.sq_sqrt (nsq_nonneg _)]
      · rw [Real.sq_sqrt (nsq_nonneg u)]; ring
      all_goals exact int (by fun_prop)

/-- A rotation invariant law on the sphere satisfies the sphere properties used for the reduced objective. -/
theorem RotInv.sphereLike {ν : Measure (Fin K → ℝ)} (h : RotInv K ν) (hK : 0 < K) :
    SigregDim.SphereLike K ν := by
  have iso := h.iso4 hK
  have cm2 : ∀ k, ∫ a, a k ^ 2 ∂ν = 1 / K := fun k => by
    have := iso.m2 (unit k)
    simpa only [dot_unit, nsq_unit] using this
  have cm4 : ∀ k, ∫ a, a k ^ 4 ∂ν = 3 / (K * (K + 2)) := fun k => by
    have := iso.m4 (unit k) (unit k)
    simp only [dot_unit, nsq_unit] at this
    have e : ∀ a : Fin K → ℝ, a k ^ 2 * a k ^ 2 = a k ^ 4 := fun a => by ring
    simp only [e] at this
    rw [this]; simp [unit]; norm_num
  have cm22 : ∀ k l, k ≠ l → ∫ a, a k ^ 2 * a l ^ 2 ∂ν = 1 / (K * (K + 2)) := fun k l hkl => by
    have := iso.m4 (unit k) (unit l)
    simp only [dot_unit, nsq_unit] at this
    rw [this]; simp [unit, hkl.symm]
  refine ⟨h.prob, h.sphere, cm2, cm4, cm22, fun i j => ?_⟩
  have := h.rot (fun k l => if Equiv.swap i j k = l then 1 else 0) (fun a b => by
    rw [Equiv.sum_comp (Equiv.swap i j) (fun k => (if k = a then (1 : ℝ) else 0) * if k = b then 1 else 0)]
    simp [ite_and, eq_comm])
  refine Eq.trans ?_ this
  congr 1; funext a k; simp

/-! ## The uniform law on the sphere -/

/-- The image of the standard normal law of `ℝ^K` under `x ↦ x / ‖x‖`. -/
noncomputable def uniLaw (K : ℕ) : Measure (Fin K → ℝ) :=
  (stdGaussian (EuclideanSpace ℝ (Fin K))).map fun x => (‖x‖⁻¹ • x).ofLp

lemma measurable_normalize : Measurable fun x : EuclideanSpace ℝ (Fin K) => (‖x‖⁻¹ • x).ofLp :=
  (WithLp.measurable_ofLp 2 _).comp (measurable_norm.inv.smul measurable_id)

/-- The uniform law is a rotation invariant probability law on the unit sphere. -/
theorem rotInv_uniLaw (hK : 0 < K) : RotInv K (uniLaw K) := by
  have prob : IsProbabilityMeasure (uniLaw K) :=
    (Measure.isProbabilityMeasure_map_iff measurable_normalize.aemeasurable).2 inferInstance
  have ne0 : ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin K)), x ≠ 0 := by
    rw [← map_pi_eq_stdGaussian, ae_map_iff (WithLp.measurable_toLp 2 _).aemeasurable
      (show MeasurableSet {x : EuclideanSpace ℝ (Fin K) | x ≠ 0} from
        (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin K))).compl)]
    have k0 : Fin K := ⟨0, hK⟩
    have : NoAtoms (gaussianReal 0 1) := noAtoms_gaussianReal one_ne_zero
    have h0 : ∀ᵐ t ∂gaussianReal 0 1, t ≠ 0 := by
      rw [ae_iff]
      simp only [ne_eq, not_not, Set.setOf_eq_eq_singleton]
      exact this.measure_singleton 0
    have := (measurePreserving_eval (fun _ : Fin K => gaussianReal 0 1) k0).quasiMeasurePreserving.ae h0
    filter_upwards [this] with g hg e
    exact hg (by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin K) => x.ofLp k0) e)
  refine ⟨prob, ?_, fun Q hQ => ?_⟩
  · have hs : MeasurableSet {a : Fin K → ℝ | nsq a = 1} := by
      exact isClosed_eq (by unfold nsq; fun_prop) continuous_const |>.measurableSet
    rw [uniLaw, ae_map_iff measurable_normalize.aemeasurable hs]
    filter_upwards [ne0] with x hx
    have e : ∀ y : EuclideanSpace ℝ (Fin K), nsq y.ofLp = ‖y‖ ^ 2 := fun y => by
      rw [EuclideanSpace.norm_sq_eq]; simp [nsq]
    rw [e, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx), one_pow]
  · set A : Matrix (Fin K) (Fin K) ℝ := Matrix.of Q
    have hA : A.transpose * A = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      exact hQ i j
    have mem : A ∈ Matrix.unitaryGroup (Fin K) ℝ := by
      rw [Matrix.mem_unitaryGroup_iff']
      simpa [Matrix.star_eq_conjTranspose] using hA
    let L := Matrix.UnitaryGroup.toLinearEquiv ⟨A, mem⟩
    have hL : ∀ x : EuclideanSpace ℝ (Fin K), ‖WithLp.toLp 2 (A.mulVec x.ofLp)‖ = ‖x‖ := by
      intro x
      have e : ∀ y : Fin K → ℝ, ‖WithLp.toLp 2 y‖ ^ 2 = dotProduct y y := fun y => by
        rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
      have h2 : ‖WithLp.toLp 2 (A.mulVec x.ofLp)‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [e, show ‖x‖ ^ 2 = dotProduct x.ofLp x.ofLp from e x.ofLp, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2
    let f : EuclideanSpace ℝ (Fin K) →ₗ[ℝ] EuclideanSpace ℝ (Fin K) := Matrix.toLpLin 2 2 A
    have hf : ∀ x, f x = WithLp.toLp 2 (A.mulVec x.ofLp) := fun x => by
      simp [f, Matrix.toLpLin_apply]
    let fi : EuclideanSpace ℝ (Fin K) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin K) :=
      ⟨f, fun x => by rw [hf]; exact hL x⟩
    let e := fi.toLinearIsometryEquiv rfl
    have he : ∀ x, e x = WithLp.toLp 2 (A.mulVec x.ofLp) := fun x => hf x
    have hm : Measurable fun (a : Fin K → ℝ) k => ∑ l, Q k l * a l := by fun_prop
    have comm : (fun (a : Fin K → ℝ) k => ∑ l, Q k l * a l) ∘ (fun x : EuclideanSpace ℝ (Fin K) =>
        (‖x‖⁻¹ • x).ofLp) = (fun x : EuclideanSpace ℝ (Fin K) => (‖x‖⁻¹ • x).ofLp) ∘ e := by
      funext x
      have h1 : (‖e x‖⁻¹ • e x) = e (‖x‖⁻¹ • x) := by rw [e.norm_map, map_smul]
      simp only [Function.comp, h1]
      rw [he]
      rfl
    rw [uniLaw, Measure.map_map hm measurable_normalize, comm,
      ← Measure.map_map measurable_normalize e.continuous.measurable, stdGaussian_map]

/-! ## Features of an orthonormal basis -/

/-- The learned variance `nᵢ = σᵢ ‖W eᵢ‖²`. -/
noncomputable def nvar (σ : Fin d → ℝ) (E : Fin d → Fin d → ℝ) (W : Fin K → Fin d → ℝ) (i : Fin d) : ℝ :=
  σ i * nsq (col W (E i))

/-- The encoder with the images `V i` of the basis vectors `E i`. -/
noncomputable def ofCols (E : Fin d → Fin d → ℝ) (V : Fin d → Fin K → ℝ) : Fin K → Fin d → ℝ :=
  fun k p => ∑ i, V i k * E i p

/-- `W` is a global minimizer of the loss over all `K × d` matrices. -/
def IsGlobalMin (ν : Measure (Fin K → ℝ)) (h : ℝ → ℝ) (μ : ℝ) (Δ S : Fin d → Fin d → ℝ)
    (W : Fin K → Fin d → ℝ) : Prop :=
  ∀ W', loss ν h μ Δ S W ≤ loss ν h μ Δ S W'

/-- The data of the commuting case: an orthonormal basis `E` of common eigenvectors of `Δ` and `Σ = Sᵀ S`. -/
structure Commuting (E : Fin d → Fin d → ℝ) (Δ S : Fin d → Fin d → ℝ) (δ σ : Fin d → ℝ) : Prop where
  orth : ∀ i j, ∑ p, E i p * E j p = if i = j then 1 else 0
  comp : ∀ p q, ∑ i, E i p * E i q = if p = q then 1 else 0
  eigΔ : ∀ i q, ∑ p, Δ q p * E i p = δ i * E i q
  eigS : ∀ i q, ∑ r, S r q * ∑ p, S r p * E i p = σ i * E i q

variable {E Δ S : Fin d → Fin d → ℝ} {δ σ : Fin d → ℝ}

lemma col_ofCols (horth : ∀ i j, ∑ p, E i p * E j p = if i = j then 1 else 0)
    (V : Fin d → Fin K → ℝ) (j : Fin d) : col (ofCols E V) (E j) = V j := by
  funext k
  simp only [col, ofCols, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, horth]
  simp

lemma Commuting.qf_eq (hC : Commuting E Δ S δ σ) (W : Fin K → Fin d → ℝ) (a : Fin K → ℝ) :
    qf (bW S W) a = ∑ i, σ i * dot (col W (E i)) a ^ 2 := by
  have key : ∀ (n : ℕ) (x : Fin n → Fin K → ℝ) (w : Fin n → ℝ),
      ∑ i, w i * dot (x i) a ^ 2 = ∑ k, ∑ l, a k * a l * ∑ i, w i * x i k * x i l := by
    intro n x w
    have t : ∀ i, w i * dot (x i) a ^ 2 = ∑ k, ∑ l, a k * a l * (w i * x i k * x i l) := by
      intro i
      rw [dot, sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    simp only [t, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
  have h1 := key d (bW S W) (fun _ => 1)
  simp only [one_mul] at h1
  rw [qf, h1, key d (fun i => col W (E i)) σ]
  simp only [M_eq hC.orth hC.comp hC.eigS]

lemma Commuting.loss_eq (hC : Commuting E Δ S δ σ) (ν : Measure (Fin K → ℝ)) (h : ℝ → ℝ) (μ : ℝ)
    (W : Fin K → Fin d → ℝ) :
    loss ν h μ Δ S W = ∑ i, δ i * nsq (col W (E i)) +
      μ * ∫ a, h (∑ i, σ i * dot (col W (E i)) a ^ 2) ∂ν := by
  rw [loss, invc_eq hC.comp hC.eigΔ]
  simp only [hC.qf_eq]

lemma Commuting.symm (hC : Commuting E Δ S δ σ) (p q : Fin d) : Δ p q = Δ q p := by
  have key : ∀ p q, Δ p q = ∑ i, δ i * E i p * E i q := by
    intro p q
    calc Δ p q = ∑ r, Δ p r * ∑ i, E i r * E i q := by simp [hC.comp]
      _ = ∑ i, (∑ r, Δ p r * E i r) * E i q := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by simp only [hC.eigΔ]
  rw [key p q, key q p]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-! ## Corollary 3 -/

/-- **Corollary 3, ratio bound.** While `tr M ≤ ε`, the relative growth of feature `n` divided by that of
feature `s` is at least `exp (4 (σₙ (κ - cₙ - η) - σₛ (κ - cₛ)) t)`, where `σ (κ - c) = σ κ - δ`,
`κ = -μ h'(0) / K` and `σₙ η = 3 μ σₙ L₂ ε / (K (K + 2))`. -/
theorem cor3_ratio {ν : Measure (Fin K → ℝ)} (hiso : Iso4 K ν) (hK : 0 < K) {h hp : ℝ → ℝ}
    (hd : ∀ x, 0 ≤ x → HasDerivAt h (hp x) x) (hm : Measurable hp) {C C0 : ℝ}
    (hC : ∀ x, 0 ≤ x → |hp x| ≤ C) (hC0 : ∀ x, 0 ≤ x → |h x| ≤ C0) (hlow : ∀ x, 0 ≤ x → hp 0 ≤ hp x)
    {L₂ : ℝ} (hL : 0 ≤ L₂) (hup : ∀ x, 0 ≤ x → hp x ≤ hp 0 + L₂ * x)
    {μ σs δs σn δn ε T : ℝ} (hμ : 0 ≤ μ) {Δ S : Fin d → Fin d → ℝ} (hΔ : ∀ p q, Δ p q = Δ q p)
    {es en : Fin d → ℝ}
    (hΔs : ∀ q, ∑ p, Δ q p * es p = δs * es q) (hSs : ∀ q, ∑ r, S r q * ∑ p, S r p * es p = σs * es q)
    (hΔn : ∀ q, ∑ p, Δ q p * en p = δn * en q) (hSn : ∀ q, ∑ r, S r q * ∑ p, S r p * en p = σn * en q)
    {W W' : ℝ → Fin K → Fin d → ℝ} (hW : ∀ t, HasDerivAt W (W' t) t)
    (hflow : ∀ t H, HasDerivAt (fun s : ℝ => loss ν h μ Δ S (W t + s • H)) (-frob (W' t) H) 0)
    (hsmall : ∀ t ∈ Icc 0 T, trM (bW S (W t)) ≤ ε)
    (hs0 : 0 < σs * nsq (col (W 0) es)) (hn0 : 0 < σn * nsq (col (W 0) en)) :
    ∀ t ∈ Icc 0 T,
      exp (4 * ((σn * (-(μ * hp 0) / K) - δn - 3 * μ * σn * L₂ * ε / (K * (K + 2))) -
          (σs * (-(μ * hp 0) / K) - δs)) * t) ≤
        (σn * nsq (col (W t) en) / (σn * nsq (col (W 0) en))) /
          (σs * nsq (col (W t) es) / (σs * nsq (col (W 0) es))) := by
  intro t ht
  have un := early_phase_flow hiso hK hd hm hC hC0 hL hup hμ hΔ hΔn hSn hW hflow hsmall t ht
  have us := never_learned_flow (T := T) hiso hK hd hm hC hC0 hlow hμ hΔ hΔs hSs hW hflow t ht
  have ls := early_phase_flow hiso hK hd hm hC hC0 hL hup hμ hΔ hΔs hSs hW hflow hsmall t ht
  have pos : 0 < σs * nsq (col (W t) es) := lt_of_lt_of_le (mul_pos hs0 (exp_pos _)) ls
  set a := σn * (-(μ * hp 0) / K) - δn - 3 * μ * σn * L₂ * ε / (K * (K + 2))
  set b := σs * (-(μ * hp 0) / K) - δs
  have h1 : exp (4 * a * t) ≤ σn * nsq (col (W t) en) / (σn * nsq (col (W 0) en)) := by
    rw [le_div_iff₀ hn0, mul_comm]; exact un
  have h2 : σs * nsq (col (W t) es) / (σs * nsq (col (W 0) es)) ≤ exp (4 * b * t) := by
    rw [div_le_iff₀ hs0, mul_comm (exp _)]; exact us
  have e : exp (4 * (a - b) * t) = exp (4 * a * t) / exp (4 * b * t) := by
    rw [← exp_sub]; congr 1; ring
  rw [e]
  exact div_le_div₀ (le_trans (exp_pos _).le h1) h1 (div_pos pos hs0) h2

/-- **Corollary 3.** If `σₙ (κ - cₙ - η) > σₛ (κ - cₛ)`, then feature `n` has grown relatively more than
feature `s` at every `t ∈ (0, T]`. -/
theorem cor3_faster {ν : Measure (Fin K → ℝ)} (hiso : Iso4 K ν) (hK : 0 < K) {h hp : ℝ → ℝ}
    (hd : ∀ x, 0 ≤ x → HasDerivAt h (hp x) x) (hm : Measurable hp) {C C0 : ℝ}
    (hC : ∀ x, 0 ≤ x → |hp x| ≤ C) (hC0 : ∀ x, 0 ≤ x → |h x| ≤ C0) (hlow : ∀ x, 0 ≤ x → hp 0 ≤ hp x)
    {L₂ : ℝ} (hL : 0 ≤ L₂) (hup : ∀ x, 0 ≤ x → hp x ≤ hp 0 + L₂ * x)
    {μ σs δs σn δn ε T : ℝ} (hμ : 0 ≤ μ) {Δ S : Fin d → Fin d → ℝ} (hΔ : ∀ p q, Δ p q = Δ q p)
    {es en : Fin d → ℝ}
    (hΔs : ∀ q, ∑ p, Δ q p * es p = δs * es q) (hSs : ∀ q, ∑ r, S r q * ∑ p, S r p * es p = σs * es q)
    (hΔn : ∀ q, ∑ p, Δ q p * en p = δn * en q) (hSn : ∀ q, ∑ r, S r q * ∑ p, S r p * en p = σn * en q)
    {W W' : ℝ → Fin K → Fin d → ℝ} (hW : ∀ t, HasDerivAt W (W' t) t)
    (hflow : ∀ t H, HasDerivAt (fun s : ℝ => loss ν h μ Δ S (W t + s • H)) (-frob (W' t) H) 0)
    (hsmall : ∀ t ∈ Icc 0 T, trM (bW S (W t)) ≤ ε)
    (hs0 : 0 < σs * nsq (col (W 0) es)) (hn0 : 0 < σn * nsq (col (W 0) en))
    (hrate : σs * (-(μ * hp 0) / K) - δs <
      σn * (-(μ * hp 0) / K) - δn - 3 * μ * σn * L₂ * ε / (K * (K + 2))) :
    ∀ t ∈ Ioc 0 T,
      σs * nsq (col (W t) es) / (σs * nsq (col (W 0) es)) <
        σn * nsq (col (W t) en) / (σn * nsq (col (W 0) en)) := by
  intro t ht
  have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
  have h1 := cor3_ratio hiso hK hd hm hC hC0 hlow hL hup hμ hΔ hΔs hSs hΔn hSn hW hflow hsmall hs0 hn0 t ht'
  have ls := early_phase_flow hiso hK hd hm hC hC0 hL hup hμ hΔ hΔs hSs hW hflow hsmall t ht'
  have pos : 0 < σs * nsq (col (W t) es) / (σs * nsq (col (W 0) es)) :=
    div_pos (lt_of_lt_of_le (mul_pos hs0 (exp_pos _)) ls) hs0
  have one : 1 < exp (4 * ((σn * (-(μ * hp 0) / K) - δn - 3 * μ * σn * L₂ * ε / (K * (K + 2))) -
      (σs * (-(μ * hp 0) / K) - δs)) * t) :=
    Real.one_lt_exp_iff.2 (mul_pos (by linarith) ht.1)
  have := (le_div_iff₀ pos).1 h1
  nlinarith [mul_lt_mul_of_pos_right one pos]

/-! ## Existence of a global minimizer -/

lemma continuous_loss {ν : Measure (Fin K → ℝ)} [IsFiniteMeasure ν] (hs : ∀ᵐ a ∂ν, nsq a = 1)
    {h : ℝ → ℝ} (hc : ContinuousOn h (Ici 0)) (μ : ℝ) (Δ S : Fin d → Fin d → ℝ) :
    Continuous (loss (d := d) ν h μ Δ S) := by
  have h1 : Continuous fun W : Fin K → Fin d → ℝ => invc Δ W := by unfold invc; fun_prop
  have h2 : Continuous fun z : (Fin K → Fin d → ℝ) × (Fin K → ℝ) => h (qf (bW S z.1) z.2) :=
    hc.comp_continuous (by unfold qf dot bW col; fun_prop) fun z => qf_nonneg _ _
  have h3 := continuous_parametric_integral_of_continuous (μ := ν)
    (f := fun (W : Fin K → Fin d → ℝ) (a : Fin K → ℝ) => h (qf (bW S W) a)) h2
    (isCompact_unitSphere (K := K))
  have r : ν.restrict {a : Fin K → ℝ | nsq a = 1} = ν := Measure.restrict_eq_self_of_ae_mem hs
  rw [r] at h3
  exact h1.add (continuous_const.mul h3)

/-- The loss has a global minimizer if the invariance term is coercive and `h` is bounded below. -/
theorem exists_min_of_coercive {ν : Measure (Fin K → ℝ)} [IsFiniteMeasure ν] (hs : ∀ᵐ a ∂ν, nsq a = 1)
    {h : ℝ → ℝ} (hc : ContinuousOn h (Ici 0)) {lo : ℝ} (hlo : ∀ x, 0 ≤ x → lo ≤ h x) {μ : ℝ}
    (hμ : 0 ≤ μ) {Δ S : Fin d → Fin d → ℝ} {m : ℝ} (hm : 0 < m)
    (hco : ∀ W : Fin K → Fin d → ℝ, m * ∑ k, ∑ p, W k p ^ 2 ≤ invc Δ W) :
    ∃ W : Fin K → Fin d → ℝ, IsGlobalMin ν h μ Δ S W := by
  refine (continuous_loss hs hc μ Δ S).exists_forall_le ?_
  have low : ∀ W : Fin K → Fin d → ℝ, m * ‖W‖ ^ 2 + μ * ∫ _a, lo ∂ν ≤ loss ν h μ Δ S W := by
    intro W
    have hn : ‖W‖ ^ 2 ≤ ∑ k, ∑ p, W k p ^ 2 := by
      have nn : 0 ≤ ∑ k, ∑ p, W k p ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have : ‖W‖ ≤ √(∑ k, ∑ p, W k p ^ 2) := by
        refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun k =>
          (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun p => ?_
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt ((Finset.single_le_sum (f := fun p => W k p ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ p)).trans (Finset.single_le_sum (f := fun k => ∑ p, W k p ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ k)))
      calc ‖W‖ ^ 2 ≤ √(∑ k, ∑ p, W k p ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
        _ = _ := Real.sq_sqrt nn
    have hint : Integrable (fun a => h (qf (bW S W) a)) ν :=
      integrable_cont hs (hc.comp_continuous (continuous_qf _) fun a => qf_nonneg _ _)
    have := integral_mono (integrable_const lo) hint fun a => hlo _ (qf_nonneg _ a)
    unfold loss
    exact add_le_add ((mul_le_mul_of_nonneg_left hn hm.le).trans (hco W)) (mul_le_mul_of_nonneg_left this hμ)
  refine tendsto_atTop_mono low ?_
  refine tendsto_atTop_add_const_right _ _ (Tendsto.const_mul_atTop hm ?_)
  exact (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop

/-- **Corollary 9, existence.** In the commuting case with positive variances and costs, `h` continuous on
`[0, ∞)` and bounded below and `μ ≥ 0`, the loss has a global minimizer. -/
theorem cor9_exists {ν : Measure (Fin K → ℝ)} [IsFiniteMeasure ν] (hs : ∀ᵐ a ∂ν, nsq a = 1)
    {h : ℝ → ℝ} (hc : ContinuousOn h (Ici 0)) {lo : ℝ} (hlo : ∀ x, 0 ≤ x → lo ≤ h x) {μ : ℝ}
    (hμ : 0 ≤ μ) (hC : Commuting E Δ S δ σ) (hσ : ∀ i, 0 < σ i) (hcost : ∀ i, 0 < δ i / σ i) :
    ∃ W : Fin K → Fin d → ℝ, IsGlobalMin ν h μ Δ S W := by
  have hδ : ∀ i, 0 < δ i := fun i => (div_pos_iff_of_pos_right (hσ i)).1 (hcost i)
  obtain ⟨m, hm, hmδ⟩ : ∃ m, 0 < m ∧ ∀ i, m ≤ δ i := by
    rcases isEmpty_or_nonempty (Fin d) with he | hne
    · exact ⟨1, one_pos, fun i => (he.false i).elim⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min δ
      exact ⟨δ i, hδ i, hi⟩
  refine exists_min_of_coercive hs hc hlo hμ hm fun W => ?_
  have hid : ∀ i q, ∑ p, (if q = p then (1 : ℝ) else 0) * E i p = (fun _ => (1 : ℝ)) i * E i q := by
    intro i q; simp
  have e := invc_eq (Δ := fun q p => if q = p then (1 : ℝ) else 0) (δ := fun _ => 1) hC.comp hid W
  have e2 : invc (fun q p => if q = p then (1 : ℝ) else 0) W = ∑ k, ∑ p, W k p ^ 2 := by
    simp [invc, sq]
  rw [← e2, e, invc_eq hC.comp hC.eigΔ, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [one_mul]; exact mul_le_mul_of_nonneg_right (hmδ i) (nsq_nonneg _)

/-! ## The learned features are the cheapest -/

/-- **Corollary 9, cheapest features.** For distinct costs and every finite direction law on the sphere, at
every global minimizer each learned feature costs less than every feature that is not learned. -/
theorem cor9_cheapest {ν : Measure (Fin K → ℝ)} [IsFiniteMeasure ν] (hs : ∀ᵐ a ∂ν, nsq a = 1)
    {h : ℝ → ℝ} {μ : ℝ} (hC : Commuting E Δ S δ σ) (hσ : ∀ i, 0 < σ i)
    (hdist : ∀ i j, i ≠ j → δ i / σ i ≠ δ j / σ j) {W : Fin K → Fin d → ℝ}
    (hmin : IsGlobalMin ν h μ Δ S W) (j i : Fin d) (hj : 0 < nvar σ E W j) (hi : nvar σ E W i = 0) :
    δ j / σ j < δ i / σ i := by
  have hij : i ≠ j := fun e => by rw [e] at hi; linarith
  rcases lt_or_gt_of_ne (hdist i j hij) with hlt | hgt
  swap
  · exact hgt
  exfalso
  set V : Fin d → Fin K → ℝ := fun l => col W (E l) with hV
  have hVi : V i = 0 := eq_zero_of_nsq ((mul_eq_zero.1 hi).resolve_left (hσ i).ne')
  set c : ℝ := √(σ j / σ i) with hc
  have hc2 : c ^ 2 = σ j / σ i := Real.sq_sqrt (div_nonneg (hσ j).le (hσ i).le)
  set V' : Fin d → Fin K → ℝ := Function.update (Function.update V i (c • V j)) j 0 with hV'
  have v'j : V' j = 0 := by simp [hV']
  have v'i : V' i = c • V j := by simp [hV', hij]
  have v'l : ∀ l, l ≠ i → l ≠ j → V' l = V l := fun l h1 h2 => by simp [hV', h1, h2]
  -- a sum over the features changes only at `i` and `j`
  have split : ∀ F : Fin d → (Fin K → ℝ) → ℝ, (∀ l, F l 0 = 0) →
      ∑ l, F l (V' l) = ∑ l, F l (V l) + F i (c • V j) - F j (V j) := by
    intro F hF
    have : ∑ l, (F l (V' l) - F l (V l)) = F i (c • V j) - F j (V j) := by
      rw [Fintype.sum_eq_add i j hij]
      · rw [v'i, v'j, hVi, hF, hF]; ring
      · rintro l ⟨h1, h2⟩; rw [v'l l h1 h2, sub_self]
    rw [Finset.sum_sub_distrib] at this
    linarith
  have hq : ∀ a : Fin K → ℝ, ∑ l, σ l * dot (V' l) a ^ 2 = ∑ l, σ l * dot (V l) a ^ 2 := by
    intro a
    rw [split (fun l v => σ l * dot v a ^ 2) (fun l => by simp [dot])]
    have : σ i * dot (c • V j) a ^ 2 = σ j * dot (V j) a ^ 2 := by
      rw [dot_smul_left, mul_pow, hc2]
      field_simp [(hσ i).ne']
    linarith
  have hI := split (fun l v => δ l * nsq v) (fun l => by simp [nsq])
  have cols : ∀ l, col (ofCols E V') (E l) = V' l := col_ofCols hC.orth V'
  have hle := hmin (ofCols E V')
  rw [hC.loss_eq, hC.loss_eq] at hle
  simp only [cols] at hle
  simp only [hq] at hle
  change (∑ l, δ l * nsq (V l)) + _ ≤ (∑ l, δ l * nsq (V' l)) + _ at hle
  rw [hI, nsq_smul, hc2] at hle
  have e : δ i * (σ j / σ i * nsq (V j)) - δ j * nsq (V j) = (δ i / σ i - δ j / σ j) * (σ j * nsq (V j)) := by
    field_simp [(hσ i).ne', (hσ j).ne']
  have : (δ i / σ i - δ j / σ j) * (σ j * nsq (V j)) < 0 := mul_neg_of_neg_of_pos (by linarith) hj
  linarith

/-! ## Reduction to the learned variances -/

/-- For `K ≤ d` and distinct costs there is an increasing enumeration of the `K` smallest costs. -/
lemma exists_cheapest (hKd : K ≤ d) (c : Fin d → ℝ) (hdist : ∀ i j, i ≠ j → c i ≠ c j) :
    ∃ ι : Fin K → Fin d, StrictMono (c ∘ ι) ∧ ∀ i, i ∉ Set.range ι → ∀ k, c (ι k) < c i := by
  set τ := Tuple.sort c
  have inj : Function.Injective c := fun i j e => by_contra fun h => hdist i j h e
  have sm : StrictMono (c ∘ τ) :=
    (Tuple.monotone_sort c).strictMono_of_injective (inj.comp τ.injective)
  refine ⟨τ ∘ Fin.castLE hKd, sm.comp (Fin.strictMono_castLE hKd), fun i hi k => ?_⟩
  have hi' : K ≤ (τ.symm i).val := by
    by_contra hlt
    push Not at hlt
    exact hi ⟨⟨_, hlt⟩, by simp⟩
  have : Fin.castLE hKd k < τ.symm i := by
    rw [Fin.lt_def]; simpa using lt_of_lt_of_le k.isLt hi'
  simpa using sm this

/-- A sum over all features that vanishes outside the range of `ι`. -/
lemma sum_range {ι : Fin K → Fin d} (hι : Function.Injective ι) (f : Fin d → ℝ)
    (hf : ∀ i, i ∉ Set.range ι → f i = 0) : ∑ i, f i = ∑ k, f (ι k) :=
  (Fintype.sum_of_injective ι hι (fun k => f (ι k)) f hf fun _ => rfl).symm

/-- Every nonnegative spectrum on the features `ι k` is attained by the loss. -/
theorem cor9_attained {ν : Measure (Fin K → ℝ)} {h : ℝ → ℝ} {μ : ℝ} (hC : Commuting E Δ S δ σ)
    (hσ : ∀ i, 0 < σ i) {ι : Fin K → Fin d} (hι : Function.Injective ι) (lam : Fin K → ℝ)
    (hlam : ∀ k, 0 ≤ lam k) :
    ∃ W : Fin K → Fin d → ℝ, loss ν h μ Δ S W =
      SigregDim.objective ν h (fun k => δ (ι k) / σ (ι k)) μ lam := by
  set V : Fin d → Fin K → ℝ := Function.extend ι (fun k => √(lam k / σ (ι k)) • unit k) 0 with hV
  have vin : ∀ k, V (ι k) = √(lam k / σ (ι k)) • unit k := fun k => by rw [hV, hι.extend_apply]
  have vout : ∀ i, i ∉ Set.range ι → V i = 0 := fun i hi => by
    rw [hV, Function.extend_apply' _ _ _ (by simpa using hi)]; rfl
  have sq' : ∀ k, √(lam k / σ (ι k)) ^ 2 = lam k / σ (ι k) := fun k =>
    Real.sq_sqrt (div_nonneg (hlam k) (hσ _).le)
  refine ⟨ofCols E V, ?_⟩
  have q : ∀ a : Fin K → ℝ, ∑ i, σ i * dot (V i) a ^ 2 = SigregDim.sliceVar lam a := by
    intro a
    rw [sum_range hι _ fun i hi => by rw [vout i hi]; simp [dot]]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [vin, dot_smul_left, dot_unit, mul_pow, sq']
    field_simp [(hσ (ι k)).ne']
  have I : ∑ i, δ i * nsq (V i) = ∑ k, δ (ι k) / σ (ι k) * lam k := by
    rw [sum_range hι _ fun i hi => by rw [vout i hi]; simp [nsq]]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [vin, nsq_smul, nsq_unit, sq']
    ring
  rw [hC.loss_eq]
  simp only [col_ofCols hC.orth, q, I, SigregDim.objective, SigregDim.sliced]

/-- A global minimizer of a differentiable loss is a critical point. -/
lemma grad_eq_zero_of_min {ν : Measure (Fin K → ℝ)} [IsFiniteMeasure ν] (hs : ∀ᵐ a ∂ν, nsq a = 1)
    {h hp : ℝ → ℝ} (hd : ∀ x, 0 ≤ x → HasDerivAt h (hp x) x) (hm : Measurable hp) {C C0 : ℝ}
    (hC : ∀ x, 0 ≤ x → |hp x| ≤ C) (hC0 : ∀ x, 0 ≤ x → |h x| ≤ C0) {Δ S : Fin d → Fin d → ℝ}
    (hΔ : ∀ p q, Δ p q = Δ q p) {μ : ℝ} {W : Fin K → Fin d → ℝ} (hmin : IsGlobalMin ν h μ Δ S W)
    (k : Fin K) (p : Fin d) : grad ν hp μ Δ S W k p = 0 := by
  set H : Fin K → Fin d → ℝ := fun k' p' => if k' = k ∧ p' = p then 1 else 0
  have h1 := hasDerivAt_loss (S := S) hs hd hm hC hC0 hΔ μ W H
  have h2 : IsLocalMin (fun s : ℝ => loss ν h μ Δ S (W + s • H)) 0 :=
    Eventually.of_forall fun s => by simpa using hmin (W + s • H)
  have := h2.hasDerivAt_eq_zero h1
  rwa [frob_single] at this

/-- **Corollary 9, reduction.** For a rotation invariant direction law and distinct positive costs
`cᵢ = δᵢ / σᵢ`, let `ι` enumerate the `K` cheapest features. At every global minimizer `W` of the loss, with
`λₖ = n_{ι k}`: no other feature is learned, `L(W) = Σ c_{ι k} λₖ + μ S_h(λ)`, `λ` is a global minimizer of
this reduced objective, and `c_s < c_n` implies `n_n ≤ n_s`. -/
theorem cor9_reduced {ν : Measure (Fin K → ℝ)} (hrot : RotInv K ν) (hK : 0 < K) {h hp : ℝ → ℝ}
    (hd : ∀ x, 0 ≤ x → HasDerivAt h (hp x) x) (hm : Measurable hp) {C C0 : ℝ}
    (hC : ∀ x, 0 ≤ x → |hp x| ≤ C) (hC0 : ∀ x, 0 ≤ x → |h x| ≤ C0) {μ : ℝ}
    (hcom : Commuting E Δ S δ σ) (hσ : ∀ i, 0 < σ i) (hdist : ∀ i j, i ≠ j → δ i / σ i ≠ δ j / σ j)
    {ι : Fin K → Fin d} (hι : Function.Injective ι)
    (hcheap : ∀ i, i ∉ Set.range ι → ∀ k, δ (ι k) / σ (ι k) < δ i / σ i)
    {W : Fin K → Fin d → ℝ} (hmin : IsGlobalMin ν h μ Δ S W) :
    (∀ i, i ∉ Set.range ι → nvar σ E W i = 0) ∧
      loss ν h μ Δ S W = SigregDim.objective ν h (fun k => δ (ι k) / σ (ι k)) μ
        (fun k => nvar σ E W (ι k)) ∧
      SigregDim.IsMinimizer ν h (fun k => δ (ι k) / σ (ι k)) μ (fun k => nvar σ E W (ι k)) ∧
      ∀ s n, δ s / σ s < δ n / σ n → nvar σ E W n ≤ nvar σ E W s := by
  have := hrot.prob
  have hs := hrot.sphere
  have hcrit := grad_eq_zero_of_min hs hd hm hC hC0 hcom.symm hmin
  have hdist' : ∀ i j, i ≠ j → δ i * σ j ≠ δ j * σ i := fun i j hij e =>
    hdist i j hij ((div_eq_div_iff (hσ i).ne' (hσ j).ne').2 e)
  have pos : ∀ i, col W (E i) ≠ 0 → 0 < nvar σ E W i := fun i hi =>
    mul_pos (hσ i) (lt_of_le_of_ne (nsq_nonneg _) fun e => hi (eq_zero_of_nsq e.symm))
  -- no feature outside the range of `ι` is learned
  have tail : ∀ j, j ∉ Set.range ι → col W (E j) = 0 := by
    intro j hj
    by_contra hne
    have all : ∀ k, col W (E (ι k)) ≠ 0 := by
      intro k hk
      have h0 : nvar σ E W (ι k) = 0 := by simp [nvar, hk, nsq]
      have := cor9_cheapest hs hcom hσ hdist hmin j (ι k) (pos j hne) h0
      exact lt_asymm this (hcheap j hj k)
    have card := crit_card_le hs hm hC hcom.eigΔ hcom.eigS hdist' hcrit
    have sub : insert j (Finset.univ.image ι) ⊆ Finset.univ.filter fun i => col W (E i) ≠ 0 := by
      intro i hi
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact hne
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hi
        exact all k
    have := (Finset.card_le_card sub).trans card
    rw [Finset.card_insert_of_notMem (by simpa using hj), Finset.card_image_of_injective _ hι,
      Finset.card_univ, Fintype.card_fin] at this
    omega
  set lam : Fin K → ℝ := fun k => nvar σ E W (ι k) with hlam
  have lam0 : ∀ k, 0 ≤ lam k := fun k => mul_nonneg (hσ _).le (nsq_nonneg _)
  set h' : ℝ → ℝ := fun x => h (max x 0) with hh'
  have hcont : Continuous h' := by
    have : ContinuousOn h (Ici 0) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
    exact this.comp_continuous (continuous_id.max continuous_const) fun x => Set.mem_Ici.2 (le_max_right _ _)
  have obj : ∀ (c l : Fin K → ℝ), (∀ k, 0 ≤ l k) →
      SigregDim.objective ν h' c μ l = SigregDim.objective ν h c μ l := by
    intro c l hl
    have : ∀ a : Fin K → ℝ, h' (SigregDim.sliceVar l a) = h (SigregDim.sliceVar l a) := fun a => by
      simp only [hh', max_eq_left (SigregDim.sliceVar_nonneg hl a)]
    simp only [SigregDim.objective, SigregDim.sliced, this]
  -- the value of the loss at `W`
  have val : loss ν h μ Δ S W = SigregDim.objective ν h (fun k => δ (ι k) / σ (ι k)) μ lam := by
    set v : Fin K → Fin K → ℝ := fun k => col W (E (ι k)) with hv
    set r : Fin K → ℝ := fun k => √(nsq (v k)) with hr
    have r2 : ∀ k, r k ^ 2 = nsq (v k) := fun k => Real.sq_sqrt (nsq_nonneg _)
    have ho : ∀ k l, k ≠ l → dot (v k) (v l) = 0 := fun k l hkl => by
      have hne : ι k ≠ ι l := fun e => hkl (hι e)
      have := crit_orth hs hm hC (hcom.eigΔ (ι k)) (hcom.eigS (ι k)) (hcom.eigΔ (ι l)) (hcom.eigS (ι l)) hcrit
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (hdist' _ _ hne))
    have rne : ∀ k, v k ≠ 0 → r k ≠ 0 := fun k hk =>
      (Real.sqrt_pos.2 (lt_of_le_of_ne (nsq_nonneg _) fun e => hk (eq_zero_of_nsq e.symm))).ne'
    have sl : ∀ (x y : ℝ) (a b : Fin K → ℝ), dot (x • a) (y • b) = x * y * dot a b := fun x y a b => by
      rw [dot_smul_left, dot_comm, dot_smul_left, dot_comm b a]; ring
    obtain ⟨Q, hQ, -, hcol⟩ := exists_orth_ext (fun k => (r k)⁻¹ • v k) {k | v k ≠ 0} (by
      intro k hk l hl
      rw [sl]
      split_ifs with e
      · subst e
        have : dot (v k) (v k) = r k ^ 2 := by rw [r2]; simp only [dot, nsq, sq]
        rw [this]; field_simp [rne k hk]
      · rw [ho k l e, mul_zero])
    have vQ : ∀ k, v k = r k • Q k := by
      intro k
      by_cases hk : v k = 0
      · have : r k = 0 := by simp [hr, hk, nsq]
        rw [this, zero_smul, hk]
      · rw [hQ k hk, smul_smul, mul_inv_cancel₀ (rne k hk), one_smul]
    have q : ∀ a : Fin K → ℝ, ∑ i, σ i * dot (col W (E i)) a ^ 2 =
        SigregDim.sliceVar lam (fun k => dot (Q k) a) := by
      intro a
      rw [sum_range hι _ fun i hi => by rw [tail i hi]; simp [dot]]
      refine Finset.sum_congr rfl fun k _ => ?_
      have : dot (v k) a = r k * dot (Q k) a := by
        conv_lhs => rw [vQ k]
        rw [dot_smul_left]
      change σ (ι k) * dot (v k) a ^ 2 = σ (ι k) * nsq (v k) * _
      rw [this, mul_pow, r2]; ring
    have I : ∑ i, δ i * nsq (col W (E i)) = ∑ k, δ (ι k) / σ (ι k) * lam k := by
      rw [sum_range hι _ fun i hi => by rw [tail i hi]; simp [nsq]]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hlam, nvar]
      field_simp [(hσ (ι k)).ne']
    have hint : ∫ a, h (∑ i, σ i * dot (col W (E i)) a ^ 2) ∂ν = ∫ a, h (SigregDim.sliceVar lam a) ∂ν := by
      have e1 : ∀ x : Fin K → ℝ, h' (SigregDim.sliceVar lam x) = h (SigregDim.sliceVar lam x) := fun x => by
        simp only [hh', max_eq_left (SigregDim.sliceVar_nonneg lam0 x)]
      have c1 : Continuous fun x : Fin K → ℝ => h' (SigregDim.sliceVar lam x) :=
        hcont.comp (by unfold SigregDim.sliceVar; fun_prop)
      have := hrot.integral_rot hcol c1
      simp only [e1] at this
      simpa only [q] using this
    rw [hcom.loss_eq, I, hint]
    rfl
  have isMin : SigregDim.IsMinimizer ν h (fun k => δ (ι k) / σ (ι k)) μ lam := by
    refine ⟨lam0, fun l hl => ?_⟩
    obtain ⟨W', hW'⟩ := cor9_attained (ν := ν) (h := h) (μ := μ) hcom hσ hι l hl
    rw [← val, ← hW']
    exact hmin W'
  have isMin' : SigregDim.IsMinimizer ν h' (fun k => δ (ι k) / σ (ι k)) μ lam := by
    refine ⟨lam0, fun l hl => ?_⟩
    rw [obj _ _ lam0, obj _ _ hl]
    exact isMin.2 l hl
  have zero : ∀ i, i ∉ Set.range ι → nvar σ E W i = 0 := fun i hi => by
    simp [nvar, tail i hi, nsq]
  refine ⟨zero, val, isMin, fun s n hsn => ?_⟩
  by_cases hn : n ∈ Set.range ι
  · by_cases hs' : s ∈ Set.range ι
    · obtain ⟨a, rfl⟩ := hs'
      obtain ⟨b, rfl⟩ := hn
      exact SigregDim.ordering (hrot.sphereLike hK) hcont.measurable isMin' hsn
    · obtain ⟨b, rfl⟩ := hn
      exact absurd (hcheap s hs' b) (not_lt.2 hsn.le)
  · rw [zero n hn]
    exact mul_nonneg (hσ _).le (nsq_nonneg _)

/-! ## General `Σ` and `Δ` -/

/-- The identity matrix. -/
def idm (d : ℕ) : Fin d → Fin d → ℝ := fun p q => if p = q then 1 else 0

lemma invc_eq_trace (Δ : Fin d → Fin d → ℝ) (W : Fin K → Fin d → ℝ) :
    invc Δ W = Matrix.trace (Matrix.of W * Matrix.of Δ * (Matrix.of W).transpose) := by
  simp only [invc, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
    Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Data of the substitution: `R` is symmetric with inverse `Ri`. -/
structure Root (R Ri : Fin d → Fin d → ℝ) : Prop where
  symm : ∀ p q, R p q = R q p
  symmi : ∀ p q, Ri p q = Ri q p
  inv : Matrix.of R * Matrix.of Ri = 1

/-- `Γ = R⁻¹ Δ R⁻¹`. -/
noncomputable def gam (Ri Δ : Fin d → Fin d → ℝ) : Fin d → Fin d → ℝ :=
  Matrix.of.symm (Matrix.of Ri * Matrix.of Δ * Matrix.of Ri)

lemma of_bW {R : Fin d → Fin d → ℝ} (hR : ∀ p q, R p q = R q p) (W : Fin K → Fin d → ℝ) :
    Matrix.of (bW R W |> fun b => fun k p => b p k) = Matrix.of W * Matrix.of R := by
  ext k p
  simp only [Matrix.of_apply, Matrix.mul_apply, bW, col]
  exact Finset.sum_congr rfl fun q _ => by rw [hR p q]

/-- `Y = W R`. -/
noncomputable def sub (R : Fin d → Fin d → ℝ) (W : Fin K → Fin d → ℝ) : Fin K → Fin d → ℝ :=
  fun k p => bW R W p k

lemma of_sub {R : Fin d → Fin d → ℝ} (hR : ∀ p q, R p q = R q p) (W : Fin K → Fin d → ℝ) :
    Matrix.of (sub R W) = Matrix.of W * Matrix.of R := of_bW hR W

/-- **The substitution `Y = W Σ^{1/2}`.** `L_{Δ, Σ}(W) = L_{Γ, I}(W R)` with `Σ = R R`, `Γ = R⁻¹ Δ R⁻¹`. -/
theorem loss_sub {R Ri : Fin d → Fin d → ℝ} (hR : Root R Ri) (ν : Measure (Fin K → ℝ)) (h : ℝ → ℝ) (μ : ℝ)
    (Δ : Fin d → Fin d → ℝ) (W : Fin K → Fin d → ℝ) :
    loss ν h μ Δ R W = loss ν h μ (gam Ri Δ) (idm d) (sub R W) := by
  have hI : invc (gam Ri Δ) (sub R W) = invc Δ W := by
    have hri : Matrix.of Ri * Matrix.of R = 1 := mul_eq_one_comm.1 hR.inv
    have tR : (Matrix.of R).transpose = Matrix.of R := by
      ext p q; exact hR.symm q p
    rw [invc_eq_trace, invc_eq_trace, of_sub hR.symm, Matrix.transpose_mul, tR]
    have g : Matrix.of (gam Ri Δ) = Matrix.of Ri * Matrix.of Δ * Matrix.of Ri := by
      simp [gam]
    rw [g]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Matrix.of R) (Matrix.of Ri), hR.inv, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.of Ri) (Matrix.of R), hri, Matrix.one_mul]
  have hq : ∀ a : Fin K → ℝ, qf (bW (idm d) (sub R W)) a = qf (bW R W) a := by
    intro a
    have : bW (idm d) (sub R W) = bW R W := by
      funext r k
      simp [bW, col, idm, sub]
    rw [this]
  unfold loss
  rw [hI]
  simp only [hq]

lemma sub_sub {R Ri : Fin d → Fin d → ℝ} (hR : Root R Ri) (Y : Fin K → Fin d → ℝ) : sub R (sub Ri Y) = Y := by
  have h : Matrix.of (sub R (sub Ri Y)) = Matrix.of Y := by
    rw [of_sub hR.symm, of_sub hR.symmi, Matrix.mul_assoc, mul_eq_one_comm.1 hR.inv, Matrix.mul_one]
  exact Matrix.of.injective h

/-- `W` minimizes the loss exactly when `Y = W R` minimizes the loss with `Σ = I` and `Γ`. -/
theorem isGlobalMin_sub {R Ri : Fin d → Fin d → ℝ} (hR : Root R Ri) {ν : Measure (Fin K → ℝ)} {h : ℝ → ℝ}
    {μ : ℝ} {Δ : Fin d → Fin d → ℝ} {W : Fin K → Fin d → ℝ} :
    IsGlobalMin ν h μ Δ R W ↔ IsGlobalMin ν h μ (gam Ri Δ) (idm d) (sub R W) := by
  constructor
  · intro hm Y
    have := hm (sub Ri Y)
    rwa [loss_sub hR, loss_sub hR ν h μ Δ (sub Ri Y), sub_sub hR] at this
  · intro hm W'
    rw [loss_sub hR, loss_sub hR ν h μ Δ W']
    exact hm _

/-- The eigenbasis of `Γ` is a commuting case with `Σ = I`. -/
lemma commuting_id {Γ u : Fin d → Fin d → ℝ} {γ : Fin d → ℝ}
    (horth : ∀ i j, ∑ p, u i p * u j p = if i = j then 1 else 0)
    (hcomp : ∀ p q, ∑ i, u i p * u i q = if p = q then 1 else 0)
    (heig : ∀ i q, ∑ p, Γ q p * u i p = γ i * u i q) : Commuting u Γ (idm d) γ (fun _ => 1) := by
  refine ⟨horth, hcomp, heig, fun i q => ?_⟩
  simp [idm]

/-- **Corollary 9 for general `Σ = R R` and symmetric `Δ`.** With an orthonormal eigenbasis `uᵢ` of
`Γ = R⁻¹ Δ R⁻¹` with distinct positive eigenvalues `γᵢ`, the loss has a global minimizer, and at every global
minimizer, with `nᵢ = ‖W R uᵢ‖²`: no feature outside the `K` cheapest is learned, the loss equals the reduced
objective with costs `γ`, the spectrum `n_{ι k}` minimizes it, and `γ_s < γ_n` implies `n_n ≤ n_s`. -/
theorem cor9_general {ν : Measure (Fin K → ℝ)} (hrot : RotInv K ν) (hK : 0 < K) {h hp : ℝ → ℝ}
    (hd : ∀ x, 0 ≤ x → HasDerivAt h (hp x) x) (hm : Measurable hp) {C C0 : ℝ}
    (hC : ∀ x, 0 ≤ x → |hp x| ≤ C) (hC0 : ∀ x, 0 ≤ x → |h x| ≤ C0) {μ : ℝ} (hμ : 0 ≤ μ)
    {Δ R Ri u : Fin d → Fin d → ℝ} {γ : Fin d → ℝ} (hR : Root R Ri)
    (horth : ∀ i j, ∑ p, u i p * u j p = if i = j then 1 else 0)
    (hcomp : ∀ p q, ∑ i, u i p * u i q = if p = q then 1 else 0)
    (heig : ∀ i q, ∑ p, gam Ri Δ q p * u i p = γ i * u i q)
    (hγ : ∀ i, 0 < γ i) (hdist : ∀ i j, i ≠ j → γ i ≠ γ j)
    {ι : Fin K → Fin d} (hι : Function.Injective ι) (hcheap : ∀ i, i ∉ Set.range ι → ∀ k, γ (ι k) < γ i) :
    (∃ W : Fin K → Fin d → ℝ, IsGlobalMin ν h μ Δ R W) ∧
      ∀ W : Fin K → Fin d → ℝ, IsGlobalMin ν h μ Δ R W →
        (∀ i, i ∉ Set.range ι → nsq (col (sub R W) (u i)) = 0) ∧
        loss ν h μ Δ R W = SigregDim.objective ν h (fun k => γ (ι k)) μ
          (fun k => nsq (col (sub R W) (u (ι k)))) ∧
        SigregDim.IsMinimizer ν h (fun k => γ (ι k)) μ (fun k => nsq (col (sub R W) (u (ι k)))) ∧
        ∀ s n, γ s < γ n → nsq (col (sub R W) (u n)) ≤ nsq (col (sub R W) (u s)) := by
  have := hrot.prob
  have hcom := commuting_id horth hcomp heig
  have hc : ContinuousOn h (Ici 0) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  refine ⟨?_, fun W hW => ?_⟩
  · obtain ⟨Y, hY⟩ := cor9_exists (K := K) hrot.sphere hc (lo := -C0)
      (fun x hx => neg_le_of_abs_le (hC0 x hx)) hμ hcom (fun _ => one_pos) (fun i => by simpa using hγ i)
    refine ⟨sub Ri Y, (isGlobalMin_sub hR).2 ?_⟩
    rwa [sub_sub hR]
  · have := cor9_reduced hrot hK hd hm hC hC0 hcom (fun _ => one_pos)
      (fun i j hij => by simpa using hdist i j hij) hι (fun i hi k => by simpa using hcheap i hi k)
      ((isGlobalMin_sub hR).1 hW)
    simp only [nvar, one_mul, div_one] at this
    rwa [← loss_sub hR] at this

/-- **Corollary 9, cheapest features, general `Σ` and `Δ`.** -/
theorem cor9_general_cheapest {ν : Measure (Fin K → ℝ)} [IsFiniteMeasure ν] (hs : ∀ᵐ a ∂ν, nsq a = 1)
    {h : ℝ → ℝ} {μ : ℝ} {Δ R Ri u : Fin d → Fin d → ℝ} {γ : Fin d → ℝ} (hR : Root R Ri)
    (horth : ∀ i j, ∑ p, u i p * u j p = if i = j then 1 else 0)
    (hcomp : ∀ p q, ∑ i, u i p * u i q = if p = q then 1 else 0)
    (heig : ∀ i q, ∑ p, gam Ri Δ q p * u i p = γ i * u i q) (hdist : ∀ i j, i ≠ j → γ i ≠ γ j)
    {W : Fin K → Fin d → ℝ} (hW : IsGlobalMin ν h μ Δ R W) (j i : Fin d)
    (hj : 0 < nsq (col (sub R W) (u j))) (hi : nsq (col (sub R W) (u i)) = 0) : γ j < γ i := by
  have := cor9_cheapest hs (commuting_id horth hcomp heig) (fun _ => one_pos)
    (fun i j hij => by simpa using hdist i j hij) ((isGlobalMin_sub hR).1 hW) j i
    (by simpa [nvar] using hj) (by simpa [nvar] using hi)
  simpa using this

/-- Every positive definite `Σ` and symmetric `Δ` give the data of `cor9_general`: a symmetric square root `R`
of `Σ` and an orthonormal eigenbasis of `Γ = R⁻¹ Δ R⁻¹`, whose eigenvalues are positive if `Δ` is positive
definite. -/
theorem exists_root_eig {Sg Δ : Matrix (Fin d) (Fin d) ℝ} (hS : Sg.PosDef) (hΔ : Δ.IsHermitian) :
    ∃ (R Ri u : Fin d → Fin d → ℝ) (γ : Fin d → ℝ), Root R Ri ∧ Matrix.of R * Matrix.of R = Sg ∧
      (∀ i j, ∑ p, u i p * u j p = if i = j then 1 else 0) ∧
      (∀ p q, ∑ i, u i p * u i q = if p = q then 1 else 0) ∧
      (∀ i q, ∑ p, gam Ri (Matrix.of.symm Δ) q p * u i p = γ i * u i q) ∧ (Δ.PosDef → ∀ i, 0 < γ i) := by
  set U : Matrix (Fin d) (Fin d) ℝ := (hS.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) with hU
  set l := hS.isHermitian.eigenvalues with hl
  have hlp : ∀ i, 0 < l i := hS.eigenvalues_pos
  have UtU : U.transpose * U = 1 := by
    have := Unitary.coe_star_mul_self hS.isHermitian.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose] using this
  have UUt : U * U.transpose = 1 := mul_eq_one_comm.1 UtU
  have spec : Sg = U * Matrix.diagonal l * U.transpose := by
    have := hS.isHermitian.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using this
  set F : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun f => U * Matrix.diagonal f * U.transpose with hF
  have Fmul : ∀ f g, F f * F g = F (fun i => f i * g i) := by
    intro f g
    simp only [hF, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U.transpose U, UtU, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal f),
      Matrix.diagonal_mul_diagonal]
  have Ft : ∀ f, (F f).transpose = F f := fun f => by
    simp [hF, Matrix.transpose_mul, Matrix.mul_assoc]
  set R := F fun i => √(l i)
  set Ri := F fun i => (√(l i))⁻¹
  have hinv : R * Ri = 1 := by
    rw [Fmul]
    have : (fun i => √(l i) * (√(l i))⁻¹) = fun _ => (1 : ℝ) :=
      funext fun i => mul_inv_cancel₀ (Real.sqrt_pos.2 (hlp i)).ne'
    rw [this]
    simp [hF, UUt]
  have hRR : R * R = Sg := by
    rw [Fmul, spec]
    have : (fun i => √(l i) * √(l i)) = l := funext fun i => Real.mul_self_sqrt (hlp i).le
    rw [this]
  have Rit : Ri.conjTranspose = Ri := by simpa using Ft _
  set G := Ri * Δ * Ri with hG
  have hGh : G.IsHermitian := by
    have := Matrix.isHermitian_conjTranspose_mul_mul Ri hΔ
    rwa [Rit] at this
  set V : Matrix (Fin d) (Fin d) ℝ := (hGh.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) with hV
  have VtV : V.transpose * V = 1 := by
    have := Unitary.coe_star_mul_self hGh.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose] using this
  have VVt : V * V.transpose = 1 := mul_eq_one_comm.1 VtV
  have heig : ∀ i q, ∑ p, G q p * V p i = hGh.eigenvalues i * V q i := by
    intro i q
    have := congrFun (hGh.mulVec_eigenvectorBasis i) q
    simpa [Matrix.mulVec, dotProduct, hV, Matrix.IsHermitian.eigenvectorUnitary_apply] using this
  refine ⟨Matrix.of.symm R, Matrix.of.symm Ri, fun i p => V p i, hGh.eigenvalues,
    ⟨fun p q => ?_, fun p q => ?_, by simpa using hinv⟩, by simpa using hRR, fun i j => ?_, fun p q => ?_,
    fun i q => ?_, fun hD i => ?_⟩
  · exact Matrix.ext_iff.2 (show R.transpose = R from Ft _) q p
  · exact Matrix.ext_iff.2 (show Ri.transpose = Ri from Ft _) q p
  · have := Matrix.ext_iff.2 VtV i j
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  · have := Matrix.ext_iff.2 VVt p q
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  · have : gam (Matrix.of.symm Ri) (Matrix.of.symm Δ) = Matrix.of.symm G := by
      simp [gam, hG]
    rw [this]
    exact heig i q
  · have inj : Function.Injective Ri.mulVec := by
      intro x y e
      have := congrArg R.mulVec e
      simpa [Matrix.mulVec_mulVec, hinv] using this
    have : G.PosDef := by
      have := hD.conjTranspose_mul_mul_same inj
      rwa [Rit] at this
    exact hGh.posDef_iff_eigenvalues_pos.1 this i

/-! ## Proposition 4 -/

/-- `R = G - h'(0) I / K` with `G = ∫ h'(aᵀ M a) a aᵀ dν`. -/
noncomputable def Rmat (ν : Measure (Fin K → ℝ)) (hp : ℝ → ℝ) (B : Fin d → Fin K → ℝ) :
    Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun k l => (∫ a, hp (qf B a) * (a k * a l) ∂ν) - hp 0 / K * if k = l then 1 else 0

lemma quad_Rmat {ν : Measure (Fin K → ℝ)} [IsFiniteMeasure ν] (hs : ∀ᵐ a ∂ν, nsq a = 1) {hp : ℝ → ℝ}
    (hm : Measurable hp) {C : ℝ} (hC : ∀ x, 0 ≤ x → |hp x| ≤ C) (B : Fin d → Fin K → ℝ) (v : Fin K → ℝ) :
    dot v ((Rmat ν hp B).mulVec v) = gq ν hp B v - hp 0 * nsq v / K := by
  have row : ∀ k, (Rmat ν hp B).mulVec v k =
      (∫ a, hp (qf B a) * (a k * dot v a) ∂ν) - hp 0 / K * v k := by
    intro k
    have int : ∀ l, Integrable (fun a => hp (qf B a) * (a k * a l) * v l) ν := fun l =>
      (integrable_hp_mul hs hm hC B (by fun_prop : Continuous fun a : Fin K → ℝ => a k * a l)).mul_const _
    have e : ∫ a, hp (qf B a) * (a k * dot v a) ∂ν = ∑ l, (∫ a, hp (qf B a) * (a k * a l) ∂ν) * v l := by
      simp only [← integral_mul_const]
      rw [← integral_finsetSum _ fun l _ => int l]
      congr 1; funext a
      simp only [dot, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [Matrix.mulVec, dotProduct, Rmat, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, e]
    congr 1
    simp
  have : dot v ((Rmat ν hp B).mulVec v) = ∑ k, v k * (∫ a, hp (qf B a) * (a k * dot v a) ∂ν) -
      hp 0 / K * nsq v := by
    simp only [dot, row, nsq, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [this, sum_mul_gq hs hm hC]
  ring

lemma Rmat_symm (ν : Measure (Fin K → ℝ)) (hp : ℝ → ℝ) (B : Fin d → Fin K → ℝ) (k l : Fin K) :
    Rmat ν hp B k l = Rmat ν hp B l k := by
  simp only [Rmat, Matrix.of_apply, mul_comm, eq_comm]

/-- **Bounds on `R`.** `0 ⪯ R ⪯ (3 L₂ tr M / (K (K + 2))) I`, as quadratic forms. -/
theorem prop4_R {ν : Measure (Fin K → ℝ)} (hiso : Iso4 K ν) (hK : 0 < K) {hp : ℝ → ℝ} (hm : Measurable hp)
    {C : ℝ} (hC : ∀ x, 0 ≤ x → |hp x| ≤ C) (hlow : ∀ x, 0 ≤ x → hp 0 ≤ hp x) {L₂ : ℝ} (hL : 0 ≤ L₂)
    (hup : ∀ x, 0 ≤ x → hp x ≤ hp 0 + L₂ * x) (B : Fin d → Fin K → ℝ) (v : Fin K → ℝ) :
    0 ≤ dot v ((Rmat ν hp B).mulVec v) ∧
      dot v ((Rmat ν hp B).mulVec v) ≤ 3 * L₂ * trM B / (K * (K + 2)) * nsq v := by
  have := hiso.prob
  rw [quad_Rmat hiso.sphere hm hC]
  have h1 := gq_ge hiso hm hC hlow B v
  have h2 := gq_le hiso hK hm hC hL hup B v
  constructor
  · linarith
  · rw [div_mul_eq_mul_div]; linarith

/-- A symmetric matrix with `0 ⪯ A ⪯ r I` satisfies `‖A x‖² ≤ r² ‖x‖²`. -/
lemma nsq_mulVec_le {A : Matrix (Fin K) (Fin K) ℝ} (hA : ∀ k l, A k l = A l k) {r : ℝ} (hr : 0 ≤ r)
    (h0 : ∀ v, 0 ≤ dot v (A.mulVec v)) (h1 : ∀ v, dot v (A.mulVec v) ≤ r * nsq v) (x : Fin K → ℝ) :
    nsq (A.mulVec x) ≤ r ^ 2 * nsq x := by
  set y := A.mulVec x with hy
  have sym : dot x (A.mulVec y) = nsq y := by
    have : dot x (A.mulVec y) = dot y (A.mulVec x) := by
      simp only [dot, Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hA l k]; ring
    rw [this, ← hy]; simp only [dot, nsq, sq]
  have self : dot y (A.mulVec x) = nsq y := by rw [← hy]; simp only [dot, nsq, sq]
  have quad : ∀ s : ℝ, 0 ≤ dot y (A.mulVec y) * (s * s) + 2 * nsq y * s + dot x (A.mulVec x) := by
    intro s
    have h := h0 (x + s • y)
    have e : dot (x + s • y) (A.mulVec (x + s • y)) =
        dot x (A.mulVec x) + s * dot x (A.mulVec y) + s * dot y (A.mulVec x) + s * s * dot y (A.mulVec y) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul]
      simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
      have e1 : ∀ f g : Fin K → ℝ, ∑ k, f k * (s * g k) = ∑ k, s * (f k * g k) := fun f g =>
        Finset.sum_congr rfl fun _ _ => by ring
      have e2 : ∑ k, s * y k * A.mulVec x k = ∑ k, s * (y k * A.mulVec x k) :=
        Finset.sum_congr rfl fun _ _ => by ring
      have e3 : ∑ k, s * y k * (s * A.mulVec y k) = ∑ k, s * s * (y k * A.mulVec y k) :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [e1, e2, e3]; ring
    rw [e, sym, self] at h
    linarith
  have disc := discrim_le_zero quad
  unfold discrim at disc
  have b1 := h1 x
  have b2 := h1 y
  have ny := nsq_nonneg y
  have : nsq y * nsq y ≤ (r ^ 2 * nsq x) * nsq y := by
    have := mul_le_mul b2 b1 (h0 x) (mul_nonneg hr ny)
    nlinarith
  rcases eq_or_lt_of_le ny with h | h
  · rw [← h]; exact mul_nonneg (sq_nonneg _) (nsq_nonneg _)
  · exact le_of_mul_le_mul_right this h

/-- `Σ = Sᵀ S`. -/
noncomputable def Sig (S : Fin d → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (Matrix.of S).transpose * Matrix.of S

/-- The gradient flow is `Ẇ = 2 W (κ Σ - Δ) - 2 μ R W Σ`. -/
lemma neg_grad_eq {ν : Measure (Fin K → ℝ)} [IsFiniteMeasure ν] (hs : ∀ᵐ a ∂ν, nsq a = 1) {hp : ℝ → ℝ}
    (hm : Measurable hp) {C : ℝ} (hC : ∀ x, 0 ≤ x → |hp x| ≤ C) (μ : ℝ) (Δ S : Fin d → Fin d → ℝ)
    (W : Fin K → Fin d → ℝ) :
    Matrix.of (-grad ν hp μ Δ S W) =
      Matrix.of W * ((2 : ℝ) • ((-(μ * hp 0) / K) • Sig S - Matrix.of Δ)) -
        (2 * μ) • (Rmat ν hp (bW S W) * (Matrix.of W * Sig S)) := by
  set G : Matrix (Fin K) (Fin K) ℝ := Matrix.of fun k l => ∫ a, hp (qf (bW S W) a) * (a k * a l) ∂ν with hG
  have gr : Matrix.of (grad ν hp μ Δ S W) =
      (2 : ℝ) • (Matrix.of W * Matrix.of Δ) + (2 * μ) • (G * (Matrix.of W * Sig S)) := by
    ext k p
    simp only [Matrix.of_apply, grad, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    congr 1
    congr 1
    have int : ∀ l, Integrable (fun a => hp (qf (bW S W) a) * (a k * a l) * ∑ j, W l j * Sig S j p) ν :=
      fun l => (integrable_hp_mul hs hm hC _ (by fun_prop : Continuous fun a : Fin K → ℝ => a k * a l)).mul_const _
    simp only [hG, Matrix.of_apply, ← integral_mul_const]
    rw [← integral_finsetSum _ fun l _ => int l]
    congr 1; funext a
    have e' : ∑ r, sl S W a r * S r p = ∑ l, a l * (Matrix.of W * Sig S) l p := by
      have : ∀ r, sl S W a r = ∑ l, a l * (Matrix.of W * (Matrix.of S).transpose) l r := by
        intro r
        simp only [sl, wa, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      have e2 : ∀ l, (Matrix.of W * Sig S) l p = ∑ r, (Matrix.of W * (Matrix.of S).transpose) l r * S r p := by
        intro l
        rw [Sig, ← Matrix.mul_assoc, Matrix.mul_apply]
        rfl
      simp only [this, e2, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    have e : ∑ r, sl S W a r * S r p = ∑ l, a l * ∑ j, W l j * Sig S j p := by
      simpa only [Matrix.mul_apply, Matrix.of_apply] using e'
    rw [e]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have R : Rmat ν hp (bW S W) = G - (hp 0 / K) • (1 : Matrix (Fin K) (Fin K) ℝ) := by
    ext k l
    simp [Rmat, hG, Matrix.one_apply]
  have neg : Matrix.of (-grad ν hp μ Δ S W) = -Matrix.of (grad ν hp μ Δ S W) := rfl
  rw [neg, gr, R, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
  simp only [Matrix.mul_smul, Matrix.mul_sub, smul_sub, smul_smul]
  have c : 2 * μ * (hp 0 / K) = -(2 * (-(μ * hp 0) / K)) := by ring
  rw [c, neg_smul]
  abel

section Frobenius

open scoped Matrix.Norms.Frobenius

lemma fnorm_sq {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) : ‖X‖ ^ 2 = ∑ i, ∑ j, X i j ^ 2 := by
  have h0 : 0 ≤ ∑ i, ∑ j, X i j ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Matrix.frobenius_norm_def]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt h0]

lemma hasDerivAt_mat {m n : ℕ} {f : ℝ → Fin m → Fin n → ℝ} {f' : Fin m → Fin n → ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) : HasDerivAt (fun s => Matrix.of (f s)) (Matrix.of f') t := by
  let L : (Fin m → Fin n → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ := (Matrix.ofLinearEquiv ℝ).toLinearMap
  exact (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt t hf

/-- **Proposition 4.** Along the gradient flow, on an interval `[0, T]` with `tr M ≤ ε`, the distance of `W(t)`
to the linear flow `W(0) exp(2 (κ Σ - Δ) t)` is at most `C ε` with
`C = 6 μ L₂ ‖Σ‖ ‖W(0)‖ T exp(4 ‖κ Σ - Δ‖ T) / (K (K + 2))` in the Frobenius norm. -/
theorem prop4_bound {ν : Measure (Fin K → ℝ)} (hiso : Iso4 K ν) (hK : 0 < K) {h hp : ℝ → ℝ}
    (hd : ∀ x, 0 ≤ x → HasDerivAt h (hp x) x) (hm : Measurable hp) {C C0 : ℝ}
    (hC : ∀ x, 0 ≤ x → |hp x| ≤ C) (hC0 : ∀ x, 0 ≤ x → |h x| ≤ C0) (hlow : ∀ x, 0 ≤ x → hp 0 ≤ hp x)
    {L₂ : ℝ} (hL : 0 ≤ L₂) (hup : ∀ x, 0 ≤ x → hp x ≤ hp 0 + L₂ * x)
    {μ ε T : ℝ} (hμ : 0 ≤ μ) {Δ S : Fin d → Fin d → ℝ} (hΔ : ∀ p q, Δ p q = Δ q p)
    {W W' : ℝ → Fin K → Fin d → ℝ} (hW : ∀ t, HasDerivAt W (W' t) t)
    (hflow : ∀ t H, HasDerivAt (fun s : ℝ => loss ν h μ Δ S (W t + s • H)) (-frob (W' t) H) 0)
    (hsmall : ∀ t ∈ Icc 0 T, trM (bW S (W t)) ≤ ε) :
    ∀ t ∈ Icc 0 T,
      ‖Matrix.of (W t) - Matrix.of (W 0) *
          NormedSpace.exp (t • ((2 : ℝ) • ((-(μ * hp 0) / K) • Sig S - Matrix.of Δ)))‖ ≤
        6 * μ * L₂ * ‖Sig S‖ * ‖Matrix.of (W 0)‖ * T *
          exp (4 * ‖(-(μ * hp 0) / K) • Sig S - Matrix.of Δ‖ * T) / (K * (K + 2)) * ε := by
  intro t ht
  have := hiso.prob
  have hs := hiso.sphere
  have hT : 0 ≤ T := ht.1.trans ht.2
  have htr0 : ∀ B : Fin d → Fin K → ℝ, 0 ≤ trM B := fun B => Finset.sum_nonneg fun _ _ => nsq_nonneg _
  have hε : 0 ≤ ε := (htr0 _).trans (hsmall 0 ⟨le_rfl, hT⟩)
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  set A := (-(μ * hp 0) / K) • Sig S - Matrix.of Δ with hA
  set a := ‖A‖ with ha
  set r := 3 * L₂ * ε / (K * (K + 2)) with hr
  have hr0 : 0 ≤ r := by positivity
  set X : ℝ → Matrix (Fin K) (Fin d) ℝ := fun t => Matrix.of (W t) with hX
  have flowX : ∀ t, HasDerivAt X (X t * ((2 : ℝ) • A) - (2 * μ) •
      (Rmat ν hp (bW S (W t)) * (X t * Sig S))) t := by
    intro t
    have h1 := hasDerivAt_mat (hW t)
    rw [flow_eq hs hd hm hC hC0 hΔ hflow t, neg_grad_eq hs hm hC] at h1
    exact h1
  -- the norm of `W` grows at most like `exp (2 a t)`
  have normW : ∀ t ∈ Icc 0 T, ‖X t‖ ≤ ‖X 0‖ * exp (2 * a * t) := by
    set n : ℝ → ℝ := fun t => ∑ k, ∑ p, W t k p ^ 2 with hn
    have nX : ∀ t, n t = ‖X t‖ ^ 2 := fun t => (fnorm_sq (X t)).symm
    set Y : ℝ → Matrix (Fin K) (Fin d) ℝ := fun t => X t * ((2 : ℝ) • A) - (2 * μ) •
      (Rmat ν hp (bW S (W t)) * (X t * Sig S)) with hY
    have dn : ∀ t, HasDerivAt n (∑ k, ∑ p, 2 * W t k p * Y t k p) t := by
      intro t
      refine HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun p _ => ?_
      have h1 : HasDerivAt (fun s => W s k p) (Y t k p) t := by
        have e := hasDerivAt_pi.1 (hasDerivAt_pi.1 (hW t) k) p
        have : W' t k p = Y t k p := by
          have h2 := neg_grad_eq (d := d) hs hm hC μ Δ S (W t)
          rw [← flow_eq hs hd hm hC hC0 hΔ hflow t] at h2
          exact Matrix.ext_iff.2 h2 k p
        rwa [this] at e
      simpa using h1.fun_pow 2
    have bound : ∀ t, (∑ k, ∑ p, 2 * W t k p * Y t k p) ≤ 4 * a * n t := by
      intro t
      set R := Rmat ν hp (bW S (W t)) with hR
      have tr : ∀ U V : Matrix (Fin K) (Fin d) ℝ, ∑ k, ∑ p, U k p * V k p = Matrix.trace (U.transpose * V) := by
        intro U V
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.sum_comm
      have pos : 0 ≤ ∑ k, ∑ p, X t k p * (R * (X t * Sig S)) k p := by
        rw [tr]
        set Z := X t * (Matrix.of S).transpose with hZ
        have e : Matrix.trace ((X t).transpose * (R * (X t * Sig S))) = Matrix.trace (Z.transpose * (R * Z)) := by
          have : R * (X t * Sig S) = R * Z * Matrix.of S := by
            simp only [hZ, Sig, Matrix.mul_assoc]
          rw [this, ← Matrix.mul_assoc, Matrix.trace_mul_comm, hZ, Matrix.transpose_mul,
            Matrix.transpose_transpose]
          simp only [Matrix.mul_assoc]
        rw [e]
        refine Finset.sum_nonneg fun q _ => ?_
        have := (prop4_R hiso hK hm hC hlow hL hup (bW S (W t)) (fun k => Z k q)).1
        rw [← hR] at this
        simpa [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, dot, Matrix.mulVec,
          dotProduct] using this
      have lin : ∑ k, ∑ p, X t k p * (X t * A) k p ≤ a * n t := by
        have cs : ∑ k, ∑ p, X t k p * (X t * A) k p ≤ ‖X t‖ * ‖X t * A‖ := by
          have h1 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin K × Fin d))
            (fun z => X t z.1 z.2) (fun z => (X t * A) z.1 z.2)
          simp only [Fintype.sum_prod_type] at h1
          rw [← fnorm_sq, ← fnorm_sq, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h1
          exact h1
        refine cs.trans ?_
        rw [nX]
        calc ‖X t‖ * ‖X t * A‖ ≤ ‖X t‖ * (‖X t‖ * a) :=
              mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
          _ = a * ‖X t‖ ^ 2 := by ring
      have e : ∑ k, ∑ p, 2 * W t k p * Y t k p = 4 * (∑ k, ∑ p, X t k p * (X t * A) k p) -
          4 * μ * ∑ k, ∑ p, X t k p * (R * (X t * Sig S)) k p := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => ?_
        simp only [hY, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_smul, smul_eq_mul, ← hR]
        simp only [hX, Matrix.of_apply]
        ring
      rw [e]
      have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hμ) pos
      linarith
    intro t ht
    have g := growth_le (R := 4 * a) (T := T) dn (fun t _ => bound t) t ht
    have e : n 0 * exp (4 * a * t) = (‖X 0‖ * exp (2 * a * t)) ^ 2 := by
      rw [nX, mul_pow, ← exp_nat_mul]; congr 2; push_cast; ring
    rw [nX, e] at g
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (exp_pos _).le)).1 g
  -- the perturbation
  have pert : ∀ t ∈ Icc 0 T, ‖Rmat ν hp (bW S (W t)) * (X t * Sig S)‖ ≤
      r * (‖X 0‖ * exp (2 * a * T) * ‖Sig S‖) := by
    intro t ht
    set R := Rmat ν hp (bW S (W t)) with hR
    set Z := X t * Sig S with hZ
    have col : ∀ q, nsq (R.mulVec fun k => Z k q) ≤ r ^ 2 * nsq (fun k => Z k q) := by
      intro q
      refine nsq_mulVec_le (Rmat_symm _ _ _) hr0 (fun v => (prop4_R hiso hK hm hC hlow hL hup _ v).1)
        (fun v => ?_) _
      refine (prop4_R hiso hK hm hC hlow hL hup _ v).2.trans (mul_le_mul_of_nonneg_right ?_ (nsq_nonneg _))
      rw [hr]
      gcongr
      exact hsmall t ht
    have h1 : ‖R * Z‖ ^ 2 ≤ (r * ‖Z‖) ^ 2 := by
      rw [mul_pow, fnorm_sq, fnorm_sq, Finset.sum_comm, Finset.sum_comm (f := fun i j => Z i j ^ 2),
        Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ => ?_
      simpa [nsq, Matrix.mul_apply, Matrix.mulVec, dotProduct] using col q
    have h2 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr0 (norm_nonneg _))).1 h1
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ hr0)
    refine (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (normW t ht).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left ht.2 (mul_nonneg zero_le_two (norm_nonneg _))
  set b := 2 * μ * (r * (‖X 0‖ * exp (2 * a * T) * ‖Sig S‖)) with hb
  have hb0 : 0 ≤ b := by positivity
  set Z : ℝ → Matrix (Fin K) (Fin d) ℝ := fun t => X t - X 0 * NormedSpace.exp (t • ((2 : ℝ) • A)) with hZ
  have dZ : ∀ t, HasDerivAt Z (Z t * ((2 : ℝ) • A) - (2 * μ) •
      (Rmat ν hp (bW S (W t)) * (X t * Sig S))) t := by
    intro t
    have he := hasDerivAt_exp_smul_const (𝕂 := ℝ) ((2 : ℝ) • A) t
    let L : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin K) (Fin d) ℝ :=
      { toFun := fun M => X 0 * M
        map_add' := fun M N => Matrix.mul_add _ _ _
        map_smul' := fun c M => Matrix.mul_smul _ _ _ }
    have h2 : HasDerivAt (fun s : ℝ => X 0 * NormedSpace.exp (s • ((2 : ℝ) • A)))
        (X 0 * (NormedSpace.exp (t • ((2 : ℝ) • A)) * ((2 : ℝ) • A))) t :=
      (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt t he
    refine ((flowX t).sub h2).congr_deriv ?_
    simp only [hZ, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have Z0 : ‖Z 0‖ ≤ 0 := by
    simp [hZ, NormedSpace.exp_zero]
  have gw := norm_le_gronwallBound_of_norm_deriv_right_le (f := Z) (a := 0) (b := T) (δ := 0) (K := 2 * a)
    (ε := b) (fun t _ => (dZ t).continuousAt.continuousWithinAt) (fun t _ => (dZ t).hasDerivWithinAt) Z0
    (fun s hs' => by
      have hs'' : s ∈ Icc 0 T := Ico_subset_Icc_self hs'
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · refine (Matrix.frobenius_norm_mul _ _).trans (le_of_eq ?_)
        rw [norm_smul, Real.norm_two, ← ha, mul_comm]
      · rw [norm_smul, Real.norm_of_nonneg (mul_nonneg zero_le_two hμ), hb]
        exact mul_le_mul_of_nonneg_left (pert s hs'') (mul_nonneg zero_le_two hμ)) t ht
  rw [sub_zero] at gw
  have gb : gronwallBound 0 (2 * a) b t ≤ b * T * exp (2 * a * T) := by
    have mono : b * t * exp (2 * a * t) ≤ b * T * exp (2 * a * T) := by
      have := ht.1
      have h2a : 0 ≤ 2 * a := mul_nonneg zero_le_two (norm_nonneg _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left ht.2 hb0)
        (exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 h2a)) (exp_pos _).le (mul_nonneg hb0 hT)
    refine le_trans ?_ mono
    by_cases h0 : 2 * a = 0
    · simp [gronwallBound, h0]
    · have hpos : 0 < 2 * a := lt_of_le_of_ne (mul_nonneg zero_le_two (norm_nonneg _)) (Ne.symm h0)
      rw [gronwallBound_of_K_ne_0 h0]
      simp only [zero_mul, zero_add]
      have key : exp (2 * a * t) - 1 ≤ 2 * a * t * exp (2 * a * t) := by
        have h1 := add_one_le_exp (-(2 * a * t))
        have h2 := mul_le_mul_of_nonneg_right h1 (exp_pos (2 * a * t)).le
        rw [← exp_add, neg_add_cancel, exp_zero] at h2
        nlinarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      nlinarith [mul_le_mul_of_nonneg_left key hb0]
  refine (gw.trans gb).trans (le_of_eq ?_)
  have e4 : exp (4 * a * T) = exp (2 * a * T) * exp (2 * a * T) := by
    rw [← exp_add]; congr 1; ring
  rw [hb, hr, e4]
  change _ = 6 * μ * L₂ * ‖Sig S‖ * ‖X 0‖ * T * _ / _ * ε
  ring

end Frobenius

/-! ## The hypotheses can hold together -/

/-- The uniform law satisfies the moment hypothesis used for the gradient flow. -/
theorem iso4_uniLaw (hK : 0 < K) : Iso4 K (uniLaw K) := (rotInv_uniLaw hK).iso4 hK

lemma commuting_diag (δ σ : Fin d → ℝ) (hσ : ∀ i, 0 ≤ σ i) :
    Commuting (idm d) (fun p q => if p = q then δ p else 0) (fun p q => if p = q then √(σ p) else 0) δ σ := by
  refine ⟨fun i j => by simp [idm, eq_comm], fun p q => by simp [idm, eq_comm],
    fun i q => ?_, fun i q => ?_⟩
  · simp only [idm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    split_ifs with h h' h' <;> subst_vars <;> first | rfl | exact absurd rfl ‹_›
  · simp only [idm, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    by_cases h : i = q
    · subst h; simp [Real.mul_self_sqrt (hσ i)]
    · simp [Ne.symm h, h]

/-- **Non-vacuity of Corollary 3.** There are a direction law, data and a gradient flow with `h = D` that
satisfy every hypothesis of `cor3_faster`, including the rate condition and `c_s < c_n`
(`σ = (10, 1)`, `δ = (2, 1)`, `μ = 0`). -/
theorem cor3_nonvacuous :
    ∃ (Δ S : Fin 2 → Fin 2 → ℝ) (es en : Fin 2 → ℝ) (W W' : ℝ → Fin 1 → Fin 2 → ℝ) (ε : ℝ),
      (∀ p q, Δ p q = Δ q p) ∧
      (∀ q, ∑ p, Δ q p * es p = 2 * es q) ∧ (∀ q, ∑ r, S r q * ∑ p, S r p * es p = 10 * es q) ∧
      (∀ q, ∑ p, Δ q p * en p = 1 * en q) ∧ (∀ q, ∑ r, S r q * ∑ p, S r p * en p = 1 * en q) ∧
      (∀ t, HasDerivAt W (W' t) t) ∧
      (∀ t H, HasDerivAt (fun s : ℝ => loss (uniLaw 1) SigregDim.epD 0 Δ S (W t + s • H)) (-frob (W' t) H) 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, trM (bW S (W t)) ≤ ε) ∧
      0 < 10 * nsq (col (W 0) es) ∧ 0 < 1 * nsq (col (W 0) en) ∧ (2 : ℝ) / 10 < 1 / 1 := by
  set δ : Fin 2 → ℝ := ![2, 1]
  set σ : Fin 2 → ℝ := ![10, 1]
  have hcom := commuting_diag δ σ (fun i => by fin_cases i <;> simp [σ])
  set Δ : Fin 2 → Fin 2 → ℝ := fun p q => if p = q then δ p else 0
  set S : Fin 2 → Fin 2 → ℝ := fun p q => if p = q then √(σ p) else 0
  set W : ℝ → Fin 1 → Fin 2 → ℝ := fun t _ p => exp (-(2 * δ p) * t)
  set W' : ℝ → Fin 1 → Fin 2 → ℝ := fun t _ p => exp (-(2 * δ p) * t) * -(2 * δ p)
  have hW : ∀ t, HasDerivAt W (W' t) t := by
    intro t
    refine hasDerivAt_pi.2 fun _ => hasDerivAt_pi.2 fun p => ?_
    change HasDerivAt (fun s => exp (-(2 * δ p) * s)) (exp (-(2 * δ p) * t) * -(2 * δ p)) t
    simpa using ((hasDerivAt_id t).const_mul (-(2 * δ p))).exp
  have hc : Continuous fun t => trM (bW S (W t)) := by
    unfold trM nsq bW col
    simp only [W]
    fun_prop
  obtain ⟨ε, hε⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨Δ, S, idm 2 0, idm 2 1, W, W', ε, hcom.symm, hcom.eigΔ 0, hcom.eigS 0, hcom.eigΔ 1,
    hcom.eigS 1, hW, fun t H => ?_, fun t ht => (le_abs_self _).trans (hε t ht), ?_, ?_, by norm_num⟩
  · have iso := iso4_uniLaw (K := 1) one_pos
    have := iso.prob
    have h1 := hasDerivAt_loss (ν := uniLaw 1) (S := S) iso.sphere (fun x hx => SigregDim.hasDerivAt_epD hx)
      measurable_epD' (fun x hx => SigregDim.abs_epD'_le hx) (fun x hx => SigregDim.abs_epD_le hx)
      hcom.symm 0 (W t) H
    refine h1.congr_deriv ?_
    simp only [frob, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => ?_
    simp only [grad, mul_zero, zero_mul, add_zero, Δ, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      W, W']
    ring
  · simp [col, nsq, W, idm]
  · simp [col, nsq, W, idm]

/-- **Non-vacuity of Corollary 9 and Proposition 4.** With `K = 1`, `d = 2`, the uniform law,
`h(x) = e^{-x}`, `μ = 10`, `Σ = I` and costs `(1, 2)`, a global minimizer exists and learns one feature and
not the other. -/
theorem cor9_nonvacuous :
    ∃ (Δ S : Fin 2 → Fin 2 → ℝ) (W : Fin 1 → Fin 2 → ℝ),
      Commuting (idm 2) Δ S ![1, 2] (fun _ => 1) ∧
      IsGlobalMin (uniLaw 1) (fun x => exp (-x)) 10 Δ S W ∧
      0 < nvar (fun _ => 1) (idm 2) W 0 ∧ nvar (fun _ => 1) (idm 2) W 1 = 0 := by
  have hcom := commuting_diag (d := 2) ![1, 2] (fun _ => 1) (fun _ => zero_le_one)
  set Δ : Fin 2 → Fin 2 → ℝ := fun p q => if p = q then (![1, 2] : Fin 2 → ℝ) p else 0
  set S : Fin 2 → Fin 2 → ℝ := fun p q => if p = q then √((fun _ => (1 : ℝ)) p) else 0
  have hrot := rotInv_uniLaw (K := 1) one_pos
  have := hrot.prob
  have hdist : ∀ i j : Fin 2, i ≠ j → (![1, 2] : Fin 2 → ℝ) i / 1 ≠ (![1, 2] : Fin 2 → ℝ) j / 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  obtain ⟨W, hW⟩ := cor9_exists (K := 1) (ν := uniLaw 1) hrot.sphere (h := fun x => exp (-x))
    (by fun_prop) (lo := 0) (fun x _ => (exp_pos _).le) (μ := 10) (by norm_num) hcom (fun _ => one_pos)
    (fun i => by fin_cases i <;> simp)
  have val : ∀ V : Fin 2 → Fin 1 → ℝ, loss (uniLaw 1) (fun x => exp (-x)) 10 Δ S (ofCols (idm 2) V) =
      V 0 0 ^ 2 + 2 * V 1 0 ^ 2 + 10 * exp (-(V 0 0 ^ 2 + V 1 0 ^ 2)) := by
    intro V
    rw [hcom.loss_eq]
    simp only [col_ofCols hcom.orth]
    have e : ∀ᵐ a ∂uniLaw 1, exp (-∑ i : Fin 2, 1 * dot (V i) a ^ 2) = exp (-(V 0 0 ^ 2 + V 1 0 ^ 2)) := by
      filter_upwards [hrot.sphere] with a ha
      simp [dot, Fin.sum_univ_two, mul_pow, sq_one_of_one ha]
    rw [integral_congr_ae e]
    simp [nsq, Fin.sum_univ_two]
  have ex : ∃ j : Fin 2, 0 < nvar (fun _ => 1) (idm 2) W j := by
    by_contra hcon
    push Not at hcon
    have c0 : ∀ j, col W (idm 2 j) = 0 := fun j =>
      eq_zero_of_nsq (le_antisymm (by simpa [nvar] using hcon j) (nsq_nonneg _))
    have l0 : loss (uniLaw 1) (fun x => exp (-x)) 10 Δ S W = 10 := by
      rw [hcom.loss_eq]
      simp [c0, nsq, dot]
    have := hW (ofCols (idm 2) ![fun _ => 1, fun _ => 0])
    rw [l0, val] at this
    have e1 : exp (-1) < 1 / 2 := by
      rw [exp_neg, one_div]
      exact inv_strictAnti₀ two_pos (by linarith [exp_one_gt_d9])
    norm_num at this
    linarith
  obtain ⟨j, hj⟩ := ex
  have other : ∃ i : Fin 2, nvar (fun _ => 1) (idm 2) W i = 0 := by
    have hcrit := grad_eq_zero_of_min (ν := uniLaw 1) hrot.sphere (h := fun x => exp (-x))
      (hp := fun x => -exp (-x)) (fun x _ => by simpa using (hasDerivAt_neg x).exp) (by fun_prop)
      (C := 1) (C0 := 1)
      (fun x hx => by rw [abs_neg, abs_of_pos (exp_pos _)]; exact exp_le_one_iff.2 (by linarith))
      (fun x hx => by rw [abs_of_pos (exp_pos _)]; exact exp_le_one_iff.2 (by linarith)) hcom.symm hW
    have card := crit_card_le (ν := uniLaw 1) hrot.sphere (hp := fun x => -exp (-x)) (by fun_prop) (C := 1)
      (fun x hx => by rw [abs_neg, abs_of_pos (exp_pos _)]; exact exp_le_one_iff.2 (by linarith))
      hcom.eigΔ hcom.eigS (fun i j hij => by simpa using hdist i j hij) hcrit
    by_contra hcon
    push Not at hcon
    have : (Finset.univ.filter fun i : Fin 2 => col W (idm 2 i) ≠ 0) = Finset.univ := by
      refine Finset.filter_true_of_mem fun i _ h => hcon i ?_
      simp [nvar, h, nsq]
    rw [this] at card
    simp at card
  obtain ⟨i, hi⟩ := other
  have lt := cor9_cheapest hrot.sphere hcom (fun _ => one_pos) hdist hW j i hj hi
  have : j = 0 ∧ i = 1 := by
    revert lt
    fin_cases i <;> fin_cases j <;> norm_num
  exact ⟨Δ, S, W, hcom, hW, this.1 ▸ hj, this.2 ▸ hi⟩

/-- **Non-vacuity of Proposition 4.** A nonzero gradient flow with `μ > 0` satisfying its hypotheses: the
constant flow at a nonzero global minimizer. -/
theorem prop4_nonvacuous :
    ∃ (Δ S : Fin 2 → Fin 2 → ℝ) (W : Fin 1 → Fin 2 → ℝ), (∀ p q, Δ p q = Δ q p) ∧ W ≠ 0 ∧
      (∀ t : ℝ, HasDerivAt (fun _ : ℝ => W) 0 t) ∧
      (∀ H, HasDerivAt (fun s : ℝ => loss (uniLaw 1) SigregDim.epD 0 Δ S (0 + s • H)) (-frob 0 H) 0) ∧
      IsGlobalMin (uniLaw 1) (fun x => exp (-x)) 10 Δ S W ∧
      (∀ H, HasDerivAt (fun s : ℝ => loss (uniLaw 1) (fun x => exp (-x)) 10 Δ S (W + s • H)) (-frob 0 H) 0) := by
  obtain ⟨Δ, S, W, hcom, hW, h0, -⟩ := cor9_nonvacuous
  have hrot := rotInv_uniLaw (K := 1) one_pos
  have := hrot.prob
  have dexp : ∀ x : ℝ, 0 ≤ x → HasDerivAt (fun x => exp (-x)) (-exp (-x)) x :=
    fun x _ => by simpa using (hasDerivAt_neg x).exp
  have b1 : ∀ x : ℝ, 0 ≤ x → |-exp (-x)| ≤ 1 := fun x hx => by
    rw [abs_neg, abs_of_pos (exp_pos _)]; exact exp_le_one_iff.2 (by linarith)
  have b0 : ∀ x : ℝ, 0 ≤ x → |exp (-x)| ≤ 1 := fun x hx => by
    rw [abs_of_pos (exp_pos _)]; exact exp_le_one_iff.2 (by linarith)
  have hcrit := grad_eq_zero_of_min (ν := uniLaw 1) hrot.sphere (hp := fun x => -exp (-x)) dexp
    (by fun_prop) b1 b0 hcom.symm hW
  refine ⟨Δ, S, W, hcom.symm, fun e => ?_, fun t => hasDerivAt_const t W, fun H => ?_, hW, fun H => ?_⟩
  · rw [e] at h0; simp [nvar, col, nsq] at h0
  · have h1 := hasDerivAt_loss (ν := uniLaw 1) (S := S) hrot.sphere (fun x hx => SigregDim.hasDerivAt_epD hx)
      measurable_epD' (fun x hx => SigregDim.abs_epD'_le hx) (fun x hx => SigregDim.abs_epD_le hx)
      hcom.symm 0 0 H
    refine h1.congr_deriv ?_
    simp [frob, grad]
  · have h1 := hasDerivAt_loss (ν := uniLaw 1) (S := S) hrot.sphere (hp := fun x => -exp (-x)) dexp (by fun_prop) b1 b0
      hcom.symm 10 W H
    refine h1.congr_deriv ?_
    simp [frob, hcrit]

/-- **Non-vacuity of Corollary 9 for general `Σ`.** Data satisfying the hypotheses of `cor9_general`. -/
theorem cor9_general_nonvacuous :
    ∃ (Δ R Ri u : Fin 2 → Fin 2 → ℝ) (γ : Fin 2 → ℝ) (ι : Fin 1 → Fin 2), Root R Ri ∧
      (∀ i j, ∑ p, u i p * u j p = if i = j then 1 else 0) ∧
      (∀ p q, ∑ i, u i p * u i q = if p = q then 1 else 0) ∧
      (∀ i q, ∑ p, gam Ri Δ q p * u i p = γ i * u i q) ∧ (∀ i, 0 < γ i) ∧ (∀ i j, i ≠ j → γ i ≠ γ j) ∧
      Function.Injective ι ∧ (∀ i, i ∉ Set.range ι → ∀ k, γ (ι k) < γ i) := by
  have hcom := commuting_diag (d := 2) ![1, 2] (fun _ => 1) (fun _ => zero_le_one)
  have one : Matrix.of (idm 2) = 1 := by
    ext p q; simp [idm, Matrix.one_apply]
  have g : ∀ Δ : Fin 2 → Fin 2 → ℝ, gam (idm 2) Δ = Δ := fun Δ => by
    simp [gam, one]
  have sym : ∀ p q, idm 2 p q = idm 2 q p := fun p q => by simp [idm, eq_comm]
  refine ⟨fun p q => if p = q then (![1, 2] : Fin 2 → ℝ) p else 0, idm 2, idm 2, idm 2, ![1, 2], fun _ => 0,
    ⟨sym, sym, by rw [one, Matrix.one_mul]⟩, hcom.orth, hcom.comp, fun i q => by rw [g]; exact hcom.eigΔ i q,
    fun i => by fin_cases i <;> simp, fun i j => by fin_cases i <;> fin_cases j <;> simp,
    fun a b _ => Subsingleton.elim a b, fun i hi k => ?_⟩
  fin_cases i
  · exact absurd ⟨0, rfl⟩ hi
  · simp

end LejepaDyn
