import NcConv.Scalar
import NcConv.NullSet
import NcConv.IsoConv

/-!
# Open basins, the constant column space and the orbit of equilibria

* `basin_S2_open`: for scalar input and `Δ > 0` the starts whose solutions converge to a point of `S₂` form an
  open set.
* `thm2_full`: every solution converges to the origin, a point of `S₁` or a point of `S₂`; the starts of the
  `S₁` case form a Lebesgue null set, the two other sets of starts are open.
* `thm7_full`: isotropic data, `τ` of either sign: convergence, the form of the limit, and the null set for `r₁`.
* `colspace_const`: on the balanced set the column space of the encoder is constant.
* `orbit_dim`, `orbit_dim_sg`: the tangent space of the orthogonal orbit of an equilibrium.
-/

set_option linter.unusedSectionVars false

open Matrix Filter Topology Set MeasureTheory

namespace NcConv
namespace Rest

open SelfPred

/-! ## A forward invariant neighbourhood of `S₂` -/

section Trap

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `a ⬝ B a`. -/
def sb (x : St n) : ℝ := x.1 ⬝ᵥ bv x

/-- `Bᵀ B a`. -/
def btb (x : St n) : n → ℝ := fun i => ∑ k, x.2 k i * bv x k

/-- The derivative of `a ⬝ B a` along the field. -/
def dsb (rho tau lam : ℝ) (x : St n) : ℝ :=
  -(3 * rho * qq x * sb x) - 3 * lam * sb x + tau * qq x ^ 2 + tau * (cv x ⬝ᵥ (bv x + cv x))
    - rho * ((btb x - qq x • x.1) ⬝ᵥ (bv x + cv x))

/-- The derivative of `|a|²` along the field. -/
def dqq (rho tau lam : ℝ) (x : St n) : ℝ :=
  2 * (-rho * (bv x ⬝ᵥ bv x) + tau * sb x - lam * qq x)

/-- The derivative of `a ⬝ B a - u₀ |a|³` along the field. -/
noncomputable def dh (rho tau lam u0 : ℝ) (x : St n) : ℝ :=
  dsb rho tau lam x - u0 * (3 / 2 * Real.sqrt (qq x) * dqq rho tau lam x)

lemma cont_qq : Continuous fun y : St n => qq y := by unfold qq dotProduct; fun_prop
lemma cont_dd : Continuous fun y : St n => dd y := by unfold dd Dm; fun_prop
lemma cont_sb : Continuous fun y : St n => sb y := by unfold sb bv dotProduct; fun_prop
lemma cont_dh (rho tau lam u0 : ℝ) : Continuous fun y : St n => dh rho tau lam u0 y := by
  unfold dh dsb dqq sb btb qq bv cv dotProduct
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fun_prop

lemma d_sb {rho tau lam t : ℝ} {s : Set ℝ} {x : ℝ → St n}
    (h : HasDerivWithinAt x (vf rho tau lam (x t)) s t) :
    HasDerivWithinAt (fun u => sb (x u)) (dsb rho tau lam (x t)) s t := by
  have hd : HasDerivWithinAt (fun u => sb (x u))
      (∑ i, ((vf rho tau lam (x t)).1 i * bv (x t) i + (x t).1 i *
        ∑ j, ((vf rho tau lam (x t)).2 i j * (x t).1 j + (x t).2 i j * (vf rho tau lam (x t)).1 j))) s t :=
    HasDerivWithinAt.fun_sum fun i _ => (d_a h i).fun_mul
      (HasDerivWithinAt.fun_sum fun j _ => (d_B h i j).fun_mul (d_a h j))
  refine hd.congr_deriv ?_
  generalize x t = y
  set f := (vf rho tau lam y).1 with hf
  have e1 : ∑ i, (f i * bv y i + y.1 i *
      ∑ j, ((vf rho tau lam y).2 i j * y.1 j + y.2 i j * f j))
      = f ⬝ᵥ (bv y + cv y) + ∑ i, y.1 i * ∑ j, (vf rho tau lam y).2 i j * y.1 j := by
    have c : ∑ i, y.1 i * ∑ j, y.2 i j * f j = f ⬝ᵥ cv y := by
      simp only [dotProduct, cv, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [dotProduct_add, ← c]
    simp only [dotProduct, Finset.sum_add_distrib, mul_add]
    ring
  have hfv : f = -(rho • btb y - tau • cv y + lam • y.1) := by
    funext i
    have : ∑ k, y.2 k i * Rv rho tau y k = rho * btb y i - tau * cv y i := by
      simp only [Rv, btb, cv, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [hf, vf, this, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have e2 : ∑ i, y.1 i * ∑ j, (vf rho tau lam y).2 i j * y.1 j
      = -((rho * sb y - tau * qq y) * qq y) - lam * sb y := by
    have inner : ∀ i, ∑ j, (vf rho tau lam y).2 i j * y.1 j = -(Rv rho tau y i * qq y) - lam * bv y i := by
      intro i
      simp only [vf, qq, bv, dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have : y.1 ⬝ᵥ Rv rho tau y = rho * sb y - tau * qq y := by
      simp only [sb, qq, Rv, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [← this]
    simp only [inner, sb, dotProduct, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e3 : btb y ⬝ᵥ (bv y + cv y) = qq y * (sb y + y.1 ⬝ᵥ cv y)
      + (btb y - qq y • y.1) ⬝ᵥ (bv y + cv y) := by
    rw [sub_dotProduct, smul_dotProduct, dotProduct_add y.1, smul_eq_mul, sb]; ring
  have e4 : y.1 ⬝ᵥ cv y = sb y := a_cv y
  have e5 : y.1 ⬝ᵥ (bv y + cv y) = 2 * sb y := by
    rw [dotProduct_add, e4, sb]; ring
  rw [e1, e2, hfv]
  rw [neg_dotProduct, add_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct,
    smul_dotProduct, e3, e4, e5, dsb]
  simp only [smul_eq_mul]
  ring

/-- On the balanced set `Bᵀ a` is parallel to `a`, and `a ⬝ B a - u₀ |a|³` increases through its zeros. -/
lemma dh_pos_balanced {rho tau lam u0 : ℝ} (htau : 0 < tau) (hu : u0 ^ 2 < 1) {x : St n}
    (hq : 0 < qq x) (hs : sb x = u0 * (qq x * Real.sqrt (qq x))) (hd : dd x = 0) :
    0 < dh rho tau lam u0 x := by
  have hD : ∀ i j, Dm x i j = 0 := by
    intro i j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)).1 hd i (Finset.mem_univ i)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).1 h1 j (Finset.mem_univ j)
    exact abs_eq_zero.1 h2
  set c := sb x / qq x with hc
  set v := cv x - c • x.1 with hv
  have hav : x.1 ⬝ᵥ v = 0 := by
    have e : x.1 ⬝ᵥ x.1 = qq x := rfl
    have e4 : x.1 ⬝ᵥ cv x = sb x := a_cv x
    rw [hv, dotProduct_sub, dotProduct_smul, e4, e, smul_eq_mul, hc, div_mul_cancel₀ _ hq.ne', sub_self]
  set Bv : n → ℝ := fun i => ∑ j, x.2 i j * v j with hBv
  have hB0 : Bv = 0 := by
    have := norm_Bv x v
    rw [hav] at this
    simp only [hD, zero_mul, Finset.sum_const_zero, mul_zero, zero_pow two_ne_zero, add_zero] at this
    exact dotProduct_self_eq_zero.1 this
  have hvc : v ⬝ᵥ cv x = 0 := by
    have : v ⬝ᵥ cv x = x.1 ⬝ᵥ Bv := by
      simp only [dotProduct, cv, hBv, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [this, hB0, dotProduct_zero]
  have hv0 : v = 0 := by
    refine dotProduct_self_eq_zero.1 ?_
    conv_lhs => arg 2; rw [hv]
    rw [dotProduct_sub, dotProduct_smul, hvc, dotProduct_comm v x.1, hav]; simp
  have hcv : cv x = c • x.1 := sub_eq_zero.1 (hv ▸ hv0)
  have hbtb : btb x - qq x • x.1 = 0 := by
    funext i
    have : btb x i - qq x * x.1 i = ∑ j, Dm x i j * x.1 j := by
      have e1 : btb x i = ∑ j, (∑ k, x.2 k i * x.2 k j) * x.1 j := by
        simp only [btb, bv, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      have e2 : qq x * x.1 i = ∑ j, x.1 i * x.1 j * x.1 j := by
        simp only [qq, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e1, e2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [Dm]; ring
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, this, hD, zero_mul,
      Finset.sum_const_zero]
  have hbb : bv x ⬝ᵥ bv x = qq x ^ 2 := by
    rw [bb_eq]; simp [aDa, hD]
  have e4 : x.1 ⬝ᵥ bv x = sb x := rfl
  have e6 : x.1 ⬝ᵥ x.1 = qq x := rfl
  have hcvs : cv x ⬝ᵥ (bv x + cv x) = 2 * (c * sb x) := by
    rw [hcv, smul_dotProduct, dotProduct_add, dotProduct_smul, e4, e6, smul_eq_mul, smul_eq_mul, hc,
      div_mul_cancel₀ _ hq.ne']
    ring
  set r := Real.sqrt (qq x) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hq
  have hr2 : qq x = r ^ 2 := (Real.sq_sqrt hq.le).symm
  have hcr : c = u0 * r := by
    rw [hc, hs, div_eq_iff hq.ne']; ring
  have key : dh rho tau lam u0 x = tau * r ^ 4 * (1 - u0 ^ 2) := by
    rw [dh, dsb, dqq, hbtb, zero_dotProduct, hcvs, hbb, hcr, hs, ← hr, hr2]; ring
  rw [key]
  have : 0 < 1 - u0 ^ 2 := by linarith
  positivity

/-- A thickening of the balanced set on which `a ⬝ B a = u₀ |a|³` is still crossed upwards. -/
lemma exists_delta {rho tau lam u0 m Q : ℝ} (htau : 0 < tau) (hu : u0 ^ 2 < 1) (hm : 0 < m) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ ∀ x : St n, m ^ 2 ≤ qq x → qq x ≤ Q →
      sb x = u0 * (qq x * Real.sqrt (qq x)) → dd x ≤ δ → 0 < dh rho tau lam u0 x := by
  set K : Set (St n) := {x | m ^ 2 ≤ qq x ∧ qq x ≤ Q ∧ sb x = u0 * (qq x * Real.sqrt (qq x)) ∧ dd x ≤ 1
    ∧ dh rho tau lam u0 x ≤ 0} with hK
  have hcl : IsClosed K := by
    refine (isClosed_le continuous_const cont_qq).inter ((isClosed_le cont_qq continuous_const).inter
      ((isClosed_eq cont_sb ?_).inter ((isClosed_le cont_dd continuous_const).inter
        (isClosed_le (cont_dh _ _ _ _) continuous_const))))
    exact continuous_const.mul (cont_qq.mul cont_qq.sqrt)
  have hcpt : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded hcl ?_
    refine (Metric.isBounded_closedBall (x := (0 : St n)) (r := Real.sqrt (Q + 1))).subset ?_
    rintro x ⟨_, h2, _, h4, _⟩
    rw [mem_closedBall_zero_iff]
    refine norm_le_of (Real.sqrt_nonneg _) (fun i => Real.abs_le_sqrt ?_) (fun i j => Real.abs_le_sqrt ?_)
    · have : x.1 i ^ 2 ≤ qq x := sq_le_dot x.1 i
      linarith
    · have := entry_sq_le x i j
      linarith
  rcases K.eq_empty_or_nonempty with h0 | hne
  · refine ⟨1, one_pos, le_rfl, fun x h1 h2 h3 h4 => ?_⟩
    by_contra h5
    have : x ∈ K := ⟨h1, h2, h3, h4, not_lt.1 h5⟩
    rw [h0] at this; exact this
  obtain ⟨z, hz, hmin⟩ := hcpt.exists_isMinOn hne cont_dd.continuousOn
  have hz0 : 0 < dd z := by
    refine lt_of_le_of_ne (dd_nonneg _) fun h => ?_
    obtain ⟨h1, _, h3, _, h5⟩ := hz
    exact absurd h5 (not_le.2 (dh_pos_balanced htau hu ((pow_pos hm 2).trans_le h1) h3 h.symm))
  refine ⟨min 1 (dd z / 2), lt_min one_pos (half_pos hz0), min_le_left _ _, fun x h1 h2 h3 h4 => ?_⟩
  by_contra h5
  have : x ∈ K := ⟨h1, h2, h3, h4.trans (min_le_left _ _), not_lt.1 h5⟩
  have h6 : dd z ≤ dd x := hmin this
  have h7 := h4.trans (min_le_right _ _)
  linarith

/-- A function that vanishes at `t > 0` with positive derivative is negative somewhere before `t`. -/
lemma neg_before {f : ℝ → ℝ} {f' t : ℝ} (ht : 0 < t) (h : HasDerivAt f f' t) (h0 : f t = 0) (hf : 0 < f') :
    ∃ s, 0 ≤ s ∧ s < t ∧ f s < 0 := by
  have h1 : Tendsto (slope f t) (𝓝[<] t) (𝓝 f') :=
    (hasDerivAt_iff_tendsto_slope.1 h).mono_left (nhdsWithin_mono _ fun s hs => ne_of_lt hs)
  have h2 := h1.eventually (lt_mem_nhds hf)
  have h3 : ∀ᶠ s in 𝓝[<] t, s ∈ Ioo 0 t := Ioo_mem_nhdsLT ht
  obtain ⟨s, hs, hs0, hst⟩ := (h2.and h3).exists
  refine ⟨s, hs0.le, hst, ?_⟩
  rw [slope_def_field, h0, sub_zero] at hs
  by_contra hc
  exact absurd hs (not_lt.2 (div_nonpos_of_nonneg_of_nonpos (not_lt.1 hc) (by linarith)))

set_option maxHeartbeats 1600000 in
/-- **Trapping region**, `τ > 0`: an open set containing every point of `S₂`, from which every solution converges
to a point of `S₂`. -/
lemma trap_pos {rho tau lam : ℝ} (hrho : 0 < rho) (hlam : 0 < lam) (htau : 0 < tau)
    (hD : 0 < tau ^ 2 - 4 * rho * lam) :
    let r2 := (tau + Real.sqrt (tau ^ 2 - 4 * rho * lam)) / (2 * rho)
    ∃ W : Set (St n), IsOpen W ∧
      (∀ e : n → ℝ, e ⬝ᵥ e = 1 → ((r2 • e, fun i j => r2 * e i * e j) : St n) ∈ W) ∧
      ∀ x, IsSolV rho tau lam x → x 0 ∈ W →
        ∃ e : n → ℝ, e ⬝ᵥ e = 1 ∧ Tendsto x atTop (𝓝 (r2 • e, fun i j => r2 * e i * e j)) := by
  intro r2
  set d := Real.sqrt (tau ^ 2 - 4 * rho * lam) with hd
  have hd0 : 0 < d := Real.sqrt_pos.2 hD
  have hd2 : d ^ 2 = tau ^ 2 - 4 * rho * lam := Real.sq_sqrt hD.le
  have hdt : d < tau := by
    rw [hd, Real.sqrt_lt' htau]; nlinarith [mul_pos hrho hlam]
  set m := tau / (2 * rho) with hm
  have hm0 : 0 < m := by positivity
  have hr2 : r2 = m + d / (2 * rho) := by simp only [r2, hm, ← hd]; ring
  have hmr : m < r2 := by rw [hr2]; have : 0 < d / (2 * rho) := by positivity
                          linarith
  have hr20 : 0 < r2 := hm0.trans hmr
  set c := tau * m - rho * m ^ 2 - lam with hc
  have hcd : c = d ^ 2 / (4 * rho) := by
    rw [hc, hm, hd2]; field_simp; ring
  have hc0 : 0 < c := by rw [hcd]; positivity
  have hcm : c < tau * m := by
    rw [hc]; nlinarith [mul_pos hrho (pow_pos hm0 2)]
  set u0 := 1 - c / (2 * (tau * m)) with hu0
  have htm : 0 < tau * m := mul_pos htau hm0
  have hfrac : 0 < c / (2 * (tau * m)) ∧ c / (2 * (tau * m)) < 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]; linarith
  have hu00 : 0 < u0 := by rw [hu0]; linarith [hfrac.2]
  have hu01 : u0 < 1 := by rw [hu0]; linarith [hfrac.1]
  have hu2 : u0 ^ 2 < 1 := by nlinarith
  have hq' : tau * u0 * m - rho * m ^ 2 - lam = c / 2 := by
    have : tau * u0 * m = tau * m - c / 2 := by
      rw [hu0]; field_simp
    rw [this, hc]; ring
  set Qb := r2 ^ 2 + 1 + 3 + tau ^ 2 / rho ^ 2 + 1 with hQb
  obtain ⟨δ0, hδ0, hδ1, hδ⟩ := exists_delta (n := n) (rho := rho) (lam := lam) (Q := Qb) htau hu2 hm0
  set δ := min δ0 (c / (4 * rho)) with hδdef
  have hδpos : 0 < δ := lt_min hδ0 (by positivity)
  set W : Set (St n) := {x | m ^ 2 < qq x ∧ u0 * (qq x * Real.sqrt (qq x)) < sb x ∧ dd x < δ
    ∧ qq x < r2 ^ 2 + 1} with hW
  refine ⟨W, ?_, ?_, ?_⟩
  · refine (isOpen_lt continuous_const cont_qq).inter ((isOpen_lt ?_ cont_sb).inter
      ((isOpen_lt cont_dd continuous_const).inter (isOpen_lt cont_qq continuous_const)))
    exact continuous_const.mul (cont_qq.mul cont_qq.sqrt)
  · intro e he
    set p : St n := (r2 • e, fun i j => r2 * e i * e j) with hp
    have hq : qq p = r2 ^ 2 := by
      simp only [qq, hp, smul_dotProduct, dotProduct_smul, he, smul_eq_mul, mul_one, sq]
    have hbv : bv p = r2 ^ 2 • e := by
      funext i
      have : ∑ j, r2 * e i * e j * (r2 * e j) = r2 ^ 2 * e i * (e ⬝ᵥ e) := by
        rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      simp only [bv, hp, Pi.smul_apply, smul_eq_mul, this, he, mul_one]
    have hsb : sb p = r2 ^ 3 := by
      rw [sb, hbv]
      simp only [hp, smul_dotProduct, dotProduct_smul, he, smul_eq_mul]; ring
    have hdd : dd p = 0 := by
      have : ∀ i j, Dm p i j = 0 := by
        intro i j
        have : ∑ k, r2 * e k * e i * (r2 * e k * e j) = r2 ^ 2 * e i * e j * (e ⬝ᵥ e) := by
          rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        simp only [Dm, hp, Pi.smul_apply, smul_eq_mul, this, he]; ring
      simp [dd, this]
    refine ⟨?_, ?_, by rw [hdd]; exact hδpos, by rw [hq]; linarith⟩
    · rw [hq]; exact pow_lt_pow_left₀ hmr hm0.le two_ne_zero
    · rw [hq, hsb, Real.sqrt_sq hr20.le]
      have := mul_lt_mul_of_pos_right hu01 (pow_pos hr20 3)
      linear_combination this
  · intro x hx hx0
    obtain ⟨h1, h2, h3, h4⟩ := hx0
    have hdd : ∀ t, 0 ≤ t → dd (x t) < δ := fun t ht => (dd_le hlam.le (hx.traj t) ⟨ht, le_rfl⟩).trans_lt h3
    have hqQ : ∀ t, 0 ≤ t → qq (x t) ≤ Qb := by
      intro t ht
      refine (qq_le hrho hlam (hx.traj t) ⟨ht, le_rfl⟩).trans ?_
      have : dd (x 0) ≤ 1 := h3.le.trans ((min_le_left _ _).trans hδ1)
      rw [Mq, hQb]; linarith
    set f1 : ℝ → ℝ := fun t => qq (x t) - m ^ 2 with hf1
    set f2 : ℝ → ℝ := fun t => sb (x t) - u0 * (qq (x t) * Real.sqrt (qq (x t))) with hf2
    have hstay : ∀ t, 0 ≤ t → 0 < f1 t ∧ 0 < f2 t := by
      intro T hT
      by_contra hbad
      set S : Set ℝ := Icc 0 T ∩ (fun t => min (f1 t) (f2 t)) ⁻¹' Iic 0 with hS
      have hcont : ContinuousOn (fun t => min (f1 t) (f2 t)) (Icc 0 T) := by
        have hxc : ContinuousOn x (Icc 0 T) := hx.cont.mono Icc_subset_Ici_self
        have c1 : Continuous fun y : St n => min (qq y - m ^ 2) (sb y - u0 * (qq y * Real.sqrt (qq y))) :=
          (cont_qq.sub continuous_const).min
            (cont_sb.sub (continuous_const.mul (cont_qq.mul cont_qq.sqrt)))
        exact c1.comp_continuousOn hxc
      have hScl : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hTS : T ∈ S := by
        refine ⟨⟨hT, le_rfl⟩, ?_⟩
        change min (f1 T) (f2 T) ≤ 0
        rcases not_and_or.1 hbad with h | h
        · exact (min_le_left _ _).trans (not_lt.1 h)
        · exact (min_le_right _ _).trans (not_lt.1 h)
      have hbdd : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
      have ht1 := hScl.csInf_mem ⟨T, hTS⟩ hbdd
      set t1 := sInf S with ht1def
      have before : ∀ s, 0 ≤ s → s < t1 → 0 < f1 s ∧ 0 < f2 s := by
        intro s hs hst
        have : s ∉ S := fun h => (csInf_le hbdd h).not_gt hst
        have h5 : ¬ min (f1 s) (f2 s) ≤ 0 := fun h => this ⟨⟨hs, hst.le.trans ht1.1.2⟩, h⟩
        exact lt_min_iff.1 (not_le.1 h5)
      have h01 : 0 < f1 0 ∧ 0 < f2 0 := ⟨sub_pos.2 h1, sub_pos.2 h2⟩
      have ht10 : 0 < t1 := by
        refine lt_of_le_of_ne ht1.1.1 fun h => ?_
        have h5 : min (f1 t1) (f2 t1) ≤ 0 := ht1.2
        rw [← h] at h5
        exact (lt_min h01.1 h01.2).not_ge h5
      have hder := hx.deriv ht10
      have dq : HasDerivAt (fun u => qq (x u)) (dqq rho tau lam (x t1)) t1 := by
        have := d_qq (s := univ) hder.hasDerivWithinAt
        exact hasDerivWithinAt_univ.1 this
      have ds : HasDerivAt (fun u => sb (x u)) (dsb rho tau lam (x t1)) t1 :=
        hasDerivWithinAt_univ.1 (d_sb (s := univ) hder.hasDerivWithinAt)
      have d1 : HasDerivAt f1 (dqq rho tau lam (x t1)) t1 := dq.sub_const _
      have hge : 0 ≤ f1 t1 ∧ 0 ≤ f2 t1 := by
        have ev : ∀ᶠ s in 𝓝[<] t1, s ∈ Ioo 0 t1 := Ioo_mem_nhdsLT ht10
        have ev1 : 0 ≤ f1 t1 := ge_of_tendsto (d1.continuousAt.mono_left (nhdsWithin_le_nhds (s := Iio t1)))
          (by filter_upwards [ev] with s hs using (before s hs.1.le hs.2).1.le)
        have hqne : qq (x t1) ≠ 0 := fun h0 => by
          simp only [hf1, h0] at ev1
          linarith [pow_pos hm0 2]
        have d2c : ContinuousAt f2 t1 :=
          (ds.sub ((dq.fun_mul (dq.sqrt hqne)).const_mul u0)).continuousAt
        exact ⟨ev1, ge_of_tendsto (d2c.mono_left (nhdsWithin_le_nhds (s := Iio t1)))
          (by filter_upwards [ev] with s hs using (before s hs.1.le hs.2).2.le)⟩
      have hqm : m ^ 2 ≤ qq (x t1) := sub_nonneg.1 hge.1
      have hq0 : 0 < qq (x t1) := (pow_pos hm0 2).trans_le hqm
      have d2 : HasDerivAt f2 (dh rho tau lam u0 (x t1)) t1 := by
        refine (ds.sub ((dq.fun_mul (dq.sqrt hq0.ne')).const_mul u0)).congr_deriv ?_
        rw [dh]
        have hr : Real.sqrt (qq (x t1)) ≠ 0 := (Real.sqrt_pos.2 hq0).ne'
        have hr2' := Real.sq_sqrt hq0.le
        congr 2
        set r := Real.sqrt (qq (x t1))
        rw [← hr2']
        field_simp
        ring
      have hzero : f1 t1 = 0 ∨ f2 t1 = 0 := by
        have h5 : min (f1 t1) (f2 t1) ≤ 0 := ht1.2
        rcases min_le_iff.1 h5 with h | h
        · exact Or.inl (le_antisymm h hge.1)
        · exact Or.inr (le_antisymm h hge.2)
      rcases hzero with h0 | h0
      · have hqe : qq (x t1) = m ^ 2 := sub_eq_zero.1 h0
        have hpos : 0 < dqq rho tau lam (x t1) := by
          have hsq : Real.sqrt (qq (x t1)) = m := by rw [hqe, Real.sqrt_sq hm0.le]
          have hs : u0 * m ^ 3 ≤ sb (x t1) := by
            have : 0 ≤ sb (x t1) - u0 * (qq (x t1) * Real.sqrt (qq (x t1))) := hge.2
            rw [hsq, hqe] at this
            linear_combination this
          have hdn : dd (x t1) ≤ c / (4 * rho) := (hdd t1 ht10.le).le.trans (min_le_right _ _)
          have ha := (abs_le.1 (abs_aDa (x t1))).2
          rw [hqe] at ha
          have h6 : rho * aDa (x t1) ≤ c / 4 * m ^ 2 := by
            have h7 : aDa (x t1) ≤ c / (4 * rho) * m ^ 2 :=
              ha.trans (mul_le_mul_of_nonneg_right hdn (sq_nonneg _))
            refine (mul_le_mul_of_nonneg_left h7 hrho.le).trans_eq ?_
            field_simp
          rw [dqq, bb_eq, hqe]
          have h8 := mul_le_mul_of_nonneg_left hs htau.le
          have h9 : 0 < c * m ^ 2 := mul_pos hc0 (pow_pos hm0 2)
          have h10 : tau * (u0 * m ^ 3) - rho * m ^ 4 - lam * m ^ 2 = c / 2 * m ^ 2 := by
            rw [← hq']; ring
          nlinarith
        obtain ⟨s, hs0, hst, hneg⟩ := neg_before ht10 d1 h0 hpos
        exact (before s hs0 hst).1.not_gt hneg
      · have hsb : sb (x t1) = u0 * (qq (x t1) * Real.sqrt (qq (x t1))) := sub_eq_zero.1 h0
        have hpos := hδ (x t1) hqm (hqQ t1 ht10.le) hsb ((hdd t1 ht10.le).le.trans (min_le_left _ _))
        obtain ⟨s, hs0, hst, hneg⟩ := neg_before ht10 d2 h0 hpos
        exact (before s hs0 hst).2.not_gt hneg
    have hqlow : ∀ᶠ t in atTop, m ^ 2 ≤ qq (x t) := by
      filter_upwards [eventually_ge_atTop 0] with t ht
      exact (sub_pos.1 (hstay t ht).1).le
    rcases convV hrho htau.ne' hlam hx with h0 | ⟨r, e, hr, hroot, he, hlim⟩
    · have : Tendsto (fun t => qq (x t)) atTop (𝓝 (qq (0 : St n))) := (cont_qq.tendsto _).comp h0
      have h5 := ge_of_tendsto this hqlow
      simp [qq] at h5
      exact absurd h5 hm0.ne'
    · rw [abs_of_pos htau] at hroot
      rw [Real.sign_of_pos htau] at hlim
      simp only [one_mul] at hlim
      have : Tendsto (fun t => qq (x t)) atTop (𝓝 (qq ((r • e, fun i j => r * e i * e j) : St n))) :=
        (cont_qq.tendsto _).comp hlim
      have h5 := ge_of_tendsto this hqlow
      have hqv : qq ((r • e, fun i j => r * e i * e j) : St n) = r ^ 2 := by
        simp only [qq, smul_dotProduct, dotProduct_smul, he, smul_eq_mul, mul_one, sq]
      rw [hqv] at h5
      have hmr' : m ≤ r := (pow_le_pow_iff_left₀ hm0.le hr.le two_ne_zero).1 h5
      have hsq : (2 * rho * r - tau) ^ 2 = d ^ 2 := by
        rw [hd2]; linear_combination (4 * rho) * hroot
      have hge : 0 ≤ 2 * rho * r - tau := by
        rw [hm, div_le_iff₀ (by positivity)] at hmr'; nlinarith
      have heq : 2 * rho * r - tau = d := (pow_left_inj₀ hge hd0.le two_ne_zero).1 hsq
      have hrr : r = r2 := by
        simp only [r2, ← hd]
        rw [eq_div_iff (by positivity)]; linear_combination heq
      exact ⟨e, he, hrr ▸ hlim⟩

/-- The trapping region for `τ` of either sign. -/
lemma trap {rho tau lam : ℝ} (hrho : 0 < rho) (hlam : 0 < lam) (htau : tau ≠ 0)
    (hD : 0 < tau ^ 2 - 4 * rho * lam) :
    let r2 := (|tau| + Real.sqrt (tau ^ 2 - 4 * rho * lam)) / (2 * rho)
    ∃ W : Set (St n), IsOpen W ∧
      (∀ e : n → ℝ, e ⬝ᵥ e = 1 → ((r2 • e, fun i j => tau / |tau| * r2 * e i * e j) : St n) ∈ W) ∧
      ∀ x, IsSolV rho tau lam x → x 0 ∈ W →
        ∃ e : n → ℝ, e ⬝ᵥ e = 1 ∧
          Tendsto x atTop (𝓝 (r2 • e, fun i j => tau / |tau| * r2 * e i * e j)) := by
  intro r2
  rcases lt_or_gt_of_ne htau with hn | hp
  · have hs : tau / |tau| = -1 := by rw [abs_of_neg hn, div_neg, div_self htau]
    have hr : (-tau + Real.sqrt ((-tau) ^ 2 - 4 * rho * lam)) / (2 * rho) = r2 := by
      simp only [r2, abs_of_neg hn, neg_sq]
    obtain ⟨W, hW, hmem, hconv⟩ := trap_pos (n := n) (tau := -tau) hrho hlam (neg_pos.2 hn)
      (by rwa [neg_sq])
    rw [hr] at hmem hconv
    set F : St n → St n := fun y => (y.1, -y.2) with hF
    have hFc : Continuous F := continuous_fst.prodMk continuous_snd.neg
    refine ⟨F ⁻¹' W, hW.preimage hFc, fun e he => ?_, fun x hx h0 => ?_⟩
    · have e1 : F (r2 • e, fun i j => tau / |tau| * r2 * e i * e j) = (r2 • e, fun i j => r2 * e i * e j) := by
        refine Prod.ext rfl (funext fun i => funext fun j => ?_)
        simp only [hF, hs, Pi.neg_apply]; ring
      rw [mem_preimage, e1]; exact hmem e he
    · obtain ⟨e, he, hlim⟩ := hconv _ (flip_sol hx) h0
      refine ⟨e, he, ?_⟩
      have h1 := (hFc.tendsto _).comp hlim
      have e2 : F (r2 • e, fun i j => r2 * e i * e j)
          = (r2 • e, fun i j => tau / |tau| * r2 * e i * e j) := by
        refine Prod.ext rfl (funext fun i => funext fun j => ?_)
        simp only [hF, hs, Pi.neg_apply]; ring
      rw [e2] at h1
      refine h1.congr fun t => ?_
      simp [hF]
  · have hs : tau / |tau| = 1 := by rw [abs_of_pos hp, div_self htau]
    have hr : (tau + Real.sqrt (tau ^ 2 - 4 * rho * lam)) / (2 * rho) = r2 := by
      simp only [r2, abs_of_pos hp]
    obtain ⟨W, hW, hmem, hconv⟩ := trap_pos (n := n) hrho hlam hp hD
    rw [hr] at hmem hconv
    simp only [hs, one_mul]
    exact ⟨W, hW, hmem, hconv⟩

/-- A set of limits with a trapping neighbourhood has an open basin. -/
lemma open_of_trap {rho tau lam : ℝ} (hrho : 0 < rho) (hlam : 0 < lam) (L : Set (St n)) {W : Set (St n)}
    (hW : IsOpen W) (hLW : L ⊆ W)
    (hconv : ∀ x, IsSolV rho tau lam x → x 0 ∈ W → ∃ p ∈ L, Tendsto x atTop (𝓝 p)) :
    IsOpen {x0 : St n | ∀ x, IsSolV rho tau lam x → x 0 = x0 → ∃ p ∈ L, Tendsto x atTop (𝓝 p)} := by
  rw [isOpen_iff_mem_nhds]
  intro x0 hx0
  obtain ⟨x, h0, hx⟩ := exists_solV (tau := tau) hrho hlam x0
  obtain ⟨p, hpL, hlim⟩ := hx0 x hx h0
  obtain ⟨T, hTU, hT⟩ := ((hlim.eventually (hW.mem_nhds (hLW hpL))).and (eventually_ge_atTop 0)).exists
  set C := Cb rho tau x0 + 1 with hC
  obtain ⟨K, hK⟩ := lip_vf (n := n) rho tau lam C
  have hCb : ∀ᶠ z in 𝓝 x0, Cb rho tau z < C := by
    have : Continuous fun z : St n => Cb rho tau z := by
      unfold Cb Mq qq dd Dm dotProduct; fun_prop
    exact this.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hW _ hTU
  have hnear : ∀ᶠ z in 𝓝 x0, dist x0 z * Real.exp (K * T) < δ := by
    have : Continuous fun z : St n => dist x0 z * Real.exp (K * T) := by fun_prop
    exact this.continuousAt.eventually (gt_mem_nhds (by simpa using hδ))
  filter_upwards [hCb, hnear] with z hz hzn
  intro w hw hw0
  have hmem : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hd := traj_dist hK (hx.traj T) (hw.traj T)
    (fun s hs => (norm_traj_le hrho hlam (hx.traj T) hs).trans (by rw [h0, hC]; linarith))
    (fun s hs => (norm_traj_le hrho hlam (hw.traj T) hs).trans (by rw [hw0]; exact hz.le)) T hmem
  rw [h0, hw0] at hd
  have hwU : w T ∈ W := hball (by rw [Metric.mem_ball, dist_comm]; exact hd.trans_lt hzn)
  obtain ⟨q, hqL, hs⟩ := hconv _ (hw.shift hT) (by simpa using hwU)
  refine ⟨q, hqL, (hs.comp (tendsto_atTop_add_const_right atTop (-T) tendsto_id)).congr fun s => ?_⟩
  show w (T + (s + -T)) = w s
  congr 1; ring

end Trap

/-! ## Theorem 2 -/

section Thm2

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The sphere of equilibria of radius `r`: the states `(r e, sgn τ · r e eᵀ)` with `|e| = 1`. -/
def sphere (tau r : ℝ) : Set (NullSet.St n (Fin 1)) :=
  {q | ∃ e : n → ℝ, e ⬝ᵥ e = 1 ∧ q = NullSet.pt r (tau / |tau|) e}

/-- `r₁ = (|τ| - √Δ) / (2 ρ)`. -/
noncomputable def rad1 (lam rho tau : ℝ) : ℝ := (|tau| - Real.sqrt (tau ^ 2 - 4 * rho * lam)) / (2 * rho)

/-- `r₂ = (|τ| + √Δ) / (2 ρ)`. -/
noncomputable def rad2 (lam rho tau : ℝ) : ℝ := (|tau| + Real.sqrt (tau ^ 2 - 4 * rho * lam)) / (2 * rho)

/-- The starts all of whose solutions converge to a point of `L`. -/
def basin (lam rho tau : ℝ) (L : Set (NullSet.St n (Fin 1))) : Set (Matrix n (Fin 1) ℝ × Matrix n n ℝ) :=
  {z | ∀ A B, IsSolOn lam rho tau A B → A 0 = z.1 → B 0 = z.2 →
    ∃ q ∈ L, Tendsto A atTop (𝓝 q.1) ∧ Tendsto B atTop (𝓝 q.2)}

lemma cont_toSt : Continuous fun z : Matrix n (Fin 1) ℝ × Matrix n n ℝ => toSt z.1 z.2 :=
  Continuous.prodMk (continuous_pi fun i => continuous_fst.matrix_elem i 0)
    (continuous_pi fun i => continuous_pi fun j => continuous_snd.matrix_elem i j)

/-- **The basin of `S₂` is open** (`Δ > 0`). Every start has a solution (`exists_sol`). -/
theorem basin_S2_open {lam rho tau : ℝ} (hrho : 0 < rho) (hlam : 0 < lam) (htau : tau ≠ 0)
    (hD : 0 < tau ^ 2 - 4 * rho * lam) :
    IsOpen (basin (n := n) lam rho tau (sphere tau (rad2 lam rho tau))) := by
  obtain ⟨W, hW, hmem, hconv⟩ := trap (n := n) hrho hlam htau hD
  set r2 := rad2 lam rho tau with hr2
  change ∀ e : n → ℝ, e ⬝ᵥ e = 1 → ((r2 • e, fun i j => tau / |tau| * r2 * e i * e j) : St n) ∈ W at hmem
  change ∀ x, IsSolV rho tau lam x → x 0 ∈ W → ∃ e : n → ℝ, e ⬝ᵥ e = 1 ∧
    Tendsto x atTop (𝓝 (r2 • e, fun i j => tau / |tau| * r2 * e i * e j)) at hconv
  set P : (n → ℝ) → St n := fun e => (r2 • e, fun i j => tau / |tau| * r2 * e i * e j) with hP
  set L : Set (St n) := P '' {e | e ⬝ᵥ e = 1} with hL
  have hLW : L ⊆ W := by
    rintro _ ⟨e, he, rfl⟩
    exact hmem e he
  have hop := open_of_trap (tau := tau) hrho hlam L hW hLW fun x hx h0 => by
    obtain ⟨e, he, hlim⟩ := hconv x hx h0
    exact ⟨P e, ⟨e, he, rfl⟩, hlim⟩
  have eA : ∀ e : n → ℝ, stA (P e) = (NullSet.pt r2 (tau / |tau|) e).1 := fun e => by
    ext i j; simp [stA, hP, NullSet.pt]
  have eB : ∀ e : n → ℝ, stB (P e) = (NullSet.pt r2 (tau / |tau|) e).2 := fun e => by
    ext i j; simp [stB, hP, NullSet.pt, vecMulVec_apply, mul_assoc]
  have eS : ∀ e : n → ℝ, toSt (NullSet.pt r2 (tau / |tau|) e).1 (NullSet.pt r2 (tau / |tau|) e).2 = P e :=
    fun e => by rw [← eA, ← eB]; rfl
  convert hop.preimage (cont_toSt (n := n)) using 1
  ext z
  constructor
  · intro hz x hx h0
    obtain ⟨q, ⟨e, he, rfl⟩, h1, h2⟩ := hz _ _ hx.toM (by rw [h0]; exact stA_toSt _ _) (by rw [h0]; rfl)
    have h3 := (cont_toSt.tendsto (NullSet.pt r2 (tau / |tau|) e)).comp (h1.prodMk_nhds h2)
    rw [eS] at h3
    exact ⟨P e, ⟨e, he, rfl⟩, h3⟩
  · intro hz A B h hA hB
    obtain ⟨p, ⟨e, he, rfl⟩, hlim⟩ := hz _ h.toV (by change toSt (A 0) (B 0) = toSt z.1 z.2; rw [hA, hB])
    have h1 := tendsto_toM hlim
    simp only [stA_toSt] at h1
    rw [eA, eB] at h1
    exact ⟨_, ⟨e, he, rfl⟩, h1⟩

universe u

/-- **Theorem 2** (`m = 1`, `Δ ≠ 0`). Every solution converges to the origin, a point of `S₁` or a point of
`S₂` (the spheres exist only for `Δ > 0`); the starts of the `S₁` case form a Lebesgue null set; the basins of the
origin and of `S₂` are open. -/
theorem thm2_full {n : Type u} [Fintype n] [DecidableEq n] (hCS : NullSet.CenterStableNull.{u})
    {lam rho tau : ℝ} (hrho : 0 < rho) (hlam : 0 < lam) (htau : tau ≠ 0)
    (hD : tau ^ 2 - 4 * rho * lam ≠ 0) :
    (∀ (A : ℝ → Matrix n (Fin 1) ℝ) (B : ℝ → Matrix n n ℝ), IsSolOn lam rho tau A B →
      (Tendsto A atTop (𝓝 0) ∧ Tendsto B atTop (𝓝 0)) ∨
      (0 < tau ^ 2 - 4 * rho * lam ∧ ∃ q ∈ sphere (n := n) tau (rad1 lam rho tau),
        Tendsto A atTop (𝓝 q.1) ∧ Tendsto B atTop (𝓝 q.2)) ∨
      (0 < tau ^ 2 - 4 * rho * lam ∧ ∃ q ∈ sphere (n := n) tau (rad2 lam rho tau),
        Tendsto A atTop (𝓝 q.1) ∧ Tendsto B atTop (𝓝 q.2))) ∧
    volume (NullSet.convStarts (n := n) (m := Fin 1) lam (rho • 1) (tau • 1)
      (fun q => 0 < tau ^ 2 - 4 * rho * lam ∧ q ∈ sphere tau (rad1 lam rho tau))) = 0 ∧
    IsOpen {z : Matrix n (Fin 1) ℝ × Matrix n n ℝ | ∀ A B, IsSolOn lam rho tau A B →
      A 0 = z.1 → B 0 = z.2 → Tendsto A atTop (𝓝 0) ∧ Tendsto B atTop (𝓝 0)} ∧
    (0 < tau ^ 2 - 4 * rho * lam → IsOpen (basin (n := n) lam rho tau (sphere tau (rad2 lam rho tau)))) := by
  refine ⟨fun A B h => ?_, ?_, basin_open hrho hlam, basin_S2_open hrho hlam htau⟩
  · rcases converges hrho htau hlam h with h0 | ⟨r, e, hr, hroot, he, hA, hB⟩
    · exact Or.inl h0
    right
    have hsq : (2 * rho * r - |tau|) ^ 2 = tau ^ 2 - 4 * rho * lam := by
      rw [← sq_abs tau]; linear_combination (4 * rho) * hroot
    have hpos : 0 < tau ^ 2 - 4 * rho * lam :=
      lt_of_le_of_ne (hsq ▸ sq_nonneg _) (Ne.symm hD)
    have hsign : Real.sign tau = tau / |tau| := by
      rcases lt_or_gt_of_ne htau with hn | hp
      · rw [Real.sign_of_neg hn, abs_of_neg hn, div_neg, div_self htau]
      · rw [Real.sign_of_pos hp, abs_of_pos hp, div_self htau]
    have hlim : Tendsto A atTop (𝓝 (NullSet.pt r (tau / |tau|) e).1) ∧
        Tendsto B atTop (𝓝 (NullSet.pt r (tau / |tau|) e).2) := by
      refine ⟨?_, hsign ▸ hB⟩
      have : (Matrix.of fun i (_ : Fin 1) => r * e i) = (NullSet.pt r (tau / |tau|) e).1 := by
        ext i j; simp [NullSet.pt]
      exact this ▸ hA
    have hs2 := Real.sq_sqrt hpos.le
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hsq.trans hs2.symm) with h1 | h1
    · refine Or.inr ⟨hpos, _, ⟨e, he, rfl⟩, ?_⟩
      have : r = rad2 lam rho tau := by
        rw [rad2, eq_div_iff (by positivity)]; linear_combination h1
      exact this ▸ hlim
    · refine Or.inl ⟨hpos, _, ⟨e, he, rfl⟩, ?_⟩
      have : r = rad1 lam rho tau := by
        rw [rad1, eq_div_iff (by positivity)]; linear_combination h1
      exact this ▸ hlim
  · by_cases hpos : 0 < tau ^ 2 - 4 * rho * lam
    · refine measure_mono_null ?_ (NullSet.null_S1 (n := n) hCS hrho hlam htau hpos)
      refine Set.image_mono fun p ⟨A, B, h0, h1, h2, q, h3, _, h4⟩ => ⟨A, B, h0, h1, h2, q, h3, h4⟩
    · have : NullSet.convStarts (n := n) (m := Fin 1) lam (rho • 1) (tau • 1)
          (fun q => 0 < tau ^ 2 - 4 * rho * lam ∧ q ∈ sphere tau (rad1 lam rho tau)) = ∅ := by
        rw [NullSet.convStarts, Set.image_eq_empty, Set.eq_empty_iff_forall_notMem]
        rintro p ⟨_, _, _, _, _, _, _, h, _⟩
        exact hpos h
      rw [this, measure_empty]

/-- The hypotheses of `thm2_full` other than the classical one hold for `ρ = 1`, `τ = 3`, `λ = 2`, `n = 3`; the
basin of `S₂` is not empty and does not contain the origin, so it is a proper nonempty open set. -/
theorem thm2_nonvacuous :
    (3 : ℝ) ^ 2 - 4 * 1 * 2 ≠ 0 ∧
    (basin (n := Fin 3) 2 1 3 (sphere 3 (rad2 2 1 3))).Nonempty ∧
      (0, 0) ∉ basin (n := Fin 3) 2 1 3 (sphere 3 (rad2 2 1 3)) := by
  have hD : (0:ℝ) < 3 ^ 2 - 4 * 1 * 2 := by norm_num
  have hr : rad2 2 1 3 = 2 := by
    have h1 : Real.sqrt (3 ^ 2 - 4 * 1 * 2) = 1 := by norm_num
    rw [rad2, h1]; norm_num
  obtain ⟨W, hW, hmem, hconv⟩ := trap (n := Fin 3) (rho := 1) (tau := 3) (lam := 2) one_pos two_pos
    three_ne_zero hD
  have he : (Pi.single 0 1 : Fin 3 → ℝ) ⬝ᵥ Pi.single 0 1 = 1 := by simp
  have h1 := hmem _ he
  refine ⟨hD.ne', ?_, ?_⟩
  · have hop := basin_S2_open (n := Fin 3) (rho := 1) (tau := 3) (lam := 2) one_pos two_pos three_ne_zero hD
    set r2 := (|(3:ℝ)| + Real.sqrt (3 ^ 2 - 4 * 1 * 2)) / (2 * 1) with hr2
    set p : St (Fin 3) := (r2 • Pi.single 0 1,
      fun i j => 3 / |(3:ℝ)| * r2 * (Pi.single 0 1 : Fin 3 → ℝ) i * (Pi.single 0 1 : Fin 3 → ℝ) j) with hp
    refine ⟨(stA p, stB p), fun A B h hA hB => ?_⟩
    have h0 : toSt (A 0) (B 0) = p := by rw [hA, hB]; rfl
    obtain ⟨e, he', hlim⟩ := hconv _ h.toV (h0 ▸ h1)
    have h2 := tendsto_toM hlim
    simp only [stA_toSt] at h2
    have e1 : r2 = rad2 2 1 3 := rfl
    refine ⟨NullSet.pt r2 (3 / |(3:ℝ)|) e, ⟨e, he', by rw [e1]⟩, ?_, ?_⟩
    · have : stA ((r2 • e, fun i j => 3 / |(3:ℝ)| * r2 * e i * e j) : St (Fin 3))
          = (NullSet.pt r2 (3 / |(3:ℝ)|) e).1 := by
        ext i j; simp [stA, NullSet.pt]
      exact this ▸ h2.1
    · have : stB ((r2 • e, fun i j => 3 / |(3:ℝ)| * r2 * e i * e j) : St (Fin 3))
          = (NullSet.pt r2 (3 / |(3:ℝ)|) e).2 := by
        ext i j; simp [stB, NullSet.pt, vecMulVec_apply, mul_assoc]
      exact this ▸ h2.2
  · intro h
    have sol : IsSolOn (n := Fin 3) 2 1 3 (fun _ => 0) (fun _ => 0) := by
      intro t _
      constructor <;> intro i j <;> simp [fieldA, fieldB, resid, hasDerivWithinAt_const]
    obtain ⟨q, ⟨e, he', rfl⟩, h2, _⟩ := h _ _ sol rfl rfl
    have h3 := tendsto_nhds_unique tendsto_const_nhds h2
    obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
      by_contra hc
      push Not at hc
      simp [dotProduct, hc] at he'
    have := congrFun (congrFun h3 i) 0
    simp [NullSet.pt, hr] at this
    exact hi this

end Thm2

/-! ## Theorem 7 -/

section Thm7

universe u v

variable {n : Type u} {m : Type v} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- **Theorem 7** (isotropic data, `τ ≠ 0` of either sign, `Δ ≠ 0`). Every solution converges to an equilibrium
with `sgn τ · B` symmetric positive semidefinite, eigenvalues in `{0, r₁, r₂}` and `A Aᵀ = B²`; the starts whose
limit has the eigenvalue `r₁` in `sgn τ · B` form a Lebesgue null set. -/
theorem thm7_full (hCS : NullSet.CenterStableNull.{max u v}) {lam rho tau : ℝ} (hrho : 0 < rho)
    (hlam : 0 < lam) (htau : tau ≠ 0) (hD : tau ^ 2 - 4 * rho * lam ≠ 0) :
    (∀ (A : ℝ → Matrix n m ℝ) (B : ℝ → Matrix n n ℝ), NcConv.IsSolFwd lam rho (tau • 1) A B →
      ∃ (As : Matrix n m ℝ) (Bs : Matrix n n ℝ),
        Tendsto A atTop (𝓝 As) ∧ Tendsto B atTop (𝓝 Bs) ∧
        fieldA lam (rho • 1) (tau • 1) As Bs As = 0 ∧ fieldB lam (rho • 1) (tau • 1) As Bs As = 0 ∧
        (Real.sign tau • Bs).PosSemidef ∧
        (∀ (μ : ℝ) (w : n → ℝ), w ≠ 0 → (Real.sign tau • Bs) *ᵥ w = μ • w →
          μ = 0 ∨ (0 < tau ^ 2 - 4 * rho * lam ∧ (μ = rad1 lam rho tau ∨ μ = rad2 lam rho tau))) ∧
        As * Asᵀ = Bs * Bs) ∧
    volume (NullSet.convStarts (n := n) (m := m) lam (rho • 1) (tau • 1)
      (fun q => 0 < tau ^ 2 - 4 * rho * lam ∧
        ∃ w : n → ℝ, w ≠ 0 ∧ (Real.sign tau • q.2) *ᵥ w = rad1 lam rho tau • w)) = 0 := by
  have hsign : Real.sign tau = tau / |tau| := by
    rcases lt_or_gt_of_ne htau with hn | hp
    · rw [Real.sign_of_neg hn, abs_of_neg hn, div_neg, div_self htau]
    · rw [Real.sign_of_pos hp, abs_of_pos hp, div_self htau]
  have habs : 0 < |tau| := abs_pos.2 htau
  have h1 : ∀ μ : ℝ, root1 lam rho |tau| = rad1 lam rho tau ∧ root2 lam rho |tau| = rad2 lam rho tau :=
    fun _ => by simp [root1, root2, rad1, rad2, sq_abs]
  constructor
  · intro A B h
    rcases lt_or_gt_of_ne htau with hn | hp
    · have hs : Real.sign tau = -1 := Real.sign_of_neg hn
      have h' : NcConv.IsSolFwd lam rho ((-tau) • 1) A (fun t => -B t) := by
        intro t ht
        obtain ⟨hA, hB⟩ := h t ht
        have eA : fieldA lam (rho • 1) ((-tau) • (1 : Matrix m m ℝ)) (A t) (-B t) (A t)
            = fieldA lam (rho • 1) (tau • 1) (A t) (B t) (A t) := by
          have : resid (rho • 1) ((-tau) • (1 : Matrix m m ℝ)) (A t) (-B t) (A t)
              = -resid (rho • 1) (tau • 1) (A t) (B t) (A t) := by
            simp only [resid, neg_smul, Matrix.mul_neg, Matrix.neg_mul]; abel
          simp only [fieldA, this, transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
        have eB : fieldB lam (rho • 1) ((-tau) • (1 : Matrix m m ℝ)) (A t) (-B t) (A t)
            = -fieldB lam (rho • 1) (tau • 1) (A t) (B t) (A t) := by
          have : resid (rho • 1) ((-tau) • (1 : Matrix m m ℝ)) (A t) (-B t) (A t)
              = -resid (rho • 1) (tau • 1) (A t) (B t) (A t) := by
            simp only [resid, neg_smul, Matrix.mul_neg, Matrix.neg_mul]; abel
          simp only [fieldB, this, Matrix.neg_mul, smul_neg]; abel
        refine ⟨eA ▸ hA, eB ▸ ?_⟩
        intro i j
        exact (hB i j).fun_neg
      obtain ⟨As, Bs, tA, tB, fA, fB, hpsd, heig, hAA⟩ := converges_iso hlam hrho (neg_pos.2 hn)
        (by rwa [neg_sq]) h'
      have tB' : Tendsto B atTop (𝓝 (-Bs)) := by
        have := tB.neg
        simpa using this
      have hR : resid (rho • 1) (tau • (1 : Matrix m m ℝ)) As (-Bs) As
          = -resid (rho • 1) ((-tau) • 1) As Bs As := by
        simp only [resid, neg_smul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_neg]; abel
      have gA : fieldA lam (rho • 1) (tau • (1 : Matrix m m ℝ)) As (-Bs) As = 0 := by
        rw [← fA]
        simp only [fieldA, hR, transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      have gB : fieldB lam (rho • 1) (tau • (1 : Matrix m m ℝ)) As (-Bs) As = 0 := by
        have : fieldB lam (rho • 1) (tau • (1 : Matrix m m ℝ)) As (-Bs) As
            = -fieldB lam (rho • 1) ((-tau) • 1) As Bs As := by
          simp only [fieldB, hR, Matrix.neg_mul, smul_neg]; abel
        rw [this, fB, neg_zero]
      have hsB : Real.sign tau • (-Bs) = Bs := by rw [hs, neg_one_smul, neg_neg]
      refine ⟨As, -Bs, tA, tB', gA, gB, by rw [hsB]; exact hpsd, fun μ w hw hμ => ?_, ?_⟩
      · rw [hsB] at hμ
        rcases heig μ w hw hμ with h2 | ⟨h2, h3⟩
        · exact Or.inl h2
        · rw [neg_sq] at h2
          rw [← abs_of_neg hn, (h1 0).1, (h1 0).2] at h3
          exact Or.inr ⟨h2, h3⟩
      · rw [hAA, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    · have hs : Real.sign tau = 1 := Real.sign_of_pos hp
      obtain ⟨As, Bs, tA, tB, fA, fB, hpsd, heig, hAA⟩ := converges_iso hlam hrho hp hD h
      refine ⟨As, Bs, tA, tB, fA, fB, by rwa [hs, one_smul], fun μ w hw hμ => ?_, hAA⟩
      rw [hs, one_smul] at hμ
      rcases heig μ w hw hμ with h2 | ⟨h2, h3⟩
      · exact Or.inl h2
      · rw [← abs_of_pos hp, (h1 0).1, (h1 0).2] at h3
        exact Or.inr ⟨h2, h3⟩
  · by_cases hpos : 0 < tau ^ 2 - 4 * rho * lam
    · refine measure_mono_null ?_ (NullSet.null_iso_r1 (n := n) (m := m) hCS hrho hlam htau hpos)
      refine Set.image_mono fun p ⟨A, B, h0, h2, h3, q, h4, _, w, hw, hq⟩ =>
        ⟨A, B, h0, h2, h3, q, h4, w, hw, ?_⟩
      have hs2 : Real.sign tau * Real.sign tau = 1 := by
        rcases lt_or_gt_of_ne htau with hn | hp
        · rw [Real.sign_of_neg hn]; norm_num
        · rw [Real.sign_of_pos hp]; norm_num
      have := congrArg (fun z => Real.sign tau • z) hq
      simp only [smul_mulVec, smul_smul, hs2, one_smul] at this
      rw [← hsign]; exact this
    · have : NullSet.convStarts (n := n) (m := m) lam (rho • 1) (tau • 1)
          (fun q => 0 < tau ^ 2 - 4 * rho * lam ∧
            ∃ w : n → ℝ, w ≠ 0 ∧ (Real.sign tau • q.2) *ᵥ w = rad1 lam rho tau • w) = ∅ := by
        rw [NullSet.convStarts, Set.image_eq_empty, Set.eq_empty_iff_forall_notMem]
        rintro p ⟨_, _, _, _, _, _, _, h, _⟩
        exact hpos h
      rw [this, measure_empty]

/-- For `ρ = 1`, `λ = 2` and `τ = ±3` (`Δ = 1`) the constant pair `A = 2 I`, `B = ±2 I` solves the flow; its limit
is not zero. -/
theorem thm7_nonvacuous (s : ℝ) (hs : s = 1 ∨ s = -1) :
    NcConv.IsSolFwd (n := Fin 2) (m := Fin 2) 2 1 ((s * 3) • 1) (fun _ => (2:ℝ) • 1)
      (fun _ => (s * 2) • 1) ∧ ((s * 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≠ 0 := by
  have hs2 : s * s = 1 := by rcases hs with h | h <;> simp [h]
  refine ⟨fun t _ => ⟨?_, ?_⟩, fun h => ?_⟩
  · refine (fwd_const _ t).congr_deriv ?_
    rw [fieldA_iso]
    simp only [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    match_scalars
    linear_combination (-4 : ℝ) * hs2
  · refine (fwd_const _ t).congr_deriv ?_
    rw [fieldB_iso]
    simp only [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    module
  · have := congrFun (congrFun h 0) 0
    rcases hs with h1 | h1 <;> simp [h1] at this

end Thm7

/-! ## The column space -/

section Col

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Two matrices whose transposes have the same kernel have the same column space. -/
lemma range_eq_of_ker {M N : Matrix n m ℝ} (h : ∀ v, Mᵀ *ᵥ v = 0 ↔ Nᵀ *ᵥ v = 0) :
    LinearMap.range M.mulVecLin = LinearMap.range N.mulVecLin := by
  classical
  refine Subspace.dualAnnihilator_inj.1 ?_
  ext φ
  obtain ⟨v, rfl⟩ := (dotProductEquiv ℝ n).surjective φ
  have key : ∀ X : Matrix n m ℝ, dotProductEquiv ℝ n v ∈ (LinearMap.range X.mulVecLin).dualAnnihilator
      ↔ Xᵀ *ᵥ v = 0 := by
    intro X
    have e : ∀ x, v ⬝ᵥ (X *ᵥ x) = (Xᵀ *ᵥ v) ⬝ᵥ x := fun x => by rw [dotProduct_mulVec, mulVec_transpose]
    rw [Submodule.mem_dualAnnihilator]
    constructor
    · intro hx
      refine dotProduct_eq_zero _ fun x => ?_
      rw [← e]
      exact hx _ ⟨x, rfl⟩
    · rintro h0 _ ⟨x, rfl⟩
      change v ⬝ᵥ (X *ᵥ x) = 0
      rw [e, h0, zero_dotProduct]
  rw [key, key, h]

/-- A solution on `[0, ∞)` of the flow for a target trajectory `C`. -/
def IsSolC (lam : ℝ) (Sig Syx : Matrix m m ℝ) (A : ℝ → Matrix n m ℝ) (B : ℝ → Matrix n n ℝ)
    (C : ℝ → Matrix n m ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasFwd A (fieldA lam Sig Syx (A t) (B t) (C t)) t ∧
    HasFwd B (fieldB lam Sig Syx (A t) (B t) (C t)) t

/-- The gap law on `[0, ∞)`, for any data and any target. -/
lemma gap_C {lam : ℝ} {Sig Syx : Matrix m m ℝ} {A : ℝ → Matrix n m ℝ} {B : ℝ → Matrix n n ℝ}
    {C : ℝ → Matrix n m ℝ} (h : IsSolC lam Sig Syx A B C) {t : ℝ} (ht : 0 ≤ t) :
    gap (A t) (B t) = Real.exp (-2 * lam * t) • gap (A 0) (B 0) := by
  have hX : ∀ s, 0 ≤ s → HasFwd (fun s => Real.exp (2 * lam * s) • gap (A s) (B s)) 0 s := by
    intro s hs
    obtain ⟨hA, hB⟩ := h s hs
    have hg : HasFwd (fun s => gap (A s) (B s)) ((-2 * lam) • gap (A s) (B s)) s := by
      refine ((hB.transpose.mul hB).sub (hA.mul hA.transpose)).congr_deriv ?_
      rw [← gap_field lam (A s) (B s) (resid Sig Syx (A s) (B s) (C s))]
      simp only [fieldA, fieldB]
    refine (HasFwd.fun_smul (exp_hasDerivAt (2 * lam) s) hg).congr_deriv ?_
    rw [smul_smul, ← add_smul, show 2 * lam * Real.exp (2 * lam * s) + Real.exp (2 * lam * s) * (-2 * lam) = 0 by
      ring, zero_smul]
  have hc : Real.exp (2 * lam * t) • gap (A t) (B t) = gap (A 0) (B 0) := by
    ext i j
    have h1 : ∀ u, (0:ℝ) ≤ u → u ≤ t → HasDerivWithinAt
        (fun s => (Real.exp (2 * lam * s) • gap (A s) (B s)) i j) 0 (Ici 0) u := fun u hu _ => by
      simpa using hX u hu i j
    have a := fwd_antitone (f' := fun _ => (0:ℝ)) le_rfl ht h1 (fun _ _ _ => le_rfl)
    have b := fwd_antitone (f := fun s => -(Real.exp (2 * lam * s) • gap (A s) (B s)) i j)
      (f' := fun _ => (0:ℝ)) le_rfl ht (fun u hu hu' => by simpa using (h1 u hu hu').fun_neg)
      (fun _ _ _ => le_rfl)
    have := le_antisymm a (neg_le_neg_iff.1 b)
    simpa using this
  rw [← hc, smul_smul, ← Real.exp_add]
  simp

/-- A nonnegative function with `|g'| ≤ K g` on `[0, T]` vanishes at `T` exactly if it vanishes at `0`. -/
lemma zero_iff_of_rate {g g' : ℝ → ℝ} {K T : ℝ} (hT : 0 ≤ T)
    (hg : ∀ t, 0 ≤ t → t ≤ T → HasDerivWithinAt g (g' t) (Ici 0) t) (h0 : ∀ t, 0 ≤ g t)
    (hb : ∀ t, 0 ≤ t → t ≤ T → |g' t| ≤ K * g t) : g T = 0 ↔ g 0 = 0 := by
  have a := fwd_antitone (f := fun s => Real.exp (-K * s) * g s)
    (f' := fun s => -K * Real.exp (-K * s) * g s + Real.exp (-K * s) * g' s) le_rfl hT
    (fun t ht ht' => (exp_hasDerivAt (-K) t).hasDerivWithinAt.fun_mul (hg t ht ht'))
    (fun t ht ht' => by
      have := (abs_le.1 (hb t ht.le ht'.le)).2
      have := mul_nonneg (Real.exp_pos (-K * t)).le (sub_nonneg.2 this)
      linarith)
  have b := fwd_antitone (f := fun s => -(Real.exp (K * s) * g s))
    (f' := fun s => -(K * Real.exp (K * s) * g s + Real.exp (K * s) * g' s)) le_rfl hT
    (fun t ht ht' => ((exp_hasDerivAt K t).hasDerivWithinAt.fun_mul (hg t ht ht')).fun_neg)
    (fun t ht ht' => by
      have h1 := (abs_le.1 (hb t ht.le ht'.le)).1
      have h2 : 0 ≤ K * g t + g' t := by linarith
      have := mul_nonneg (Real.exp_pos (K * t)).le h2
      linarith)
  simp only [mul_zero, Real.exp_zero, one_mul, neg_le_neg_iff] at a b
  constructor
  · intro h
    rw [h, mul_zero] at b
    exact le_antisymm b (h0 0)
  · intro h
    rw [h] at a
    exact le_antisymm (nonpos_of_mul_nonpos_right a (Real.exp_pos _)) (h0 T)

/-- **Theorem 1, column space.** On the balanced set `Bᵀ B = A Aᵀ` the column space of `A(t)` is that of `A(0)`,
for every continuous target trajectory `C`, and the set stays balanced. -/
theorem colspace_const {lam : ℝ} {Sig Syx : Matrix m m ℝ} {A : ℝ → Matrix n m ℝ} {B : ℝ → Matrix n n ℝ}
    {C : ℝ → Matrix n m ℝ} (h : IsSolC lam Sig Syx A B C) (hC : ContinuousOn C (Ici 0))
    (h0 : (B 0)ᵀ * B 0 = A 0 * (A 0)ᵀ) {T : ℝ} (hT : 0 ≤ T) :
    (B T)ᵀ * B T = A T * (A T)ᵀ ∧
      LinearMap.range (A T).mulVecLin = LinearMap.range (A 0).mulVecLin := by
  have hbal : ∀ t, 0 ≤ t → (B t)ᵀ * B t = A t * (A t)ᵀ := by
    intro t ht
    have := gap_C h ht
    rw [show gap (A 0) (B 0) = 0 from sub_eq_zero.2 h0, smul_zero] at this
    exact sub_eq_zero.1 this
  refine ⟨hbal T hT, range_eq_of_ker fun v => ?_⟩
  set y : ℝ → m → ℝ := fun t => (A t)ᵀ *ᵥ v with hy
  set R : ℝ → Matrix n m ℝ := fun t => resid Sig Syx (A t) (B t) (C t) with hR
  set g : ℝ → ℝ := fun t => y t ⬝ᵥ y t with hg
  set F : ℝ → ℝ := fun t => Real.sqrt (∑ i, ∑ j, R t i j ^ 2) with hF
  have hgn : ∀ t, 0 ≤ g t := fun t => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hAc : ContinuousOn A (Ici 0) := continuousOn_pi.2 fun i => continuousOn_pi.2 fun j t ht =>
    ((h t ht).1 i j).continuousWithinAt
  have hBc : ContinuousOn B (Ici 0) := continuousOn_pi.2 fun i => continuousOn_pi.2 fun j t ht =>
    ((h t ht).2 i j).continuousWithinAt
  have hRc : ContinuousOn R (Icc 0 T) := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    have hA' : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 T) := fun i j =>
      (continuousOn_pi.1 (continuousOn_pi.1 hAc i) j).mono Icc_subset_Ici_self
    have hB' : ∀ i j, ContinuousOn (fun t => B t i j) (Icc 0 T) := fun i j =>
      (continuousOn_pi.1 (continuousOn_pi.1 hBc i) j).mono Icc_subset_Ici_self
    have hC' : ∀ i j, ContinuousOn (fun t => C t i j) (Icc 0 T) := fun i j =>
      (continuousOn_pi.1 (continuousOn_pi.1 hC i) j).mono Icc_subset_Ici_self
    simp only [hR, resid, Matrix.sub_apply, Matrix.mul_apply]
    exact (continuousOn_finsetSum _ fun k _ => (continuousOn_finsetSum _ fun l _ =>
        (hB' i l).mul (hA' l k)).mul continuousOn_const).sub
      (continuousOn_finsetSum _ fun k _ => (hC' i k).mul continuousOn_const)
  have hFc : ContinuousOn F (Icc 0 T) := by
    refine ContinuousOn.sqrt ?_
    exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (continuousOn_pi.1 (continuousOn_pi.1 hRc i) j).pow 2
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hFc
  have hd : ∀ t, 0 ≤ t → HasDerivWithinAt g (-2 * ((R t *ᵥ y t) ⬝ᵥ (B t *ᵥ v)) - 2 * lam * g t) (Ici 0) t := by
    intro t ht
    have hyd : ∀ j, HasDerivWithinAt (fun s => y s j)
        (((fieldA lam Sig Syx (A t) (B t) (C t))ᵀ *ᵥ v) j) (Ici 0) t := fun j =>
      HasDerivWithinAt.fun_sum fun i _ => ((h t ht).1 i j).mul_const (v i)
    have : HasDerivWithinAt g (∑ j, (((fieldA lam Sig Syx (A t) (B t) (C t))ᵀ *ᵥ v) j * y t j
        + y t j * ((fieldA lam Sig Syx (A t) (B t) (C t))ᵀ *ᵥ v) j)) (Ici 0) t :=
      HasDerivWithinAt.fun_sum fun j _ => (hyd j).fun_mul (hyd j)
    refine this.congr_deriv ?_
    have e : (fieldA lam Sig Syx (A t) (B t) (C t))ᵀ *ᵥ v = -((R t)ᵀ *ᵥ (B t *ᵥ v) + lam • y t) := by
      simp only [fieldA, hR, hy, transpose_neg, transpose_add, transpose_mul, transpose_transpose,
        transpose_smul, neg_mulVec, add_mulVec, smul_mulVec, mulVec_mulVec]
    have e2 : y t ⬝ᵥ ((R t)ᵀ *ᵥ (B t *ᵥ v)) = (R t *ᵥ y t) ⬝ᵥ (B t *ᵥ v) := by
      rw [dotProduct_mulVec, vecMul_transpose]
    have e3 : ∀ w : m → ℝ, ∑ j, (w j * y t j + y t j * w j) = 2 * (y t ⬝ᵥ w) := fun w => by
      rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e3, e, dotProduct_neg, dotProduct_add, dotProduct_smul, e2, smul_eq_mul, hg]; ring
  have hbound : ∀ t, 0 ≤ t → t ≤ T →
      |-2 * ((R t *ᵥ y t) ⬝ᵥ (B t *ᵥ v)) - 2 * lam * g t| ≤ (2 * M + 2 * |lam|) * g t := by
    intro t ht ht'
    have hBv : (B t *ᵥ v) ⬝ᵥ (B t *ᵥ v) = g t := by
      have e1 : (B t *ᵥ v) ⬝ᵥ (B t *ᵥ v) = v ⬝ᵥ (((B t)ᵀ * B t) *ᵥ v) := by
        rw [← mulVec_mulVec, dotProduct_mulVec v, vecMul_transpose]
      have e2 : y t ⬝ᵥ y t = v ⬝ᵥ ((A t * (A t)ᵀ) *ᵥ v) := by
        rw [← mulVec_mulVec, dotProduct_mulVec v, ← mulVec_transpose]
      rw [e1, hbal t ht]
      exact e2.symm
    have hRy : (R t *ᵥ y t) ⬝ᵥ (R t *ᵥ y t) ≤ F t ^ 2 * g t := by
      have hsq : F t ^ 2 = ∑ i, ∑ j, R t i j ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [hsq, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (R t i) (y t)
      simpa [mulVec, dotProduct, sq, hg] using this
    have hF0 : 0 ≤ F t := Real.sqrt_nonneg _
    have hFM : F t ≤ M := (le_abs_self _).trans (hM t ⟨ht, ht'⟩)
    have hcs : |(R t *ᵥ y t) ⬝ᵥ (B t *ᵥ v)| ≤ F t * g t := by
      refine abs_le_of_sq_le_sq ?_ (mul_nonneg hF0 (hgn t))
      have h1 : ((R t *ᵥ y t) ⬝ᵥ (B t *ᵥ v)) ^ 2
          ≤ ((R t *ᵥ y t) ⬝ᵥ (R t *ᵥ y t)) * ((B t *ᵥ v) ⬝ᵥ (B t *ᵥ v)) := by
        simpa [dotProduct, sq] using
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (R t *ᵥ y t) (B t *ᵥ v)
      rw [hBv] at h1
      refine h1.trans ((mul_le_mul_of_nonneg_right hRy (hgn t)).trans_eq (by ring))
    have h2 := hcs.trans (mul_le_mul_of_nonneg_right hFM (hgn t))
    rw [abs_le] at h2 ⊢
    have h3 := mul_le_mul_of_nonneg_right (le_abs_self lam) (hgn t)
    have h4 := mul_le_mul_of_nonneg_right (neg_le_abs lam) (hgn t)
    constructor <;> linarith [h2.1, h2.2]
  have key := zero_iff_of_rate hT (fun t ht _ => hd t ht) hgn hbound
  have e : ∀ t, g t = 0 ↔ (A t)ᵀ *ᵥ v = 0 := fun t => dotProduct_self_eq_zero
  rw [← e, ← e, key]

/-- The stop-gradient case `C = A`. -/
theorem colspace_const_sg {lam : ℝ} {Sig Syx : Matrix m m ℝ} {A : ℝ → Matrix n m ℝ} {B : ℝ → Matrix n n ℝ}
    (h : IsSolC lam Sig Syx A B A) (h0 : (B 0)ᵀ * B 0 = A 0 * (A 0)ᵀ) {T : ℝ} (hT : 0 ≤ T) :
    LinearMap.range (A T).mulVecLin = LinearMap.range (A 0).mulVecLin :=
  (colspace_const h (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j t ht =>
    ((h t ht).1 i j).continuousWithinAt) h0 hT).2

/-- The moving-average case `C' = κ (A - C)`. -/
theorem colspace_const_ema {lam kap : ℝ} {Sig Syx : Matrix m m ℝ} {A : ℝ → Matrix n m ℝ}
    {B : ℝ → Matrix n n ℝ} {C : ℝ → Matrix n m ℝ} (h : IsSolC lam Sig Syx A B C)
    (hC : ∀ t, 0 ≤ t → HasFwd C (kap • (A t - C t)) t) (h0 : (B 0)ᵀ * B 0 = A 0 * (A 0)ᵀ) {T : ℝ}
    (hT : 0 ≤ T) : LinearMap.range (A T).mulVecLin = LinearMap.range (A 0).mulVecLin :=
  (colspace_const h (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j t ht =>
    (hC t ht i j).continuousWithinAt) h0 hT).2

/-- A balanced solution with nonzero encoder: `ρ = 1`, `τ = 3`, `λ = 2`, `A = B = 2 I`. -/
theorem colspace_nonvacuous :
    ∃ (A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ), IsSolC 2 ((1:ℝ) • 1) ((3:ℝ) • 1) A B A ∧
      (B 0)ᵀ * B 0 = A 0 * (A 0)ᵀ ∧ A 0 ≠ 0 := by
  refine ⟨fun _ => (2:ℝ) • 1, fun _ => (2:ℝ) • 1, fun t _ => ⟨?_, ?_⟩, by simp, fun h => ?_⟩
  · refine (fwd_const _ t).congr_deriv ?_
    rw [fieldA_iso]
    simp only [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    module
  · refine (fwd_const _ t).congr_deriv ?_
    rw [fieldB_iso]
    simp only [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    module
  · have := congrFun (congrFun h 0) 0
    simp at this

end Col

/-! ## The orbit of an equilibrium -/

section Orbit

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]

/-- The skew-symmetric matrices. -/
def skew (k : Type*) : Submodule ℝ (Matrix k k ℝ) where
  carrier := {K | Kᵀ = -K}
  add_mem' {a b} ha hb := by
    change (a + b)ᵀ = -(a + b)
    rw [transpose_add, ha, hb, neg_add]
  zero_mem' := by simp
  smul_mem' c a ha := by
    change (c • a)ᵀ = -(c • a)
    rw [transpose_smul, ha, smul_neg]

lemma finrank_skew (k : Type*) [Fintype k] :
    2 * Module.finrank ℝ (skew k) = Fintype.card k * (Fintype.card k - 1) := by
  classical
  letI : LinearOrder k := LinearOrder.lift' (Fintype.equivFin k) (Fintype.equivFin k).injective
  have anti : ∀ K : skew k, ∀ i j, K.1 j i = -K.1 i j := fun K i j => by
    have := congrFun (congrFun (show K.1ᵀ = -K.1 from K.2) i) j
    simpa using this
  let e : skew k ≃ₗ[ℝ] ({p : k × k // p.1 < p.2} → ℝ) :=
    { toFun := fun K p => K.1 p.1.1 p.1.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨Matrix.of fun i j =>
          if h : i < j then f ⟨(i, j), h⟩ else if h' : j < i then -f ⟨(j, i), h'⟩ else 0, by
        change _ᵀ = -_
        ext i j
        simp only [transpose_apply, Matrix.of_apply, Matrix.neg_apply]
        rcases lt_trichotomy i j with h | h | h
        · simp [h, h.asymm]
        · subst h; simp
        · simp [h, h.asymm]⟩
      left_inv := fun K => by
        refine Subtype.ext (Matrix.ext fun i j => ?_)
        simp only [Matrix.of_apply]
        rcases lt_trichotomy i j with h | h | h
        · simp [h]
        · subst h
          have := anti K i i
          simp only [lt_irrefl, dite_false]
          linarith
        · simp [h, h.asymm, anti K i j]
      right_inv := fun f => by
        funext ⟨⟨i, j⟩, h⟩
        simp [show i < j from h] }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]
  set L := Finset.univ.filter fun p : k × k => p.1 < p.2 with hL
  set G := Finset.univ.filter fun p : k × k => p.2 < p.1 with hG
  have hLG : L.card = G.card := by
    refine Finset.card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_ <;> simp [hL, hG]
  have hdisj : Disjoint L G := by
    rw [Finset.disjoint_left]
    intro p hp hq
    simp only [hL, hG, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    exact hp.asymm hq
  have hun : L ∪ G = (Finset.univ : Finset k).offDiag := by
    ext p
    simp only [hL, hG, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag]
    exact lt_or_lt_iff_ne
  have := congrArg Finset.card hun
  rw [Finset.card_union_of_disjoint hdisj, ← hLG, Finset.offDiag_card, Finset.card_univ] at this
  rw [two_mul, this, Nat.mul_sub_one]

/-- Skew matrices that annihilate `A` have dimension at most that of the skew matrices of size `n - rank A`. -/
lemma finrank_ann (A : Matrix n m ℝ) (N : Submodule ℝ (Matrix n n ℝ))
    (hN : ∀ K ∈ N, Kᵀ = -K ∧ K * A = 0) :
    2 * Module.finrank ℝ N ≤ (Fintype.card n - A.rank) * (Fintype.card n - A.rank - 1) := by
  classical
  set V := LinearMap.ker Aᵀ.mulVecLin with hV
  set d := Module.finrank ℝ V with hd
  have hdim : d = Fintype.card n - A.rank := by
    have := LinearMap.finrank_range_add_finrank_ker Aᵀ.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at this
    have h2 : Module.finrank ℝ (LinearMap.range Aᵀ.mulVecLin) = A.rank := by
      rw [← Matrix.rank_transpose A]; rfl
    rw [h2, ← hV, ← hd] at this
    omega
  let b := Module.finBasis ℝ V
  let f : (Fin d → ℝ) →ₗ[ℝ] (n → ℝ) := V.subtype ∘ₗ b.equivFun.symm.toLinearMap
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact V.injective_subtype.comp b.equivFun.symm.injective
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective hf
  set W := LinearMap.toMatrix' f with hW
  set L := LinearMap.toMatrix' g with hL
  have hLW : L * W = 1 := by
    rw [hL, hW, ← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  have hfix : ∀ y ∈ V, (W * L) *ᵥ y = y := by
    intro y hy
    have : y = W *ᵥ b.equivFun ⟨y, hy⟩ := by
      rw [hW, LinearMap.toMatrix'_mulVec]
      simp [f]
    rw [this, mulVec_mulVec, Matrix.mul_assoc, hLW, Matrix.mul_one]
  have hK : ∀ K ∈ N, W * (L * K * Lᵀ) * Wᵀ = K := by
    intro K hKN
    obtain ⟨hs, hA⟩ := hN K hKN
    have h1 : (W * L) * K = K := by
      have hcol : ∀ w, K *ᵥ w ∈ V := by
        intro w
        change Aᵀ *ᵥ (K *ᵥ w) = 0
        have : Aᵀ * K = 0 := by
          have := congrArg Matrix.transpose hA
          rw [transpose_mul, transpose_zero, hs, Matrix.mul_neg, neg_eq_zero] at this
          exact this
        rw [mulVec_mulVec, this, zero_mulVec]
      refine Matrix.toLin'.injective (LinearMap.ext fun w => ?_)
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← mulVec_mulVec, hfix _ (hcol w)]
    have h2 : K * (W * L)ᵀ = K := by
      have := congrArg Matrix.transpose h1
      rw [transpose_mul, hs, Matrix.neg_mul, neg_inj] at this
      exact this
    calc W * (L * K * Lᵀ) * Wᵀ = ((W * L) * K) * (W * L)ᵀ := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = K := by rw [h1, h2]
  let φ : N →ₗ[ℝ] skew (Fin d) :=
    { toFun := fun K => ⟨L * K.1 * Lᵀ, by
        change _ᵀ = -_
        rw [transpose_mul, transpose_mul, transpose_transpose, (hN _ K.2).1, Matrix.neg_mul,
          Matrix.mul_neg, Matrix.mul_assoc]⟩
      map_add' := fun K K' => Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun c K => Subtype.ext (by simp) }
  have hφ : Function.Injective φ := by
    intro K K' h
    refine Subtype.ext ?_
    rw [← hK _ K.2, ← hK _ K'.2]
    have : L * K.1 * Lᵀ = L * K'.1 * Lᵀ := congrArg Subtype.val h
    rw [this]
  have h1 := LinearMap.finrank_le_finrank_of_injective hφ
  have h2 := finrank_skew (Fin d)
  rw [Fintype.card_fin] at h2
  rw [← hdim, ← h2]
  omega

/-- A linear image of the skew matrices has dimension at least `k (2 n - k - 1) / 2`, `k = rank A`, if the map
determines `K A`. -/
lemma finrank_image {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (A : Matrix n m ℝ)
    (Φ : Matrix n n ℝ →ₗ[ℝ] E) (hΦ : ∀ K, Φ K = 0 → K * A = 0) :
    A.rank * (2 * Fintype.card n - A.rank - 1) / 2 ≤ Module.finrank ℝ ((skew n).map Φ) := by
  set f : skew n →ₗ[ℝ] E := Φ ∘ₗ (skew n).subtype with hf
  have hr : LinearMap.range f = (skew n).map Φ := by
    rw [hf, LinearMap.range_comp, Submodule.range_subtype]
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  rw [hr] at h1
  have h2 := finrank_ann A ((LinearMap.ker f).map (skew n).subtype) (by
    rintro _ ⟨K, hK, rfl⟩
    exact ⟨K.2, hΦ _ hK⟩)
  rw [Submodule.finrank_map_subtype_eq] at h2
  have h3 := finrank_skew n
  have hk : A.rank ≤ Fintype.card n := A.rank_le_card_height
  set N := Fintype.card n
  set k := A.rank
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  have h4 : N - k = d := by omega
  rw [h4] at h2
  have h5 : k * (2 * N - k - 1) + d * (d - 1) = N * (N - 1) := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · simp [h0] at hd ⊢; rw [hd]
    have e1 : 2 * N - k - 1 = k + 2 * d - 1 := by omega
    rw [e1, hd]
    rcases Nat.eq_zero_or_pos d with h6 | h6
    · simp [h6]
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le h0
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le h6
    rw [ha, hb]
    have f1 : 1 + a + 2 * (1 + b) - 1 = a + 2 * b + 2 := by omega
    have f2 : 1 + b - 1 = b := by omega
    have f3 : 1 + a + (1 + b) - 1 = a + b + 1 := by omega
    rw [f1, f2, f3]; ring
  omega

/-- The map `K ↦ (K A, K B - B K, K C)`. -/
def tangent (A C : Matrix n m ℝ) (B : Matrix n n ℝ) :
    Matrix n n ℝ →ₗ[ℝ] Matrix n m ℝ × Matrix n n ℝ × Matrix n m ℝ where
  toFun K := (K * A, K * B - B * K, K * C)
  map_add' K L := by
    refine Prod.ext (by simp [Matrix.add_mul]) (Prod.ext ?_ (by simp [Matrix.add_mul]))
    simp only [Matrix.add_mul, Matrix.mul_add, Prod.snd_add, Prod.fst_add]; abel
  map_smul' c K := by
    refine Prod.ext (by simp) (Prod.ext ?_ (by simp))
    simp [smul_sub]

/-- **Proposition 4.** At an equilibrium of the moving-average flow with `rank A = k`, the tangent vectors
`(K A, K B - B K, K C)`, `K` skew, form a space of dimension at least `k (2 n - k - 1) / 2` in the kernel of the
Jacobian. -/
theorem orbit_dim {lam kap : ℝ} {Sig Syx : Matrix m m ℝ} {A C : Matrix n m ℝ} {B : Matrix n n ℝ}
    (hA : fieldA lam Sig Syx A B C = 0) (hB : fieldB lam Sig Syx A B C = 0) (hC : kap • (A - C) = 0) :
    A.rank * (2 * Fintype.card n - A.rank - 1) / 2 ≤ Module.finrank ℝ ((skew n).map (tangent A C B)) ∧
      ∀ w ∈ (skew n).map (tangent A C B),
        NullSet.dfield lam Sig Syx A B C w.1 w.2.1 w.2.2 = 0 ∧ kap • (w.1 - w.2.2) = 0 := by
  refine ⟨finrank_image A _ fun K h => congrArg Prod.fst h, ?_⟩
  rintro _ ⟨K, hK, rfl⟩
  exact NullSet.orbit_jac hK hA hB hC

/-- The map `K ↦ (K A, K B - B K)`. -/
def tangentSG (A : Matrix n m ℝ) (B : Matrix n n ℝ) : Matrix n n ℝ →ₗ[ℝ] NullSet.St n m where
  toFun K := (K * A, K * B - B * K)
  map_add' K L := by
    refine Prod.ext (by simp [Matrix.add_mul]) ?_
    simp only [Matrix.add_mul, Matrix.mul_add, Prod.snd_add]; abel
  map_smul' c K := by
    refine Prod.ext (by simp) ?_
    simp [smul_sub]

/-- **Proposition 4, stop-gradient flow.** The tangent space of the orbit has dimension at least
`k (2 n - k - 1) / 2` and lies in the kernel of the Jacobian. -/
theorem orbit_dim_sg {lam : ℝ} {Sig Syx : Matrix m m ℝ} {p : NullSet.St n m}
    (h : NullSet.sgField lam Sig Syx p = 0) :
    p.1.rank * (2 * Fintype.card n - p.1.rank - 1) / 2
        ≤ Module.finrank ℝ ((skew n).map (tangentSG p.1 p.2)) ∧
      (skew n).map (tangentSG p.1 p.2) ≤ LinearMap.ker (NullSet.jac lam Sig Syx p) := by
  refine ⟨finrank_image p.1 _ fun K h => congrArg Prod.fst h, ?_⟩
  rintro _ ⟨K, hK, rfl⟩
  exact (NullSet.orbit_jac (kap := 0) (C := p.1) hK (congrArg Prod.fst h) (congrArg Prod.snd h)
    (zero_smul _ _)).1

/-- An equilibrium with `n = 3`, `rank A = 1`: the tangent space has dimension at least `2`. -/
theorem orbit_dim_nonvacuous :
    2 ≤ Module.finrank ℝ (LinearMap.ker (NullSet.jac 2 ((1:ℝ) • 1) ((3:ℝ) • 1)
      (NullSet.pt 1 1 (Pi.single (0 : Fin 3) 1)))) := by
  have h := orbit_dim_sg (NullSet.equil_instance (r := 1) (Or.inl rfl))
  set p : NullSet.St (Fin 3) (Fin 1) := NullSet.pt 1 1 (Pi.single (0 : Fin 3) 1) with hp
  have hr : p.1.rank = 1 := by
    refine le_antisymm ((Matrix.rank_le_card_width _).trans (by simp)) ?_
    refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
    have h1 : LinearMap.range p.1.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 h0
    have h2 : p.1 *ᵥ (fun _ => 1) = 0 := by
      have : p.1.mulVecLin (fun _ => 1) ∈ LinearMap.range p.1.mulVecLin := ⟨_, rfl⟩
      rw [h1] at this
      exact this
    have := congrFun h2 0
    simp [hp, NullSet.pt, mulVec, dotProduct] at this
  have h3 := h.1.trans (Submodule.finrank_mono h.2)
  rw [hr] at h3
  simpa using h3

end Orbit

end Rest
end NcConv
