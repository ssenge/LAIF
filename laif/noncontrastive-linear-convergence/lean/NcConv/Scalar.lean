import NcConv.Reduce

/-!
# The stop-gradient flow with scalar input: global convergence

For a scalar input (`Σ = ρ`, `Σyx = τ`, `ρ > 0`, `τ ≠ 0`, `λ > 0`, target `C = A`) every solution on `[0, ∞)`
converges to an equilibrium: the origin, or `(r e, sgn τ · r e eᵀ)` with `|e| = 1` and `ρ r² - |τ| r + λ = 0`.

* `bounded`: every solution is bounded.
* `origin_attracts`: all solutions starting near the origin converge to it.
* `converges`: every solution converges to an equilibrium.
* `zero_iff`: for `τ² - 4ρλ < 0` every solution converges to the origin.
* `basin_open`: the set of starts whose solutions converge to the origin is open.
* `exists_sol`: from every start there is a solution on `[0, ∞)`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Matrix Filter Topology Set

namespace NcConv

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## Scalar facts -/

/-- A bounded function cannot have derivative eventually above a positive constant. -/
lemma no_drift {f f' : ℝ → ℝ} {M c : ℝ} (hd : ∀ᶠ t in atTop, HasDerivAt f (f' t) t)
    (hM : ∀ᶠ t in atTop, |f t| ≤ M) (hc0 : 0 < c) (hc : ∀ᶠ t in atTop, c ≤ f' t) : False := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hd.and (hM.and hc))
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hT T le_rfl).2.1
  set s := T + (2 * M + 1) / c with hs
  have hTs : T ≤ s := by rw [hs]; have : 0 ≤ (2 * M + 1) / c := by positivity
                         linarith
  have key : c * (s - T) ≤ f s - f T := by
    refine (convex_Ici T).mul_sub_le_image_sub_of_le_deriv
      (fun t ht => (hT t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => ?_) (fun t ht => ?_) T self_mem_Ici s hTs hTs
    · rw [interior_Ici] at ht; exact (hT t ht.le).1.differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht; rw [(hT t ht.le).1.deriv]; exact (hT t ht.le).2.2
  have h1 : c * (s - T) = 2 * M + 1 := by
    rw [hs, add_sub_cancel_left]; field_simp
  have a1 := abs_le.1 (hT s hTs).2.1
  have a2 := abs_le.1 (hT T le_rfl).2.1
  linarith [a1.2, a2.1]

lemma tendsto_expneg {mu : ℝ} (hmu : 0 < mu) : Tendsto (fun t => Real.exp (-(mu * t))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hmu)

/-- A bounded function with derivative at least `-K e^{-μ t}` converges. -/
lemma tendsto_of_deriv_ge {f f' : ℝ → ℝ} {K mu M : ℝ} (hmu : 0 < mu) (hK : 0 ≤ K)
    (hd : ∀ᶠ t in atTop, HasDerivAt f (f' t) t) (hM : ∀ᶠ t in atTop, f t ≤ M)
    (hge : ∀ᶠ t in atTop, -(K * Real.exp (-(mu * t))) ≤ f' t) : ∃ L, Tendsto f atTop (𝓝 L) := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hd.and (hM.and hge))
  set h := fun t => f t - K / mu * Real.exp (-(mu * t)) with hh
  have hhd : ∀ t, T ≤ t → HasDerivAt h (f' t + K * Real.exp (-(mu * t))) t := by
    intro t ht
    have he : HasDerivAt (fun s => Real.exp (-(mu * s))) (Real.exp (-(mu * t)) * -(mu * 1)) t :=
      ((hasDerivAt_id t).const_mul mu).neg.exp
    refine ((hT t ht).1.fun_sub (he.const_mul (K / mu))).congr_deriv ?_
    field_simp
    ring
  have hmono : MonotoneOn h (Ici T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici T)
      (fun t ht => (hhd t ht).continuousAt.continuousWithinAt)
      (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Ici] at ht; exact (hhd t ht.le).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht; rw [(hhd t ht.le).deriv]; linarith [(hT t ht.le).2.2]
  have hm : Monotone (fun t => h (max t T)) := fun a b hab =>
    hmono (mem_Ici.2 (le_max_right a T)) (mem_Ici.2 (le_max_right b T))
      (max_le_max_right T hab)
  have hb : BddAbove (range fun t => h (max t T)) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨t, rfl⟩
    have h1 := (hT _ (le_max_right t T)).2.1
    have h2 : 0 ≤ K / mu * Real.exp (-(mu * max t T)) := by positivity
    simp only [hh]; linarith
  have hlim := tendsto_atTop_ciSup hm hb
  have h2 : Tendsto h atTop (𝓝 (⨆ t, h (max t T))) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop T] with t ht
    rw [max_eq_left ht]
  refine ⟨_, (h2.add ((tendsto_expneg hmu).const_mul (K / mu))).congr fun t => ?_⟩
  simp only [hh]; ring

/-- If `x' = g(x) + e` with `e → 0` and `g z > 0`, then `x` eventually stays on one side of `z`. -/
lemma one_side {x e : ℝ → ℝ} {g : ℝ → ℝ} {z : ℝ} (hd : ∀ᶠ t in atTop, HasDerivAt x (g (x t) + e t) t)
    (he : Tendsto e atTop (𝓝 0)) (hz : 0 < g z) :
    (∀ᶠ t in atTop, x t ≤ z) ∨ (∀ᶠ t in atTop, z ≤ x t) := by
  have h1 : ∀ᶠ t in atTop, -g z < e t := he.eventually (lt_mem_nhds (by linarith))
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hd.and h1)
  by_cases h : ∃ t0, T ≤ t0 ∧ z ≤ x t0
  · obtain ⟨t0, ht0, hx⟩ := h
    right
    filter_upwards [eventually_ge_atTop t0] with t ht
    have := image_le_of_deriv_right_lt_deriv_boundary (f := fun s => -x s)
      (f' := fun s => -(g (x s) + e s)) (a := t0) (b := t)
      (fun s hs => (hT s (ht0.trans hs.1)).1.neg.continuousAt.continuousWithinAt)
      (fun s hs => (hT s (ht0.trans hs.1)).1.neg.hasDerivWithinAt)
      (B := fun _ => -z) (B' := fun _ => 0) (neg_le_neg hx) (fun s => hasDerivAt_const s _)
      (fun s hs heq => by
        have hxs : x s = z := neg_injective heq
        have := (hT s (ht0.trans hs.1)).2
        rw [hxs]; linarith) (right_mem_Icc.2 ht)
    exact neg_le_neg_iff.1 this
  · left
    filter_upwards [eventually_ge_atTop T] with t ht
    exact le_of_not_ge fun hc => h ⟨t, ht, hc⟩

/-- A bounded solution of `x' = g(x) + e`, `e → 0`, converges when `g` is a nonzero polynomial. -/
lemma tendsto_scalar {x e : ℝ → ℝ} {P : Polynomial ℝ} (hP : P ≠ 0) {lo hi : ℝ}
    (hd : ∀ᶠ t in atTop, HasDerivAt x (P.eval (x t) + e t) t) (he : Tendsto e atTop (𝓝 0))
    (hlo : ∀ᶠ t in atTop, lo ≤ x t) (hhi : ∀ᶠ t in atTop, x t ≤ hi) :
    ∃ L, Tendsto x atTop (𝓝 L) ∧ P.eval L = 0 := by
  have hbu : IsBoundedUnder (· ≤ ·) atTop x := ⟨hi, hhi⟩
  have hbl : IsBoundedUnder (· ≥ ·) atTop x := ⟨lo, hlo⟩
  have side : ∀ z, P.eval z ≠ 0 → (∀ᶠ t in atTop, x t ≤ z) ∨ (∀ᶠ t in atTop, z ≤ x t) := by
    intro z hz
    rcases lt_or_gt_of_ne hz with h | h
    · have hd' : ∀ᶠ t in atTop, HasDerivAt (fun s => -x s) (-P.eval (-(-x t)) + -e t) t := by
        filter_upwards [hd] with t ht
        rw [neg_neg, ← neg_add]; exact ht.neg
      rcases one_side (g := fun y => -P.eval (-y)) (z := -z) hd' (by simpa using he.neg)
        (by simpa using h) with h' | h'
      · right; filter_upwards [h'] with t ht; linarith
      · left; filter_upwards [h'] with t ht; linarith
    · exact one_side (g := fun y => P.eval y) hd he h
  have heq : liminf x atTop = limsup x atTop := by
    refine le_antisymm (liminf_le_limsup hbu hbl) (le_of_not_gt fun hlt => ?_)
    have hfin : {y | P.IsRoot y}.Finite := Polynomial.finite_setOfPred_isRoot hP
    obtain ⟨z, hz, hzr⟩ := ((Ioo_infinite hlt).sdiff hfin).nonempty
    rcases side z hzr with h | h
    · exact absurd (limsup_le_of_le hbl.isCoboundedUnder_le h) (not_le.2 hz.2)
    · exact absurd (le_liminf_of_le hbu.isCoboundedUnder_ge h) (not_le.2 hz.1)
  have hlim : Tendsto x atTop (𝓝 (liminf x atTop)) :=
    tendsto_of_liminf_eq_limsup rfl heq.symm hbu hbl
  set L := liminf x atTop
  refine ⟨L, hlim, by_contra fun hL => ?_⟩
  have hd1 : Tendsto (fun t => P.eval (x t) + e t) atTop (𝓝 (P.eval L)) := by
    simpa using (((P.continuous.tendsto L).comp hlim).add he)
  have hM : ∀ᶠ t in atTop, |x t| ≤ |L| + 1 := by
    filter_upwards [hlim.abs.eventually (gt_mem_nhds (lt_add_one |L|))] with t ht
    exact ht.le
  rcases lt_or_gt_of_ne hL with h | h
  · refine no_drift (f := fun s => -x s) (f' := fun t => -(P.eval (x t) + e t)) (M := |L| + 1)
      (c := -P.eval L / 2) (hd.mono fun t ht => ht.neg) (hM.mono fun t ht => by rwa [abs_neg])
      (by linarith) ?_
    filter_upwards [hd1.eventually (gt_mem_nhds (show P.eval L < P.eval L / 2 by linarith))] with t ht
    linarith
  · refine no_drift (c := P.eval L / 2) hd hM (by linarith) ?_
    filter_upwards [hd1.eventually (lt_mem_nhds (show P.eval L / 2 < P.eval L by linarith))] with t ht
    exact ht.le

/-! ## The flow in vector form -/

/-- State: the encoder column and the entries of the predictor. -/
abbrev St (n : Type*) := (n → ℝ) × (n → n → ℝ)

/-- `B a`. -/
def bv (x : St n) : n → ℝ := fun i => ∑ j, x.2 i j * x.1 j

/-- `Bᵀ a`. -/
def cv (x : St n) : n → ℝ := fun j => ∑ i, x.2 i j * x.1 i

/-- `|a|²`. -/
def qq (x : St n) : ℝ := x.1 ⬝ᵥ x.1

/-- The entries of `Bᵀ B - a aᵀ`. -/
def Dm (x : St n) (i j : n) : ℝ := (∑ k, x.2 k i * x.2 k j) - x.1 i * x.1 j

/-- The sum of the absolute values of the entries of the gap. -/
def dd (x : St n) : ℝ := ∑ i, ∑ j, |Dm x i j|

/-- `R = ρ B a - τ a`. -/
def Rv (rho tau : ℝ) (x : St n) : n → ℝ := fun i => rho * bv x i - tau * x.1 i

/-- The stop-gradient field in vector form. -/
def vf (rho tau lam : ℝ) (x : St n) : St n :=
  (fun i => -((∑ k, x.2 k i * Rv rho tau x k) + lam * x.1 i),
   fun i j => -(Rv rho tau x i * x.1 j + lam * x.2 i j))

lemma qq_nonneg (x : St n) : 0 ≤ qq x := Finset.sum_nonneg fun i _ => mul_self_nonneg _

lemma dd_nonneg (x : St n) : 0 ≤ dd x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma sq_le_dot (v : n → ℝ) (i : n) : v i ^ 2 ≤ v ⬝ᵥ v := by
  rw [sq]
  exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)

lemma abs_le_sqrt_dot (v : n → ℝ) (i : n) : |v i| ≤ Real.sqrt (v ⬝ᵥ v) :=
  Real.abs_le_sqrt (sq_le_dot v i)

lemma abs_dot_le {u v : n → ℝ} {U V : ℝ} (hu : ∀ i, |u i| ≤ U) (hv : ∀ i, |v i| ≤ V) :
    |u ⬝ᵥ v| ≤ Fintype.card n * (U * V) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i ∈ Finset.univ, |u i * v i| ≤ U * V := fun i _ => by
    rw [abs_mul]; exact mul_le_mul (hu i) (hv i) (abs_nonneg _) ((abs_nonneg _).trans (hu i))
  simpa using Finset.sum_le_card_nsmul _ _ _ this

lemma abs_Dm_mulVec (x : St n) (v : n → ℝ) {V : ℝ} (hv : ∀ j, |v j| ≤ V) (i : n) :
    |∑ j, Dm x i j * v j| ≤ dd x * V := by
  have hV : 0 ≤ V := (abs_nonneg _).trans (hv i)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∑ j, |Dm x i j| ≤ dd x :=
    Finset.single_le_sum (f := fun k => ∑ j, |Dm x k j|)
      (fun k _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 hV)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)

/-- `v ⬝ D v ≤ d |v|²`. -/
lemma quad_le (x : St n) (v : n → ℝ) :
    |∑ i, v i * ∑ j, Dm x i j * v j| ≤ dd x * (v ⬝ᵥ v) := by
  have h0 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [dd, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_mul, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (mul_le_mul (abs_le_sqrt_dot v i) (abs_le_sqrt_dot v j) (abs_nonneg _)
    (Real.sqrt_nonneg _)).trans ?_
  rw [Real.mul_self_sqrt h0]

/-- `|B v|² = v ⬝ D v + (a ⬝ v)²`. -/
lemma norm_Bv (x : St n) (v : n → ℝ) :
    (fun i => ∑ j, x.2 i j * v j) ⬝ᵥ (fun i => ∑ j, x.2 i j * v j)
      = (∑ i, v i * ∑ j, Dm x i j * v j) + (x.1 ⬝ᵥ v) ^ 2 := by
  have h1 : (fun i => ∑ j, x.2 i j * v j) ⬝ᵥ (fun i => ∑ j, x.2 i j * v j)
      = ∑ i, ∑ j, ∑ k, x.2 k i * x.2 k j * v i * v j := by
    simp only [dotProduct, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have h2 : (x.1 ⬝ᵥ v) ^ 2 = ∑ i, ∑ j, x.1 i * x.1 j * v i * v j := by
    rw [sq]; simp only [dotProduct, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Dm, ← Finset.sum_mul, ← Finset.sum_mul]; ring

/-- `a ⬝ D a`. -/
def aDa (x : St n) : ℝ := ∑ i, x.1 i * ∑ j, Dm x i j * x.1 j

lemma abs_aDa (x : St n) : |aDa x| ≤ dd x * qq x := quad_le x x.1

lemma bb_eq (x : St n) : bv x ⬝ᵥ bv x = qq x ^ 2 + aDa x := by
  rw [add_comm]; exact norm_Bv x x.1

lemma entry_sq_le (x : St n) (i j : n) : x.2 i j ^ 2 ≤ dd x + qq x := by
  have h1 : x.2 i j ^ 2 ≤ ∑ k, x.2 k j * x.2 k j := by
    rw [sq]
    exact Finset.single_le_sum (f := fun k => x.2 k j * x.2 k j) (fun k _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  have h2 : Dm x j j ≤ dd x := by
    refine (le_abs_self _).trans (le_trans ?_ (Finset.single_le_sum
      (f := fun k => ∑ l, |Dm x k l|) (fun k _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)))
    exact Finset.single_le_sum (f := fun l => |Dm x j l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have h3 : x.1 j * x.1 j ≤ qq x := by rw [← sq]; exact sq_le_dot x.1 j
  unfold Dm at h2
  linarith

lemma a_cv (x : St n) : x.1 ⬝ᵥ cv x = x.1 ⬝ᵥ bv x := by
  simp only [dotProduct, cv, bv, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- A trajectory on `[0, T]`. -/
def IsTraj (rho tau lam : ℝ) (x : ℝ → St n) (T : ℝ) : Prop :=
  ContinuousOn x (Icc 0 T) ∧ ∀ t ∈ Ico 0 T, HasDerivWithinAt x (vf rho tau lam (x t)) (Ici t) t

/-- A solution on `[0, ∞)`. -/
def IsSolV (rho tau lam : ℝ) (x : ℝ → St n) : Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt x (vf rho tau lam (x t)) (Ici 0) t

lemma IsSolV.cont {rho tau lam : ℝ} {x : ℝ → St n} (h : IsSolV rho tau lam x) :
    ContinuousOn x (Ici 0) := fun t ht => (h t ht).continuousWithinAt

lemma IsSolV.traj {rho tau lam : ℝ} {x : ℝ → St n} (h : IsSolV rho tau lam x) (T : ℝ) :
    IsTraj rho tau lam x T :=
  ⟨h.cont.mono Icc_subset_Ici_self, fun t ht => (h t ht.1).mono (Ici_subset_Ici.2 ht.1)⟩

lemma IsSolV.deriv {rho tau lam : ℝ} {x : ℝ → St n} (h : IsSolV rho tau lam x) {t : ℝ} (ht : 0 < t) :
    HasDerivAt x (vf rho tau lam (x t)) t := (h t ht.le).hasDerivAt (Ici_mem_nhds ht)

lemma IsSolV.shift {rho tau lam : ℝ} {x : ℝ → St n} (h : IsSolV rho tau lam x) {T : ℝ} (hT : 0 ≤ T) :
    IsSolV rho tau lam (fun s => x (T + s)) := by
  intro t ht
  have hg : HasDerivWithinAt (fun s : ℝ => T + s) 1 (Ici 0) t :=
    ((hasDerivAt_id t).const_add T).hasDerivWithinAt
  have := (h (T + t) (add_nonneg hT ht)).scomp t hg (fun s hs => add_nonneg hT hs)
  rw [one_smul] at this
  exact this

/-! ### Derivatives along the flow -/

section Deriv

variable {rho tau lam : ℝ} {x : ℝ → St n} {t : ℝ} {s : Set ℝ}
  (h : HasDerivWithinAt x (vf rho tau lam (x t)) s t)

include h

lemma d_a (i : n) : HasDerivWithinAt (fun u => (x u).1 i) ((vf rho tau lam (x t)).1 i) s t :=
  hasDerivWithinAt_pi.1
    ((ContinuousLinearMap.fst ℝ (n → ℝ) (n → n → ℝ)).hasFDerivAt.comp_hasDerivWithinAt t h) i

lemma d_B (i j : n) : HasDerivWithinAt (fun u => (x u).2 i j) ((vf rho tau lam (x t)).2 i j) s t :=
  hasDerivWithinAt_pi.1 (hasDerivWithinAt_pi.1
    ((ContinuousLinearMap.snd ℝ (n → ℝ) (n → n → ℝ)).hasFDerivAt.comp_hasDerivWithinAt t h) i) j

lemma d_qq : HasDerivWithinAt (fun u => qq (x u))
    (2 * (-rho * (bv (x t) ⬝ᵥ bv (x t)) + tau * ((x t).1 ⬝ᵥ bv (x t)) - lam * qq (x t))) s t := by
  have hd : HasDerivWithinAt (fun u => qq (x u))
      (∑ i, ((vf rho tau lam (x t)).1 i * (x t).1 i + (x t).1 i * (vf rho tau lam (x t)).1 i)) s t :=
    HasDerivWithinAt.fun_sum fun i _ => (d_a h i).fun_mul (d_a h i)
  refine hd.congr_deriv ?_
  have key : (x t).1 ⬝ᵥ (vf rho tau lam (x t)).1
      = -(bv (x t) ⬝ᵥ Rv rho tau (x t)) - lam * qq (x t) := by
    have : (x t).1 ⬝ᵥ (fun i => ∑ k, (x t).2 k i * Rv rho tau (x t) k)
        = bv (x t) ⬝ᵥ Rv rho tau (x t) := by
      simp only [dotProduct, bv, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [← this]
    simp only [vf, qq, dotProduct]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have key2 : bv (x t) ⬝ᵥ Rv rho tau (x t)
      = rho * (bv (x t) ⬝ᵥ bv (x t)) - tau * ((x t).1 ⬝ᵥ bv (x t)) := by
    simp only [dotProduct, Rv, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have : ∑ i, ((vf rho tau lam (x t)).1 i * (x t).1 i + (x t).1 i * (vf rho tau lam (x t)).1 i)
      = 2 * ((x t).1 ⬝ᵥ (vf rho tau lam (x t)).1) := by
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this, key, key2]; ring

lemma d_Dm (i j : n) :
    HasDerivWithinAt (fun u => Dm (x u) i j) (-2 * lam * Dm (x t) i j) s t := by
  have hd := (HasDerivWithinAt.fun_sum (u := Finset.univ)
    fun k _ => (d_B h k i).fun_mul (d_B h k j)).fun_sub ((d_a h i).fun_mul (d_a h j))
  refine hd.congr_deriv ?_
  have e : ∑ k, ((vf rho tau lam (x t)).2 k i * (x t).2 k j + (x t).2 k i * (vf rho tau lam (x t)).2 k j)
      = -((∑ k, (x t).2 k j * Rv rho tau (x t) k) * (x t).1 i)
        - (∑ k, (x t).2 k i * Rv rho tau (x t) k) * (x t).1 j
        - 2 * lam * ∑ k, (x t).2 k i * (x t).2 k j := by
    simp only [vf, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e, Dm]
  simp only [vf]
  ring

end Deriv

/-- **Gap law** on `[0, T]`. -/
lemma dd_law {rho tau lam T : ℝ} {x : ℝ → St n} (h : IsTraj rho tau lam x T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    dd (x t) = Real.exp (-(2 * lam * t)) * dd (x 0) := by
  have key : ∀ i j, Dm (x t) i j = Real.exp (-(2 * lam * t)) * Dm (x 0) i j := by
    intro i j
    have hc : ContinuousOn (fun s => Real.exp (2 * lam * s) * Dm (x s) i j) (Icc 0 T) := by
      refine (by fun_prop : Continuous fun s : ℝ => Real.exp (2 * lam * s)).continuousOn.mul ?_
      have hD : Continuous fun y : St n => Dm y i j := by unfold Dm; fun_prop
      exact hD.comp_continuousOn h.1
    have := constant_of_has_deriv_right_zero hc (fun s hs => by
      have he : HasDerivWithinAt (fun s => Real.exp (2 * lam * s))
          (Real.exp (2 * lam * s) * (2 * lam * 1)) (Ici s) s :=
        (((hasDerivAt_id s).const_mul (2 * lam)).exp).hasDerivWithinAt
      exact (he.fun_mul (d_Dm (h.2 s hs) i j)).congr_deriv (by ring)) t ht
    simp only [mul_zero, Real.exp_zero, one_mul] at this
    rw [← this, ← mul_assoc, ← Real.exp_add]; simp
  simp only [dd, key, abs_mul, abs_of_pos (Real.exp_pos _), Finset.mul_sum]

lemma dd_le {rho tau lam T : ℝ} (hlam : 0 ≤ lam) {x : ℝ → St n} (h : IsTraj rho tau lam x T) {t : ℝ}
    (ht : t ∈ Icc 0 T) : dd (x t) ≤ dd (x 0) := by
  rw [dd_law h ht]
  refine mul_le_of_le_one_left (dd_nonneg _) (Real.exp_le_one_iff.2 ?_)
  have := mul_nonneg (mul_nonneg (zero_le_two (α := ℝ)) hlam) ht.1
  linarith

lemma abs_ab (x : St n) : |x.1 ⬝ᵥ bv x| ≤ qq x * Real.sqrt (qq x + dd x) := by
  have hq := qq_nonneg x
  have hd := dd_nonneg x
  have cs : (x.1 ⬝ᵥ bv x) ^ 2 ≤ qq x * (bv x ⬝ᵥ bv x) := by
    simpa [qq, dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x.1 (bv x)
  have h2 : bv x ⬝ᵥ bv x ≤ qq x * (qq x + dd x) := by
    rw [bb_eq]; have := (abs_le.1 (abs_aDa x)).2; nlinarith
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg hq (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (add_nonneg hq hd)]
  refine cs.trans ((mul_le_mul_of_nonneg_left h2 hq).trans_eq (by ring))

/-- `q' ≤ 2 q (ρ d + |τ| √(q + d) - ρ q - λ)`. -/
lemma qq_rate {rho tau lam : ℝ} (hrho : 0 ≤ rho) (x : St n) :
    2 * (-rho * (bv x ⬝ᵥ bv x) + tau * (x.1 ⬝ᵥ bv x) - lam * qq x)
      ≤ 2 * qq x * (rho * dd x + |tau| * Real.sqrt (qq x + dd x) - rho * qq x - lam) := by
  have h1 : tau * (x.1 ⬝ᵥ bv x) ≤ |tau| * (qq x * Real.sqrt (qq x + dd x)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_ab x) (abs_nonneg _)
  have h2 : qq x ^ 2 - dd x * qq x ≤ bv x ⬝ᵥ bv x := by
    rw [bb_eq]; have := (abs_le.1 (abs_aDa x)).1; linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hrho
  nlinarith

/-- The bound for `|a|²`. -/
noncomputable def Mq (rho tau : ℝ) (x : St n) : ℝ := qq x + 3 * dd x + tau ^ 2 / rho ^ 2 + 1

/-- The bound for the norm of the state. -/
noncomputable def Cb (rho tau : ℝ) (x : St n) : ℝ := Real.sqrt (Mq rho tau x + dd x)

lemma qq_le {rho tau lam T : ℝ} (hrho : 0 < rho) (hlam : 0 < lam) {x : ℝ → St n}
    (h : IsTraj rho tau lam x T) {t : ℝ} (ht : t ∈ Icc 0 T) : qq (x t) ≤ Mq rho tau (x 0) := by
  set M := Mq rho tau (x 0) with hM
  have hd0 := dd_nonneg (x 0)
  have htr : 0 ≤ tau ^ 2 / rho ^ 2 := by positivity
  have hM0 : 0 < M := by rw [hM, Mq]; have := qq_nonneg (x 0); linarith
  have hc : ContinuousOn (fun s => qq (x s)) (Icc 0 T) := by
    have : Continuous fun y : St n => qq y := by unfold qq dotProduct; fun_prop
    exact this.comp_continuousOn h.1
  refine image_le_of_deriv_right_lt_deriv_boundary hc (fun s hs => d_qq (h.2 s hs))
    (B := fun _ => M) (B' := fun _ => 0) (by rw [hM, Mq]; linarith) (fun s => hasDerivAt_const s _)
    (fun s hs heq => ?_) ht
  have hdd := dd_le hlam.le h (Ico_subset_Icc_self hs)
  have hdn := dd_nonneg (x s)
  refine (qq_rate hrho.le (x s)).trans_lt (mul_neg_of_pos_of_neg (by rw [heq]; positivity) ?_)
  have hbig : 3 * dd (x 0) + tau ^ 2 / rho ^ 2 ≤ M := by rw [hM, Mq]; linarith [qq_nonneg (x 0)]
  have hsq : |tau| * Real.sqrt (M + dd (x s)) ≤ rho / 2 * (M + dd (x s)) + tau ^ 2 / (2 * rho) := by
    have hs2 := Real.sq_sqrt (show 0 ≤ M + dd (x s) by linarith)
    have := sq_nonneg (rho * Real.sqrt (M + dd (x s)) - |tau|)
    have e : rho / 2 * (M + dd (x s)) + tau ^ 2 / (2 * rho)
        = ((rho * Real.sqrt (M + dd (x s))) ^ 2 + |tau| ^ 2) / (2 * rho) := by
      rw [mul_pow, hs2, sq_abs]; field_simp
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith
  have htau : tau ^ 2 / (2 * rho) ≤ rho / 2 * (M - 3 * dd (x 0)) := by
    have h1 : tau ^ 2 / rho ^ 2 ≤ M - 3 * dd (x 0) := by linarith
    rw [div_le_iff₀ (by positivity)] at h1
    rw [div_le_iff₀ (by positivity)]; nlinarith
  rw [heq]
  have h5 := mul_le_mul_of_nonneg_left hdd hrho.le
  have h6 : rho * (3 * dd (x 0)) ≤ rho * M := mul_le_mul_of_nonneg_left (by linarith) hrho.le
  nlinarith

lemma norm_le_of {x : St n} {C : ℝ} (hC : 0 ≤ C) (ha : ∀ i, |x.1 i| ≤ C) (hB : ∀ i j, |x.2 i j| ≤ C) :
    ‖x‖ ≤ C := by
  rw [Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg hC).2 fun i => ha i)
    ((pi_norm_le_iff_of_nonneg hC).2 fun i => (pi_norm_le_iff_of_nonneg hC).2 fun j => hB i j)

lemma entries_le {rho tau lam T : ℝ} (hrho : 0 < rho) (hlam : 0 < lam) {x : ℝ → St n}
    (h : IsTraj rho tau lam x T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∀ i, |(x t).1 i| ≤ Cb rho tau (x 0)) ∧ (∀ i j, |(x t).2 i j| ≤ Cb rho tau (x 0)) := by
  have hq := qq_le hrho hlam h ht
  have hd := dd_le hlam.le h ht
  refine ⟨fun i => Real.abs_le_sqrt ?_, fun i j => Real.abs_le_sqrt ?_⟩
  · have : (x t).1 i ^ 2 ≤ qq (x t) := sq_le_dot _ i
    linarith [dd_nonneg (x 0)]
  · have := entry_sq_le (x t) i j
    linarith

lemma norm_traj_le {rho tau lam T : ℝ} (hrho : 0 < rho) (hlam : 0 < lam) {x : ℝ → St n}
    (h : IsTraj rho tau lam x T) {t : ℝ} (ht : t ∈ Icc 0 T) : ‖x t‖ ≤ Cb rho tau (x 0) :=
  norm_le_of (Real.sqrt_nonneg _) (entries_le hrho hlam h ht).1 (entries_le hrho hlam h ht).2

/-! ### The sink -/

/-- The size of the neighbourhood of the origin. -/
noncomputable def eta (rho tau lam : ℝ) : ℝ := min (lam / (4 * rho)) (lam ^ 2 / (32 * (tau ^ 2 + 1)))

lemma eta_pos {rho tau lam : ℝ} (hrho : 0 < rho) (hlam : 0 < lam) : 0 < eta rho tau lam :=
  lt_min (by positivity) (by positivity)

lemma tendsto_state {x : ℝ → St n} {y : St n} (ha : ∀ i, Tendsto (fun t => (x t).1 i) atTop (𝓝 (y.1 i)))
    (hB : ∀ i j, Tendsto (fun t => (x t).2 i j) atTop (𝓝 (y.2 i j))) : Tendsto x atTop (𝓝 y) :=
  (tendsto_pi_nhds.2 ha).prodMk_nhds (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => hB i j)

lemma tendsto_zero_of_sq {f g : ℝ → ℝ} (h : ∀ᶠ t in atTop, f t ^ 2 ≤ g t) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  have hs : Tendsto (fun t => Real.sqrt (g t)) atTop (𝓝 0) := by
    simpa using hg.sqrt
  refine squeeze_zero_norm' ?_ hs
  filter_upwards [h] with t ht
  exact Real.abs_le_sqrt ht

lemma dd_tendsto {rho tau lam : ℝ} (hlam : 0 < lam) {x : ℝ → St n} (h : IsSolV rho tau lam x) :
    Tendsto (fun t => dd (x t)) atTop (𝓝 0) := by
  have := (tendsto_expneg (show 0 < 2 * lam by linarith)).mul_const (dd (x 0))
  rw [zero_mul] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (dd_law (h.traj t) ⟨ht, le_rfl⟩).symm

lemma sink {rho tau lam : ℝ} (hrho : 0 < rho) (hlam : 0 < lam) {x : ℝ → St n} (h : IsSolV rho tau lam x)
    (hq : qq (x 0) < eta rho tau lam) (hd : dd (x 0) ≤ eta rho tau lam) : Tendsto x atTop (𝓝 0) := by
  set e := eta rho tau lam with he
  have he0 : 0 < e := eta_pos hrho hlam
  have h1 : rho * e ≤ lam / 4 := by
    have : e ≤ lam / (4 * rho) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have h2 : |tau| * Real.sqrt (e + e) ≤ lam / 4 := by
    have : e ≤ lam ^ 2 / (32 * (tau ^ 2 + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, sq_abs, Real.sq_sqrt (by linarith)]
    nlinarith
  have hqle : ∀ t, 0 ≤ t → qq (x t) ≤ e * Real.exp (-(lam / 2 * t)) := by
    intro t ht
    have hc : ContinuousOn (fun s => qq (x s)) (Icc 0 t) := by
      have : Continuous fun y : St n => qq y := by unfold qq dotProduct; fun_prop
      exact this.comp_continuousOn (h.traj t).1
    refine image_le_of_deriv_right_lt_deriv_boundary hc (fun s hs => d_qq ((h.traj t).2 s hs))
      (B := fun s => e * Real.exp (-(lam / 2 * s)))
      (B' := fun s => e * (Real.exp (-(lam / 2 * s)) * -(lam / 2 * 1)))
      (by simpa using hq.le) (fun s => (((hasDerivAt_id s).const_mul (lam / 2)).neg.exp).const_mul e)
      (fun s hs heq => ?_) ⟨ht, le_rfl⟩
    have hBs : 0 < e * Real.exp (-(lam / 2 * s)) := mul_pos he0 (Real.exp_pos _)
    have hBe : e * Real.exp (-(lam / 2 * s)) ≤ e := by
      refine mul_le_of_le_one_right he0.le (Real.exp_le_one_iff.2 ?_)
      have := mul_nonneg (half_pos hlam).le hs.1
      linarith
    have hds : dd (x s) ≤ e := (dd_le hlam.le (h.traj t) (Ico_subset_Icc_self hs)).trans hd
    refine (qq_rate hrho.le (x s)).trans_lt ?_
    have hsq : |tau| * Real.sqrt (qq (x s) + dd (x s)) ≤ lam / 4 :=
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add (heq ▸ hBe) hds))
        (abs_nonneg _)).trans h2
    have h3 := mul_le_mul_of_nonneg_left hds hrho.le
    have h4 := mul_nonneg hrho.le (qq_nonneg (x s))
    have h5 : rho * dd (x s) + |tau| * Real.sqrt (qq (x s) + dd (x s)) - rho * qq (x s) - lam
        ≤ -(lam / 2) := by linarith
    refine (mul_le_mul_of_nonneg_left h5 (by linarith [qq_nonneg (x s)])).trans_lt ?_
    rw [heq]
    nlinarith [mul_pos hBs hlam]
  have hq0 : Tendsto (fun t => qq (x t)) atTop (𝓝 0) := by
    have := (tendsto_expneg (half_pos hlam)).const_mul e
    rw [mul_zero] at this
    refine squeeze_zero' (.of_forall fun t => qq_nonneg _) ?_ this
    filter_upwards [eventually_ge_atTop 0] with t ht using hqle t ht
  refine tendsto_state (fun i => ?_) (fun i j => ?_)
  · exact tendsto_zero_of_sq (.of_forall fun t => sq_le_dot _ i) hq0
  · have := (dd_tendsto hlam h).add hq0
    rw [add_zero] at this
    exact tendsto_zero_of_sq (.of_forall fun t => entry_sq_le _ i j) this

/-! ### Convergence away from the origin, `τ > 0` -/

lemma main_pos {rho tau lam : ℝ} (hrho : 0 < rho) (htau : 0 < tau) (hlam : 0 < lam) {x : ℝ → St n}
    (h : IsSolV rho tau lam x) {q0 : ℝ} (hq0 : 0 < q0) (hlow : ∀ᶠ t in atTop, q0 ≤ qq (x t)) :
    ∃ (r : ℝ) (e : n → ℝ), 0 < r ∧ rho * r ^ 2 - tau * r + lam = 0 ∧ e ⬝ᵥ e = 1 ∧
      Tendsto x atTop (𝓝 (r • e, fun i j => r * e i * e j)) := by
  set d0 := dd (x 0) with hd0
  have hd0n : 0 ≤ d0 := dd_nonneg _
  set C := Cb rho tau (x 0) with hC
  have hC0 : 0 ≤ C := Real.sqrt_nonneg _
  set Q := Mq rho tau (x 0) with hQ
  set N : ℝ := (Fintype.card n : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set p := fun t => (x t).1 ⬝ᵥ bv (x t) with hp
  set r := fun t => Real.sqrt (qq (x t)) with hr
  set U := fun t => p t / (qq (x t) * r t) with hU
  set v := fun t => fun i => cv (x t) i - p t / qq (x t) * (x t).1 i with hv
  set g := fun t => fun i => ∑ j, Dm (x t) i j * (x t).1 j with hg
  set E := fun t => Real.exp (-(lam * t)) with hE
  have hE0 : Tendsto E atTop (𝓝 0) := tendsto_expneg hlam
  set r0 := Real.sqrt q0 with hr0
  have hr00 : 0 < r0 := Real.sqrt_pos.2 hq0
  set R := Real.sqrt Q with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  -- facts for large times
  have base : ∀ᶠ t in atTop, 0 < t ∧ q0 ≤ qq (x t) := (eventually_gt_atTop 0).and hlow
  have facts : ∀ t, 0 < t → q0 ≤ qq (x t) →
      0 < qq (x t) ∧ r0 ≤ r t ∧ r t ≤ R ∧ r t * r t = qq (x t) ∧ 0 < r t ∧
      E t ≤ 1 ∧ 0 < E t ∧ dd (x t) = d0 * E t ^ 2 ∧ (∀ i, |(x t).1 i| ≤ C) ∧
      (∀ i, |bv (x t) i| ≤ N * (C * C)) ∧ (∀ i, |cv (x t) i| ≤ N * (C * C)) := by
    intro t ht hq
    have hmem : t ∈ Icc 0 t := ⟨ht.le, le_rfl⟩
    have hqp : 0 < qq (x t) := hq0.trans_le hq
    have hent := entries_le hrho hlam (h.traj t) hmem
    refine ⟨hqp, Real.sqrt_le_sqrt hq, Real.sqrt_le_sqrt (qq_le hrho hlam (h.traj t) hmem),
      Real.mul_self_sqrt hqp.le, Real.sqrt_pos.2 hqp, ?_, Real.exp_pos _, ?_, hent.1, ?_, ?_⟩
    · exact Real.exp_le_one_iff.2 (by have := mul_nonneg hlam.le ht.le; linarith)
    · rw [dd_law (h.traj t) hmem, ← hd0]
      simp only [hE]
      rw [sq, ← Real.exp_add, mul_comm]; congr 2; ring
    · intro i
      exact abs_dot_le (hent.2 i) hent.1
    · intro i
      exact abs_dot_le (fun j => hent.2 j i) hent.1
  -- the orthogonal part of `Bᵀ a`
  have av : ∀ t, 0 < qq (x t) → (x t).1 ⬝ᵥ v t = 0 := by
    intro t hq
    have : v t = cv (x t) - (p t / qq (x t)) • (x t).1 := by
      funext i; simp [hv]
    rw [this, dotProduct_sub, dotProduct_smul, a_cv, smul_eq_mul]
    change p t - p t / qq (x t) * qq (x t) = 0
    field_simp; ring
  have vv : ∀ t, 0 < qq (x t) → v t ⬝ᵥ v t ≤ qq (x t) * dd (x t) := by
    intro t hq
    set w : n → ℝ := fun i => ∑ j, (x t).2 i j * v t j with hw
    have h1 : v t ⬝ᵥ v t = (x t).1 ⬝ᵥ w := by
      have e1 : v t = cv (x t) - (p t / qq (x t)) • (x t).1 := by
        funext i; simp [hv]
      have e2 : v t ⬝ᵥ v t = cv (x t) ⬝ᵥ v t := by
        conv_lhs => arg 1; rw [e1]
        rw [sub_dotProduct, smul_dotProduct, av t hq, smul_zero, sub_zero]
      rw [e2]
      simp only [dotProduct, cv, hw, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h2 : w ⬝ᵥ w ≤ dd (x t) * (v t ⬝ᵥ v t) := by
      rw [hw, norm_Bv, av t hq]
      have := (abs_le.1 (quad_le (x t) (v t))).2
      simpa using this
    have h3 : ((x t).1 ⬝ᵥ w) ^ 2 ≤ qq (x t) * (w ⬝ᵥ w) := by
      simpa [qq, dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (x t).1 w
    have h4 : (v t ⬝ᵥ v t) ^ 2 ≤ qq (x t) * dd (x t) * (v t ⬝ᵥ v t) := by
      rw [h1] at h2 ⊢
      rw [← h1] at h2
      refine h3.trans ?_
      rw [← h1, mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hq.le
    have hvn : 0 ≤ v t ⬝ᵥ v t := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rcases hvn.eq_or_lt with h0 | h0
    · rw [← h0]; exact mul_nonneg hq.le (dd_nonneg _)
    · exact le_of_mul_le_mul_right (by rw [← sq]; exact h4) h0
  -- bounds on the error terms
  have vb : ∀ t, 0 < t → q0 ≤ qq (x t) → ∀ i, |v t i| ≤ R * Real.sqrt d0 * E t := by
    intro t ht hq i
    obtain ⟨hqp, -, hrR, hrr, hrp, -, hEp, hdd, -⟩ := facts t ht hq
    have h1 : v t i ^ 2 ≤ (R * Real.sqrt d0 * E t) ^ 2 := by
      refine (sq_le_dot (v t) i).trans ((vv t hqp).trans ?_)
      rw [mul_pow, mul_pow, Real.sq_sqrt hd0n, hdd, ← hrr]
      have := mul_le_mul_of_nonneg_right (mul_le_mul hrR hrR hrp.le hR0)
        (show 0 ≤ d0 * E t ^ 2 by positivity)
      linear_combination this
    exact abs_le_of_sq_le_sq h1 (mul_nonneg (mul_nonneg hR0 (Real.sqrt_nonneg _)) hEp.le)
  have gb : ∀ t, 0 < t → q0 ≤ qq (x t) → ∀ i, |g t i| ≤ d0 * C * E t := by
    intro t ht hq i
    obtain ⟨-, -, -, -, -, hE1, hEp, hdd, ha, -⟩ := facts t ht hq
    refine (abs_Dm_mulVec (x t) (x t).1 ha i).trans ?_
    rw [hdd, mul_right_comm]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hd0n hC0)
    rw [sq]; exact mul_le_of_le_one_left hEp.le hE1
  have agq : ∀ t, 0 < qq (x t) → |aDa (x t) / qq (x t)| ≤ dd (x t) := by
    intro t hq
    rw [abs_div, abs_of_pos hq, div_le_iff₀ hq]
    exact abs_aDa _
  have dd0 : Tendsto (fun t => dd (x t)) atTop (𝓝 0) := dd_tendsto hlam h
  have ag0 : Tendsto (fun t => aDa (x t) / qq (x t)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ dd0
    filter_upwards [base] with t ht
    exact agq t (hq0.trans_le ht.2)
  -- derivatives
  have hdx : ∀ t, 0 < t → HasDerivWithinAt x (vf rho tau lam (x t)) univ t :=
    fun t ht => (h.deriv ht).hasDerivWithinAt
  set q' := fun t => 2 * (-rho * (qq (x t) ^ 2 + aDa (x t)) + tau * p t - lam * qq (x t)) with hq'
  have dq : ∀ t, 0 < t → HasDerivAt (fun s => qq (x s)) (q' t) t := by
    intro t ht
    have := (d_qq (hdx t ht)).hasDerivAt univ_mem
    rwa [bb_eq] at this
  have da : ∀ t, 0 < t → q0 ≤ qq (x t) → ∀ i, HasDerivAt (fun s => (x s).1 i)
      (-rho * g t i + tau * v t i + (-rho * qq (x t) - lam + tau * p t / qq (x t)) * (x t).1 i) t := by
    intro t ht hq i
    have hqp : 0 < qq (x t) := hq0.trans_le hq
    refine ((d_a (hdx t ht) i).hasDerivAt univ_mem).congr_deriv ?_
    have hBb : ∑ k, (x t).2 k i * bv (x t) k = g t i + qq (x t) * (x t).1 i := by
      have h1 : ∑ k, (x t).2 k i * bv (x t) k = ∑ j, (∑ k, (x t).2 k i * (x t).2 k j) * (x t).1 j := by
        simp only [bv, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      have h2 : qq (x t) * (x t).1 i = ∑ j, (x t).1 i * (x t).1 j * (x t).1 j := by
        rw [qq, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h1, h2, hg]
      simp only
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [Dm]; ring
    have hBR : ∑ k, (x t).2 k i * Rv rho tau (x t) k
        = rho * (g t i + qq (x t) * (x t).1 i) - tau * cv (x t) i := by
      rw [← hBb]
      simp only [Rv, cv, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [vf, hBR, hv]
    ring
  set e1 := fun t => tau * (v t ⬝ᵥ bv (x t) + v t ⬝ᵥ v t) - rho * (g t ⬝ᵥ bv (x t) + g t ⬝ᵥ cv (x t))
      + 3 * rho * p t * (aDa (x t) / qq (x t)) with he1
  set err := fun t => e1 t / (qq (x t) * r t) with herr
  have dr : ∀ t, 0 < t → q0 ≤ qq (x t) → HasDerivAt r (q' t / (2 * r t)) t := by
    intro t ht hq
    exact (dq t ht).sqrt (hq0.trans_le hq).ne'
  have dU : ∀ t, 0 < t → q0 ≤ qq (x t) →
      HasDerivAt U (tau * r t * (1 - U t ^ 2) + err t) t := by
    intro t ht hq
    obtain ⟨hqp, -, -, hrr, hrp, -⟩ := facts t ht hq
    -- derivative of `p`
    set a' := (vf rho tau lam (x t)).1 with ha'
    have da' : ∀ i, HasDerivAt (fun s => (x s).1 i) (a' i) t :=
      fun i => (d_a (hdx t ht) i).hasDerivAt univ_mem
    have dB' : ∀ i j, HasDerivAt (fun s => (x s).2 i j) (-(Rv rho tau (x t) i * (x t).1 j
        + lam * (x t).2 i j)) t := fun i j => (d_B (hdx t ht) i j).hasDerivAt univ_mem
    have hav : ∀ i, a' i = -rho * g t i + tau * v t i
        + (-rho * qq (x t) - lam + tau * p t / qq (x t)) * (x t).1 i :=
      fun i => (da' i).unique (da t ht hq i)
    have dp : HasDerivAt p (a' ⬝ᵥ bv (x t) + a' ⬝ᵥ cv (x t)
        + (-(qq (x t) * ((x t).1 ⬝ᵥ Rv rho tau (x t))) - lam * p t)) t := by
      have d1 : HasDerivAt p (∑ i, (a' i * bv (x t) i + (x t).1 i
          * ∑ j, (-(Rv rho tau (x t) i * (x t).1 j + lam * (x t).2 i j) * (x t).1 j
              + (x t).2 i j * a' j))) t :=
        HasDerivAt.fun_sum fun i _ => (da' i).fun_mul
          (HasDerivAt.fun_sum fun j _ => (dB' i j).fun_mul (da' j))
      refine d1.congr_deriv ?_
      have h1 : ∀ i, ∑ j, (-(Rv rho tau (x t) i * (x t).1 j + lam * (x t).2 i j) * (x t).1 j
              + (x t).2 i j * a' j)
          = -(Rv rho tau (x t) i * qq (x t)) - lam * bv (x t) i + ∑ j, (x t).2 i j * a' j := by
        intro i
        simp only [qq, bv, dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have h2 : a' ⬝ᵥ cv (x t) = ∑ i, (x t).1 i * ∑ j, (x t).2 i j * a' j := by
        simp only [dotProduct, cv, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h2]
      simp only [h1, hp, dotProduct, Finset.mul_sum (s := Finset.univ) (a := qq (x t)),
        Finset.mul_sum (s := Finset.univ) (a := lam), ← Finset.sum_neg_distrib,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mul_add, mul_sub]
      ring
    have hab : a' = (-rho) • g t + tau • v t
        + (-rho * qq (x t) - lam + tau * p t / qq (x t)) • (x t).1 := by
      funext i; simp [hav i]
    have hcv : cv (x t) = (p t / qq (x t)) • (x t).1 + v t := by
      funext i; simp [hv]
    have hab' : (x t).1 ⬝ᵥ bv (x t) = p t := rfl
    have hac : (x t).1 ⬝ᵥ cv (x t) = p t := a_cv _
    have haR : (x t).1 ⬝ᵥ Rv rho tau (x t) = rho * p t - tau * qq (x t) := by
      have : Rv rho tau (x t) = rho • bv (x t) - tau • (x t).1 := by funext i; simp [Rv]
      rw [this, dotProduct_sub, dotProduct_smul, dotProduct_smul, hab']; rfl
    have h1 : a' ⬝ᵥ bv (x t) = -rho * (g t ⬝ᵥ bv (x t)) + tau * (v t ⬝ᵥ bv (x t))
        + (-rho * qq (x t) - lam + tau * p t / qq (x t)) * p t := by
      rw [hab]; simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hab']
    have h2 : a' ⬝ᵥ cv (x t) = -rho * (g t ⬝ᵥ cv (x t)) + tau * (v t ⬝ᵥ cv (x t))
        + (-rho * qq (x t) - lam + tau * p t / qq (x t)) * p t := by
      rw [hab]; simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hac]
    have h3 : v t ⬝ᵥ cv (x t) = v t ⬝ᵥ v t := by
      conv_lhs => arg 2; rw [hcv]
      rw [dotProduct_add, dotProduct_smul, dotProduct_comm (v t) (x t).1, av t hqp, smul_zero, zero_add]
    have dqr : HasDerivAt (fun s => qq (x s) * r s)
        (q' t * r t + qq (x t) * (q' t / (2 * r t))) t := (dq t ht).fun_mul (dr t ht hq)
    refine (dp.fun_div dqr (mul_pos hqp hrp).ne').congr_deriv ?_
    rw [h1, h2, h3, haR]
    simp only [herr, he1, hU, hq']
    generalize g t ⬝ᵥ bv (x t) = gb
    generalize g t ⬝ᵥ cv (x t) = gc
    generalize v t ⬝ᵥ bv (x t) = vb'
    generalize v t ⬝ᵥ v t = vv'
    generalize aDa (x t) = ad
    generalize p t = pp
    rw [← hrr]
    generalize r t = s at hrp ⊢
    field_simp
    ring
  -- size of the error
  set K1 : ℝ := tau * (N * (R * Real.sqrt d0 * (N * (C * C)))
      + N * (R * Real.sqrt d0 * (R * Real.sqrt d0)))
      + rho * (N * (d0 * C * (N * (C * C))) + N * (d0 * C * (N * (C * C))))
      + 3 * rho * (N * (C * (N * (C * C)))) * d0 with hK1
  have hK10 : 0 ≤ K1 := by positivity
  set K : ℝ := K1 / (r0 * r0 * r0) with hK
  have hK0 : 0 ≤ K := by positivity
  have errb : ∀ t, 0 < t → q0 ≤ qq (x t) → |err t| ≤ K * E t := by
    intro t ht hq
    obtain ⟨hqp, hr0r, -, hrr, hrp, hE1, hEp, hdd, ha, hb, hc⟩ := facts t ht hq
    have vB := vb t ht hq
    have gB := gb t ht hq
    have vB1 : ∀ i, |v t i| ≤ R * Real.sqrt d0 := fun i =>
      (vB i).trans (mul_le_of_le_one_right (by positivity) hE1)
    have t1 := abs_dot_le vB hb
    have t2 := abs_dot_le vB vB1
    have t3 := abs_dot_le gB hb
    have t4 := abs_dot_le gB hc
    have t5 : |p t| ≤ N * (C * (N * (C * C))) := abs_dot_le ha hb
    have t6 : |aDa (x t) / qq (x t)| ≤ d0 * E t := by
      refine (agq t hqp).trans ?_
      rw [hdd, sq]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hEp.le hE1) hd0n
    have he : |e1 t| ≤ K1 * E t := by
      have m1 : |tau * (v t ⬝ᵥ bv (x t) + v t ⬝ᵥ v t)|
          ≤ tau * (N * (R * Real.sqrt d0 * E t * (N * (C * C)))
            + N * (R * Real.sqrt d0 * E t * (R * Real.sqrt d0))) := by
        rw [abs_mul, abs_of_pos htau]
        exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add t1 t2)) htau.le
      have m2 : |rho * (g t ⬝ᵥ bv (x t) + g t ⬝ᵥ cv (x t))|
          ≤ rho * (N * (d0 * C * E t * (N * (C * C))) + N * (d0 * C * E t * (N * (C * C)))) := by
        rw [abs_mul, abs_of_pos hrho]
        exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add t3 t4)) hrho.le
      have m3 : |3 * rho * p t * (aDa (x t) / qq (x t))|
          ≤ 3 * rho * (N * (C * (N * (C * C)))) * (d0 * E t) := by
        rw [abs_mul, abs_mul (3 * rho), abs_of_pos (by positivity : (0:ℝ) < 3 * rho)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left t5 (by positivity)) t6 (abs_nonneg _)
          (by positivity)
      refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
      refine (add_le_add (add_le_add m1 m2) m3).trans_eq ?_
      rw [hK1]; ring
    have hden : r0 * r0 * r0 ≤ qq (x t) * r t := by
      rw [← hrr]
      exact mul_le_mul (mul_le_mul hr0r hr0r hr00.le hrp.le) hr0r hr00.le (by positivity)
    simp only [herr, abs_div, abs_of_pos (mul_pos hqp hrp)]
    rw [hK, div_mul_eq_mul_div]
    exact div_le_div₀ (mul_nonneg hK10 hEp.le) he (by positivity) hden
  -- bounds on `U`
  have U2 : ∀ t, 0 < t → q0 ≤ qq (x t) → U t ^ 2 ≤ 1 + d0 * E t ^ 2 / q0 := by
    intro t ht hq
    obtain ⟨hqp, -, -, hrr, hrp, -, -, hdd, -⟩ := facts t ht hq
    have h1 := abs_ab (x t)
    have h2 : p t ^ 2 ≤ qq (x t) ^ 2 * (qq (x t) + dd (x t)) := by
      have := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rwa [sq_abs, mul_pow, Real.sq_sqrt (add_nonneg hqp.le (dd_nonneg _))] at this
    have h3 : U t ^ 2 = p t ^ 2 / qq (x t) ^ 3 := by
      simp only [hU, div_pow, mul_pow]
      rw [show r t ^ 2 = qq (x t) by rw [sq, hrr]]
      congr 1
    have h4 : U t ^ 2 ≤ 1 + dd (x t) / qq (x t) := by
      rw [h3, div_le_iff₀ (by positivity)]
      refine h2.trans_eq ?_
      field_simp
    refine h4.trans (add_le_add le_rfl ?_)
    rw [hdd]
    exact div_le_div_of_nonneg_left (by positivity) hq0 hq
  have U2lim : Tendsto (fun t => 1 + d0 * E t ^ 2 / q0) atTop (𝓝 1) := by
    have := (((hE0.pow 2).const_mul d0).div_const q0).const_add 1
    simpa using this
  have Ub : ∀ᶠ t in atTop, |U t| ≤ 2 := by
    filter_upwards [base, U2lim.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 4))] with t ht h4
    exact abs_le_of_sq_le_sq ((U2 t ht.1 ht.2).trans (by linarith)) (by norm_num)
  -- `U` converges
  obtain ⟨L, hL⟩ : ∃ L, Tendsto U atTop (𝓝 L) := by
    set K2 : ℝ := tau * R * (d0 / q0) + K with hK2
    refine tendsto_of_deriv_ge (f' := fun t => tau * r t * (1 - U t ^ 2) + err t) (K := K2)
      (M := 2) hlam (by positivity) (base.mono fun t ht => dU t ht.1 ht.2)
      (Ub.mono fun t ht => (le_abs_self _).trans ht) ?_
    filter_upwards [base] with t ht
    obtain ⟨hqp, -, hrR, -, hrp, hE1, hEp, -⟩ := facts t ht.1 ht.2
    have h1 := (abs_le.1 (errb t ht.1 ht.2)).1
    have h2 := U2 t ht.1 ht.2
    have h3 : -(d0 * E t / q0) ≤ 1 - U t ^ 2 := by
      have : d0 * E t ^ 2 / q0 ≤ d0 * E t / q0 := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hd0n) hq0.le
        rw [sq]; exact mul_le_of_le_one_left hEp.le hE1
      linarith
    have h4 : -(tau * R * (d0 * E t / q0)) ≤ tau * r t * (1 - U t ^ 2) := by
      have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg htau.le hrp.le)
      have h6 : tau * r t * (d0 * E t / q0) ≤ tau * R * (d0 * E t / q0) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrR htau.le)
          (div_nonneg (mul_nonneg hd0n hEp.le) hq0.le)
      linarith
    have : K2 * Real.exp (-(lam * t)) = tau * R * (d0 * E t / q0) + K * E t := by
      rw [hK2]; change _ * E t = _; ring
    rw [this]; linarith
  -- the limit is `±1`
  have hL2 : L ^ 2 ≤ 1 := by
    refine le_of_tendsto_of_tendsto (hL.pow 2) U2lim ?_
    filter_upwards [base] with t ht using U2 t ht.1 ht.2
  have err0 : Tendsto err atTop (𝓝 0) := by
    have := hE0.const_mul K
    rw [mul_zero] at this
    refine squeeze_zero_norm' ?_ this
    filter_upwards [base] with t ht using errb t ht.1 ht.2
  have hL1 : L ^ 2 = 1 := by
    refine le_antisymm hL2 (le_of_not_gt fun hlt => ?_)
    set c := tau * r0 * (1 - L ^ 2) with hc
    have hc0 : 0 < c := mul_pos (mul_pos htau hr00) (by linarith)
    have h1 : Tendsto (fun t => tau * r0 * (1 - U t ^ 2)) atTop (𝓝 c) :=
      ((hL.pow 2).const_sub 1).const_mul _
    refine no_drift (f := U) (c := c / 4) (base.mono fun t ht => dU t ht.1 ht.2) Ub (by linarith) ?_
    filter_upwards [base, h1.eventually (lt_mem_nhds (show c / 2 < c by linarith)),
      err0.eventually (lt_mem_nhds (show -(c / 4) < 0 by linarith))] with t ht h2 h3
    have h4 : 0 ≤ 1 - U t ^ 2 := by
      have : 0 < tau * r0 := mul_pos htau hr00
      exact (pos_of_mul_pos_right (lt_trans (half_pos hc0) h2) this.le).le
    have h5 : tau * r0 * (1 - U t ^ 2) ≤ tau * r t * (1 - U t ^ 2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (facts t ht.1 ht.2).2.1 htau.le) h4
    linarith
  -- the form of `q'`
  have pU : ∀ t, 0 < qq (x t) → p t = U t * (qq (x t) * r t) := by
    intro t hq
    have : 0 < r t := Real.sqrt_pos.2 hq
    simp only [hU]; field_simp
  have hLone : L = 1 := by
    rcases sq_eq_one_iff.1 hL1 with h1 | h1
    · exact h1
    exfalso
    have hqb : ∀ᶠ t in atTop, |(-qq (x t))| ≤ Q := by
      filter_upwards [base] with t ht
      rw [abs_neg, abs_of_nonneg (qq_nonneg _)]
      exact qq_le hrho hlam (h.traj t) ⟨ht.1.le, le_rfl⟩
    refine no_drift (f := fun s => -qq (x s)) (f' := fun t => -q' t) (c := lam * q0)
      (base.mono fun t ht => (dq t ht.1).neg) hqb (mul_pos hlam hq0) ?_
    have hUneg : ∀ᶠ t in atTop, U t < 0 := hL.eventually (gt_mem_nhds (by rw [h1]; norm_num))
    have hsm : ∀ᶠ t in atTop, -(lam / (2 * rho)) < aDa (x t) / qq (x t) :=
      ag0.eventually (lt_mem_nhds (neg_lt_zero.2 (by positivity)))
    filter_upwards [base, hUneg, hsm] with t ht hu hs
    have hqp : 0 < qq (x t) := hq0.trans_le ht.2
    have h2 : tau * p t ≤ 0 := by
      rw [pU t hqp]
      exact mul_nonpos_of_nonneg_of_nonpos htau.le
        (mul_nonpos_of_nonpos_of_nonneg hu.le (mul_nonneg hqp.le (Real.sqrt_nonneg _)))
    have h3 : -(lam / 2 * qq (x t)) ≤ rho * aDa (x t) := by
      rw [lt_div_iff₀ hqp] at hs
      have := mul_le_mul_of_nonneg_left hs.le hrho.le
      refine le_trans (le_of_eq ?_) this
      field_simp
    have h4 := mul_le_mul_of_nonneg_left ht.2 hlam.le
    have h5 := mul_nonneg hrho.le (sq_nonneg (qq (x t)))
    simp only [hq']
    linarith
  rw [hLone] at hL
  -- `r` converges
  set P : Polynomial ℝ := Polynomial.X * (-Polynomial.C rho * Polynomial.X ^ 2
    + Polynomial.C tau * Polynomial.X - Polynomial.C lam) with hP
  have Pev : ∀ z, P.eval z = z * (-rho * z ^ 2 + tau * z - lam) := by
    intro z; simp [hP]
  have hP0 : P ≠ 0 := by
    intro h0
    have h1 := congrArg (fun Q => Polynomial.eval 1 Q) h0
    have h2 := congrArg (fun Q => Polynomial.eval (-1) Q) h0
    simp only [Pev, Polynomial.eval_zero] at h1 h2
    nlinarith
  set e3 := fun t => r t * (tau * r t * (U t - 1) - rho * (aDa (x t) / qq (x t))) with he3
  have dr' : ∀ t, 0 < t → q0 ≤ qq (x t) → HasDerivAt r (P.eval (r t) + e3 t) t := by
    intro t ht hq
    obtain ⟨hqp, -, -, hrr, hrp, -⟩ := facts t ht hq
    refine (dr t ht hq).congr_deriv ?_
    rw [Pev]
    simp only [hq', he3, pU t hqp]
    rw [← hrr]
    generalize U t = u
    generalize aDa (x t) = ad
    generalize r t = s at hrp ⊢
    field_simp
    ring
  have e30 : Tendsto e3 atTop (𝓝 0) := by
    have hU1 : Tendsto (fun t => tau * R * |U t - 1| + rho * |aDa (x t) / qq (x t)|) atTop (𝓝 0) := by
      have := (((hL.sub_const 1).abs).const_mul (tau * R)).add (ag0.abs.const_mul rho)
      simpa using this
    have := hU1.const_mul R
    rw [mul_zero] at this
    refine squeeze_zero_norm' ?_ this
    filter_upwards [base] with t ht
    obtain ⟨-, -, hrR, -, hrp, -⟩ := facts t ht.1 ht.2
    simp only [he3, Real.norm_eq_abs, abs_mul, abs_of_pos hrp]
    refine mul_le_mul hrR ((abs_sub _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _) hR0
    · rw [abs_mul, abs_mul, abs_of_pos htau, abs_of_pos hrp]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrR htau.le) (abs_nonneg _)
    · rw [abs_mul, abs_of_pos hrho]
  obtain ⟨l, hl, hPl⟩ := tendsto_scalar hP0 (x := r) (e := e3) (lo := r0) (hi := R)
    (base.mono fun t ht => dr' t ht.1 ht.2) e30
    (base.mono fun t ht => (facts t ht.1 ht.2).2.1)
    (base.mono fun t ht => (facts t ht.1 ht.2).2.2.1)
  have hl0 : 0 < l := by
    refine hr00.trans_le (ge_of_tendsto hl ?_)
    filter_upwards [base] with t ht using (facts t ht.1 ht.2).2.1
  have hroot : rho * l ^ 2 - tau * l + lam = 0 := by
    rw [Pev] at hPl
    rcases mul_eq_zero.1 hPl with h1 | h1
    · exact absurd h1 hl0.ne'
    · linarith
  -- the direction converges
  have dhat : ∀ t, 0 < t → q0 ≤ qq (x t) → ∀ i, HasDerivAt (fun s => (x s).1 i / r s)
      ((-rho * g t i + tau * v t i + rho * (aDa (x t) / qq (x t)) * (x t).1 i) / r t) t := by
    intro t ht hq i
    obtain ⟨hqp, -, -, hrr, hrp, -⟩ := facts t ht hq
    refine ((da t ht hq i).fun_div (dr t ht hq) hrp.ne').congr_deriv ?_
    simp only [hq']
    rw [← hrr]
    generalize g t i = gi
    generalize v t i = vi
    generalize (x t).1 i = ai
    generalize aDa (x t) = ad
    generalize p t = pp
    generalize r t = s at hrp ⊢
    field_simp
    ring
  have hatb : ∀ t, 0 < qq (x t) → ∀ i, |(x t).1 i / r t| ≤ 1 := by
    intro t hq i
    have hrp : 0 < r t := Real.sqrt_pos.2 hq
    rw [abs_div, abs_of_pos hrp, div_le_one hrp]
    exact abs_le_sqrt_dot (x t).1 i
  have hat : ∀ i, ∃ ei, Tendsto (fun t => (x t).1 i / r t) atTop (𝓝 ei) := by
    intro i
    set K3 : ℝ := (rho * (d0 * C) + tau * (R * Real.sqrt d0) + rho * d0 * C) / r0 with hK3
    refine tendsto_of_deriv_ge (K := K3) (M := 1) hlam (by positivity)
      (base.mono fun t ht => dhat t ht.1 ht.2 i)
      (base.mono fun t ht => (le_abs_self _).trans (hatb t (hq0.trans_le ht.2) i)) ?_
    filter_upwards [base] with t ht
    obtain ⟨hqp, hr0r, -, -, hrp, hE1, hEp, hdd, ha, -⟩ := facts t ht.1 ht.2
    have m1 : |-rho * g t i| ≤ rho * (d0 * C * E t) := by
      rw [abs_mul, abs_neg, abs_of_pos hrho]
      exact mul_le_mul_of_nonneg_left (gb t ht.1 ht.2 i) hrho.le
    have m2 : |tau * v t i| ≤ tau * (R * Real.sqrt d0 * E t) := by
      rw [abs_mul, abs_of_pos htau]
      exact mul_le_mul_of_nonneg_left (vb t ht.1 ht.2 i) htau.le
    have m3 : |rho * (aDa (x t) / qq (x t)) * (x t).1 i| ≤ rho * (d0 * E t) * C := by
      rw [abs_mul, abs_mul, abs_of_pos hrho]
      refine mul_le_mul (mul_le_mul_of_nonneg_left ((agq t hqp).trans ?_) hrho.le) (ha i)
        (abs_nonneg _) (by positivity)
      rw [hdd, sq]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hEp.le hE1) hd0n
    have m : |(-rho * g t i + tau * v t i + rho * (aDa (x t) / qq (x t)) * (x t).1 i) / r t|
        ≤ K3 * E t := by
      rw [abs_div, abs_of_pos hrp, hK3, div_mul_eq_mul_div]
      refine div_le_div₀ (by positivity) ?_ hr00 hr0r
      refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      refine (add_le_add (add_le_add m1 m2) m3).trans_eq ?_
      ring
    exact (abs_le.1 m).1
  choose e he using hat
  -- limits of the encoder and the predictor
  have la : ∀ i, Tendsto (fun t => (x t).1 i) atTop (𝓝 (l * e i)) := by
    intro i
    refine (hl.mul (he i)).congr' ?_
    filter_upwards [base] with t ht
    have := (facts t ht.1 ht.2).2.2.2.2.1
    field_simp
  have le1 : e ⬝ᵥ e = 1 := by
    have h1 : Tendsto (fun t => ∑ i, (x t).1 i / r t * ((x t).1 i / r t)) atTop (𝓝 (e ⬝ᵥ e)) :=
      tendsto_finsetSum _ fun i _ => (he i).mul (he i)
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [base] with t ht
    obtain ⟨hqp, -, -, hrr, hrp, -⟩ := facts t ht.1 ht.2
    have : ∑ i, (x t).1 i / r t * ((x t).1 i / r t) = qq (x t) / (r t * r t) := by
      simp only [qq, dotProduct, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hrr, div_self hqp.ne']
  have pq : Tendsto (fun t => p t / qq (x t)) atTop (𝓝 l) := by
    have := hL.mul hl
    rw [one_mul] at this
    refine this.congr' ?_
    filter_upwards [base] with t ht
    have hqp : 0 < qq (x t) := hq0.trans_le ht.2
    rw [pU t hqp]; field_simp
  have lb : ∀ i, Tendsto (fun t => bv (x t) i) atTop (𝓝 (l * (l * e i))) := by
    intro i
    have h0 : Tendsto (fun t => bv (x t) i - p t / qq (x t) * (x t).1 i) atTop (𝓝 0) := by
      have hg0 : Tendsto (fun t => R ^ 4 * |1 - U t ^ 2| + dd (x t) * R ^ 2) atTop (𝓝 0) := by
        have := ((((hL.pow 2).const_sub 1).abs).const_mul (R ^ 4)).add (dd0.mul_const (R ^ 2))
        simpa using this
      refine tendsto_zero_of_sq ?_ hg0
      filter_upwards [base] with t ht
      obtain ⟨hqp, -, hrR, hrr, hrp, -⟩ := facts t ht.1 ht.2
      set w : n → ℝ := bv (x t) - (p t / qq (x t)) • (x t).1 with hw
      have h1 : w ⬝ᵥ w = qq (x t) ^ 2 * (1 - U t ^ 2) + aDa (x t) := by
        have hab : (x t).1 ⬝ᵥ bv (x t) = p t := rfl
        have hba : bv (x t) ⬝ᵥ (x t).1 = p t := by rw [dotProduct_comm]
        have haa : (x t).1 ⬝ᵥ (x t).1 = qq (x t) := rfl
        rw [hw]
        simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          hab, hba, haa, bb_eq, pU t hqp]
        rw [← hrr]
        generalize U t = u
        generalize aDa (x t) = ad
        generalize r t = s at hrp ⊢
        field_simp
        ring
      have h2 : w i ^ 2 ≤ w ⬝ᵥ w := sq_le_dot w i
      have hq2 : qq (x t) ≤ R ^ 2 := by rw [← hrr, sq]; exact mul_le_mul hrR hrR hrp.le hR0
      have h3 : qq (x t) ^ 2 * (1 - U t ^ 2) ≤ R ^ 4 * |1 - U t ^ 2| := by
        refine (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
        exact (pow_le_pow_left₀ hqp.le hq2 2).trans_eq (by ring)
      have h4 : aDa (x t) ≤ dd (x t) * R ^ 2 :=
        (le_abs_self _).trans ((abs_aDa _).trans (mul_le_mul_of_nonneg_left hq2 (dd_nonneg _)))
      have h5 : w i = bv (x t) i - p t / qq (x t) * (x t).1 i := by simp [hw]
      rw [← h5]; linarith
    have := h0.add (pq.mul (la i))
    rw [zero_add] at this
    exact this.congr fun t => by ring
  have lB : ∀ i j, Tendsto (fun t => (x t).2 i j) atTop (𝓝 (l * e i * e j)) := by
    intro i j
    have h0 : Tendsto (fun t => (x t).2 i j - bv (x t) i * ((x t).1 j / qq (x t))) atTop (𝓝 0) := by
      refine tendsto_zero_of_sq ?_ dd0
      filter_upwards [base] with t ht
      have hqp : 0 < qq (x t) := hq0.trans_le ht.2
      set z : n → ℝ := Pi.single j 1 - ((x t).1 j / qq (x t)) • (x t).1 with hz
      have haz : (x t).1 ⬝ᵥ z = 0 := by
        rw [hz, dotProduct_sub, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
        change (x t).1 j - (x t).1 j / qq (x t) * qq (x t) = 0
        field_simp; ring
      have hzz : z ⬝ᵥ z ≤ 1 := by
        have h1 : z ⬝ᵥ z = z j := by
          conv_lhs => arg 1; rw [hz]
          rw [sub_dotProduct, smul_dotProduct, haz, smul_zero, sub_zero, single_dotProduct, one_mul]
        have h2 : z j = 1 - (x t).1 j ^ 2 / qq (x t) := by
          simp [hz]; ring
        rw [h1, h2]
        have : 0 ≤ (x t).1 j ^ 2 / qq (x t) := by positivity
        linarith
      have hBz : (fun k => ∑ m, (x t).2 k m * z m) i
          = (x t).2 i j - bv (x t) i * ((x t).1 j / qq (x t)) := by
        have h1 : ∑ m, (x t).2 i m * Pi.single (M := fun _ => ℝ) j 1 m = (x t).2 i j := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro m _ hm; simp [hm]
          · simp
        simp only [hz, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, h1,
          bv, Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun m _ => by ring
      rw [← hBz]
      refine (sq_le_dot (fun k => ∑ m, (x t).2 k m * z m) i).trans ?_
      rw [norm_Bv, haz]
      have := (abs_le.1 (quad_le (x t) z)).2
      have h3 := mul_le_mul_of_nonneg_left hzz (dd_nonneg (x t))
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      linarith
    have haq : Tendsto (fun t => (x t).1 j / qq (x t)) atTop (𝓝 (l * e j / (l * l))) := by
      have := (la j).div (hl.mul hl) (mul_pos hl0 hl0).ne'
      refine this.congr' ?_
      filter_upwards [base] with t ht
      have := (facts t ht.1 ht.2).2.2.2.1
      simp only [Pi.div_apply, this]
    have h1 := h0.add ((lb i).mul haq)
    have h2 : (0 : ℝ) + l * (l * e i) * (l * e j / (l * l)) = l * e i * e j := by
      field_simp; ring
    rw [h2] at h1
    exact h1.congr fun t => by ring
  exact ⟨l, e, hl0, hroot, le1, tendsto_state (y := (l • e, fun i j => l * e i * e j))
    (fun i => by simpa using la i) lB⟩

/-! ### All signs of `τ` -/

lemma flip_sol {rho tau lam : ℝ} {x : ℝ → St n} (h : IsSolV rho tau lam x) :
    IsSolV rho (-tau) lam (fun t => ((x t).1, -(x t).2)) := by
  intro t ht
  have h1 : HasDerivWithinAt (fun u => (x u).1) (vf rho tau lam (x t)).1 (Ici 0) t :=
    hasDerivWithinAt_pi.2 fun i => d_a (h t ht) i
  have h2 : HasDerivWithinAt (fun u => (x u).2) (vf rho tau lam (x t)).2 (Ici 0) t :=
    hasDerivWithinAt_pi.2 fun i => hasDerivWithinAt_pi.2 fun j => d_B (h t ht) i j
  refine (h1.prodMk h2.fun_neg).congr_deriv ?_
  have hR : ∀ k, Rv rho (-tau) ((x t).1, -(x t).2) k = -Rv rho tau (x t) k := by
    intro k
    simp only [Rv, bv, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    ring
  refine Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_)
  · simp only [vf, hR, Pi.neg_apply, neg_mul_neg]
  · simp only [vf, hR, Pi.neg_apply]; ring

lemma eventually_low {rho tau lam : ℝ} (hrho : 0 < rho) (hlam : 0 < lam) {x : ℝ → St n}
    (h : IsSolV rho tau lam x) :
    Tendsto x atTop (𝓝 0) ∨ ∀ᶠ t in atTop, eta rho tau lam ≤ qq (x t) := by
  by_cases h0 : ∀ᶠ t in atTop, eta rho tau lam ≤ qq (x t)
  · exact .inr h0
  left
  obtain ⟨T, hT⟩ := eventually_atTop.1 (((dd_tendsto hlam h).eventually
    (gt_mem_nhds (eta_pos (tau := tau) hrho hlam))).and (eventually_ge_atTop 0))
  obtain ⟨t, hq, ht⟩ := ((not_eventually.1 h0).and_eventually (eventually_ge_atTop T)).exists
  have hs := sink hrho hlam (h.shift (hT t ht).2) (by simpa using lt_of_not_ge hq)
    (by simpa using (hT t ht).1.le)
  refine (hs.comp (tendsto_atTop_add_const_right atTop (-t) tendsto_id)).congr fun s => ?_
  show x (t + (s + -t)) = x s
  congr 1; ring

theorem convV {rho tau lam : ℝ} (hrho : 0 < rho) (htau : tau ≠ 0) (hlam : 0 < lam) {x : ℝ → St n}
    (h : IsSolV rho tau lam x) :
    Tendsto x atTop (𝓝 0) ∨ ∃ (r : ℝ) (e : n → ℝ), 0 < r ∧ rho * r ^ 2 - |tau| * r + lam = 0 ∧
      e ⬝ᵥ e = 1 ∧ Tendsto x atTop (𝓝 (r • e, fun i j => Real.sign tau * r * e i * e j)) := by
  rcases eventually_low hrho hlam h with h0 | hlow
  · exact .inl h0
  right
  rcases lt_or_gt_of_ne htau with hn | hp
  · obtain ⟨r, e, hr, hroot, he, hlim⟩ := main_pos hrho (neg_pos.2 hn) hlam (flip_sol h)
      (eta_pos (tau := tau) hrho hlam) hlow
    refine ⟨r, e, hr, by rwa [abs_of_neg hn], he, ?_⟩
    have h1 := (continuous_fst.tendsto _).comp hlim
    have h2 := ((continuous_snd.tendsto _).comp hlim).neg
    have h3 := h1.prodMk_nhds h2
    simp only [Function.comp_def, neg_neg, Prod.mk.eta] at h3
    rw [Real.sign_of_neg hn]
    convert h3 using 3
    funext i j; simp only [Pi.neg_apply]; ring
  · obtain ⟨r, e, hr, hroot, he, hlim⟩ := main_pos hrho hp hlam h
      (eta_pos (tau := tau) hrho hlam) hlow
    refine ⟨r, e, hr, by rwa [abs_of_pos hp], he, ?_⟩
    rw [Real.sign_of_pos hp]
    simpa using hlim

/-! ## Existence, uniqueness, dependence on the start -/

lemma contDiff_vf (rho tau lam : ℝ) : ContDiff ℝ 1 (vf (n := n) rho tau lam) := by
  unfold vf Rv bv
  fun_prop

lemma lip_vf (rho tau lam C : ℝ) :
    ∃ K, LipschitzOnWith K (vf (n := n) rho tau lam) (Metric.closedBall 0 C) :=
  (contDiff_vf rho tau lam).contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _)
    (isCompact_closedBall _ _)

/-- Truncation of every coordinate to `[-K, K]`. -/
def clampE (K : ℝ) (x : St n) : St n :=
  (fun i => max (-K) (min K (x.1 i)), fun i j => max (-K) (min K (x.2 i j)))

lemma clamp_dist (K a b : ℝ) : dist (max (-K) (min K a)) (max (-K) (min K b)) ≤ dist a b := by
  simpa using ((LipschitzWith.id.const_min K).const_max (-K)).dist_le_mul a b

lemma clampE_lip (K : ℝ) : LipschitzWith 1 (clampE (n := n) K) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, Prod.dist_eq, Prod.dist_eq]
  refine max_le_max ((dist_pi_le_iff dist_nonneg).2 fun i => ?_)
    ((dist_pi_le_iff dist_nonneg).2 fun i => (dist_pi_le_iff dist_nonneg).2 fun j => ?_)
  · exact (clamp_dist _ _ _).trans (dist_le_pi_dist x.1 y.1 i)
  · exact (clamp_dist _ _ _).trans ((dist_le_pi_dist (x.2 i) (y.2 i) j).trans (dist_le_pi_dist x.2 y.2 i))

lemma abs_clamp {K : ℝ} (hK : 0 ≤ K) (a : ℝ) : |max (-K) (min K a)| ≤ K :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma clampE_norm {K : ℝ} (hK : 0 ≤ K) (x : St n) : ‖clampE K x‖ ≤ K :=
  norm_le_of hK (fun _ => abs_clamp hK _) (fun _ _ => abs_clamp hK _)

lemma clampE_eq {K : ℝ} {x : St n} (hx : ‖x‖ ≤ K) : clampE K x = x := by
  have hc : ∀ a : ℝ, |a| ≤ K → max (-K) (min K a) = a := fun a ha => by
    rw [min_eq_right (abs_le.1 ha).2, max_eq_right (abs_le.1 ha).1]
  have h1 : ∀ i, |x.1 i| ≤ K := fun i =>
    ((norm_le_pi_norm x.1 i).trans (norm_fst_le x)).trans hx
  have h2 : ∀ i j, |x.2 i j| ≤ K := fun i j =>
    (((norm_le_pi_norm (x.2 i) j).trans (norm_le_pi_norm x.2 i)).trans (norm_snd_le x)).trans hx
  exact Prod.ext (funext fun i => hc _ (h1 i)) (funext fun i => funext fun j => hc _ (h2 i j))

/-- A solution on `[0, T]`. -/
lemma exists_traj {rho tau lam : ℝ} (hrho : 0 < rho) (hlam : 0 < lam) (x0 : St n) {T : ℝ} (hT : 0 ≤ T) :
    ∃ y : ℝ → St n, y 0 = x0 ∧ IsTraj rho tau lam y T ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt y (vf rho tau lam (y t)) (Icc 0 T) t := by
  set C := Cb rho tau x0 with hC
  have hC0 : 0 ≤ C := Real.sqrt_nonneg _
  set K := C + 1 with hK
  have hK0 : 0 ≤ K := by linarith
  set G := fun y : St n => vf rho tau lam (clampE K y) with hG
  obtain ⟨L, hL⟩ := lip_vf (n := n) rho tau lam K
  have hmaps : ∀ y : St n, clampE K y ∈ Metric.closedBall (0 : St n) K := fun y => by
    rw [mem_closedBall_zero_iff]; exact clampE_norm hK0 y
  have hGlip : LipschitzWith (L * 1) G := by
    refine lipschitzOnWith_univ.1 ?_
    exact hL.comp (clampE_lip K).lipschitzOnWith fun y _ => hmaps y
  obtain ⟨Lb, hLb⟩ := (isCompact_closedBall (0 : St n) K).exists_bound_of_continuousOn
    (contDiff_vf rho tau lam).continuous.continuousOn
  have hLb0 : 0 ≤ Lb := (norm_nonneg _).trans (hLb _ (hmaps 0))
  set t0 : Icc (0 : ℝ) T := ⟨0, le_rfl, hT⟩
  have hPL : IsPicardLindelof (fun _ => G) t0 x0 (Lb.toNNReal * T.toNNReal) 0 Lb.toNNReal (L * 1) := by
    refine ⟨fun t _ => hGlip.lipschitzOnWith, fun _ _ => continuousOn_const,
      fun t _ y _ => (hLb _ (hmaps y)).trans (Real.le_coe_toNNReal _), ?_⟩
    simp [t0, hT, Real.coe_toNNReal, hLb0]
  obtain ⟨y, hy0, hy⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hy00 : y 0 = x0 := hy0
  have hycont : ContinuousOn y (Icc 0 T) := fun t ht => (hy t ht).continuousWithinAt
  have hright : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (G (y t)) (Ici t) t := fun t ht =>
    ((hy t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)))
  have hsmall : ∀ t ∈ Icc 0 T, ‖y t‖ < K := by
    by_contra hcon
    push Not at hcon
    obtain ⟨t2, ht2, hK2⟩ := hcon
    set S := Icc 0 T ∩ (fun t => ‖y t‖) ⁻¹' Ici K with hS
    have hScl : IsClosed S := hycont.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hScpt : IsCompact S := isCompact_Icc.of_isClosed_subset hScl inter_subset_left
    obtain ⟨t1, ht1, hmin⟩ := hScpt.exists_isLeast ⟨t2, ht2, hK2⟩
    have hbelow : ∀ t ∈ Ico 0 t1, ‖y t‖ ≤ K := fun t ht => by
      refine le_of_lt (lt_of_not_ge fun hge => ?_)
      exact absurd (hmin ⟨⟨ht.1, ht.2.le.trans ht1.1.2⟩, hge⟩) (not_le.2 ht.2)
    have htraj : IsTraj rho tau lam y t1 := by
      refine ⟨hycont.mono (Icc_subset_Icc_right ht1.1.2), fun t ht => ?_⟩
      have := hright t ⟨ht.1, ht.2.trans_le ht1.1.2⟩
      simp only [hG, clampE_eq (hbelow t ht)] at this
      exact this
    have := norm_traj_le hrho hlam htraj (t := t1) ⟨ht1.1.1, le_rfl⟩
    rw [hy00, ← hC] at this
    have h2 : K ≤ ‖y t1‖ := ht1.2
    linarith
  have hGeq : ∀ t ∈ Icc 0 T, G (y t) = vf rho tau lam (y t) := fun t ht => by
    simp only [hG, clampE_eq (hsmall t ht).le]
  refine ⟨y, hy00, ⟨hycont, fun t ht => ?_⟩, fun t ht => ?_⟩
  · rw [← hGeq t (Ico_subset_Icc_self ht)]; exact hright t ht
  · rw [← hGeq t ht]; exact hy t ht

lemma traj_dist {rho tau lam : ℝ} {x y : ℝ → St n} {T C : ℝ} {K : NNReal}
    (hK : LipschitzOnWith K (vf (n := n) rho tau lam) (Metric.closedBall 0 C))
    (hx : IsTraj rho tau lam x T) (hy : IsTraj rho tau lam y T)
    (bx : ∀ t ∈ Icc 0 T, ‖x t‖ ≤ C) (byy : ∀ t ∈ Icc 0 T, ‖y t‖ ≤ C) :
    ∀ t ∈ Icc 0 T, dist (x t) (y t) ≤ dist (x 0) (y 0) * Real.exp (K * t) := by
  intro t ht
  have := dist_le_of_trajectories_ODE_of_mem (v := fun _ => vf rho tau lam)
    (s := fun _ => Metric.closedBall 0 C) (fun _ _ => hK) hx.1 hx.2
    (fun s hs => mem_closedBall_zero_iff.2 (bx s (Ico_subset_Icc_self hs))) hy.1 hy.2
    (fun s hs => mem_closedBall_zero_iff.2 (byy s (Ico_subset_Icc_self hs))) le_rfl t ht
  simpa using this

lemma traj_unique {rho tau lam : ℝ} (hrho : 0 < rho) (hlam : 0 < lam) {x y : ℝ → St n} {T : ℝ}
    (hx : IsTraj rho tau lam x T) (hy : IsTraj rho tau lam y T) (h0 : x 0 = y 0) :
    ∀ t ∈ Icc 0 T, x t = y t := by
  intro t ht
  obtain ⟨K, hK⟩ := lip_vf (n := n) rho tau lam (Cb rho tau (x 0))
  have := traj_dist hK hx hy (fun s hs => norm_traj_le hrho hlam hx hs)
    (fun s hs => h0 ▸ norm_traj_le hrho hlam hy hs) t ht
  rw [h0, dist_self, zero_mul] at this
  exact dist_le_zero.1 this

lemma exists_solV {rho tau lam : ℝ} (hrho : 0 < rho) (hlam : 0 < lam) (x0 : St n) :
    ∃ x : ℝ → St n, x 0 = x0 ∧ IsSolV rho tau lam x := by
  have hex := fun N : ℕ => exists_traj (tau := tau) hrho hlam x0 (T := (N : ℝ)) (Nat.cast_nonneg N)
  choose y hy0 hytr hyd using hex
  have agree : ∀ N M : ℕ, ∀ s : ℝ, 0 ≤ s → s ≤ N → s ≤ M → y N s = y M s := by
    intro N M s hs hN hM
    have r : ∀ K : ℕ, ((min N M : ℕ) : ℝ) ≤ K → IsTraj rho tau lam (y K) ((min N M : ℕ) : ℝ) :=
      fun K hK => ⟨(hytr K).1.mono (Icc_subset_Icc_right hK),
        fun t ht => (hytr K).2 t ⟨ht.1, ht.2.trans_le hK⟩⟩
    exact traj_unique hrho hlam (r N (by exact_mod_cast min_le_left N M))
      (r M (by exact_mod_cast min_le_right N M)) (by rw [hy0, hy0]) s
      ⟨hs, by rw [Nat.cast_min]; exact le_min hN hM⟩
  have hlt : ∀ s : ℝ, s < ((⌊s⌋₊ + 2 : ℕ) : ℝ) := fun s => by
    push_cast; linarith [Nat.lt_floor_add_one s]
  refine ⟨fun t => y (⌊t⌋₊ + 2) t, hy0 _, fun t ht => ?_⟩
  set N := ⌊t⌋₊ + 2 with hN
  have htN : t < N := hlt t
  have heq : (fun s => y (⌊s⌋₊ + 2) s) =ᶠ[𝓝[Ici 0] t] y N := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htN)] with s hs hsN
    exact agree _ _ s hs (hlt s).le (le_of_lt hsN)
  have hd : HasDerivWithinAt (y N) (vf rho tau lam (y N t)) (Ici 0) t := by
    refine (hyd N t ⟨ht, htN.le⟩).mono_of_mem_nhdsWithin ?_
    refine mem_of_superset (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htN))) fun s hs => ⟨hs.1, le_of_lt hs.2⟩
  exact hd.congr_of_eventuallyEq heq rfl

lemma basin_openV {rho tau lam : ℝ} (hrho : 0 < rho) (hlam : 0 < lam) :
    IsOpen {x0 : St n | ∀ x, IsSolV rho tau lam x → x 0 = x0 → Tendsto x atTop (𝓝 0)} := by
  rw [isOpen_iff_mem_nhds]
  intro x0 hx0
  obtain ⟨x, h0, hx⟩ := exists_solV (tau := tau) hrho hlam x0
  have hlim := hx0 x hx h0
  set U : Set (St n) := {y | qq y < eta rho tau lam ∧ dd y < eta rho tau lam} with hU
  have hUo : IsOpen U := by
    have h1 : Continuous fun y : St n => qq y := by unfold qq dotProduct; fun_prop
    have h2 : Continuous fun y : St n => dd y := by unfold dd Dm; fun_prop
    exact (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)
  have h0U : (0 : St n) ∈ U := by
    have h1 : qq (0 : St n) = 0 := by simp [qq]
    have h2 : dd (0 : St n) = 0 := by simp [dd, Dm]
    simp only [hU, mem_setOf_eq, h1, h2]
    exact ⟨eta_pos hrho hlam, eta_pos hrho hlam⟩
  obtain ⟨T, hTU, hT⟩ := ((hlim.eventually (hUo.mem_nhds h0U)).and (eventually_ge_atTop 0)).exists
  set C := Cb rho tau x0 + 1 with hC
  obtain ⟨K, hK⟩ := lip_vf (n := n) rho tau lam C
  have hCb : ∀ᶠ z in 𝓝 x0, Cb rho tau z < C := by
    have : Continuous fun z : St n => Cb rho tau z := by
      unfold Cb Mq qq dd Dm dotProduct; fun_prop
    exact this.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hUo _ hTU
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
  have hwU : w T ∈ U := hball (by rw [Metric.mem_ball, dist_comm]; exact hd.trans_lt hzn)
  have hs := sink hrho hlam (hw.shift hT) (by simpa using hwU.1) (by simpa using hwU.2.le)
  refine (hs.comp (tendsto_atTop_add_const_right atTop (-T) tendsto_id)).congr fun s => ?_
  show w (T + (s + -T)) = w s
  congr 1; ring

/-! ## The matrix flow -/

/-- A solution on `[0, ∞)` of the stop-gradient flow with scalar input (`Σ = ρ`, `Σyx = τ`, `C = A`), with
derivatives taken entrywise, one sided at `0`. -/
def IsSolOn (lam rho tau : ℝ) (A : ℝ → Matrix n (Fin 1) ℝ) (B : ℝ → Matrix n n ℝ) : Prop :=
  ∀ t, 0 ≤ t →
    (∀ i j, HasDerivWithinAt (fun s => A s i j)
      (fieldA lam (rho • 1) (tau • 1) (A t) (B t) (A t) i j) (Ici 0) t) ∧
    (∀ i j, HasDerivWithinAt (fun s => B s i j)
      (fieldB lam (rho • 1) (tau • 1) (A t) (B t) (A t) i j) (Ici 0) t)

/-- The state of a pair of matrices. -/
def toSt (A : Matrix n (Fin 1) ℝ) (B : Matrix n n ℝ) : St n := (colv A, fun i j => B i j)

lemma field_eq (lam rho tau : ℝ) (A : Matrix n (Fin 1) ℝ) (B : Matrix n n ℝ) :
    (∀ i, fieldA lam (rho • 1) (tau • 1) A B A i 0 = (vf rho tau lam (toSt A B)).1 i) ∧
    (∀ i j, fieldB lam (rho • 1) (tau • 1) A B A i j = (vf rho tau lam (toSt A B)).2 i j) := by
  have hR : ∀ i, resid (rho • 1) (tau • 1) A B A i 0 = Rv rho tau (toSt A B) i := by
    intro i
    have e : ∀ X Y : Matrix n (Fin 1) ℝ, colv (X - Y) = colv X - colv Y := fun _ _ => rfl
    have : colv (resid (rho • 1) (tau • 1) A B A) = rho • (B *ᵥ colv A) - tau • colv A := by
      simp only [resid, e, colv_smul_one]
      simp only [colv_mul]
    exact (congrFun this i).trans (by simp [Rv, bv, toSt, mulVec, dotProduct])
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · simp only [fieldA, vf, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, hR]
    rfl
  · simp only [fieldB, vf, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Matrix.mul_apply, Fin.sum_univ_one, hR]
    rfl

lemma IsSolOn.toV {lam rho tau : ℝ} {A : ℝ → Matrix n (Fin 1) ℝ} {B : ℝ → Matrix n n ℝ}
    (h : IsSolOn lam rho tau A B) : IsSolV rho tau lam (fun t => toSt (A t) (B t)) := by
  intro t ht
  refine HasDerivWithinAt.prodMk (hasDerivWithinAt_pi.2 fun i => ?_)
    (hasDerivWithinAt_pi.2 fun i => hasDerivWithinAt_pi.2 fun j => ?_)
  · exact ((h t ht).1 i 0).congr_deriv ((field_eq lam rho tau (A t) (B t)).1 i)
  · exact ((h t ht).2 i j).congr_deriv ((field_eq lam rho tau (A t) (B t)).2 i j)

/-- The encoder of a state. -/
def stA (x : St n) : Matrix n (Fin 1) ℝ := Matrix.of fun i _ => x.1 i

/-- The predictor of a state. -/
def stB (x : St n) : Matrix n n ℝ := Matrix.of x.2

lemma IsSolV.toM {lam rho tau : ℝ} {x : ℝ → St n} (h : IsSolV rho tau lam x) :
    IsSolOn lam rho tau (fun t => stA (x t)) (fun t => stB (x t)) := by
  intro t ht
  have hf := field_eq lam rho tau (stA (x t)) (stB (x t))
  have e : toSt (stA (x t)) (stB (x t)) = x t := rfl
  rw [e] at hf
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · have : j = 0 := Subsingleton.elim _ _
    subst this
    exact (d_a (h t ht) i).congr_deriv (hf.1 i).symm
  · exact (d_B (h t ht) i j).congr_deriv (hf.2 i j).symm

lemma tendsto_toM {x : ℝ → St n} {y : St n} (h : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun t => stA (x t)) atTop (𝓝 (stA y)) ∧ Tendsto (fun t => stB (x t)) atTop (𝓝 (stB y)) := by
  have h1 : Continuous (stA (n := n)) :=
    continuous_matrix fun i _ => (continuous_apply i).comp continuous_fst
  have h2 : Continuous (stB (n := n)) :=
    continuous_matrix fun i j => (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
  exact ⟨(h1.tendsto y).comp h, (h2.tendsto y).comp h⟩

lemma stA_toSt (A : Matrix n (Fin 1) ℝ) (B : Matrix n n ℝ) : stA (toSt A B) = A := by
  ext i j
  have : j = 0 := Subsingleton.elim _ _
  subst this; rfl

lemma stA_zero : stA (0 : St n) = 0 := by ext i j; rfl

lemma stB_zero : stB (0 : St n) = 0 := by ext i j; rfl

/-- From every start there is a solution on `[0, ∞)`. -/
theorem exists_sol {lam rho tau : ℝ} (hrho : 0 < rho) (hlam : 0 < lam) (A0 : Matrix n (Fin 1) ℝ)
    (B0 : Matrix n n ℝ) :
    ∃ A B, IsSolOn lam rho tau A B ∧ A 0 = A0 ∧ B 0 = B0 := by
  obtain ⟨x, h0, hx⟩ := exists_solV (tau := tau) hrho hlam (toSt A0 B0)
  refine ⟨_, _, hx.toM, ?_, ?_⟩
  · change stA (x 0) = A0
    rw [h0, stA_toSt]
  · change stB (x 0) = B0
    rw [h0]; rfl

/-- **Boundedness.** Every solution on `[0, ∞)` is bounded. -/
theorem bounded {lam rho tau : ℝ} (hrho : 0 < rho) (hlam : 0 < lam) {A : ℝ → Matrix n (Fin 1) ℝ}
    {B : ℝ → Matrix n n ℝ} (h : IsSolOn lam rho tau A B) :
    ∃ M : ℝ, ∀ t, 0 ≤ t → (∀ i j, |A t i j| ≤ M) ∧ (∀ i j, |B t i j| ≤ M) := by
  refine ⟨Cb rho tau (toSt (A 0) (B 0)), fun t ht => ?_⟩
  have hx := entries_le hrho hlam (h.toV.traj t) (t := t) ⟨ht, le_rfl⟩
  refine ⟨fun i j => ?_, hx.2⟩
  have : j = 0 := Subsingleton.elim _ _
  subst this
  exact hx.1 i

/-- **The origin attracts.** All solutions starting in a neighbourhood of the origin converge to it. -/
theorem origin_attracts {lam rho tau : ℝ} (hrho : 0 < rho) (hlam : 0 < lam) :
    ∃ U : Set (Matrix n (Fin 1) ℝ × Matrix n n ℝ), IsOpen U ∧ (0, 0) ∈ U ∧
      ∀ A B, IsSolOn lam rho tau A B → (A 0, B 0) ∈ U →
        Tendsto A atTop (𝓝 0) ∧ Tendsto B atTop (𝓝 0) := by
  set e := eta rho tau lam
  have hc : Continuous fun z : Matrix n (Fin 1) ℝ × Matrix n n ℝ => toSt z.1 z.2 := by
    refine Continuous.prodMk (continuous_pi fun i => continuous_fst.matrix_elem i 0)
      (continuous_pi fun i => continuous_pi fun j => continuous_snd.matrix_elem i j)
  have h1 : Continuous fun y : St n => qq y := by unfold qq dotProduct; fun_prop
  have h2 : Continuous fun y : St n => dd y := by unfold dd Dm; fun_prop
  refine ⟨{z | qq (toSt z.1 z.2) < e ∧ dd (toSt z.1 z.2) < e},
    (isOpen_lt (h1.comp hc) continuous_const).inter (isOpen_lt (h2.comp hc) continuous_const), ?_, ?_⟩
  · have z : toSt (0 : Matrix n (Fin 1) ℝ) (0 : Matrix n n ℝ) = 0 := rfl
    have z1 : qq (0 : St n) = 0 := by simp [qq]
    have z2 : dd (0 : St n) = 0 := by simp [dd, Dm]
    simp only [mem_setOf_eq, z, z1, z2]
    exact ⟨eta_pos hrho hlam, eta_pos hrho hlam⟩
  · intro A B h hU
    have := tendsto_toM (sink hrho hlam h.toV hU.1 hU.2.le)
    rw [stA_zero, stB_zero] at this
    simp only [stA_toSt] at this
    exact this

/-- **Convergence.** Every solution on `[0, ∞)` converges to an equilibrium: the origin, or
`(r e, sgn τ · r e eᵀ)` with `|e| = 1` and `ρ r² - |τ| r + λ = 0`. -/
theorem converges {lam rho tau : ℝ} (hrho : 0 < rho) (htau : tau ≠ 0) (hlam : 0 < lam)
    {A : ℝ → Matrix n (Fin 1) ℝ} {B : ℝ → Matrix n n ℝ} (h : IsSolOn lam rho tau A B) :
    (Tendsto A atTop (𝓝 0) ∧ Tendsto B atTop (𝓝 0)) ∨
    ∃ (r : ℝ) (e : n → ℝ), 0 < r ∧ rho * r ^ 2 - |tau| * r + lam = 0 ∧ e ⬝ᵥ e = 1 ∧
      Tendsto A atTop (𝓝 (Matrix.of fun i _ => r * e i)) ∧
      Tendsto B atTop (𝓝 ((Real.sign tau * r) • vecMulVec e e)) := by
  rcases convV hrho htau hlam h.toV with h0 | ⟨r, e, hr, hroot, he, hlim⟩
  · left
    have := tendsto_toM h0
    rw [stA_zero, stB_zero] at this
    simp only [stA_toSt] at this
    exact this
  · right
    refine ⟨r, e, hr, hroot, he, ?_⟩
    have := tendsto_toM hlim
    simp only [stA_toSt] at this
    refine ⟨this.1, ?_⟩
    have eB : stB (r • e, fun i j => Real.sign tau * r * e i * e j)
        = (Real.sign tau * r) • vecMulVec e e := by
      ext i j
      simp [stB, vecMulVec_apply, mul_assoc]
    rw [eB] at this
    exact this.2

/-- **No nonzero equilibrium.** For `Δ = τ² - 4ρλ < 0` every solution converges to the origin. -/
theorem zero_iff {lam rho tau : ℝ} (hrho : 0 < rho) (htau : tau ≠ 0) (hlam : 0 < lam)
    (hD : tau ^ 2 - 4 * rho * lam < 0) {A : ℝ → Matrix n (Fin 1) ℝ} {B : ℝ → Matrix n n ℝ}
    (h : IsSolOn lam rho tau A B) : Tendsto A atTop (𝓝 0) ∧ Tendsto B atTop (𝓝 0) := by
  rcases converges hrho htau hlam h with h0 | ⟨r, e, -, hroot, -⟩
  · exact h0
  exfalso
  have h1 : (2 * rho * r - |tau|) ^ 2 = tau ^ 2 - 4 * rho * lam := by
    rw [← sq_abs tau]
    linear_combination (4 * rho) * hroot
  nlinarith [sq_nonneg (2 * rho * r - |tau|)]

/-- **The basin of the origin is open.** The set of starts all of whose solutions converge to the origin is open.
By `exists_sol` every start has a solution. -/
theorem basin_open {lam rho tau : ℝ} (hrho : 0 < rho) (hlam : 0 < lam) :
    IsOpen {z : Matrix n (Fin 1) ℝ × Matrix n n ℝ | ∀ A B, IsSolOn lam rho tau A B →
      A 0 = z.1 → B 0 = z.2 → Tendsto A atTop (𝓝 0) ∧ Tendsto B atTop (𝓝 0)} := by
  have hc : Continuous fun z : Matrix n (Fin 1) ℝ × Matrix n n ℝ => toSt z.1 z.2 := by
    refine Continuous.prodMk (continuous_pi fun i => continuous_fst.matrix_elem i 0)
      (continuous_pi fun i => continuous_pi fun j => continuous_snd.matrix_elem i j)
  convert (basin_openV (n := n) (tau := tau) hrho hlam).preimage hc using 1
  ext z
  constructor
  · intro hz x hx h0
    have h1 := hz _ _ hx.toM (by rw [h0]; exact stA_toSt _ _) (by rw [h0]; rfl)
    have h2 : Tendsto (fun t => toSt (stA (x t)) (stB (x t))) atTop (𝓝 (toSt 0 0)) :=
      (hc.tendsto (0, 0)).comp (h1.1.prodMk_nhds h1.2)
    exact h2
  · intro hz A B h hA hB
    have h1 := tendsto_toM (hz _ h.toV (by change toSt (A 0) (B 0) = toSt z.1 z.2; rw [hA, hB]))
    rw [stA_zero, stB_zero] at h1
    simp only [stA_toSt] at h1
    exact h1

/-! ## Non-vacuity -/

/-- For `ρ = 1`, `τ = 3`, `λ = 2` (so `Δ = 1`) the constant pair `a = (2, 0)`, `B = diag(2, 0)`, a point of the
sphere of radius `2`, is a solution. It does not converge to the origin, so the origin does not attract every start
and its basin is a proper open set. -/
theorem converges_nonvacuous :
    ∃ (A0 : Matrix (Fin 2) (Fin 1) ℝ) (B0 : Matrix (Fin 2) (Fin 2) ℝ),
      IsSolOn 2 1 3 (fun _ => A0) (fun _ => B0) ∧ ¬ Tendsto (fun _ : ℝ => A0) atTop (𝓝 0) := by
  set x0 : St (Fin 2) := (![2, 0], ![![2, 0], ![0, 0]]) with hx0
  have hv : vf 1 3 2 x0 = 0 := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_)
    · fin_cases i <;> simp [vf, Rv, bv, hx0, Fin.sum_univ_two] <;> norm_num
    · fin_cases i <;> fin_cases j <;> simp [vf, Rv, bv, hx0, Fin.sum_univ_two] <;> norm_num
  have hsol : IsSolV 1 3 2 (fun _ : ℝ => x0) := fun t _ => by
    rw [hv]; exact hasDerivWithinAt_const t _ _
  refine ⟨stA x0, stB x0, hsol.toM, fun h => ?_⟩
  have h1 : Tendsto (fun _ : ℝ => stA x0 0 0) atTop (𝓝 ((0 : Matrix (Fin 2) (Fin 1) ℝ) 0 0)) :=
    ((continuous_id.matrix_elem 0 0).tendsto _).comp h
  have := tendsto_nhds_unique tendsto_const_nhds h1
  simp [stA, hx0] at this

/-- The hypotheses of `zero_iff` hold for `ρ = τ = λ = 1`, with a solution from a nonzero start. -/
theorem zero_iff_nonvacuous :
    ∃ (A : ℝ → Matrix (Fin 2) (Fin 1) ℝ) (B : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      IsSolOn 1 1 1 A B ∧ A 0 ≠ 0 ∧ (1 : ℝ) ^ 2 - 4 * 1 * 1 < 0 := by
  obtain ⟨A, B, h, hA, -⟩ := exists_sol (n := Fin 2) (lam := 1) (rho := 1) (tau := 1) one_pos one_pos
    (Matrix.of fun _ _ => 1) 0
  refine ⟨A, B, h, fun h0 => ?_, by norm_num⟩
  rw [hA] at h0
  have := congrFun (congrFun h0 0) 0
  simp at this

end NcConv
