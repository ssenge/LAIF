import NcConv.Sym
import NcConv.Reduce

/-!
# Null sets of starts, the spectrum at the equilibrium spheres, orbits of equilibria

Stop-gradient flow `A' = -(Bᵀ R + λ A)`, `B' = -(R Aᵀ + λ B)`, `R = B A Σ - A Σyx`.

* `exists_isFwd`: a `C¹` field with `⟨x, F x⟩ ≤ K |x|²` has a forward solution from every point.
* `exists_sg_solution`: hence the isotropic flow (`Σ = ρ I`, `ρ > 0`) has a forward solution from every start.
* `jac` is the Jacobian of the field (`fderiv_vecField`).
* `jac_positive_S1`, `jac_negative_S2`, `jac_annihilator`, `jac_ker`, `jac_sq_ker`, `finrank_ker_jac`, `jac_spectrum`: the spectrum at a
  point of the spheres `S₁`, `S₂`.
* `jac_positive_iso`: at an equilibrium whose predictor has an eigenvalue `b` with `b (τ - 2 ρ b) > 0`, the
  Jacobian has the positive eigenvalue `b (τ - 2 ρ b)`.
* `null_unstable`, `null_iso`, `null_S1`: under `CenterStableNull`, the starts converging to such equilibria form a
  Lebesgue null set.
* `orbit_sol`, `orbit_jac`, `orbit_not_isolated_sg`, `orbit_not_isolated_ema`: the orthogonal orbits of equilibria.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix Filter Topology Set MeasureTheory Polynomial

namespace NcConv
namespace NullSet

open SelfPred

/-! ## Forward solutions -/

section Forward

variable {ι : Type*} [Fintype ι]

/-- `φ` solves `φ' = F φ` on `[0, ∞)`. -/
def IsFwd (F : (ι → ℝ) → (ι → ℝ)) (φ : ℝ → ι → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt φ (F (φ t)) (Ici 0) t

/-- The energy bound `|α t|² ≤ |α 0|² e^{2 K t}` on `[0, T]`. -/
lemma energy_bound {α : ℝ → ι → ℝ} {v : ℝ → ι → ℝ} {T K : ℝ}
    (hα : ∀ t ∈ Icc (0:ℝ) T, HasDerivWithinAt α (v t) (Icc 0 T) t)
    (hv : ∀ t ∈ Icc (0:ℝ) T, ∑ i, α t i * v t i ≤ K * ∑ i, α t i * α t i)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    ∑ i, α t i * α t i ≤ (∑ i, α 0 i * α 0 i) * Real.exp (2 * K * t) := by
  set g : ℝ → ℝ := fun s => (∑ i, α s i * α s i) * Real.exp (-(2 * K * s))
  have hg : ∀ s ∈ Icc (0:ℝ) T, HasDerivWithinAt g
      ((∑ i, (v s i * α s i + α s i * v s i)) * Real.exp (-(2 * K * s))
        + (∑ i, α s i * α s i) * (Real.exp (-(2 * K * s)) * (-(2 * K)))) (Icc 0 T) s := by
    intro s hs
    have h1 := hasDerivWithinAt_pi.1 (hα s hs)
    have he : HasDerivAt (fun s => Real.exp (-(2 * K * s))) (Real.exp (-(2 * K * s)) * (-(2 * K))) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 * K)).neg.exp
    exact (HasDerivWithinAt.fun_sum fun i _ => (h1 i).fun_mul (h1 i)).mul he.hasDerivWithinAt
  have anti : AntitoneOn g (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun s hs => (hg s hs).continuousWithinAt)
      (fun s hs => (hg s (interior_subset hs)).mono interior_subset) fun s hs => ?_
    have h2 := hv s (interior_subset hs)
    have e : ∑ i, (v s i * α s i + α s i * v s i) = 2 * ∑ i, α s i * v s i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    have := Real.exp_pos (-(2 * K * s))
    nlinarith
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) T := ⟨le_rfl, ht.1.trans ht.2⟩
  have := anti h0 ht ht.1
  simp only [g, mul_zero, neg_zero, Real.exp_zero, mul_one] at this
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at this
  exact this

lemma norm_le_sqrt_sum (x : ι → ℝ) {c : ℝ} (h : ∑ i, x i * x i ≤ c) : ‖x‖ ≤ Real.sqrt c := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt ?_
  rw [sq]
  exact (Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)).trans h

/-- **Global forward existence.** A `C¹` field with `⟨x, F x⟩ ≤ K |x|²` has a forward solution from every point. -/
theorem exists_isFwd {F : (ι → ℝ) → (ι → ℝ)} (hF : ContDiff ℝ 1 F) {K : ℝ} (hK : 0 ≤ K)
    (hgrow : ∀ x, ∑ i, x i * F x i ≤ K * ∑ i, x i * x i) (x0 : ι → ℝ) :
    ∃ φ : ℝ → ι → ℝ, φ 0 = x0 ∧ IsFwd F φ := by
  set q0 := ∑ i, x0 i * x0 i with hq0
  have hq : 0 ≤ q0 := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  set ρ : ℝ → ℝ := fun T => Real.sqrt (q0 * Real.exp (2 * K * T))
  have hρmono : ∀ {T T'}, T ≤ T' → ρ T ≤ ρ T' := fun h =>
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hq)
  have key : ∀ T : ℝ, 0 ≤ T → ∃ (G : (ι → ℝ) → (ι → ℝ)) (L : NNReal) (α : ℝ → ι → ℝ),
      LipschitzWith L G ∧ (∀ x, ‖x‖ ≤ ρ T → G x = F x) ∧ α 0 = x0 ∧
      (∀ t ∈ Icc (0:ℝ) T, HasDerivWithinAt α (F (α t)) (Icc 0 T) t) ∧ ∀ t ∈ Icc (0:ℝ) T, ‖α t‖ ≤ ρ T := by
    intro T hT
    have hρ0 : 0 ≤ ρ T := Real.sqrt_nonneg _
    let χ : ContDiffBump (0 : ι → ℝ) := ⟨ρ T + 1, ρ T + 2, by linarith, by linarith⟩
    set G : (ι → ℝ) → (ι → ℝ) := fun x => χ x • F x with hGdef
    have hG : ContDiff ℝ 1 G := χ.contDiff.smul hF
    have hGs : HasCompactSupport G := χ.hasCompactSupport.smul_right
    obtain ⟨L, hL⟩ := hG.lipschitzWith_of_hasCompactSupport hGs one_ne_zero
    obtain ⟨M, hM⟩ := hGs.exists_bound_of_continuous hG.continuous
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    have hPL : IsPicardLindelof (fun _ : ℝ => G) (tmin := 0) (tmax := T) ⟨0, le_rfl, hT⟩ x0
        ⟨M * T, mul_nonneg hM0 hT⟩ 0 ⟨M, hM0⟩ L :=
      { lipschitzOnWith := fun _ _ => hL.lipschitzOnWith
        continuousOn := fun _ _ => continuousOn_const
        norm_le := fun _ _ x _ => hM x
        mul_max_le := by
          simp only [sub_zero, NNReal.coe_zero]
          rw [max_eq_left hT]
          exact le_rfl }
    obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    have hα0' : α 0 = x0 := hα0
    have hb : ∀ t ∈ Icc (0:ℝ) T, ‖α t‖ ≤ ρ T := by
      intro t ht
      refine norm_le_sqrt_sum _ ?_
      have h1 := energy_bound (K := K) hα (fun s _ => by
        have e : ∑ i, α s i * G (α s) i = χ (α s) * ∑ i, α s i * F (α s) i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by simp only [hGdef, Pi.smul_apply, smul_eq_mul]; ring
        rw [e]
        have hs : 0 ≤ ∑ i, α s i * α s i := Finset.sum_nonneg fun i _ => mul_self_nonneg _
        calc χ (α s) * ∑ i, α s i * F (α s) i ≤ χ (α s) * (K * ∑ i, α s i * α s i) :=
              mul_le_mul_of_nonneg_left (hgrow _) χ.nonneg
          _ ≤ 1 * (K * ∑ i, α s i * α s i) := mul_le_mul_of_nonneg_right χ.le_one (mul_nonneg hK hs)
          _ = _ := one_mul _) ht
      rw [hα0', ← hq0] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [ht.2])) hq)
    have hGF : ∀ x : ι → ℝ, ‖x‖ ≤ ρ T → G x = F x := fun x hx => by
      have : χ x = 1 := χ.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hx.trans (by simp [χ]))
      simp only [hGdef, this, one_smul]
    exact ⟨G, L, α, hL, hGF, hα0', fun t ht => hGF _ (hb t ht) ▸ hα t ht, hb⟩
  choose G L α hL hGF hα0 hα hb using fun k : ℕ => key (k + 1) (by positivity)
  have agree : ∀ j k : ℕ, j ≤ k → EqOn (α j) (α k) (Icc (0:ℝ) (j + 1)) := by
    intro j k hjk
    have hjk' : (j:ℝ) + 1 ≤ k + 1 := by exact_mod_cast Nat.succ_le_succ hjk
    have sub : Icc (0:ℝ) (j+1) ⊆ Icc (0:ℝ) (k+1) := Icc_subset_Icc_right hjk'
    have mk : ∀ (β : ℝ → ι → ℝ) (T : ℝ), (j:ℝ) + 1 ≤ T →
        (∀ t ∈ Icc (0:ℝ) T, HasDerivWithinAt β (F (β t)) (Icc 0 T) t) →
        (∀ t ∈ Icc (0:ℝ) (j+1), ‖β t‖ ≤ ρ (k+1)) →
        ContinuousOn β (Icc (0:ℝ) (j+1)) ∧
          ∀ t ∈ Ico (0:ℝ) (j+1), HasDerivWithinAt β (G k (β t)) (Ici t) t := by
      intro β T hT hβ hn
      refine ⟨fun t ht => ((hβ t (Icc_subset_Icc_right hT ht)).continuousWithinAt).mono
        (Icc_subset_Icc_right hT), fun t ht => ?_⟩
      have htT : t ∈ Ico (0:ℝ) T := ⟨ht.1, ht.2.trans_le hT⟩
      rw [hGF k _ (hn t (Ico_subset_Icc_self ht))]
      exact (hβ t (Ico_subset_Icc_self htT)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem htT)
    obtain ⟨c1, d1⟩ := mk (α j) (j+1) le_rfl (hα j) fun t ht => (hb j t ht).trans (hρmono hjk')
    obtain ⟨c2, d2⟩ := mk (α k) (k+1) hjk' (hα k) fun t ht => hb k t (sub ht)
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => G k) (s := fun _ => univ)
      (fun _ _ => (hL k).lipschitzOnWith) c1 d1 (fun _ _ => mem_univ _) c2 d2 (fun _ _ => mem_univ _)
      ((hα0 j).trans (hα0 k).symm)
  refine ⟨fun t => α ⌊t⌋₊ t, by simpa using hα0 0, fun t ht => ?_⟩
  set k := ⌊t⌋₊ + 1 with hk
  have htk : t < k := by rw [hk]; push_cast; exact Nat.lt_floor_add_one t
  have hmem : ∀ s ∈ Ico (0:ℝ) k, α ⌊s⌋₊ s = α k s := fun s hs => by
    have h1 : ⌊s⌋₊ < k := (Nat.floor_lt hs.1).2 hs.2
    exact agree _ _ h1.le ⟨hs.1, (Nat.lt_floor_add_one s).le⟩
  have htI : t ∈ Ico (0:ℝ) (k+1) := ⟨ht, by linarith⟩
  have hd := (hα k t (Ico_subset_Icc_self htI)).mono_of_mem_nhdsWithin
    (show Icc (0:ℝ) (k+1) ∈ 𝓝[Ici 0] t from
      mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds htI.2))) fun s hs => ⟨hs.1, le_of_lt hs.2⟩)
  rw [← hmem t ⟨ht, htk⟩] at hd
  refine hd.congr_of_eventuallyEq ?_ (hmem t ⟨ht, htk⟩)
  exact mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds htk))) fun s hs => hmem s ⟨hs.1, hs.2⟩

/-- The limit of a convergent forward solution of a continuous field is an equilibrium. -/
lemma field_zero_of_tendsto {F : (ι → ℝ) → (ι → ℝ)} (hF : Continuous F) {φ : ℝ → ι → ℝ} (h : IsFwd F φ)
    {z : ι → ℝ} (hz : Tendsto φ atTop (𝓝 z)) : F z = 0 := by
  funext i
  have hi : Tendsto (fun t => φ t i) atTop (𝓝 (z i)) := (tendsto_pi_nhds.1 hz) i
  have mvt : ∀ n : ℕ, ∃ c ∈ Ioo ((n:ℝ)+1) ((n:ℝ)+2), F (φ c) i = φ ((n:ℝ)+2) i - φ ((n:ℝ)+1) i := by
    intro n
    have hd : ∀ t : ℝ, 0 < t → HasDerivAt (fun s => φ s i) (F (φ t) i) t := fun t ht =>
      (hasDerivWithinAt_pi.1 (h t ht.le) i).hasDerivAt (Ici_mem_nhds ht)
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (fun s => φ s i) (fun t => F (φ t) i)
      (show (n:ℝ)+1 < n+2 by linarith)
      (fun t ht => (hd t (by linarith [ht.1])).continuousAt.continuousWithinAt)
      (fun t ht => hd t (by linarith [ht.1]))
    refine ⟨c, hc, ?_⟩
    rw [he, show (n:ℝ)+2 - (n+1) = 1 by ring, div_one]
  choose c hc he using mvt
  have hcT : Tendsto c atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith [(hc n).1]) tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n => F (φ (c n)) i) atTop (𝓝 (F z i)) :=
    ((continuous_apply i).comp hF).continuousAt.tendsto.comp (hz.comp hcT)
  have h2 : Tendsto (fun n : ℕ => φ ((n:ℝ)+2) i - φ ((n:ℝ)+1) i) atTop (𝓝 (z i - z i)) :=
    (hi.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)).sub
      (hi.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
  rw [sub_self] at h2
  simp only [he] at h1
  exact tendsto_nhds_unique h1 h2

end Forward

/-! ## The classical null-set theorem -/

section Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The linear map `T` has a (complex) eigenvalue with positive real part. -/
def PosEig (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) : Prop :=
  ∃ μ : ℂ, 0 < μ.re ∧ μ ∈ spectrum ℂ ((LinearMap.toMatrix' T).map (algebraMap ℝ ℂ))

lemma posEig_of_eigenvector {T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)} {μ : ℝ} (hμ : 0 < μ) {v : ι → ℝ} (hv : v ≠ 0)
    (h : T v = μ • v) : PosEig T := by
  refine ⟨(μ : ℂ), by simpa using hμ, ?_⟩
  rw [spectrum.mem_iff]
  intro hu
  have hinj := Matrix.mulVec_injective_iff_isUnit.2 hu
  set w : ι → ℂ := fun i => (v i : ℂ) with hw
  have hTw : ((LinearMap.toMatrix' T).map (algebraMap ℝ ℂ)) *ᵥ w = (μ:ℂ) • w := by
    funext i
    have h1 := (RingHom.map_mulVec (algebraMap ℝ ℂ) (LinearMap.toMatrix' T) v i).symm
    rw [LinearMap.toMatrix'_mulVec, h] at h1
    simpa [hw, Function.comp_def] using h1
  have h0 : w = 0 := by
    refine hinj ?_
    rw [sub_mulVec, hTw, mulVec_zero, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, sub_self]
  exact hv (funext fun i => by simpa [hw] using congrFun h0 i)

/-- Starts of forward solutions that converge to an equilibrium at which the derivative of the field has an
eigenvalue with positive real part. -/
def unstableStarts (F : (ι → ℝ) → (ι → ℝ)) : Set (ι → ℝ) :=
  {x | ∃ φ : ℝ → ι → ℝ, φ 0 = x ∧ IsFwd F φ ∧ ∃ z, Tendsto φ atTop (𝓝 z) ∧ F z = 0 ∧
    PosEig (fderiv ℝ F z).toLinearMap}

end Classical

/-- **Center-stable null sets (classical).** For a `C¹` vector field on `ℝ^N` with a globally defined forward flow,
the set of points whose forward orbit converges to an equilibrium at which the derivative has an eigenvalue with
positive real part has Lebesgue measure zero. Equilibria need not be isolated.
Sources: Global Stability of Dynamical Systems (Springer, 1987), Theorem III.7, on invariant manifolds (the local
center-stable manifold); Gradient descent only converges to minimizers: non-isolated critical points and invariant
regions, Theorem 2 (the countable covering of the equilibria and the pull-back by the time-one map). -/
def CenterStableNull.{u} : Prop :=
  ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] (F : (ι → ℝ) → (ι → ℝ)), ContDiff ℝ 1 F →
    (∀ x, ∃ φ : ℝ → ι → ℝ, φ 0 = x ∧ IsFwd F φ) → volume (unstableStarts F) = 0

/-! ## The stop-gradient field and its Jacobian -/

section Field

variable {n m : Type*} [Fintype n] [Fintype m]

/-- The state `(A, B)`. -/
abbrev St (n m : Type*) := Matrix n m ℝ × Matrix n n ℝ

/-- The stop-gradient field. -/
def sgField (lam : ℝ) (Sig Syx : Matrix m m ℝ) (p : St n m) : St n m :=
  (fieldA lam Sig Syx p.1 p.2 p.1, fieldB lam Sig Syx p.1 p.2 p.1)

/-- The derivative of the field `(fieldA, fieldB)` at `(A, B, C)` in the direction `(X, Y, Z)`. -/
def dfield (lam : ℝ) (Sig Syx : Matrix m m ℝ) (A : Matrix n m ℝ) (B : Matrix n n ℝ) (C : Matrix n m ℝ)
    (X : Matrix n m ℝ) (Y : Matrix n n ℝ) (Z : Matrix n m ℝ) : St n m :=
  (-(Yᵀ * resid Sig Syx A B C + Bᵀ * ((Y * A + B * X) * Sig - Z * Syx) + lam • X),
   -(((Y * A + B * X) * Sig - Z * Syx) * Aᵀ + resid Sig Syx A B C * Xᵀ + lam • Y))

/-- The Jacobian of the stop-gradient field at `p`. -/
def jac (lam : ℝ) (Sig Syx : Matrix m m ℝ) (p : St n m) : St n m →ₗ[ℝ] St n m where
  toFun v := dfield lam Sig Syx p.1 p.2 p.1 v.1 v.2 v.1
  map_add' v w := by
    ext1 <;> simp only [dfield, Prod.fst_add, Prod.snd_add, transpose_add, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub, smul_add] <;> module
  map_smul' c v := by
    ext1 <;> simp only [dfield, Prod.smul_fst, Prod.smul_snd, transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      ← smul_add, ← smul_sub, smul_comm lam c, smul_neg, RingHom.id_apply]

lemma hmd_line {m l : Type*} [Fintype m] [Fintype l] (A X : Matrix m l ℝ) (t : ℝ) :
    HasMatDeriv (fun s => A + s • X) X t := fun i j => by
  simpa using ((hasDerivAt_id t).mul_const (X i j)).const_add (A i j)

/-- `dfield` is the derivative of the field along lines. -/
lemma hasMatDeriv_field (lam : ℝ) (Sig Syx : Matrix m m ℝ) (A : Matrix n m ℝ) (B : Matrix n n ℝ)
    (C : Matrix n m ℝ) (X : Matrix n m ℝ) (Y : Matrix n n ℝ) (Z : Matrix n m ℝ) :
    HasMatDeriv (fun s : ℝ => fieldA lam Sig Syx (A + s • X) (B + s • Y) (C + s • Z))
        (dfield lam Sig Syx A B C X Y Z).1 0 ∧
      HasMatDeriv (fun s : ℝ => fieldB lam Sig Syx (A + s • X) (B + s • Y) (C + s • Z))
        (dfield lam Sig Syx A B C X Y Z).2 0 := by
  have hA := hmd_line A X 0
  have hB := hmd_line B Y 0
  have hC := hmd_line C Z 0
  have hR : HasMatDeriv (fun s : ℝ => resid Sig Syx (A + s • X) (B + s • Y) (C + s • Z))
      ((Y * A + B * X) * Sig - Z * Syx) 0 := by
    refine (hmd_sub ((hB.mul hA).mul (hasMatDeriv_const Sig 0))
      (hC.mul (hasMatDeriv_const Syx 0))).congr_deriv ?_
    simp
  have hlA := hmd_smul (hasDerivAt_const (0:ℝ) lam) hA
  have hlB := hmd_smul (hasDerivAt_const (0:ℝ) lam) hB
  constructor
  · intro i j
    have h := (hmd_add (hB.transpose.mul hR) hlA) i j
    refine (h.neg).congr_deriv ?_
    simp [dfield]
  · intro i j
    have h := (hmd_add (hR.mul hA.transpose) hlB) i j
    refine (h.neg).congr_deriv ?_
    simp [dfield]

/-- Coordinates of a state. -/
def pack : St n m ≃ₗ[ℝ] ((n × m) ⊕ (n × n) → ℝ) where
  toFun p := Sum.elim (fun q => p.1 q.1 q.2) (fun q => p.2 q.1 q.2)
  invFun x := (Matrix.of fun i j => x (Sum.inl (i, j)), Matrix.of fun i j => x (Sum.inr (i, j)))
  left_inv p := rfl
  right_inv x := by funext i; rcases i with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
  map_add' p q := by funext i; rcases i with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
  map_smul' c p := by funext i; rcases i with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

/-- The field in coordinates. -/
def vecField (lam : ℝ) (Sig Syx : Matrix m m ℝ) (x : (n × m) ⊕ (n × n) → ℝ) : (n × m) ⊕ (n × n) → ℝ :=
  pack (sgField lam Sig Syx (pack.symm x))

lemma contDiff_vecField (lam : ℝ) (Sig Syx : Matrix m m ℝ) :
    ContDiff ℝ 1 (vecField (n := n) lam Sig Syx) := by
  refine contDiff_pi.2 fun i => ?_
  rcases i with ⟨i, j⟩ | ⟨i, j⟩
  · show ContDiff ℝ 1 fun x : (n × m) ⊕ (n × n) → ℝ => fieldA lam Sig Syx
      (Matrix.of fun i j => x (Sum.inl (i, j))) (Matrix.of fun i j => x (Sum.inr (i, j)))
      (Matrix.of fun i j => x (Sum.inl (i, j))) i j
    simp only [fieldA, resid, Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul]
    fun_prop
  · show ContDiff ℝ 1 fun x : (n × m) ⊕ (n × n) → ℝ => fieldB lam Sig Syx
      (Matrix.of fun i j => x (Sum.inl (i, j))) (Matrix.of fun i j => x (Sum.inr (i, j)))
      (Matrix.of fun i j => x (Sum.inl (i, j))) i j
    simp only [fieldB, resid, Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul]
    fun_prop

/-- **The Jacobian.** The Fréchet derivative of the field at `p` is `jac p`. -/
theorem fderiv_vecField (lam : ℝ) (Sig Syx : Matrix m m ℝ) (p : St n m) :
    (fderiv ℝ (vecField lam Sig Syx) (pack p)).toLinearMap
      = (pack (n := n) (m := m)).conj (jac lam Sig Syx p) := by
  refine LinearMap.ext fun w => ?_
  obtain ⟨v, rfl⟩ := (pack (n := n) (m := m)).surjective w
  have hdiff := ((contDiff_vecField (n := n) lam Sig Syx).differentiable one_ne_zero (pack p)).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => pack p + s • pack v) (pack v) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (pack v)).const_add (pack p)
  have h1 := HasFDerivAt.comp_hasDerivAt (0:ℝ) (f := fun s : ℝ => pack p + s • pack v)
    (l := vecField lam Sig Syx) (by simpa using hdiff) hline
  have h2 : HasDerivAt (vecField lam Sig Syx ∘ fun s : ℝ => pack p + s • pack v)
      (pack (jac lam Sig Syx p v)) 0 := by
    have e : (vecField lam Sig Syx ∘ fun s : ℝ => pack p + s • pack v)
        = fun s : ℝ => pack (sgField lam Sig Syx (p + s • v)) := by
      funext s
      simp only [Function.comp_apply, vecField, ← map_smul, ← map_add, LinearEquiv.symm_apply_apply]
    rw [e]
    obtain ⟨hA, hB⟩ := hasMatDeriv_field lam Sig Syx p.1 p.2 p.1 v.1 v.2 v.1
    refine hasDerivAt_pi.2 fun i => ?_
    rcases i with ⟨i, j⟩ | ⟨i, j⟩
    · exact hA i j
    · exact hB i j
  have := h1.unique h2
  simpa [LinearEquiv.conj_apply] using this

/-! ## Forward solutions of the flow -/

/-- `(A, B)` solves the stop-gradient flow on `[0, ∞)`. -/
def IsSolFwd (lam : ℝ) (Sig Syx : Matrix m m ℝ) (A : ℝ → Matrix n m ℝ) (B : ℝ → Matrix n n ℝ) : Prop :=
  ∀ t, 0 ≤ t →
    (∀ i j, HasDerivWithinAt (fun s => A s i j) (fieldA lam Sig Syx (A t) (B t) (A t) i j) (Ici 0) t) ∧
    (∀ i j, HasDerivWithinAt (fun s => B s i j) (fieldB lam Sig Syx (A t) (B t) (A t) i j) (Ici 0) t)

lemma isFwd_of_sol {lam : ℝ} {Sig Syx : Matrix m m ℝ} {A : ℝ → Matrix n m ℝ} {B : ℝ → Matrix n n ℝ}
    (h : IsSolFwd lam Sig Syx A B) : IsFwd (vecField lam Sig Syx) (fun t => pack (A t, B t)) := by
  intro t ht
  refine hasDerivWithinAt_pi.2 fun i => ?_
  rcases i with ⟨i, j⟩ | ⟨i, j⟩
  · exact (h t ht).1 i j
  · exact (h t ht).2 i j

lemma sum_pack (p q : St n m) :
    ∑ i, pack p i * pack q i = trace (p.1ᵀ * q.1) + trace (p.2ᵀ * q.2) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [pack, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr, trace, diag,
    Matrix.mul_apply, transpose_apply]
  congr 1 <;> exact Finset.sum_comm

lemma frob_nonneg' {k l : Type*} [Fintype k] [Fintype l] (X : Matrix k l ℝ) : 0 ≤ trace (Xᵀ * X) := by
  simp only [trace, diag, Matrix.mul_apply, transpose_apply]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- The growth bound of the isotropic field. -/
lemma growth [DecidableEq m] {lam rho tau : ℝ} (hrho : 0 < rho) (hlam : 0 ≤ lam)
    (x : (n × m) ⊕ (n × n) → ℝ) :
    ∑ i, x i * vecField lam (rho • 1) (tau • 1) x i ≤ tau ^ 2 / (2 * rho) * ∑ i, x i * x i := by
  obtain ⟨p, rfl⟩ := (pack (n := n) (m := m)).surjective x
  obtain ⟨A, B⟩ := p
  simp only [vecField, LinearEquiv.symm_apply_apply, sum_pack, sgField]
  have hR : resid (rho • (1 : Matrix m m ℝ)) (tau • 1) A B A = rho • (B * A) - tau • A := by
    simp [resid]
  have e1 : trace (Aᵀ * fieldA lam (rho • 1) (tau • 1) A B A)
      = -(trace ((B * A)ᵀ * (rho • (B * A) - tau • A))) - lam * trace (Aᵀ * A) := by
    simp only [fieldA, hR, Matrix.mul_neg, Matrix.mul_add, trace_neg, trace_add, Matrix.mul_smul, trace_smul,
      smul_eq_mul, transpose_mul, Matrix.mul_assoc]
    ring
  have e2 : trace (Bᵀ * fieldB lam (rho • 1) (tau • 1) A B A)
      = -(trace ((B * A)ᵀ * (rho • (B * A) - tau • A))) - lam * trace (Bᵀ * B) := by
    have : trace (Bᵀ * ((rho • (B * A) - tau • A) * Aᵀ))
        = trace ((B * A)ᵀ * (rho • (B * A) - tau • A)) := by
      rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, transpose_mul]
    simp only [fieldB, hR, Matrix.mul_neg, Matrix.mul_add, trace_neg, trace_add, Matrix.mul_smul _ lam,
      trace_smul, smul_eq_mul, this]
    ring
  have sq : 0 ≤ trace (((2:ℝ) • (rho • (B * A)) - tau • A)ᵀ *
      ((2:ℝ) • (rho • (B * A)) - tau • A)) := frob_nonneg' _
  have hcross : trace (Aᵀ * (B * A)) = trace ((B * A)ᵀ * A) := by
    rw [← trace_transpose]; simp [transpose_mul, Matrix.mul_assoc]
  simp only [smul_smul, transpose_sub, transpose_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, trace_sub, trace_smul, smul_eq_mul, hcross] at sq
  have nA : 0 ≤ trace (Aᵀ * A) := frob_nonneg' _
  have nB : 0 ≤ trace (Bᵀ * B) := frob_nonneg' _
  rw [e1, e2]
  simp only [Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, smul_eq_mul]
  have hk : 0 ≤ tau ^ 2 / (2 * rho) := by positivity
  have main : -2 * (rho * trace ((B * A)ᵀ * (B * A)) - tau * trace ((B * A)ᵀ * A))
      ≤ tau ^ 2 / (2 * rho) * trace (Aᵀ * A) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [sq]
  nlinarith [mul_nonneg hlam nA, mul_nonneg hlam nB, mul_nonneg hk nB]

/-- The isotropic flow has a forward solution from every start. -/
theorem exists_sg_solution [DecidableEq m] {lam rho tau : ℝ} (hrho : 0 < rho) (hlam : 0 ≤ lam) (p : St n m) :
    ∃ (A : ℝ → Matrix n m ℝ) (B : ℝ → Matrix n n ℝ), A 0 = p.1 ∧ B 0 = p.2 ∧
      IsSolFwd lam (rho • 1) (tau • 1) A B := by
  obtain ⟨φ, h0, h⟩ := exists_isFwd (contDiff_vecField (n := n) lam (rho • (1 : Matrix m m ℝ)) (tau • 1))
    (by positivity) (growth (n := n) (m := m) (tau := tau) hrho hlam) (pack p)
  refine ⟨fun t => (pack.symm (φ t)).1, fun t => (pack.symm (φ t)).2, ?_, ?_, fun t ht => ?_⟩
  · simp [h0]
  · simp [h0]
  · have h1 := hasDerivWithinAt_pi.1 (h t ht)
    exact ⟨fun i j => h1 (Sum.inl (i, j)), fun i j => h1 (Sum.inr (i, j))⟩

end Field

/-! ## The spectrum at the spheres of equilibria (`m = 1`)

The point is `a = r â`, `B = σ r â âᵀ` with `|â| = 1`, `σ = ±1`, `r > 0` and `ρ r² + λ = σ τ r`. -/

section Sphere

variable {n : Type*} [Fintype n]

/-- The equilibrium `(r â, σ r â âᵀ)`. -/
def pt (r sig : ℝ) (e : n → ℝ) : St n (Fin 1) := (replicateCol (Fin 1) (r • e), (sig * r) • vecMulVec e e)

/-- The radial direction `(α â, β â âᵀ)`. -/
def radv (e : n → ℝ) (al be : ℝ) : St n (Fin 1) := (replicateCol (Fin 1) (al • e), be • vecMulVec e e)

/-- The direction `(v, σ (c₁ v âᵀ + c₂ â vᵀ))`. -/
def orthv (sig : ℝ) (e v : n → ℝ) (c1 c2 : ℝ) : St n (Fin 1) :=
  (replicateCol (Fin 1) v, sig • (c1 • vecMulVec v e + c2 • vecMulVec e v))

lemma mul_col (M : Matrix n n ℝ) (v : n → ℝ) :
    M * replicateCol (Fin 1) v = replicateCol (Fin 1) (M *ᵥ v) := (replicateCol_mulVec M v).symm

lemma col_mul_one (v : n → ℝ) (c : ℝ) :
    replicateCol (Fin 1) v * (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = replicateCol (Fin 1) (c • v) := by
  rw [Matrix.mul_smul, Matrix.mul_one]; rfl

lemma col_mul_colT (u v : n → ℝ) : replicateCol (Fin 1) u * (replicateCol (Fin 1) v)ᵀ = vecMulVec u v := by
  ext i j; simp [Matrix.mul_apply, vecMulVec_apply]

lemma col_sub (u v : n → ℝ) :
    replicateCol (Fin 1) (u - v) = replicateCol (Fin 1) u - replicateCol (Fin 1) v := by
  ext; simp

lemma col_neg (u : n → ℝ) : replicateCol (Fin 1) (-u) = -replicateCol (Fin 1) u := by
  ext; simp

lemma vmv_mulVec' (u v w : n → ℝ) : vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := vmv_mulVec u v w

/-- The Jacobian at `pt r σ â` in closed form, with `d = ρ (r Y â + σ r (â·x) â) - τ x`. -/
lemma jac_col {lam rho tau r sig : ℝ} {e : n → ℝ} (he : e ⬝ᵥ e = 1) (x : n → ℝ) (Y : Matrix n n ℝ)
    (d : n → ℝ) (hd : d = rho • (r • (Y *ᵥ e) + (sig * r * (e ⬝ᵥ x)) • e) - tau • x) :
    jac lam (rho • 1) (tau • 1) (pt r sig e) (replicateCol (Fin 1) x, Y)
      = (replicateCol (Fin 1) (-((((rho * (sig * r) - tau) * r) • (Yᵀ *ᵥ e)) + (sig * r * (e ⬝ᵥ d)) • e + lam • x)),
         -(r • vecMulVec d e + ((rho * (sig * r) - tau) * r) • vecMulVec e x + lam • Y)) := by
  have hR : resid (rho • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (tau • 1) (pt r sig e).1 (pt r sig e).2 (pt r sig e).1
      = replicateCol (Fin 1) (((rho * (sig * r) - tau) * r) • e) := by
    simp only [resid, pt, mul_col, col_mul_one]
    rw [← col_sub]
    congr 1
    rw [smul_mulVec, vmv_mulVec', dotProduct_smul, he]
    module
  have hdR : (Y * (pt r sig e).1 + (pt r sig e).2 * replicateCol (Fin 1) x) * (rho • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      - replicateCol (Fin 1) x * (tau • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = replicateCol (Fin 1) d := by
    simp only [pt, mul_col, ← replicateCol_add, col_mul_one]
    rw [← col_sub, hd, mulVec_smul, smul_mulVec, vmv_mulVec', smul_smul]
  change dfield _ _ _ _ _ _ _ _ _ = _
  simp only [dfield]
  rw [hR, hdR]
  simp only [pt, mul_col, col_mul_colT]
  ext1
  · simp only [← replicateCol_smul, ← replicateCol_add]
    rw [← col_neg]
    congr 1
    rw [mulVec_smul, transpose_smul, transpose_vecMulVec, smul_mulVec, vmv_mulVec', smul_smul]
  · simp only [vecMulVec_smul, smul_vecMulVec]

lemma jac_rad {lam rho tau r sig : ℝ} {e : n → ℝ} (he : e ⬝ᵥ e = 1) (hs : sig ^ 2 = 1)
    (hroot : rho * r ^ 2 + lam = sig * tau * r) (al be : ℝ) :
    jac lam (rho • 1) (tau • 1) (pt r sig e) (radv e al be)
      = radv e (-(sig * (rho * r ^ 2 - lam)) * be) (-(rho * r ^ 2 + lam) * be + 2 * sig * lam * al) := by
  have hl : lam = sig * tau * r - rho * r ^ 2 := by linarith
  have hk : (rho * (sig * r) - tau) * r = -(sig * lam) := by
    rw [hl]; linear_combination (tau * r) * hs
  rw [radv, jac_col he (al • e) _ ((rho * r * be + (rho * (sig * r) - tau) * al) • e) (by
    rw [smul_mulVec, vmv_mulVec', he, dotProduct_smul, he, smul_eq_mul]; module), radv, hk]
  have h1 : (be • vecMulVec e e)ᵀ *ᵥ e = be • e := by
    rw [transpose_smul, transpose_vecMulVec, smul_mulVec, vmv_mulVec', he, one_smul]
  rw [h1]
  ext1
  · simp only [dotProduct_smul, he, smul_eq_mul]
    congr 1
    have key : -(sig * lam) * be + sig * r * ((rho * r * be + (rho * (sig * r) - tau) * al) * 1) + lam * al
        = sig * (rho * r ^ 2 - lam) * be := by
      linear_combination (al * sig) * hk - (al * lam) * hs
    have := congrArg (fun c : ℝ => -(c • e)) key
    refine Eq.trans ?_ (this.trans ?_)
    · module
    · module
  · simp only [smul_vecMulVec, vecMulVec_smul]
    have key : r * (rho * r * be + (rho * (sig * r) - tau) * al) + -(sig * lam) * al + lam * be
        = (rho * r ^ 2 + lam) * be - 2 * sig * lam * al := by
      linear_combination al * hk
    have := congrArg (fun c : ℝ => -(c • vecMulVec e e)) key
    refine Eq.trans ?_ (this.trans ?_)
    · module
    · module

lemma jac_orth {lam rho tau r sig : ℝ} {e v : n → ℝ} (he : e ⬝ᵥ e = 1) (hv : e ⬝ᵥ v = 0) (hs : sig ^ 2 = 1)
    (hroot : rho * r ^ 2 + lam = sig * tau * r) (c1 c2 : ℝ) :
    jac lam (rho • 1) (tau • 1) (pt r sig e) (orthv sig e v c1 c2)
      = (replicateCol (Fin 1) ((-lam * (1 - c2)) • v),
         sig • ((-(rho * r ^ 2 + lam) * (c1 - 1)) • vecMulVec v e + (-lam * (c2 - 1)) • vecMulVec e v)) := by
  have hl : lam = sig * tau * r - rho * r ^ 2 := by linarith
  have hk : (rho * (sig * r) - tau) * r = -(sig * lam) := by
    rw [hl]; linear_combination (tau * r) * hs
  have hv' : v ⬝ᵥ e = 0 := by rw [dotProduct_comm]; exact hv
  rw [orthv, jac_col he v _ ((rho * r * sig * c1 - tau) • v) (by
    rw [smul_mulVec, add_mulVec, smul_mulVec, smul_mulVec, vmv_mulVec', vmv_mulVec', he, hv', hv]
    module), hk]
  have h1 : (sig • (c1 • vecMulVec v e + c2 • vecMulVec e v))ᵀ *ᵥ e = (sig * c2) • v := by
    rw [transpose_smul, transpose_add, transpose_smul, transpose_smul, transpose_vecMulVec, transpose_vecMulVec,
      smul_mulVec, add_mulVec, smul_mulVec, smul_mulVec, vmv_mulVec', vmv_mulVec', he, hv']
    module
  rw [h1, dotProduct_smul, hv]
  ext1
  · simp only [smul_zero, mul_zero, zero_smul, add_zero]
    congr 1
    have key : -(sig * lam) * (sig * c2) + lam = lam * (1 - c2) := by
      linear_combination (-(lam * c2)) * hs
    have := congrArg (fun c : ℝ => -(c • v)) key
    refine Eq.trans ?_ (this.trans ?_)
    · module
    · module
  · simp only [smul_vecMulVec, vecMulVec_smul]
    have k1 : r * (rho * r * sig * c1 - tau) + lam * sig * c1 = sig * ((rho * r ^ 2 + lam) * (c1 - 1)) := by
      linear_combination sig * hroot + (tau * r) * hs
    have k2 : -(sig * lam) + lam * sig * c2 = sig * (lam * (c2 - 1)) := by ring
    have := congrArg₂ (fun a b : ℝ => -(a • vecMulVec v e + b • vecMulVec e v)) k1 k2
    refine Eq.trans ?_ (this.trans ?_)
    · module
    · module

lemma jac_side {lam rho tau r sig : ℝ} {e u : n → ℝ} (he : e ⬝ᵥ e = 1) (hu : e ⬝ᵥ u = 0) :
    jac lam (rho • 1) (tau • 1) (pt r sig e) (0, vecMulVec u e)
      = (-(rho * r ^ 2 + lam)) • (0, vecMulVec u e) := by
  have h0 : (0 : Matrix n (Fin 1) ℝ) = replicateCol (Fin 1) (0 : n → ℝ) := by ext; simp
  have hu' : u ⬝ᵥ e = 0 := by rw [dotProduct_comm]; exact hu
  rw [h0, jac_col he 0 _ ((rho * r) • u) (by
    rw [vmv_mulVec', he, dotProduct_zero]; module)]
  rw [transpose_vecMulVec, vmv_mulVec', hu', dotProduct_smul, hu]
  ext1
  · ext; simp
  · simp only [smul_vecMulVec, vecMulVec_zero, smul_zero, add_zero, Prod.smul_snd]
    module

lemma jac_rest {lam rho tau r sig : ℝ} {e : n → ℝ} (he : e ⬝ᵥ e = 1) {Z : Matrix n n ℝ} (h1 : Z *ᵥ e = 0)
    (h2 : Zᵀ *ᵥ e = 0) :
    jac lam (rho • 1) (tau • 1) (pt r sig e) (0, Z) = (-lam) • (0, Z) := by
  have h0 : (0 : Matrix n (Fin 1) ℝ) = replicateCol (Fin 1) (0 : n → ℝ) := by ext; simp
  rw [h0, jac_col he 0 _ 0 (by rw [h1, dotProduct_zero]; module)]
  rw [h2, dotProduct_zero]
  ext1
  · ext; simp
  · simp only [zero_vecMulVec, vecMulVec_zero, smul_zero, add_zero, zero_add, Prod.smul_snd]
    module

/-- Every state splits into the eigendirections orthogonal to `â` and a radial part. -/
lemma decomp {sig k : ℝ} {e : n → ℝ} (he : e ⬝ᵥ e = 1) (hs : sig ^ 2 = 1) (v : St n (Fin 1)) :
    ∃ (v0 v1 u : n → ℝ) (Z : Matrix n n ℝ) (al be : ℝ), e ⬝ᵥ v0 = 0 ∧ e ⬝ᵥ v1 = 0 ∧ e ⬝ᵥ u = 0 ∧
      Z *ᵥ e = 0 ∧ Zᵀ *ᵥ e = 0 ∧
      v = orthv sig e v0 1 1 + orthv sig e v1 k (-1) + (0, vecMulVec u e) + (0, Z) + radv e al be := by
  obtain ⟨X, Y⟩ := v
  set x : n → ℝ := fun i => X i 0 with hx
  have hX : X = replicateCol (Fin 1) x := by
    ext i j; rw [Subsingleton.elim j 0]; rfl
  set al := e ⬝ᵥ x with hal
  set be := e ⬝ᵥ (Y *ᵥ e) with hbe
  set xp : n → ℝ := x - al • e with hxp
  set u0 : n → ℝ := Y *ᵥ e - be • e with hu0
  set w : n → ℝ := Yᵀ *ᵥ e - be • e with hw
  have hbe' : e ⬝ᵥ (Yᵀ *ᵥ e) = be := by
    rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  have o1 : e ⬝ᵥ xp = 0 := by rw [hxp, dotProduct_sub, dotProduct_smul, he, ← hal]; simp
  have o2 : e ⬝ᵥ u0 = 0 := by rw [hu0, dotProduct_sub, dotProduct_smul, he, ← hbe]; simp
  have o3 : e ⬝ᵥ w = 0 := by rw [hw, dotProduct_sub, dotProduct_smul, he, hbe']; simp
  set v0 : n → ℝ := (2⁻¹ : ℝ) • (xp + sig • w) with hv0
  set v1 : n → ℝ := (2⁻¹ : ℝ) • (xp - sig • w) with hv1
  set u : n → ℝ := u0 - sig • (v0 + k • v1) with hu
  have p0 : e ⬝ᵥ v0 = 0 := by simp [hv0, dotProduct_add, dotProduct_smul, o1, o3]
  have p1 : e ⬝ᵥ v1 = 0 := by simp [hv1, dotProduct_sub, dotProduct_smul, o1, o3]
  have p2 : e ⬝ᵥ u = 0 := by simp [hu, dotProduct_sub, dotProduct_add, dotProduct_smul, o2, p0, p1]
  set Z : Matrix n n ℝ := Y - vecMulVec u0 e - vecMulVec e w - be • vecMulVec e e with hZ
  have z1 : Z *ᵥ e = 0 := by
    have c : w ⬝ᵥ e = 0 := by rw [dotProduct_comm]; exact o3
    rw [hZ, sub_mulVec, sub_mulVec, sub_mulVec, smul_mulVec, vmv_mulVec', vmv_mulVec', vmv_mulVec', he, c, hu0]
    module
  have z2 : Zᵀ *ᵥ e = 0 := by
    have c : u0 ⬝ᵥ e = 0 := by rw [dotProduct_comm]; exact o2
    rw [hZ, transpose_sub, transpose_sub, transpose_sub, transpose_smul, transpose_vecMulVec,
      transpose_vecMulVec, transpose_vecMulVec, sub_mulVec, sub_mulVec, sub_mulVec, smul_mulVec, vmv_mulVec',
      vmv_mulVec', vmv_mulVec', he, c, hw]
    module
  refine ⟨v0, v1, u, Z, al, be, p0, p1, p2, z1, z2, ?_⟩
  have s2 : sig * sig = 1 := by rw [← sq]; exact hs
  have ex : x = v0 + v1 + al • e := by
    rw [hv0, hv1, hxp]; module
  have ew : sig • v0 - sig • v1 = w := by
    have : sig • v0 - sig • v1 = (sig * sig) • w := by rw [hv0, hv1]; module
    rw [this, s2, one_smul]
  have eu : sig • v0 + (sig * k) • v1 + u = u0 := by rw [hu]; module
  have eY : Y = vecMulVec u0 e + vecMulVec e w + be • vecMulVec e e + Z := by rw [hZ]; abel
  ext1
  · simp only [orthv, radv, Prod.fst_add, add_zero]
    rw [hX, ← replicateCol_add, ← replicateCol_add, ← ex]
  · simp only [orthv, radv, Prod.snd_add]
    conv_lhs => rw [eY, ← eu, ← ew]
    simp only [add_vecMulVec, vecMulVec_add, vecMulVec_sub, smul_vecMulVec, vecMulVec_smul]
    module

/-- The annihilating polynomial of the Jacobian at a point of the sphere, without the factor `X`. -/
noncomputable def sPoly (lam rho r : ℝ) : ℝ[X] :=
  (X + C lam) * (X + C (2 * lam)) * (X + C (rho * r ^ 2 + lam)) * (X - C (lam - rho * r ^ 2))

lemma aeval_eig {V : Type*} [AddCommGroup V] [Module ℝ V] {f : Module.End ℝ V} {x : V} {mu : ℝ}
    (h : f x = mu • x) (p : ℝ[X]) : aeval f p x = p.eval mu • x := by
  by_cases hx : x = 0
  · simp [hx]
  · exact Module.End.aeval_apply_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 h, hx⟩

variable {lam rho tau r sig : ℝ} {e : n → ℝ}

/-- `s(J) v = s(0) v₀`, where `v₀` is a tangent vector of the sphere. -/
lemma sPoly_apply (he : e ⬝ᵥ e = 1) (hs : sig ^ 2 = 1) (hroot : rho * r ^ 2 + lam = sig * tau * r)
    (hne : rho * r ^ 2 ≠ lam) (v : St n (Fin 1)) :
    ∃ v0 v1 : n → ℝ, e ⬝ᵥ v0 = 0 ∧ e ⬝ᵥ v1 = 0 ∧
      aeval (jac lam (rho • 1) (tau • 1) (pt r sig e)) (sPoly lam rho r) v
        = (sPoly lam rho r).eval 0 • orthv sig e v0 1 1 ∧
      (∀ w : n → ℝ, e ⬝ᵥ w = 0 → v = orthv sig e w 1 1 → v0 = w) := by
  set J := jac lam (rho • 1) (tau • 1) (pt r sig e) with hJ
  have hd : rho * r ^ 2 - lam ≠ 0 := sub_ne_zero.2 hne
  obtain ⟨v0, v1, u, Z, al, be, p0, p1, p2, z1, z2, hv⟩ :=
    decomp (k := (rho * r ^ 2 + lam) / (rho * r ^ 2 - lam)) he hs v
  refine ⟨v0, v1, p0, p1, ?_, ?_⟩
  · have e0 : J (orthv sig e v0 1 1) = (0:ℝ) • orthv sig e v0 1 1 := by
      rw [hJ, jac_orth he p0 hs hroot]; simp
    have e1 : J (orthv sig e v1 ((rho * r ^ 2 + lam) / (rho * r ^ 2 - lam)) (-1))
        = (-(2 * lam)) • orthv sig e v1 ((rho * r ^ 2 + lam) / (rho * r ^ 2 - lam)) (-1) := by
      rw [hJ, jac_orth he p1 hs hroot]
      have c : -(rho * r ^ 2 + lam) * ((rho * r ^ 2 + lam) / (rho * r ^ 2 - lam) - 1)
          = (-(2 * lam)) * ((rho * r ^ 2 + lam) / (rho * r ^ 2 - lam)) := by
        field_simp; ring
      ext1
      · simp only [orthv, Prod.smul_fst, ← replicateCol_smul]; congr 1; module
      · simp only [orthv, Prod.smul_snd, c]; module
    have e2 : J (0, vecMulVec u e) = (-(rho * r ^ 2 + lam)) • (0, vecMulVec u e) := jac_side he p2
    have e3 : J (0, Z) = (-lam) • (0, Z) := jac_rest he z1 z2
    have erad : aeval J ((X + C (2 * lam)) * (X - C (lam - rho * r ^ 2))) (radv e al be) = 0 := by
      have s2 : sig * sig = 1 := by rw [← sq]; exact hs
      simp only [map_mul, map_add, map_sub, aeval_X, aeval_C, Module.End.mul_apply, LinearMap.add_apply,
        LinearMap.sub_apply, Module.algebraMap_end_apply, map_smul]
      simp only [hJ, jac_rad he hs hroot]
      ext1
      · simp only [radv, Prod.fst_add, Prod.fst_sub, Prod.smul_fst, Prod.fst_zero, ← replicateCol_smul,
          ← replicateCol_add, ← col_sub]
        rw [← replicateCol_zero]
        congr 1
        match_scalars
        linear_combination (-(2 * lam * al * (rho * r ^ 2 - lam))) * s2
      · simp only [radv, Prod.snd_add, Prod.snd_sub, Prod.smul_snd, Prod.snd_zero]
        match_scalars
        linear_combination (-(2 * lam * be * (rho * r ^ 2 - lam))) * s2
    have h1 : aeval J (sPoly lam rho r) (orthv sig e v1 ((rho * r ^ 2 + lam) / (rho * r ^ 2 - lam)) (-1)) = 0 := by
      rw [aeval_eig e1, show (sPoly lam rho r).eval (-(2 * lam)) = 0 by simp [sPoly], zero_smul]
    have h2 : aeval J (sPoly lam rho r) (0, vecMulVec u e) = 0 := by
      rw [aeval_eig e2, show (sPoly lam rho r).eval (-(rho * r ^ 2 + lam)) = 0 by simp [sPoly], zero_smul]
    have h3 : aeval J (sPoly lam rho r) (0, Z) = 0 := by
      rw [aeval_eig e3, show (sPoly lam rho r).eval (-lam) = 0 by simp [sPoly], zero_smul]
    have h4 : aeval J (sPoly lam rho r) (radv e al be) = 0 := by
      have : sPoly lam rho r = ((X + C lam) * (X + C (rho * r ^ 2 + lam)))
          * ((X + C (2 * lam)) * (X - C (lam - rho * r ^ 2))) := by unfold sPoly; ring
      rw [this, map_mul, Module.End.mul_apply, erad, map_zero]
    conv_lhs => rw [hv]
    rw [map_add, map_add, map_add, map_add, aeval_eig e0, h1, h2, h3, h4]
    simp
  · -- the tangent component of a tangent vector is itself
    intro w hw hvw
    have key : ∀ y : n → ℝ, e ⬝ᵥ y = 0 → (orthv sig e y 1 1).1 = replicateCol (Fin 1) y := fun _ _ => rfl
    have p0' : v0 ⬝ᵥ e = 0 := by rw [dotProduct_comm]; exact p0
    have p1' : v1 ⬝ᵥ e = 0 := by rw [dotProduct_comm]; exact p1
    have pu : u ⬝ᵥ e = 0 := by rw [dotProduct_comm]; exact p2
    have pw : w ⬝ᵥ e = 0 := by rw [dotProduct_comm]; exact hw
    have s2 : sig * sig = 1 := by rw [← sq]; exact hs
    have h1 := congrArg (fun q : St n (Fin 1) => fun i => q.1 i 0) (hv.symm.trans hvw)
    have h2 := congrArg (fun q : St n (Fin 1) => q.2ᵀ *ᵥ e) (hv.symm.trans hvw)
    have hx : v0 + v1 + al • e = w := by
      funext i
      have := congrFun h1 i
      simpa [orthv, radv] using this
    have hy : sig • v0 - sig • v1 + be • e = sig • w := by
      simp only [orthv, radv, Prod.snd_add, transpose_add, transpose_smul, transpose_vecMulVec, add_mulVec,
        smul_mulVec, vmv_mulVec', he, p0', p1', pu, pw, z2] at h2
      refine Eq.trans ?_ (h2.trans ?_)
      · module
      · module
    have hal : al = 0 := by
      have := congrArg (fun y => e ⬝ᵥ y) hx
      simpa [dotProduct_add, dotProduct_smul, p0, p1, hw, he] using this
    have hbe : be = 0 := by
      have := congrArg (fun y => e ⬝ᵥ y) hy
      simpa [dotProduct_add, dotProduct_sub, dotProduct_smul, p0, p1, hw, he] using this
    rw [hal, zero_smul, add_zero] at hx
    rw [hbe, zero_smul, add_zero] at hy
    have hy' : v0 - v1 = w := by
      have := congrArg (fun y => sig • y) hy
      simpa [smul_sub, smul_smul, s2] using this
    have : (2:ℝ) • v0 = (2:ℝ) • w := by
      have h3 : (v0 + v1) + (v0 - v1) = w + w := by rw [hx, hy']
      rw [two_smul, two_smul, ← h3]; abel
    exact smul_right_injective (n → ℝ) (two_ne_zero) this

/-- **Spectrum.** At a point of the sphere the Jacobian is annihilated by
`X (X + λ) (X + 2λ) (X + ρr² + λ) (X - (λ - ρr²))`, where `λ - ρr² = r (στ - 2ρr)`. -/
theorem jac_annihilator (he : e ⬝ᵥ e = 1) (hs : sig ^ 2 = 1) (hroot : rho * r ^ 2 + lam = sig * tau * r)
    (hne : rho * r ^ 2 ≠ lam) :
    aeval (jac lam (rho • 1) (tau • 1) (pt r sig e)) (X * sPoly lam rho r) = 0 := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨v0, v1, p0, p1, h, _⟩ := sPoly_apply he hs hroot hne v
  rw [map_mul, Module.End.mul_apply, h, map_smul, aeval_X, jac_orth he p0 hs hroot]
  simp

lemma sPoly_eval_zero (hlam : 0 < lam) (hrho : 0 ≤ rho) (hne : rho * r ^ 2 ≠ lam) :
    (sPoly lam rho r).eval 0 ≠ 0 := by
  have h1 : 0 < rho * r ^ 2 + lam := by have := mul_nonneg hrho (sq_nonneg r); linarith
  have h2 : -(lam - rho * r ^ 2) ≠ 0 := by rw [neg_sub]; exact sub_ne_zero.2 hne
  simp only [sPoly, eval_mul, eval_add, eval_sub, eval_X, eval_C, zero_add, zero_sub]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hlam.ne' (by positivity)) h1.ne') h2

/-- **Kernel.** The kernel of the Jacobian is the tangent space of the sphere. -/
theorem jac_ker (he : e ⬝ᵥ e = 1) (hs : sig ^ 2 = 1) (hroot : rho * r ^ 2 + lam = sig * tau * r)
    (hne : rho * r ^ 2 ≠ lam) (hlam : 0 < lam) (hrho : 0 ≤ rho) (v : St n (Fin 1)) :
    jac lam (rho • 1) (tau • 1) (pt r sig e) v = 0 ↔ ∃ w : n → ℝ, e ⬝ᵥ w = 0 ∧ v = orthv sig e w 1 1 := by
  constructor
  · intro hv
    obtain ⟨v0, v1, p0, p1, h, _⟩ := sPoly_apply he hs hroot hne v
    refine ⟨v0, p0, ?_⟩
    have h' := aeval_eig (mu := 0) (x := v) (f := jac lam (rho • 1) (tau • 1) (pt r sig e))
      (by rw [hv, zero_smul]) (sPoly lam rho r)
    exact smul_right_injective _ (sPoly_eval_zero hlam hrho hne) (h'.symm.trans h)
  · rintro ⟨w, hw, rfl⟩
    rw [jac_orth he hw hs hroot]; simp

/-- There is no generalized kernel: `J² v = 0` implies `J v = 0`. -/
theorem jac_sq_ker (he : e ⬝ᵥ e = 1) (hs : sig ^ 2 = 1) (hroot : rho * r ^ 2 + lam = sig * tau * r)
    (hne : rho * r ^ 2 ≠ lam) (hlam : 0 < lam) (hrho : 0 ≤ rho) (v : St n (Fin 1))
    (h2 : jac lam (rho • 1) (tau • 1) (pt r sig e) (jac lam (rho • 1) (tau • 1) (pt r sig e) v) = 0) :
    jac lam (rho • 1) (tau • 1) (pt r sig e) v = 0 := by
  set J := jac lam (rho • 1) (tau • 1) (pt r sig e) with hJ
  have ann : aeval J (X * sPoly lam rho r) v = 0 := by rw [jac_annihilator he hs hroot hne]; rfl
  rw [mul_comm, map_mul, Module.End.mul_apply, aeval_X] at ann
  have h' := aeval_eig (mu := 0) (x := J v) (f := J) (by rw [h2, zero_smul]) (sPoly lam rho r)
  exact (smul_eq_zero.1 (h'.symm.trans ann)).resolve_left (sPoly_eval_zero hlam hrho hne)

/-- The kernel has dimension `n - 1`. -/
theorem finrank_ker_jac (he : e ⬝ᵥ e = 1) (hs : sig ^ 2 = 1) (hroot : rho * r ^ 2 + lam = sig * tau * r)
    (hne : rho * r ^ 2 ≠ lam) (hlam : 0 < lam) (hrho : 0 ≤ rho) :
    Module.finrank ℝ (LinearMap.ker (jac lam (rho • 1) (tau • 1) (pt r sig e))) = Fintype.card n - 1 := by
  set f : (n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w => e ⬝ᵥ w, map_add' := fun a b => dotProduct_add _ _ _,
      map_smul' := fun c a => dotProduct_smul _ _ _ } with hf
  set T : (n → ℝ) →ₗ[ℝ] St n (Fin 1) :=
    { toFun := fun w => orthv sig e w 1 1
      map_add' := fun a b => by
        ext1
        · simp [orthv, replicateCol_add]
        · simp only [orthv, add_vecMulVec, vecMulVec_add, Prod.snd_add]; module
      map_smul' := fun c a => by
        ext1
        · simp [orthv, replicateCol_smul]
        · simp only [orthv, smul_vecMulVec, vecMulVec_smul, Prod.smul_snd, RingHom.id_apply]; module } with hT
  have hker : LinearMap.ker (jac lam (rho • 1) (tau • 1) (pt r sig e)) = (LinearMap.ker f).map T := by
    ext v
    rw [LinearMap.mem_ker, jac_ker he hs hroot hne hlam hrho, Submodule.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
  have hinj : Function.Injective T := fun a b h => by
    funext i
    exact congrFun (congrFun (congrArg Prod.fst h) i) 0
  have hf0 : f ≠ 0 := fun h => by
    have := LinearMap.congr_fun h e
    simp [hf, he] at this
  have h1 := Module.Dual.finrank_ker_add_one_of_ne_zero (f := f) hf0
  rw [Module.finrank_fintype_fun_eq_card] at h1
  rw [hker, ← (Submodule.equivMapOfInjective T hinj _).finrank_eq]
  omega

/-- The radial direction `(â, σ â âᵀ)` is an eigenvector for `λ - ρr²`. -/
theorem jac_eig_radial (he : e ⬝ᵥ e = 1) (hs : sig ^ 2 = 1) (hroot : rho * r ^ 2 + lam = sig * tau * r) :
    jac lam (rho • 1) (tau • 1) (pt r sig e) (radv e 1 sig) = (lam - rho * r ^ 2) • radv e 1 sig ∧
      radv e 1 sig ≠ 0 := by
  have s2 : sig * sig = 1 := by rw [← sq]; exact hs
  constructor
  · rw [jac_rad he hs hroot]
    ext1
    · simp only [radv, Prod.smul_fst, ← replicateCol_smul]
      congr 1
      match_scalars
      linear_combination (-(rho * r ^ 2 - lam)) * s2
    · simp only [radv, Prod.smul_snd]
      match_scalars
      ring
  · intro h
    have h1 : e = 0 := by
      funext i
      have := congrFun (congrFun (congrArg Prod.fst h) i) 0
      simpa [radv] using this
    rw [h1] at he; simp at he

/-- The Jacobian as a complex matrix in coordinates. -/
noncomputable def cjac [DecidableEq n] (lam : ℝ) (Sig Syx : Matrix (Fin 1) (Fin 1) ℝ) (p : St n (Fin 1)) :
    Matrix ((n × Fin 1) ⊕ (n × n)) ((n × Fin 1) ⊕ (n × n)) ℂ :=
  (LinearMap.toMatrix' ((pack (n := n) (m := Fin 1)).conj (jac lam Sig Syx p))).map (algebraMap ℝ ℂ)

/-- **All complex eigenvalues** at a point of the sphere lie in
`{0, -λ, -2λ, -(ρr² + λ), λ - ρr²}`. -/
theorem jac_spectrum [DecidableEq n] (he : e ⬝ᵥ e = 1) (hs : sig ^ 2 = 1)
    (hroot : rho * r ^ 2 + lam = sig * tau * r) (hne : rho * r ^ 2 ≠ lam) (mu : ℂ)
    (hmu : mu ∈ spectrum ℂ (cjac lam (rho • 1) (tau • 1) (pt r sig e))) :
    mu = 0 ∨ mu = -(lam : ℂ) ∨ mu = -(2 * lam : ℂ) ∨ mu = -((rho * r ^ 2 + lam : ℝ) : ℂ) ∨
      mu = ((lam - rho * r ^ 2 : ℝ) : ℂ) := by
  set Φ : Module.End ℝ (St n (Fin 1)) →ₐ[ℝ] Matrix ((n × Fin 1) ⊕ (n × n)) ((n × Fin 1) ⊕ (n × n)) ℂ :=
    ((Algebra.ofId ℝ ℂ).mapMatrix.comp
      (LinearMap.toMatrixAlgEquiv' (R := ℝ) (n := (n × Fin 1) ⊕ (n × n))).toAlgHom).comp
      ((pack (n := n) (m := Fin 1)).conjAlgEquiv ℝ).toAlgHom with hΦ
  have hM : cjac lam (rho • 1) (tau • 1) (pt r sig e) = Φ (jac lam (rho • 1) (tau • 1) (pt r sig e)) := rfl
  have h0 : aeval (cjac lam (rho • 1) (tau • 1) (pt r sig e))
      ((X * sPoly lam rho r).map (algebraMap ℝ ℂ)) = 0 := by
    rw [aeval_map_algebraMap, hM, aeval_algHom_apply, jac_annihilator he hs hroot hne, map_zero]
  have h1 := spectrum.subset_polynomial_aeval (cjac lam (rho • 1) (tau • 1) (pt r sig e))
    ((X * sPoly lam rho r).map (algebraMap ℝ ℂ)) ⟨mu, hmu, rfl⟩
  rw [h0] at h1
  have hne' : Nonempty ((n × Fin 1) ⊕ (n × n)) := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    exact hmu (isUnit_of_subsingleton _)
  rw [spectrum.zero_eq] at h1
  simp only [Set.mem_singleton_iff, sPoly, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, map_X,
    map_C, eval_mul, eval_add, eval_sub, eval_X, eval_C, mul_eq_zero, Complex.coe_algebraMap] at h1
  rcases h1 with h | (((h | h) | h) | h)
  · exact Or.inl h
  · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h))
  · refine Or.inr (Or.inr (Or.inl ?_))
    have := eq_neg_of_add_eq_zero_left h
    simpa using this
  · exact Or.inr (Or.inr (Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (sub_eq_zero.1 h))))

end Sphere

/-! ## The two spheres -/

/-- The radii `r = (|τ| + ε √Δ) / (2 ρ)`, `ε = ±1`, with `σ = τ / |τ|`. -/
lemma sphere_data {lam rho tau eps : ℝ} (hlam : 0 < lam) (hrho : 0 < rho) (htau : tau ≠ 0)
    (hD : 0 < tau ^ 2 - 4 * rho * lam) (heps : eps ^ 2 = 1) :
    let r := (|tau| + eps * Real.sqrt (tau ^ 2 - 4 * rho * lam)) / (2 * rho)
    0 < r ∧ (tau / |tau|) ^ 2 = 1 ∧ rho * r ^ 2 + lam = tau / |tau| * tau * r ∧ rho * r ^ 2 ≠ lam ∧
      lam - rho * r ^ 2 = -eps * r * Real.sqrt (tau ^ 2 - 4 * rho * lam) := by
  intro r
  set d := Real.sqrt (tau ^ 2 - 4 * rho * lam) with hd
  have hd0 : 0 < d := Real.sqrt_pos.2 hD
  have hd2 : d ^ 2 = tau ^ 2 - 4 * rho * lam := Real.sq_sqrt hD.le
  have ha : 0 < |tau| := abs_pos.2 htau
  have hdlt : d < |tau| := by
    rw [hd, Real.sqrt_lt' ha, sq_abs]
    nlinarith
  have hr : 0 < r := by
    refine div_pos ?_ (by positivity)
    have : eps = 1 ∨ eps = -1 := sq_eq_one_iff.1 heps
    rcases this with h | h <;> rw [h] <;> linarith
  have hs : (tau / |tau|) ^ 2 = 1 := by
    rw [div_pow, sq_abs, div_self (pow_ne_zero 2 htau)]
  have hst : tau / |tau| * tau = |tau| := by
    rw [div_mul_eq_mul_div, div_eq_iff ha.ne', ← sq, ← sq, sq_abs]
  have h2 : 2 * rho * r = |tau| + eps * d := by
    simp only [r, ← hd]; rw [mul_div_cancel₀ _ (by positivity)]
  have hroot : rho * r ^ 2 + lam = |tau| * r := by
    have h3 : (2 * rho * r - |tau|) ^ 2 = d ^ 2 := by
      rw [h2]; linear_combination d ^ 2 * heps
    rw [hd2, ← sq_abs tau] at h3
    have h4 : 4 * rho * (rho * r ^ 2 + lam - |tau| * r) = 0 := by linear_combination h3
    have := (mul_eq_zero.1 h4).resolve_left (by positivity)
    linarith
  have hdiff : lam - rho * r ^ 2 = -eps * r * d := by
    linear_combination hroot - r * h2
  refine ⟨hr, hs, by rw [hst]; exact hroot, fun h => ?_, hdiff⟩
  rw [h, sub_self] at hdiff
  have : eps ≠ 0 := fun h0 => by rw [h0] at heps; norm_num at heps
  exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 this) hr.ne') hd0.ne') hdiff.symm

/-- **`S₁` is of saddle type.** At every point of `S₁` the Jacobian has the eigenvalue `r₁ √Δ > 0`. -/
theorem jac_positive_S1 {n : Type*} [Fintype n] {lam rho tau : ℝ} (hlam : 0 < lam) (hrho : 0 < rho)
    (htau : tau ≠ 0) (hD : 0 < tau ^ 2 - 4 * rho * lam) {e : n → ℝ} (he : e ⬝ᵥ e = 1) :
    let r1 := (|tau| - Real.sqrt (tau ^ 2 - 4 * rho * lam)) / (2 * rho)
    0 < r1 * Real.sqrt (tau ^ 2 - 4 * rho * lam) ∧
      Module.End.HasEigenvalue (jac lam (rho • 1) (tau • 1) (pt r1 (tau / |tau|) e))
        (r1 * Real.sqrt (tau ^ 2 - 4 * rho * lam)) := by
  intro r1
  obtain ⟨hr, hs, hroot, _, hdiff⟩ := sphere_data (eps := -1) hlam hrho htau hD (by norm_num)
  have e1 : (|tau| + -1 * Real.sqrt (tau ^ 2 - 4 * rho * lam)) / (2 * rho) = r1 := by
    simp only [r1]; ring
  rw [e1] at hr hroot hdiff
  rw [neg_neg, one_mul] at hdiff
  obtain ⟨h1, h2⟩ := jac_eig_radial he hs hroot
  rw [hdiff] at h1
  exact ⟨mul_pos hr (Real.sqrt_pos.2 hD),
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 h1, h2⟩⟩

/-- **`S₂` is normally attracting.** At every point of `S₂`: every complex eigenvalue of the Jacobian is `0` or a
negative real number, the kernel is the tangent space of the sphere, it has dimension `n - 1`, and there is no
generalized kernel. -/
theorem jac_negative_S2 {n : Type*} [Fintype n] [DecidableEq n] {lam rho tau : ℝ} (hlam : 0 < lam)
    (hrho : 0 < rho) (htau : tau ≠ 0) (hD : 0 < tau ^ 2 - 4 * rho * lam) {e : n → ℝ} (he : e ⬝ᵥ e = 1) :
    let r2 := (|tau| + Real.sqrt (tau ^ 2 - 4 * rho * lam)) / (2 * rho)
    let J := jac lam (rho • 1) (tau • 1) (pt r2 (tau / |tau|) e)
    (∀ mu ∈ spectrum ℂ (cjac lam (rho • 1) (tau • 1) (pt r2 (tau / |tau|) e)),
        mu = 0 ∨ mu.im = 0 ∧ mu.re < 0) ∧
      (∀ v, J v = 0 ↔ ∃ w : n → ℝ, e ⬝ᵥ w = 0 ∧ v = orthv (tau / |tau|) e w 1 1) ∧
      Module.finrank ℝ (LinearMap.ker J) = Fintype.card n - 1 ∧ (∀ v, J (J v) = 0 → J v = 0) := by
  intro r2 J
  obtain ⟨hr, hs, hroot, hne, hdiff⟩ := sphere_data (eps := 1) hlam hrho htau hD (by norm_num)
  rw [one_mul] at hr hroot hne hdiff
  refine ⟨fun mu hmu => ?_, jac_ker he hs hroot hne hlam hrho.le, finrank_ker_jac he hs hroot hne hlam hrho.le,
    jac_sq_ker he hs hroot hne hlam hrho.le⟩
  have neg : ∀ x : ℝ, x < 0 → ((x : ℂ)).im = 0 ∧ ((x : ℂ)).re < 0 := fun x hx => ⟨by simp, by simpa using hx⟩
  have hpos : 0 < rho * r2 ^ 2 + lam := by have := mul_nonneg hrho.le (sq_nonneg r2); linarith
  have hmu5 : lam - rho * r2 ^ 2 < 0 := by
    have := mul_pos hr (Real.sqrt_pos.2 hD)
    change lam - rho * r2 ^ 2 = -1 * r2 * _ at hdiff
    rw [hdiff]; linarith
  rcases jac_spectrum he hs hroot hne mu hmu with h | h | h | h | h
  · exact Or.inl h
  · refine Or.inr ?_
    rw [h, ← Complex.ofReal_neg]; exact neg _ (by linarith)
  · refine Or.inr ?_
    rw [h, show -(2 * (lam:ℂ)) = ((-(2 * lam) : ℝ) : ℂ) by push_cast; ring]; exact neg _ (by linarith)
  · refine Or.inr ?_
    rw [h, ← Complex.ofReal_neg]; exact neg _ (by linarith)
  · refine Or.inr ?_
    rw [h]; exact neg _ hmu5

/-! ## Isotropic data, any `m` -/

section Iso

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- At every equilibrium of the isotropic flow the gap vanishes and the predictor is symmetric. -/
lemma equil_symm {lam rho tau : ℝ} (hlam : 0 < lam) (hrho : 0 ≤ rho) {p : St n m}
    (h : sgField lam (rho • 1) (tau • 1) p = 0) : gap p.1 p.2 = 0 ∧ (p.2)ᵀ = p.2 := by
  obtain ⟨A, B⟩ := p
  have hA : fieldA lam (rho • 1) (tau • 1) A B A = 0 := congrArg Prod.fst h
  have hB : fieldB lam (rho • 1) (tau • 1) A B A = 0 := congrArg Prod.snd h
  have sol : IsSol lam (rho • (1 : Matrix m m ℝ)) (tau • 1) (fun _ => A) (fun _ => B) (fun _ => A) := fun t =>
    ⟨by rw [hA]; exact hasMatDeriv_const _ t, by rw [hB]; exact hasMatDeriv_const _ t⟩
  have he : Real.exp (-2 * lam * 1) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hg : gap A B = 0 := by
    have h1 := gap_law sol 1
    have h2 : (1 - Real.exp (-2 * lam * 1)) • gap A B = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]; exact h1
    exact (smul_eq_zero.1 h2).resolve_left (by linarith)
  refine ⟨hg, ?_⟩
  have hS : (tau • (1 : Matrix m m ℝ))ᵀ = tau • 1 := by simp
  have h1 := sym_decay hS hrho sol hg zero_le_one
  have h0 := frob_nonneg (B - Bᵀ)
  have h2 : trace ((B - Bᵀ)ᵀ * (B - Bᵀ)) = 0 := by nlinarith
  rw [trace_frob] at h2
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => mul_self_nonneg _).1 h2
  ext i j
  have := mul_self_eq_zero.1 (h3 (i, j) (Finset.mem_univ _))
  rw [Matrix.sub_apply, sub_eq_zero] at this
  exact this.symm

/-- **A positive eigenvalue for isotropic data.** At an equilibrium whose predictor has an eigenvalue `b` with
`b (τ - 2 ρ b) > 0` (the smaller root `r₁` of `ρ r² - τ r + λ` for `τ > 0`, and `-r₁` for `τ < 0`), the number
`b (τ - 2 ρ b)` is an eigenvalue of the Jacobian. The eigenvector is `(v qᵀ, v vᵀ)` with `q = Aᵀ v / b`, and `b` is
a root of `ρ b² - τ b + λ`. -/
theorem jac_positive_iso {lam rho tau b : ℝ} (hlam : 0 < lam) (hrho : 0 ≤ rho) {p : St n m}
    (h : sgField lam (rho • 1) (tau • 1) p = 0) {v : n → ℝ} (hv : v ≠ 0) (hb : p.2 *ᵥ v = b • v)
    (hpos : 0 < b * (tau - 2 * rho * b)) :
    rho * b ^ 2 - tau * b + lam = 0 ∧
      ∃ w : St n m, w ≠ 0 ∧ jac lam (rho • 1) (tau • 1) p w = (b * (tau - 2 * rho * b)) • w := by
  obtain ⟨hg, hsym⟩ := equil_symm hlam hrho h
  obtain ⟨A, B⟩ := p
  have hA : fieldA lam (rho • 1) (tau • 1) A B A = 0 := congrArg Prod.fst h
  change B *ᵥ v = b • v at hb
  change Bᵀ = B at hsym
  have hb0 : b ≠ 0 := fun h0 => by rw [h0, zero_mul] at hpos; exact lt_irrefl _ hpos
  have hvB : v ᵥ* B = b • v := by rw [← mulVec_transpose, hsym, hb]
  have hBB : A * Aᵀ = B * B := by
    have : Bᵀ * B = A * Aᵀ := sub_eq_zero.1 hg
    rw [← this, hsym]
  set q : m → ℝ := b⁻¹ • (v ᵥ* A) with hq
  have hvA : v ᵥ* A = b • q := by rw [hq, smul_smul, mul_inv_cancel₀ hb0, one_smul]
  have hAq : A *ᵥ q = b • v := by
    rw [hq, mulVec_smul, ← mulVec_transpose, mulVec_mulVec, hBB, ← mulVec_mulVec, hb, mulVec_smul, hb,
      smul_smul, smul_smul]
    congr 1
    field_simp
  have hR : resid (rho • (1 : Matrix m m ℝ)) (tau • 1) A B A = rho • (B * A) - tau • A := by simp [resid]
  have hvR : v ᵥ* (rho • (B * A) - tau • A) = (rho * b - tau) • (v ᵥ* A) := by
    rw [vecMul_sub, vecMul_smul, vecMul_smul, ← vecMul_vecMul, hvB, smul_vecMul]
    module
  have hroot : rho * b ^ 2 - tau * b + lam = 0 := by
    have h1 := congrArg (fun M => v ᵥ* M) hA
    simp only [fieldA, hR, hsym, vecMul_neg, vecMul_add, vecMul_smul, vecMul_zero, neg_eq_zero] at h1
    rw [← vecMul_vecMul, hvB, smul_vecMul, hvR] at h1
    have h2 : (rho * b ^ 2 - tau * b + lam) • (v ᵥ* A) = 0 := by rw [← h1]; module
    refine (smul_eq_zero.1 h2).resolve_right fun h3 => ?_
    have h4 : q = 0 := by rw [hq, h3, smul_zero]
    rw [h4, mulVec_zero] at hAq
    exact hv ((smul_eq_zero.1 hAq.symm).resolve_left hb0)
  refine ⟨hroot, (vecMulVec v q, vecMulVec v v), ?_, ?_⟩
  · intro h0
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    have := congrFun (congrFun (congrArg Prod.snd h0) i) i
    simp only [vecMulVec_apply, Prod.snd_zero, Matrix.zero_apply] at this
    exact hi (mul_self_eq_zero.1 this)
  have hdR : (vecMulVec v v * A + B * vecMulVec v q) * (rho • (1 : Matrix m m ℝ))
      - vecMulVec v q * (tau • (1 : Matrix m m ℝ)) = (2 * rho * b - tau) • vecMulVec v q := by
    rw [vecMulVec_mul, mul_vecMulVec, hb, hvA, vecMulVec_smul, smul_vecMulVec, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.mul_one, Matrix.mul_one]
    module
  change dfield lam (rho • 1) (tau • 1) A B A (vecMulVec v q) (vecMulVec v v) (vecMulVec v q) = _
  simp only [dfield]
  rw [hdR, hR]
  have h1 : (vecMulVec v v)ᵀ * (rho • (B * A) - tau • A) = ((rho * b - tau) * b) • vecMulVec v q := by
    rw [transpose_vecMulVec, vecMulVec_mul, hvR, hvA, smul_smul, vecMulVec_smul]
  have h2 : Bᵀ * ((2 * rho * b - tau) • vecMulVec v q) = ((2 * rho * b - tau) * b) • vecMulVec v q := by
    rw [hsym, Matrix.mul_smul, mul_vecMulVec, hb, smul_vecMulVec, smul_smul]
  have h3 : ((2 * rho * b - tau) • vecMulVec v q) * Aᵀ = ((2 * rho * b - tau) * b) • vecMulVec v v := by
    rw [Matrix.smul_mul, vecMulVec_mul, vecMul_transpose, hAq, vecMulVec_smul, smul_smul]
  have h4 : (rho • (B * A) - tau • A) * (vecMulVec v q)ᵀ = ((rho * b - tau) * b) • vecMulVec v v := by
    rw [transpose_vecMulVec, mul_vecMulVec, sub_mulVec, smul_mulVec, smul_mulVec, ← mulVec_mulVec, hAq,
      mulVec_smul, hb]
    have : rho • b • b • v - tau • b • v = ((rho * b - tau) * b) • v := by module
    rw [this, smul_vecMulVec]
  have hl : lam = tau * b - rho * b ^ 2 := by linarith
  rw [h1, h2, h3, h4]
  ext1
  · simp only [Prod.smul_fst]
    match_scalars
    rw [hl]; ring
  · simp only [Prod.smul_snd]
    match_scalars
    rw [hl]; ring

end Iso

/-! ## Null sets of starts -/

section Null

universe u v

variable {n : Type u} {m : Type v} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- The starts (in coordinates) of forward solutions of the flow that converge to a state satisfying `P`. -/
def convStarts (lam : ℝ) (Sig Syx : Matrix m m ℝ) (P : St n m → Prop) : Set ((n × m) ⊕ (n × n) → ℝ) :=
  pack '' {p : St n m | ∃ (A : ℝ → Matrix n m ℝ) (B : ℝ → Matrix n n ℝ), A 0 = p.1 ∧ B 0 = p.2 ∧
    IsSolFwd lam Sig Syx A B ∧ ∃ q, Tendsto (fun t => (A t, B t)) atTop (𝓝 q) ∧ P q}

lemma continuous_pack : Continuous (pack : St n m → ((n × m) ⊕ (n × n) → ℝ)) := by
  refine continuous_pi fun i => ?_
  rcases i with ⟨i, j⟩ | ⟨i, j⟩
  · exact (continuous_apply_apply i j).comp continuous_fst
  · exact (continuous_apply_apply i j).comp continuous_snd

/-- Null set for every property of the limit that forces a positive eigenvalue at equilibria. -/
lemma null_of_posEig (hCS : CenterStableNull.{max u v}) {lam rho tau : ℝ} (hrho : 0 < rho) (hlam : 0 ≤ lam)
    (P : St n m → Prop)
    (hP : ∀ q, sgField lam (rho • 1) (tau • 1) q = 0 → P q →
      PosEig ((pack (n := n) (m := m)).conj (jac lam (rho • 1) (tau • 1) q))) :
    volume (convStarts (n := n) lam (rho • 1) (tau • 1) P) = 0 := by
  have hF := contDiff_vecField (n := n) lam (rho • (1 : Matrix m m ℝ)) (tau • 1)
  refine measure_mono_null ?_ (hCS ((n × m) ⊕ (n × n)) (vecField lam (rho • 1) (tau • 1)) hF
    (exists_isFwd hF (by positivity) (growth (n := n) (m := m) (tau := tau) hrho hlam)))
  rintro x ⟨p, ⟨A, B, hA0, hB0, hsol, q, hq, hPq⟩, rfl⟩
  have hfwd := isFwd_of_sol hsol
  have ht : Tendsto (fun t => pack (A t, B t)) atTop (𝓝 (pack q)) := (continuous_pack.tendsto q).comp hq
  have h0 := field_zero_of_tendsto hF.continuous hfwd ht
  have hq0 : sgField lam (rho • 1) (tau • 1) q = 0 := by
    rw [vecField, LinearEquiv.symm_apply_apply] at h0
    exact (LinearEquiv.map_eq_zero_iff _).1 h0
  refine ⟨_, ?_, hfwd, _, ht, h0, ?_⟩
  · simp only [hA0, hB0]
  · rw [fderiv_vecField]
    exact hP q hq0 hPq

/-- **Null set.** The starts of the isotropic flow that converge to an equilibrium at which the Jacobian has an
eigenvalue with positive real part form a Lebesgue null set. -/
theorem null_unstable (hCS : CenterStableNull.{max u v}) {lam rho tau : ℝ} (hrho : 0 < rho) (hlam : 0 ≤ lam) :
    volume (convStarts (n := n) (m := m) lam (rho • 1) (tau • 1)
      (fun q => PosEig ((pack (n := n) (m := m)).conj (jac lam (rho • 1) (tau • 1) q)))) = 0 :=
  null_of_posEig hCS hrho hlam _ fun _ _ h => h

/-- **Theorem 7, null set.** For isotropic data, limits whose predictor has an eigenvalue `b` with
`b (τ - 2 ρ b) > 0` arise only from a null set of starts. -/
theorem null_iso (hCS : CenterStableNull.{max u v}) {lam rho tau : ℝ} (hrho : 0 < rho) (hlam : 0 < lam) :
    volume (convStarts (n := n) (m := m) lam (rho • 1) (tau • 1)
      (fun q => ∃ (b : ℝ) (v : n → ℝ), v ≠ 0 ∧ q.2 *ᵥ v = b • v ∧ 0 < b * (tau - 2 * rho * b))) = 0 := by
  refine null_of_posEig hCS hrho hlam.le _ fun q hq ⟨b, v, hv, hb, hpos⟩ => ?_
  obtain ⟨_, w, hw, hJ⟩ := jac_positive_iso hlam hrho.le hq hv hb hpos
  refine posEig_of_eigenvector hpos (v := pack w) ((LinearEquiv.map_ne_zero_iff _).2 hw) ?_
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, hJ, map_smul]

/-- **Theorem 7, null set, for the root `r₁`.** Limits whose predictor has the eigenvalue `r₁` (for `τ > 0`) or
`-r₁` (for `τ < 0`) arise only from a null set of starts. -/
theorem null_iso_r1 (hCS : CenterStableNull.{max u v}) {lam rho tau : ℝ} (hrho : 0 < rho) (hlam : 0 < lam)
    (htau : tau ≠ 0) (hD : 0 < tau ^ 2 - 4 * rho * lam) :
    volume (convStarts (n := n) (m := m) lam (rho • 1) (tau • 1)
      (fun q => ∃ v : n → ℝ, v ≠ 0 ∧ q.2 *ᵥ v = (tau / |tau| *
        ((|tau| - Real.sqrt (tau ^ 2 - 4 * rho * lam)) / (2 * rho))) • v)) = 0 := by
  refine measure_mono_null ?_ (null_iso (n := n) (m := m) (tau := tau) hCS hrho hlam)
  refine Set.image_mono fun p ⟨A, B, h0, h1, h2, q, h3, v, hv, hb⟩ => ⟨A, B, h0, h1, h2, q, h3, _, v, hv, hb, ?_⟩
  obtain ⟨hr, hs, hroot, _, hdiff⟩ := sphere_data (eps := -1) hlam hrho htau hD (by norm_num)
  rw [neg_one_mul, ← sub_eq_add_neg] at hr hroot hdiff
  rw [neg_neg, one_mul] at hdiff
  set r := (|tau| - Real.sqrt (tau ^ 2 - 4 * rho * lam)) / (2 * rho)
  set s := tau / |tau|
  have e : s * r * (tau - 2 * rho * (s * r)) = r * Real.sqrt (tau ^ 2 - 4 * rho * lam) := by
    linear_combination hdiff - hroot - (2 * rho * r ^ 2) * hs
  rw [e]
  exact mul_pos hr (Real.sqrt_pos.2 hD)

/-- **Theorem 2, null set.** For scalar input the starts whose solution converges to a point of `S₁` form a
Lebesgue null set. -/
theorem null_S1 (hCS : CenterStableNull.{u}) {lam rho tau : ℝ} (hrho : 0 < rho) (hlam : 0 < lam)
    (htau : tau ≠ 0) (hD : 0 < tau ^ 2 - 4 * rho * lam) :
    volume (convStarts (n := n) (m := Fin 1) lam (rho • 1) (tau • 1)
      (fun q => ∃ e : n → ℝ, e ⬝ᵥ e = 1 ∧
        q = pt ((|tau| - Real.sqrt (tau ^ 2 - 4 * rho * lam)) / (2 * rho)) (tau / |tau|) e)) = 0 := by
  refine measure_mono_null ?_ (null_iso_r1 (n := n) (m := Fin 1) hCS hrho hlam htau hD)
  refine Set.image_mono fun p ⟨A, B, h0, h1, h2, q, h3, e, he, hq⟩ => ⟨A, B, h0, h1, h2, q, h3, e, ?_, ?_⟩
  · intro h; rw [h] at he; simp at he
  · rw [hq]; simp only [pt]
    rw [smul_mulVec, vmv_mulVec', he, one_smul]

end Null

/-! ## Orbits of equilibria -/

section Orbit

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]

lemma resid_orbit (Sig Syx : Matrix m m ℝ) (A C : Matrix n m ℝ) (B : Matrix n n ℝ) {Q : Matrix n n ℝ}
    (hQ : Qᵀ * Q = 1) :
    resid Sig Syx (Q * A) (Q * B * Qᵀ) (Q * C) = Q * resid Sig Syx A B C := by
  have : Q * B * Qᵀ * (Q * A) = Q * (B * A) := by
    rw [Matrix.mul_assoc (Q * B), ← Matrix.mul_assoc Qᵀ, hQ, Matrix.one_mul, Matrix.mul_assoc]
  rw [resid, resid, this, Matrix.mul_sub]
  simp only [Matrix.mul_assoc]

lemma fieldA_orbit (lam : ℝ) (Sig Syx : Matrix m m ℝ) (A C : Matrix n m ℝ) (B : Matrix n n ℝ)
    {Q : Matrix n n ℝ} (hQ : Qᵀ * Q = 1) :
    fieldA lam Sig Syx (Q * A) (Q * B * Qᵀ) (Q * C) = Q * fieldA lam Sig Syx A B C := by
  have : (Q * B * Qᵀ)ᵀ * (Q * resid Sig Syx A B C) = Q * (Bᵀ * resid Sig Syx A B C) := by
    rw [transpose_mul, transpose_mul, transpose_transpose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Qᵀ, hQ, Matrix.one_mul]
  simp only [fieldA, resid_orbit Sig Syx A C B hQ, this, Matrix.mul_neg, Matrix.mul_add, Matrix.mul_smul]

lemma fieldB_orbit (lam : ℝ) (Sig Syx : Matrix m m ℝ) (A C : Matrix n m ℝ) (B : Matrix n n ℝ)
    {Q : Matrix n n ℝ} (hQ : Qᵀ * Q = 1) :
    fieldB lam Sig Syx (Q * A) (Q * B * Qᵀ) (Q * C) = Q * fieldB lam Sig Syx A B C * Qᵀ := by
  rw [fieldB, fieldB, resid_orbit Sig Syx A C B hQ]
  simp only [transpose_mul, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

lemma hmd_left {k l : Type*} [Fintype k] [Fintype l] (Q : Matrix n k ℝ) {X : ℝ → Matrix k l ℝ}
    {X' : Matrix k l ℝ} {t : ℝ} (h : HasMatDeriv X X' t) : HasMatDeriv (fun s => Q * X s) (Q * X') t :=
  ((hasMatDeriv_const Q t).mul h).congr_deriv (by simp)

/-- **Equivariance.** `(A, B, C) ↦ (Q A, Q B Qᵀ, Q C)` maps solutions to solutions, and it respects the
moving-average equation of the target. -/
theorem orbit_sol {lam kap : ℝ} {Sig Syx : Matrix m m ℝ} {Q : Matrix n n ℝ} (hQ : Qᵀ * Q = 1)
    {A : ℝ → Matrix n m ℝ} {B : ℝ → Matrix n n ℝ} {C : ℝ → Matrix n m ℝ} (h : IsSol lam Sig Syx A B C) :
    IsSol lam Sig Syx (fun t => Q * A t) (fun t => Q * B t * Qᵀ) (fun t => Q * C t) ∧
      ((∀ t, HasMatDeriv C (kap • (A t - C t)) t) →
        ∀ t, HasMatDeriv (fun s => Q * C s) (kap • (Q * A t - Q * C t)) t) := by
  refine ⟨fun t => ⟨?_, ?_⟩, fun hC t => ?_⟩
  · rw [fieldA_orbit lam Sig Syx _ _ _ hQ]; exact hmd_left Q (h t).1
  · rw [fieldB_orbit lam Sig Syx _ _ _ hQ]
    exact ((hmd_left Q (h t).2).mul (hasMatDeriv_const Qᵀ t)).congr_deriv (by simp)
  · exact (hmd_left Q (hC t)).congr_deriv (by rw [Matrix.mul_smul, Matrix.mul_sub])

/-- **Zero eigenvectors.** At an equilibrium, for skew `K` the direction `(K A, K B - B K, K C)` lies in the kernel
of the Jacobian of the field `(A, B, C) ↦ (fieldA, fieldB, κ (A - C))`. -/
theorem orbit_jac {lam kap : ℝ} {Sig Syx : Matrix m m ℝ} {A C : Matrix n m ℝ} {B K : Matrix n n ℝ}
    (hK : Kᵀ = -K) (hA : fieldA lam Sig Syx A B C = 0) (hB : fieldB lam Sig Syx A B C = 0)
    (hC : kap • (A - C) = 0) :
    dfield lam Sig Syx A B C (K * A) (K * B - B * K) (K * C) = 0 ∧ kap • (K * A - K * C) = 0 := by
  refine ⟨?_, by rw [← Matrix.mul_sub, ← Matrix.mul_smul, hC, Matrix.mul_zero]⟩
  have hdR : ((K * B - B * K) * A + B * (K * A)) * Sig - (K * C) * Syx = K * resid Sig Syx A B C := by
    have : (K * B - B * K) * A + B * (K * A) = K * (B * A) := by
      rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]; abel
    simp only [resid, this, Matrix.mul_sub, Matrix.mul_assoc]
  have hT : (K * B - B * K)ᵀ = K * Bᵀ - Bᵀ * K := by
    rw [transpose_sub, transpose_mul, transpose_mul, hK, Matrix.mul_neg, Matrix.neg_mul]; abel
  have eA : (dfield lam Sig Syx A B C (K * A) (K * B - B * K) (K * C)).1 = K * fieldA lam Sig Syx A B C := by
    simp only [dfield]
    rw [hdR, hT]
    simp only [fieldA, Matrix.mul_neg, Matrix.mul_add, Matrix.mul_smul, Matrix.sub_mul,
      Matrix.mul_assoc]
    abel
  have eB : (dfield lam Sig Syx A B C (K * A) (K * B - B * K) (K * C)).2
      = K * fieldB lam Sig Syx A B C - fieldB lam Sig Syx A B C * K := by
    simp only [dfield]
    rw [hdR]
    simp only [fieldB, transpose_mul, hK, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    module
  ext1
  · rw [eA, hA, Matrix.mul_zero]; rfl
  · rw [eB, hB, Matrix.mul_zero, Matrix.zero_mul, sub_zero]; rfl

/-- The rotation by the angle `θ` in the plane of the orthonormal pair `(e, w)`. -/
noncomputable def rot (e w : n → ℝ) (th : ℝ) : Matrix n n ℝ :=
  1 + (Real.cos th - 1) • (vecMulVec e e + vecMulVec w w) + Real.sin th • (vecMulVec w e - vecMulVec e w)

lemma rot_orth {e w : n → ℝ} (he : e ⬝ᵥ e = 1) (hw : w ⬝ᵥ w = 1) (hew : e ⬝ᵥ w = 0) (th : ℝ) :
    (rot e w th)ᵀ * rot e w th = 1 := by
  have hwe : w ⬝ᵥ e = 0 := by rw [dotProduct_comm]; exact hew
  set P := vecMulVec e e + vecMulVec w w with hP
  set J := vecMulVec w e - vecMulVec e w with hJ
  have PP : P * P = P := by
    simp only [hP, hJ, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, vecMulVec_mul_vecMulVec, he, hw,
      hew, hwe, one_smul, zero_smul, vecMulVec_zero, zero_vecMulVec]
    abel
  have PJ : P * J = J := by
    simp only [hP, hJ, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, vecMulVec_mul_vecMulVec, he, hw,
      hew, hwe, one_smul, zero_smul, vecMulVec_zero, zero_vecMulVec]
    abel
  have JP : J * P = J := by
    simp only [hP, hJ, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, vecMulVec_mul_vecMulVec, he, hw,
      hew, hwe, one_smul, zero_smul, vecMulVec_zero, zero_vecMulVec]
    abel
  have JJ : J * J = -P := by
    simp only [hP, hJ, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, vecMulVec_mul_vecMulVec, he, hw,
      hew, hwe, one_smul, zero_smul, vecMulVec_zero, zero_vecMulVec]
    abel
  have Pt : Pᵀ = P := by simp [hP, transpose_add, transpose_vecMulVec]
  have Jt : Jᵀ = -J := by simp [hJ, transpose_sub, transpose_vecMulVec]
  have hT : (rot e w th)ᵀ = 1 + (Real.cos th - 1) • P - Real.sin th • J := by
    simp only [rot, ← hP, ← hJ, transpose_add, transpose_one, transpose_smul, Pt, Jt, smul_neg, sub_eq_add_neg]
  rw [hT]
  simp only [rot, ← hP, ← hJ, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, PP, PJ, JP, JJ]
  match_scalars
  all_goals first | ring1 | linear_combination Real.sin_sq_add_cos_sq th

/-- Rotations arbitrarily close to the identity that move `A ≠ 0`, when `A` has fewer columns than rows. -/
lemma exists_rotation (hcard : Fintype.card m < Fintype.card n) {A : Matrix n m ℝ} (hA : A ≠ 0) :
    ∃ Q : ℝ → Matrix n n ℝ, (∀ th, (Q th)ᵀ * Q th = 1) ∧ Continuous Q ∧ Q 0 = 1 ∧
      ∀ th ∈ Ioo 0 Real.pi, Q th * A ≠ A := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, A *ᵥ Pi.single j 1 ≠ 0 := by
    by_contra h
    push Not at h
    refine hA (Matrix.ext fun i j => ?_)
    have := congrFun (h j) i
    simpa [mulVec_single_one] using this
  set a : n → ℝ := A *ᵥ Pi.single j 1 with ha
  obtain ⟨w0, hw0, hw0'⟩ : ∃ w : n → ℝ, Aᵀ *ᵥ w = 0 ∧ w ≠ 0 := by
    have h := LinearMap.ker_ne_bot_of_finrank_lt (f := (Aᵀ).mulVecLin) (by
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]; exact hcard)
    obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 h
    exact ⟨w, hw, hw0⟩
  have normalize : ∀ x : n → ℝ, x ≠ 0 → ∃ c : ℝ, 0 < c ∧ (c • x) ⬝ᵥ (c • x) = 1 := by
    intro x hx
    have h := dot_self_pos hx
    refine ⟨(Real.sqrt (x ⬝ᵥ x))⁻¹, inv_pos.2 (Real.sqrt_pos.2 h), ?_⟩
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt h.le, inv_mul_cancel₀ h.ne']
  obtain ⟨c, hc, he⟩ := normalize a hj
  obtain ⟨d, hd, hw⟩ := normalize w0 hw0'
  set e := c • a with hedef
  set w := d • w0 with hwdef
  have hwa : w ⬝ᵥ a = 0 := by
    rw [ha, dotProduct_mulVec, ← mulVec_transpose, hwdef, mulVec_smul, hw0, smul_zero, zero_dotProduct]
  have hew : e ⬝ᵥ w = 0 := by
    rw [hedef, smul_dotProduct, dotProduct_comm, hwa, smul_zero]
  refine ⟨rot e w, fun th => rot_orth he hw hew th, ?_, by simp [rot], fun th hth h => ?_⟩
  · unfold rot
    exact (continuous_const.add ((Real.continuous_cos.sub continuous_const).smul continuous_const)).add
      (Real.continuous_sin.smul continuous_const)
  have h1 : w ⬝ᵥ ((rot e w th * A) *ᵥ Pi.single j 1) = w ⬝ᵥ a := by rw [h]
  have hea : e ⬝ᵥ a = c * (a ⬝ᵥ a) := by rw [hedef, smul_dotProduct, smul_eq_mul]
  have key : w ⬝ᵥ (rot e w th *ᵥ a) = Real.sin th * (e ⬝ᵥ a) := by
    have hwe : w ⬝ᵥ e = 0 := by rw [dotProduct_comm]; exact hew
    simp only [rot, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, vmv_mulVec', dotProduct_add,
      dotProduct_sub, dotProduct_smul, hwe, hw, hwa, smul_eq_mul]
    ring
  rw [← mulVec_mulVec, ← ha, key, hwa, hea] at h1
  exact (mul_pos (Real.sin_pos_of_pos_of_lt_pi hth.1 hth.2) (mul_pos hc (dot_self_pos hj))).ne' h1

/-- Equilibria of the moving-average flow: the state `(A, B, C)` is a rest point of the field. -/
def IsEq (lam kap : ℝ) (Sig Syx : Matrix m m ℝ) (p : Matrix n m ℝ × Matrix n n ℝ × Matrix n m ℝ) : Prop :=
  fieldA lam Sig Syx p.1 p.2.1 p.2.2 = 0 ∧ fieldB lam Sig Syx p.1 p.2.1 p.2.2 = 0 ∧ kap • (p.1 - p.2.2) = 0

lemma isEq_orbit {lam kap : ℝ} {Sig Syx : Matrix m m ℝ} {A C : Matrix n m ℝ} {B Q : Matrix n n ℝ}
    (hQ : Qᵀ * Q = 1) (h : IsEq lam kap Sig Syx (A, B, C)) :
    IsEq lam kap Sig Syx (Q * A, Q * B * Qᵀ, Q * C) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · simp only at h1 ⊢; rw [fieldA_orbit lam Sig Syx _ _ _ hQ, h1, Matrix.mul_zero]
  · simp only at h2 ⊢; rw [fieldB_orbit lam Sig Syx _ _ _ hQ, h2, Matrix.mul_zero, Matrix.zero_mul]
  · simp only at h3 ⊢; rw [← Matrix.mul_sub, ← Matrix.mul_smul, h3, Matrix.mul_zero]

/-- **No equilibrium with `A ≠ 0` is isolated** (moving-average flow, `n > m`). -/
theorem orbit_not_isolated_ema {lam kap : ℝ} {Sig Syx : Matrix m m ℝ}
    (hcard : Fintype.card m < Fintype.card n) {p : Matrix n m ℝ × Matrix n n ℝ × Matrix n m ℝ}
    (h : IsEq lam kap Sig Syx p) (hA : p.1 ≠ 0) : p ∈ closure ({q | IsEq lam kap Sig Syx q} \ {p}) := by
  obtain ⟨A, B, C⟩ := p
  obtain ⟨Q, hQ, hQc, hQ0, hmove⟩ := exists_rotation hcard hA
  set γ : ℝ → Matrix n m ℝ × Matrix n n ℝ × Matrix n m ℝ :=
    fun th => (Q th * A, Q th * B * (Q th)ᵀ, Q th * C)
  have hγ : Continuous γ :=
    (hQc.matrix_mul continuous_const).prodMk (((hQc.matrix_mul continuous_const).matrix_mul
      hQc.matrix_transpose).prodMk (hQc.matrix_mul continuous_const))
  have h0 : γ 0 = (A, B, C) := by simp [γ, hQ0]
  have ht : Tendsto γ (𝓝[>] 0) (𝓝 (A, B, C)) := h0 ▸ hγ.continuousAt.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with th hth
  exact ⟨isEq_orbit (hQ th) h, fun he => hmove th hth (congrArg Prod.fst he)⟩

/-- **No equilibrium with `A ≠ 0` is isolated** (stop-gradient flow, `n > m`). -/
theorem orbit_not_isolated_sg {lam : ℝ} {Sig Syx : Matrix m m ℝ} (hcard : Fintype.card m < Fintype.card n)
    {p : St n m} (h : sgField lam Sig Syx p = 0) (hA : p.1 ≠ 0) :
    p ∈ closure ({q : St n m | sgField lam Sig Syx q = 0} \ {p}) := by
  obtain ⟨A, B⟩ := p
  obtain ⟨Q, hQ, hQc, hQ0, hmove⟩ := exists_rotation hcard hA
  set γ : ℝ → St n m := fun th => (Q th * A, Q th * B * (Q th)ᵀ)
  have hγ : Continuous γ :=
    (hQc.matrix_mul continuous_const).prodMk ((hQc.matrix_mul continuous_const).matrix_mul hQc.matrix_transpose)
  have h0 : γ 0 = (A, B) := by simp [γ, hQ0]
  have ht : Tendsto γ (𝓝[>] 0) (𝓝 (A, B)) := h0 ▸ hγ.continuousAt.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with th hth
  refine ⟨?_, fun he => hmove th hth (congrArg Prod.fst he)⟩
  have h1 : fieldA lam Sig Syx A B A = 0 := congrArg Prod.fst h
  have h2 : fieldB lam Sig Syx A B A = 0 := congrArg Prod.snd h
  show sgField lam Sig Syx (Q th * A, Q th * B * (Q th)ᵀ) = 0
  simp only [sgField, fieldA_orbit lam Sig Syx A A B (hQ th), fieldB_orbit lam Sig Syx A A B (hQ th), h1, h2,
    Matrix.mul_zero, Matrix.zero_mul, Prod.mk_eq_zero, and_self]

end Orbit

/-! ## Instances -/

/-- With `ρ = 1`, `τ = 3`, `λ = 2` (`r₁ = 1`, `r₂ = 2`) the points of both spheres are equilibria, `n = 3`. -/
theorem equil_instance {r : ℝ} (hr : r = 1 ∨ r = 2) :
    sgField 2 ((1 : ℝ) • 1) ((3 : ℝ) • 1) (pt r 1 (Pi.single (0 : Fin 3) 1)) = 0 := by
  have h0 : (Pi.single (0 : Fin 3) (1:ℝ)) ⬝ᵥ Pi.single 0 1 = 1 := by simp
  have key : ∀ i j : Fin 3, (vecMulVec (Pi.single 0 (1:ℝ)) (Pi.single (0 : Fin 3) 1)) i j
      = if i = 0 ∧ j = 0 then 1 else 0 := fun i j => by
    rw [vecMulVec_apply, Pi.single_apply, Pi.single_apply]; split_ifs <;> simp_all
  rcases hr with h | h <;> subst h <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [sgField, fieldA, fieldB, resid, pt, Matrix.mul_apply, Fin.sum_univ_three, vecMulVec_apply,
      Pi.single_apply] <;> norm_num

/-- **Non-vacuity of the null sets.** For `ρ = 1`, `τ = 3`, `λ = 2`, `n = 3` the set of `null_S1` contains the
point `(e₀, e₀ e₀ᵀ)` of `S₁`: it is a nonempty null set. -/
theorem null_S1_nonvacuous :
    pack (pt 1 1 (Pi.single (0 : Fin 3) 1)) ∈ convStarts (n := Fin 3) (m := Fin 1) 2 ((1:ℝ) • 1) ((3:ℝ) • 1)
      (fun q => ∃ e : Fin 3 → ℝ, e ⬝ᵥ e = 1 ∧
        q = pt ((|(3:ℝ)| - Real.sqrt (3 ^ 2 - 4 * 1 * 2)) / (2 * 1)) (3 / |(3:ℝ)|) e) := by
  set p := pt 1 1 (Pi.single (0 : Fin 3) (1:ℝ)) with hp
  have h : sgField 2 ((1 : ℝ) • 1) ((3 : ℝ) • 1) p = 0 := equil_instance (Or.inl rfl)
  have hA : fieldA 2 ((1 : ℝ) • 1) ((3 : ℝ) • 1) p.1 p.2 p.1 = 0 := congrArg Prod.fst h
  have hB : fieldB 2 ((1 : ℝ) • 1) ((3 : ℝ) • 1) p.1 p.2 p.1 = 0 := congrArg Prod.snd h
  refine ⟨p, ⟨fun _ => p.1, fun _ => p.2, rfl, rfl, fun t _ => ⟨fun i j => ?_, fun i j => ?_⟩, p,
    tendsto_const_nhds, Pi.single 0 1, by simp, ?_⟩, rfl⟩
  · rw [hA]; exact hasDerivWithinAt_const t _ _
  · rw [hB]; exact hasDerivWithinAt_const t _ _
  · have h1 : Real.sqrt (3 ^ 2 - 4 * 1 * 2) = 1 := by norm_num
    rw [hp, h1]; norm_num

/-- The hypotheses of `jac_positive_iso` hold at the same point with `b = 1`, and `b (τ - 2 ρ b) = 1`. -/
theorem jac_positive_iso_nonvacuous :
    ∃ (p : St (Fin 3) (Fin 1)) (v : Fin 3 → ℝ), sgField 2 ((1 : ℝ) • 1) ((3 : ℝ) • 1) p = 0 ∧ v ≠ 0 ∧
      p.2 *ᵥ v = (1:ℝ) • v ∧ (0:ℝ) < 1 * (3 - 2 * 1 * 1) ∧ p.1 ≠ 0 := by
  refine ⟨pt 1 1 (Pi.single 0 1), Pi.single 0 1, equil_instance (Or.inl rfl), ?_, ?_, by norm_num, ?_⟩
  · intro h; have := congrFun h 0; simp at this
  · simp only [pt]; rw [smul_mulVec, vmv_mulVec']; simp
  · intro h; have := congrFun (congrFun h 0) 0; simp [pt] at this

/-- **Non-vacuity of the orbit statement.** The equilibrium above has `A ≠ 0` and `n = 3 > m = 1`, so it is a limit
of other equilibria. -/
theorem orbit_nonvacuous :
    pt 1 1 (Pi.single (0 : Fin 3) 1) ∈ closure ({q : St (Fin 3) (Fin 1) |
      sgField 2 ((1 : ℝ) • 1) ((3 : ℝ) • 1) q = 0} \ {pt 1 1 (Pi.single (0 : Fin 3) 1)}) := by
  refine orbit_not_isolated_sg (by simp) (equil_instance (Or.inl rfl)) fun h => ?_
  have := congrFun (congrFun h 0) 0
  simp [pt] at this

/-- The hypothesis `n > m` is needed: for `n = m = 1` the equilibria of this example are isolated. -/
theorem isolated_square :
    ∀ q : St (Fin 1) (Fin 1), sgField 2 ((1 : ℝ) • 1) ((3 : ℝ) • 1) q = 0 → 0 < q.1 0 0 → q.1 0 0 < 3 / 2 →
      q.1 0 0 = 1 ∧ q.2 0 0 = 1 := by
  intro q h h0 h1
  obtain ⟨hg, _⟩ := equil_symm (by norm_num) zero_le_one h
  have hA := congrFun (congrFun (congrArg Prod.fst h) 0) 0
  have hg' := congrFun (congrFun hg 0) 0
  simp [sgField, fieldA, resid, Matrix.mul_apply] at hA
  simp [gap, Matrix.mul_apply] at hg'
  set a := q.1 0 0
  set b := q.2 0 0
  have hb : b = a ∨ b = -a := mul_self_eq_mul_self_iff.1 (by linarith)
  rcases hb with hb | hb
  · rw [hb] at hA ⊢
    have h2 : a * ((a - 1) * (a - 2)) = 0 := by linear_combination (-1 : ℝ) * hA
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 h0.ne'
    · rcases mul_eq_zero.1 h3 with h4 | h4
      · exact ⟨by linarith, by linarith⟩
      · linarith
  · rw [hb] at hA
    have h2 : a * (a ^ 2 + 3 * a + 2) = 0 := by linear_combination (-1 : ℝ) * hA
    have : 0 < a * (a ^ 2 + 3 * a + 2) := mul_pos h0 (by positivity)
    linarith

/-- The hypotheses of `jac_positive_S1` and `jac_negative_S2` hold for `ρ = 1`, `τ = 3`, `λ = 2`, `n = 3`: then
`r₁ √Δ = 1` and the kernel at `S₂` has dimension `2`. -/
theorem sphere_nonvacuous :
    ((|(3:ℝ)| - Real.sqrt (3 ^ 2 - 4 * 1 * 2)) / (2 * 1)) * Real.sqrt (3 ^ 2 - 4 * 1 * 2) = 1 ∧
      Module.finrank ℝ (LinearMap.ker (jac 2 ((1:ℝ) • 1) ((3:ℝ) • 1)
        (pt ((|(3:ℝ)| + Real.sqrt (3 ^ 2 - 4 * 1 * 2)) / (2 * 1)) (3 / |(3:ℝ)|)
          (Pi.single (0 : Fin 3) 1)))) = 2 := by
  have h1 : Real.sqrt (3 ^ 2 - 4 * 1 * 2) = 1 := by norm_num
  refine ⟨by rw [h1]; norm_num, ?_⟩
  have := (jac_negative_S2 (n := Fin 3) (lam := 2) (rho := 1) (tau := 3) (by norm_num) one_pos (by norm_num)
    (by norm_num) (e := Pi.single 0 1) (by simp)).2.2.1
  simpa using this

/-- The zero eigenvectors of `orbit_jac` are not trivial: at the equilibrium of `equil_instance` there is a skew
`K` with `K A ≠ 0`. -/
theorem orbit_jac_nonvacuous :
    ∃ K : Matrix (Fin 3) (Fin 3) ℝ, Kᵀ = -K ∧
      K * (pt 1 1 (Pi.single (0 : Fin 3) 1) : St (Fin 3) (Fin 1)).1 ≠ 0 := by
  refine ⟨vecMulVec (Pi.single 1 1) (Pi.single 0 1) - vecMulVec (Pi.single 0 1) (Pi.single 1 1), ?_, fun h => ?_⟩
  · rw [transpose_sub, transpose_vecMulVec, transpose_vecMulVec, neg_sub]
  · have := congrFun (congrFun h 1) 0
    simp [pt, Matrix.mul_apply, vecMulVec_apply, Fin.sum_univ_three, Pi.single_apply] at this

end NullSet
end NcConv
