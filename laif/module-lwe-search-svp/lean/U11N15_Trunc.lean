import Mathlib
import U11M2_Main
import U11M7_Interface
import U11N6_Main
import U11N7_Main

/-!
# Truncation of the discrete Gaussian on `G = R⁻¹ X*`

Provides finiteness of closed balls in any discrete additive subgroup of `ℝ^m`, the truncated
finite error set `keptBall X R hR ρ = {v ∈ G | ‖v‖ ≤ ρ}` on `G = R⁻¹ X*`, its identification
with `U11N6.ballFin` when `G` is represented as a lattice, the discrete Gaussian + tail-bucket
weights `truncWeights`, and the tail-bucket mass bound from `U11N6.err_bucket` and
`U11N6.Fact23bTail`.
-/

noncomputable section

open MeasureTheory Real Finset Classical
open scoped ENNReal

namespace U11N15

/-- On any discrete additive subgroup `G` of `ℝ^m`, the Gaussian weights `ρ_s(g)` are summable
for every `s > 0`. -/
lemma summable_rho_of_discrete {m : ℕ} (G : AddSubgroup (U11M2.Eu m)) [DiscreteTopology G]
    {s : ℝ} (hs : 0 < s) :
    Summable (fun g : G => U11M2.rho s g.1) := by
  have h : Summable (fun g : G => (U11M2.rhoE s g.1).toReal) :=
    ENNReal.summable_toReal (U11M2.rhoMass_ne_top G hs)
  exact h.congr fun g => ENNReal.toReal_ofReal (U11M2.rho_nonneg s g.1)

/-- Every closed ball about the origin intersects a discrete additive subgroup `G` of `ℝ^m` in
a finite set. -/
lemma discrete_ball_finite {m : ℕ} (G : AddSubgroup (U11M2.Eu m)) [DiscreteTopology G] (ρ : ℝ) :
    {x : U11M2.Eu m | x ∈ G ∧ ‖x‖ ≤ ρ}.Finite := by
  have hs := (summable_rho_of_discrete G one_pos).tendsto_cofinite_zero
  have hev := hs.eventually (gt_mem_nhds (Real.exp_pos (-Real.pi * ρ ^ 2)))
  rw [Filter.eventually_cofinite] at hev
  have hfin : {g : G | ¬ U11M2.rho 1 g.1 < Real.exp (-Real.pi * ρ ^ 2)}.Finite := hev
  refine (hfin.image Subtype.val).subset ?_
  rintro x ⟨hxG, hxρ⟩
  refine ⟨⟨x, hxG⟩, ?_, rfl⟩
  show ¬ U11M2.rho 1 x < Real.exp (-Real.pi * ρ ^ 2)
  rw [not_lt]
  unfold U11M2.rho
  rw [one_pow, div_one]
  apply Real.exp_le_exp.mpr
  have h0 : 0 ≤ ‖x‖ := norm_nonneg x
  have hsq : ‖x‖ ^ 2 ≤ ρ ^ 2 := by nlinarith
  nlinarith [Real.pi_pos]

/-- The finite set of points of `G = R⁻¹ X*` inside the closed ball of radius `ρ` about `0`. -/
def keptBall {P : MlweC.Par} [NeZero P.N] (X : U11M3.ModLat P) (R : ℕ) (hR : 0 < R) (ρ : ℝ) :
    Finset (U11M2.Eu P.n) :=
  letI : DiscreteTopology (U11M7.groupG X R) := U11M7.scaledDual_discrete X.isLat_L R hR
  (discrete_ball_finite (U11M7.groupG X R) ρ).toFinset

/-- Membership characterization of `keptBall X R hR ρ`. -/
lemma mem_keptBall {P : MlweC.Par} [NeZero P.N] (X : U11M3.ModLat P) (R : ℕ) (hR : 0 < R)
    (ρ : ℝ) {v : U11M2.Eu P.n} :
    v ∈ keptBall X R hR ρ ↔ v ∈ U11M7.groupG X R ∧ ‖v‖ ≤ ρ := by
  let : DiscreteTopology (U11M7.groupG X R) := U11M7.scaledDual_discrete X.isLat_L R hR
  simp [keptBall]

/-- Every element of `keptBall X R hR ρ` lies in `G = R⁻¹ X*`. -/
lemma keptBall_subset_groupG {P : MlweC.Par} [NeZero P.N] (X : U11M3.ModLat P) (R : ℕ)
    (hR : 0 < R) (ρ : ℝ) {v : U11M2.Eu P.n} (hv : v ∈ keptBall X R hR ρ) :
    v ∈ U11M7.groupG X R :=
  ((mem_keptBall X R hR ρ).1 hv).1

/-- The origin belongs to `keptBall X R hR ρ` for every nonnegative radius `ρ`. -/
lemma zero_mem_keptBall {P : MlweC.Par} [NeZero P.N] (X : U11M3.ModLat P) (R : ℕ) (hR : 0 < R)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (0 : U11M2.Eu P.n) ∈ keptBall X R hR ρ := by
  rw [mem_keptBall]
  exact ⟨(U11M7.groupG X R).zero_mem, by simpa using hρ⟩

/-- When `G = R⁻¹ X*` is the underlying additive subgroup of a lattice `L`, `keptBall X R hR ρ`
coincides with `U11N6.ballFin L ρ`. -/
lemma keptBall_eq_ballFin {P : MlweC.Par} [NeZero P.N] (X : U11M3.ModLat P) (R : ℕ) (hR : 0 < R)
    (ρ : ℝ) {L : Submodule ℤ (U11M3.En P.n)} (hL : U11M3.IsLat L)
    (hLG : L.toAddSubgroup = U11M7.groupG X R) :
    keptBall X R hR ρ = U11N6.ballFin L ρ := by
  ext v
  rw [mem_keptBall, U11N6.mem_ballFin hL, ← hLG]
  rfl

/-- The discrete Gaussian probability mass summed over any finite subset of a discrete subgroup
`G` is at most `1`. -/
lemma dGauss_sum_le_one {m : ℕ} (G : AddSubgroup (U11M2.Eu m)) [DiscreteTopology G]
    {s : ℝ} (hs : 0 < s) (K : Finset (U11M2.Eu m)) (hK : ∀ v ∈ K, v ∈ G) :
    ∑ v ∈ K, (U11M2.dGauss s G v).toReal ≤ 1 := by
  let φ : {v // v ∈ K} → G := fun v => ⟨v.1, hK v.1 v.2⟩
  have hφ : Function.Injective φ := fun _ _ h =>
    Subtype.ext (congrArg (fun g : G => (g : U11M2.Eu m)) h)
  have hsumE : ∑ v : {v // v ∈ K}, U11M2.dGauss s G v.1 ≤ 1 := by
    have h1 := ENNReal.tsum_comp_le_tsum_of_injective hφ (fun e : G => U11M2.dGauss s G e.1)
    rw [tsum_fintype, U11M2.dGauss_tsum_eq_one G hs] at h1
    exact h1
  have hne : ∀ v : {v // v ∈ K}, U11M2.dGauss s G v.1 ≠ ⊤ := fun v =>
    U11N7.dGauss_ne_top hs (φ v)
  have htr : (∑ v : {v // v ∈ K}, U11M2.dGauss s G v.1).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hsumE
  rw [ENNReal.toReal_sum (fun v _ => hne v),
    Finset.sum_coe_sort K (fun v => (U11M2.dGauss s G v).toReal)] at htr
  exact htr

/-- Subtype-indexed form of `dGauss_sum_le_one`. -/
lemma dGauss_sum_subtype_le_one {m : ℕ} (G : AddSubgroup (U11M2.Eu m)) [DiscreteTopology G]
    {s : ℝ} (hs : 0 < s) (K : Finset (U11M2.Eu m)) (hK : ∀ v ∈ K, v ∈ G) :
    ∑ v : {v // v ∈ K}, (U11M2.dGauss s G v.1).toReal ≤ 1 := by
  rw [Finset.sum_coe_sort K (fun v => (U11M2.dGauss s G v).toReal)]
  exact dGauss_sum_le_one G hs K hK

/-- Truncated discrete Gaussian weights on `Option {v // v ∈ K}`: each kept vector `some v`
carries its exact discrete Gaussian mass `D_{G,s}(v)`, and the tail bucket `none` carries the
remaining probability mass `1 - ∑_{v ∈ K} D_{G,s}(v)`. -/
def truncWeights {m : ℕ} (G : AddSubgroup (U11M2.Eu m)) (s : ℝ) (K : Finset (U11M2.Eu m)) :
    Option {v // v ∈ K} → ℝ
  | some v => (U11M2.dGauss s G v.1).toReal
  | none => 1 - ∑ v : {v // v ∈ K}, (U11M2.dGauss s G v.1).toReal

/-- Every truncated weight is nonnegative when `K ⊆ G` and `s > 0`. -/
lemma truncWeights_nonneg {m : ℕ} (G : AddSubgroup (U11M2.Eu m)) [DiscreteTopology G]
    {s : ℝ} (hs : 0 < s) (K : Finset (U11M2.Eu m)) (hK : ∀ v ∈ K, v ∈ G) :
    ∀ e : Option {v // v ∈ K}, 0 ≤ truncWeights G s K e
  | some _ => ENNReal.toReal_nonneg
  | none => sub_nonneg.2 (dGauss_sum_subtype_le_one G hs K hK)

/-- The truncated weights sum to `1`. -/
lemma truncWeights_sum {m : ℕ} (G : AddSubgroup (U11M2.Eu m)) (s : ℝ) (K : Finset (U11M2.Eu m)) :
    ∑ e : Option {v // v ∈ K}, truncWeights G s K e = 1 := by
  rw [Fintype.sum_option]
  unfold truncWeights
  ring

/-- Connection to `U11N6.err_bucket` and `U11N6.Fact23bTail`: when `G = R⁻¹ X*` is a lattice `L`,
the tail-bucket weight at radius `t √n s` is at most `B(t)^n`. -/
theorem bucketWeight_le_Bf (hT : U11N6.Fact23bTail) {P : MlweC.Par} [NeZero P.N]
    (X : U11M3.ModLat P) (R : ℕ) (hR : 0 < R)
    {L : Submodule ℤ (U11M3.En P.n)} (hL : U11M3.IsLat L)
    (hLG : L.toAddSubgroup = U11M7.groupG X R)
    {s t : ℝ} (hs : 0 < s) (ht : 1 / √(2 * π) ≤ t) :
    truncWeights (U11M7.groupG X R) s (keptBall X R hR (t * √(P.n : ℝ) * s)) none ≤
      U11N6.Bf t ^ P.n := by
  let : DiscreteTopology (U11M7.groupG X R) := U11M7.scaledDual_discrete X.isLat_L R hR
  set G := U11M7.groupG X R
  set ρ := t * √(P.n : ℝ) * s
  set K := keptBall X R hR ρ
  set A : Set (U11M3.En P.n) := Metric.closedBall 0 ρ
  have hA : MeasurableSet A := Metric.isClosed_closedBall.measurableSet
  have : IsProbabilityMeasure (U11M3.dgM L s 0) := U11M3.dgM_prob hL hs 0
  let eLG : L ≃ G :=
    { toFun := fun x => ⟨x.1, by rw [← hLG]; exact x.2⟩
      invFun := fun y => ⟨y.1, by
        have hy : y.1 ∈ L.toAddSubgroup := by rw [hLG]; exact y.2
        exact hy⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  have huniv : U11M3.dgRaw L s 0 Set.univ = U11M2.rhoMass s G := by
    rw [U11M3.dgRaw_univ, U11M2.rhoMass, ← eLG.tsum_eq]
    refine tsum_congr fun x => ?_
    simp [U11M3.gw, U11M2.rhoE, U11M2.rho, eLG]
  let embKL : {v // v ∈ K} ↪ L :=
    ⟨fun v => ⟨v.1, by
        have hv : v.1 ∈ L.toAddSubgroup := by
          rw [hLG]
          exact keptBall_subset_groupG X R hR ρ v.2
        exact hv⟩,
      fun _ _ h => Subtype.ext (congrArg (fun x : L => (x : U11M3.En P.n)) h)⟩
  let S : Finset L := K.attach.map embKL
  have hrawA : U11M3.dgRaw L s 0 A = ∑ v ∈ K, U11M2.rhoE s v := by
    rw [U11N6.dgRaw_apply L s 0 hA]
    rw [tsum_eq_sum (s := S)]
    · dsimp only [S]
      rw [Finset.sum_map]
      rw [← Finset.sum_attach K (fun v => U11M2.rhoE s v)]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hvA : v.1 ∈ A := by
        simp only [A, Metric.mem_closedBall, dist_zero_right]
        exact ((mem_keptBall X R hR ρ).1 v.2).2
      change U11M3.gw s (v.1 + 0) * A.indicator 1 (v.1 + 0) = U11M2.rhoE s v.1
      rw [add_zero, Set.indicator_of_mem hvA, Pi.one_apply, mul_one]
      rfl
    · intro x hxS
      have hxnotA : (x : U11M3.En P.n) + 0 ∉ A := by
        intro hxA
        apply hxS
        have hxG : (x : U11M3.En P.n) ∈ G := by rw [← hLG]; exact x.2
        have hxK : (x : U11M3.En P.n) ∈ K := by
          rw [mem_keptBall]
          refine ⟨hxG, ?_⟩
          simpa [A, Metric.mem_closedBall, dist_zero_right] using hxA
        dsimp only [S]
        rw [Finset.mem_map]
        exact ⟨⟨x.1, hxK⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
      rw [Set.indicator_of_notMem hxnotA, mul_zero]
  have hdgA : U11M3.dgM L s 0 A = ∑ v ∈ K, U11M2.dGauss s G v := by
    rw [U11N6.dgM_apply, huniv, hrawA, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold U11M2.dGauss
    rw [div_eq_mul_inv, mul_comm]
  have hne : ∀ v ∈ K, U11M2.dGauss s G v ≠ ⊤ := fun v hv =>
    U11N7.dGauss_ne_top hs ⟨v, keptBall_subset_groupG X R hR ρ hv⟩
  have htrA : (U11M3.dgM L s 0 A).toReal =
      ∑ v : {v // v ∈ K}, (U11M2.dGauss s G v.1).toReal := by
    rw [hdgA, ENNReal.toReal_sum hne, ← Finset.sum_coe_sort K (fun v => (U11M2.dGauss s G v).toReal)]
  have hcompl : U11M3.dgM L s 0 A + U11M3.dgM L s 0 Aᶜ = 1 := by
    rw [measure_add_measure_compl hA, measure_univ]
  have hcompl_real : (U11M3.dgM L s 0 A).toReal + (U11M3.dgM L s 0 Aᶜ).toReal = 1 := by
    have := congrArg ENNReal.toReal hcompl
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at this
    exact this
  have htrunc_eq : truncWeights G s K none = (U11M3.dgM L s 0 Aᶜ).toReal := by
    unfold truncWeights
    rw [← htrA]
    linarith
  rw [htrunc_eq]
  have hBnn : 0 ≤ U11N6.Bf t ^ P.n :=
    pow_nonneg (U11N6.Bf_nonneg (le_trans (by positivity) ht)) P.n
  exact ENNReal.toReal_le_of_le_ofReal hBnn (U11N6.err_bucket hT hL hs ht)

end U11N15

end
