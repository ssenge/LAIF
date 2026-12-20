import Mathlib
import U11NV_Main
import U11N15_Trunc
import U11N12_NonVac
import U11N24_Params

/-!
# Lattice, tail and numeric facts for the `ℤ^16` round at `c = 32`

* `mem_dualX_std`, `Lg`, `groupG_eq`: the dual of the standard lattice `ℤ^n` and the group
  `G = R⁻¹ ℤ^n` as the lattice `R⁻¹ ℤ^n`;
* `bucket_le_of_tail`: the tail bucket weight of the truncated discrete Gaussian from a tail bound
  on the discrete Gaussian outside a ball;
* `tail_dgM`: the tail bound `B(t)^n` from the Gaussian tail statement `Fact 2.3(b)`;
* numeric bounds for `κ`, the width `s0 = 1 / (contr q)`, the radius `ρ0 = √n s0` and `B(1)`;
* `coset_inj`: two vectors of norm `< 1/2` in the same coset of `ℤ^n` agree.
-/

noncomputable section

open MeasureTheory

namespace U11N29

/-! ## The dual of the standard lattice -/

section Std

variable {P : MlweC.Par} [NeZero P.N]

lemma single_mem_stdL (i : Fin P.n) :
    (EuclideanSpace.single i (1 : ℝ) : U11M3.En P.n) ∈ (U11NV.stdModLat P).L :=
  Submodule.subset_span ⟨i, rfl⟩

/-- The dual of `ℤ^n` consists of the vectors with integer coordinates. -/
lemma mem_dualX_std (w : U11M2.Eu P.n) :
    w ∈ U11M7.dualX (U11NV.stdModLat P) ↔ ∀ i, ∃ z : ℤ, w i = z := by
  constructor
  · intro hw i
    obtain ⟨z, hz⟩ := (U11M7.mem_dualSub.mp hw).2 _ (single_mem_stdL i)
    refine ⟨z, ?_⟩
    have hinner : inner ℝ w (EuclideanSpace.single i (1 : ℝ)) = w i := by
      rw [EuclideanSpace.inner_single_right]
      simp
    linarith
  · intro h
    choose a ha using h
    rw [U11M7.dualX, U11M7.mem_dualSub]
    refine ⟨?_, fun x hx => ?_⟩
    · have hw : w = ∑ i, w i • (EuclideanSpace.single i (1 : ℝ) : U11M3.En P.n) := by
        first
          | (have := (EuclideanSpace.basisFun (Fin P.n) ℝ).sum_repr w
             simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using this.symm)
          | (ext j
             simp [Finset.sum_apply, Pi.single_apply, EuclideanSpace.single_apply])
      rw [hw]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (single_mem_stdL i))
    · have hx' : x ∈ MlweJ.lat
          (fun i : Fin P.n => (EuclideanSpace.single i (1 : ℝ) : U11M3.En P.n)) := hx
      choose b hb using (U11M3.mem_lat_single x).1 hx'
      refine ⟨∑ i, a i * b i, ?_⟩
      rw [PiLp.inner_apply]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ha i, hb i]
      simp [mul_comm]

/-- The lattice `R⁻¹ ℤ^n`. -/
def Lg (P : MlweC.Par) [NeZero P.N] (R : ℕ) : Submodule ℤ (U11M3.En P.n) :=
  U11M7.smulSub ((R : ℝ)⁻¹)
    (MlweJ.lat (fun i : Fin P.n => (EuclideanSpace.single i (1 : ℝ) : U11M3.En P.n)))

lemma isLat_Lg {R : ℕ} (hR : 0 < R) : U11M3.IsLat (Lg P R) :=
  U11M7.isLat_smulSub (inv_ne_zero (by exact_mod_cast hR.ne')) (U11NV.stdModLat P).isLat_L

/-- The group `G = R⁻¹ X*` of the standard lattice `X = ℤ^n` is the lattice `R⁻¹ ℤ^n`. -/
lemma groupG_eq {R : ℕ} (hR : 0 < R) :
    (Lg P R).toAddSubgroup = U11M7.groupG (U11NV.stdModLat P) R := by
  ext y
  have hR' : (R : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hR.ne')
  rw [Submodule.mem_toAddSubgroup]
  unfold Lg
  rw [U11M7.mem_smulSub hR']
  have h1 : y ∈ U11M7.groupG (U11NV.stdModLat P) R ↔
      ((R : ℝ) • y) ∈ U11M7.dualX (U11NV.stdModLat P) := Iff.rfl
  rw [h1, mem_dualX_std, inv_inv]
  exact U11M3.mem_lat_single _

/-- Two vectors of norm at most `ρ < 1/2` of `ℤ^n` in the same coset modulo `X*` are equal. -/
lemma coset_inj {R : ℕ} (hR : 0 < R) {ρ : ℝ} (hρ : ρ < 1 / 2) {v v' : U11M2.Eu P.n}
    (hv : v ∈ U11N15.keptBall (U11NV.stdModLat P) R hR ρ)
    (hv' : v' ∈ U11N15.keptBall (U11NV.stdModLat P) R hR ρ)
    (h : (QuotientAddGroup.mk v : U11N15.Coset (U11NV.stdModLat P)) = QuotientAddGroup.mk v') :
    v = v' := by
  have hmem : -v + v' ∈ U11M7.dualX (U11NV.stdModLat P) := QuotientAddGroup.eq.1 h
  have hint := (mem_dualX_std (-v + v')).1 hmem
  have hn1 := ((U11N15.mem_keptBall _ R hR ρ).1 hv).2
  have hn2 := ((U11N15.mem_keptBall _ R hR ρ).1 hv').2
  have hnorm : ‖-v + v'‖ < 1 := by
    calc ‖-v + v'‖ ≤ ‖-v‖ + ‖v'‖ := norm_add_le _ _
      _ = ‖v‖ + ‖v'‖ := by rw [norm_neg]
      _ < 1 := by linarith
  ext i
  obtain ⟨z, hz⟩ := hint i
  have hle : |(-v + v') i| ≤ ‖-v + v'‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (-v + v') i
  have hzabs : |(z : ℝ)| < 1 := by
    rw [← hz]
    exact lt_of_le_of_lt hle hnorm
  have hz0 : z = 0 := by
    have h1 : |z| < 1 := by exact_mod_cast hzabs
    exact Int.abs_lt_one_iff.mp h1
  rw [hz0] at hz
  simp at hz
  linarith

end Std

/-! ## Tail bucket of the truncated discrete Gaussian -/

section Bucket

open Finset Classical

/-- The tail bucket weight `1 - ∑_{v ∈ K} D_{G,s}(v)` of the ball-truncated discrete Gaussian on
`G = R⁻¹ X*` is at most `B` once the discrete Gaussian mass outside the ball of radius `ρ` is at most
`B`, when `G` is the lattice `L`. -/
theorem bucket_le_of_tail {P : MlweC.Par} [NeZero P.N]
    (X : U11M3.ModLat P) (R : ℕ) (hR : 0 < R)
    {L : Submodule ℤ (U11M3.En P.n)} (hL : U11M3.IsLat L)
    (hLG : L.toAddSubgroup = U11M7.groupG X R)
    {s ρ B : ℝ} (hs : 0 < s) (hB : 0 ≤ B)
    (htail : U11M3.dgM L s 0 (Metric.closedBall 0 ρ)ᶜ ≤ ENNReal.ofReal B) :
    U11N15.truncWeights (U11M7.groupG X R) s (U11N15.keptBall X R hR ρ) none ≤ B := by
  let : DiscreteTopology (U11M7.groupG X R) := U11M7.scaledDual_discrete X.isLat_L R hR
  set G := U11M7.groupG X R
  set K := U11N15.keptBall X R hR ρ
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
          exact U11N15.keptBall_subset_groupG X R hR ρ v.2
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
        exact ((U11N15.mem_keptBall X R hR ρ).1 v.2).2
      change U11M3.gw s (v.1 + 0) * A.indicator 1 (v.1 + 0) = U11M2.rhoE s v.1
      rw [add_zero, Set.indicator_of_mem hvA, Pi.one_apply, mul_one]
      rfl
    · intro x hxS
      have hxnotA : (x : U11M3.En P.n) + 0 ∉ A := by
        intro hxA
        apply hxS
        have hxG : (x : U11M3.En P.n) ∈ G := by rw [← hLG]; exact x.2
        have hxK : (x : U11M3.En P.n) ∈ K := by
          rw [U11N15.mem_keptBall]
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
    U11N7.dGauss_ne_top hs ⟨v, U11N15.keptBall_subset_groupG X R hR ρ hv⟩
  have htrA : (U11M3.dgM L s 0 A).toReal =
      ∑ v : {v // v ∈ K}, (U11M2.dGauss s G v.1).toReal := by
    rw [hdgA, ENNReal.toReal_sum hne,
      ← Finset.sum_coe_sort K (fun v => (U11M2.dGauss s G v).toReal)]
  have hcompl : U11M3.dgM L s 0 A + U11M3.dgM L s 0 Aᶜ = 1 := by
    rw [measure_add_measure_compl hA, measure_univ]
  have hcompl_real : (U11M3.dgM L s 0 A).toReal + (U11M3.dgM L s 0 Aᶜ).toReal = 1 := by
    have := congrArg ENNReal.toReal hcompl
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at this
    exact this
  have htrunc_eq : U11N15.truncWeights G s K none = (U11M3.dgM L s 0 Aᶜ).toReal := by
    unfold U11N15.truncWeights
    rw [← htrA]
    linarith
  rw [htrunc_eq]
  exact ENNReal.toReal_le_of_le_ofReal hB htail

end Bucket

/-- Gaussian tail bound for a lattice `L` in `ℝ^n`, `n ≥ 1`, from Fact 2.3(b): the discrete Gaussian
of width `s` has mass at most `B(t)^n` outside the ball of radius `t √n s`. -/
theorem tail_dgM (hT : U11N12.Fact23bTail) {n : ℕ} (hn : 1 ≤ n)
    (L : Submodule ℤ (U11M3.En n)) (hL : U11M3.IsLat L) {s t : ℝ} (hs : 0 < s)
    (ht : 1 / Real.sqrt (2 * Real.pi) ≤ t) :
    U11M3.dgM L s 0 (Metric.closedBall 0 (t * Real.sqrt (n : ℝ) * s))ᶜ ≤
      ENNReal.ofReal (U11M7.Bfun t ^ n) := by
  obtain ⟨Lb, _, _, _, htail⟩ := U11N12.adapt_Trunc hT hn L hL hs ht
  exact htail

/-! ## Numeric bounds at `par16` -/

section Numeric

open U11NV

lemma sqrt16 : Real.sqrt ((par16.n : ℕ) : ℝ) = 4 := by
  rw [par16_n, show ((16 : ℕ) : ℝ) = 4 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

lemma sqrt2_ge : (1.41 : ℝ) ≤ Real.sqrt 2 := by
  rw [show (1.41 : ℝ) = Real.sqrt (1.41 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
  exact Real.sqrt_le_sqrt (by norm_num)

lemma sqrt3_ge : (1.73 : ℝ) ≤ Real.sqrt 3 := by
  rw [show (1.73 : ℝ) = Real.sqrt (1.73 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
  exact Real.sqrt_le_sqrt (by norm_num)

lemma logX_ge : 3 ≤ Real.log (MlweC.X par16) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hX : MlweC.X par16 = 64 * Real.log 2 := by
    unfold MlweC.X
    have h4 : Real.log (2 / par16.α) = 2 * Real.log 2 := by
      rw [show (2 / par16.α) = (2 : ℝ) ^ 2 by norm_num [par16], Real.log_pow]
      norm_num
    rw [h4]
    have hn : ((par16.n : ℕ) : ℝ) = 16 := by norm_num [par16, MlweC.Par.n]
    have hm : ((par16.m : ℕ) : ℝ) = 1 := by norm_num [par16]
    have hδ : par16.δ = 1 / 2 := rfl
    rw [hn, hm, hδ]
    ring
  rw [hX]
  have hpos : 0 < 64 * Real.log 2 := mul_pos (by norm_num) hl
  rw [Real.le_log_iff_exp_le hpos]
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h3 : Real.exp 1 ^ 3 = Real.exp 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h4 : Real.exp 1 ^ 3 ≤ 2.7182818286 ^ 3 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le he.le 3
  have h5 := Real.log_two_gt_d9
  rw [← h3]
  calc Real.exp 1 ^ 3 ≤ 2.7182818286 ^ 3 := h4
    _ ≤ 64 * 0.6931471803 := by norm_num
    _ ≤ 64 * Real.log 2 := by linarith

lemma kappa_ge : (1.73 : ℝ) ≤ MlweC.kappa 1 par16 := by
  have h : (3 : ℝ) ≤ MlweC.kappaSq 1 par16 := by
    rw [MlweC.kappaSq_eq par16_cond.2.2]
    have hl : Real.log ((par16.ℓ : ℕ) : ℝ) = 0 := by
      have : par16.ℓ = 1 := rfl
      rw [this]
      simp
    rw [hl]
    linarith [logX_ge]
  unfold MlweC.kappa
  exact sqrt3_ge.trans (Real.sqrt_le_sqrt h)

lemma contr_q :
    MlweB.contr 1 ((par16.n : ℕ) : ℝ) (MlweC.kappa 1 par16) par16.α ((par16.q : ℕ) : ℝ) *
      ((par16.q : ℕ) : ℝ) = 8 * Real.sqrt 2 * MlweC.kappa 1 par16 := by
  unfold MlweB.contr
  rw [sqrt16]
  have hq : ((par16.q : ℕ) : ℝ) = 257 := by norm_num [par16]
  have ha : par16.α = 1 / 2 := rfl
  rw [hq, ha]
  field_simp
  ring

lemma cq_ge : (19 : ℝ) ≤ 8 * Real.sqrt 2 * MlweC.kappa 1 par16 := by
  have h := mul_le_mul sqrt2_ge kappa_ge (by norm_num) (Real.sqrt_nonneg 2)
  nlinarith [h]

/-- The width `s0 = 1 / (contr q)` of the discretized sampler. -/
def s0 : ℝ := sOfConst 1 1 par16 0

lemma s0_eq : s0 = 1 / (8 * Real.sqrt 2 * MlweC.kappa 1 par16) := by
  unfold s0 sOfConst
  rw [contr_q]

lemma s0_pos : 0 < s0 := by
  rw [s0_eq]
  exact div_pos one_pos (by linarith [cq_ge])

lemma s0_le : s0 ≤ 1 / 19 := by
  rw [s0_eq]
  exact one_div_le_one_div_of_le (by norm_num) cq_ge

lemma s0_le_slot : s0 ≤ 7 / 128 := by
  have := s0_le
  linarith

/-- The truncation radius `ρ0 = 1 · √n · s0`. -/
def rho0 : ℝ := 1 * Real.sqrt ((par16.n : ℕ) : ℝ) * s0

lemma rho0_lt : rho0 < 1 / 2 := by
  unfold rho0
  rw [sqrt16]
  have := s0_le
  linarith

lemma rho0_nonneg : 0 ≤ rho0 := by
  unfold rho0
  rw [sqrt16]
  have := s0_pos
  linarith

lemma Bfun_one_le : U11M7.Bfun 1 ≤ 1 / 4 := by
  unfold U11M7.Bfun
  have hπ : Real.pi < 3.15 := Real.pi_lt_d2
  have hπ3 : 3 < Real.pi := Real.pi_gt_three
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hge : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h1 : Real.sqrt (2 * Real.pi * Real.exp 1) ≤ 5 := by
    rw [show (5 : ℝ) = Real.sqrt 25 by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    refine Real.sqrt_le_sqrt ?_
    have : 2 * Real.pi * Real.exp 1 ≤ 2 * 3.15 * 2.7182818286 := by
      gcongr
    linarith
  have h2 : Real.exp (-Real.pi * 1 ^ 2) ≤ 1 / 20 := by
    have h3 : Real.exp 1 ^ 3 = Real.exp 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have h4 : (2.7182818283 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hge.le 3
    have h5 : (20 : ℝ) ≤ Real.exp 3 := by
      rw [← h3]
      have : (20 : ℝ) ≤ 2.7182818283 ^ 3 := by norm_num
      linarith
    have h6 : Real.exp (-Real.pi * 1 ^ 2) ≤ Real.exp (-3) := by
      apply Real.exp_le_exp.mpr
      linarith
    rw [Real.exp_neg] at h6
    refine h6.trans ?_
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h5
  have h7 := mul_le_mul h1 h2 (Real.exp_pos _).le (by norm_num)
  calc 1 * Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-Real.pi * 1 ^ 2)
      = Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-Real.pi * 1 ^ 2) := by ring
    _ ≤ 5 * (1 / 20) := h7
    _ = 1 / 4 := by norm_num

lemma one_div_sqrt_le_one : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by
  have h1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  rw [div_le_one (lt_of_lt_of_le one_pos h1)]
  exact h1

/-- The tail bucket weight of the truncated discrete Gaussian on `G = R⁻¹ ℤ^16` at width `s0` and
radius `ρ0` is at most `0.0012`. -/
theorem tail_trunc (hT : U11N12.Fact23bTail) :
    U11N15.truncWeights (U11M7.groupG lat16 R_val) s0
      (U11N15.keptBall lat16 R_val R_val_pos rho0) none ≤ 0.0012 := by
  have hn1 : 1 ≤ par16.n := by rw [par16_n]; norm_num
  have htail := tail_dgM hT hn1 (Lg par16 R_val) (isLat_Lg R_val_pos) s0_pos one_div_sqrt_le_one
  have hB0 : 0 ≤ U11M7.Bfun 1 ^ par16.n := by
    apply pow_nonneg
    unfold U11M7.Bfun
    positivity
  have h1 : U11N15.truncWeights (U11M7.groupG lat16 R_val) s0
      (U11N15.keptBall lat16 R_val R_val_pos rho0) none ≤ U11M7.Bfun 1 ^ par16.n :=
    bucket_le_of_tail lat16 R_val R_val_pos (isLat_Lg R_val_pos) (groupG_eq R_val_pos) s0_pos
      hB0 htail
  refine h1.trans ?_
  rw [par16_n]
  calc U11M7.Bfun 1 ^ 16 ≤ (1 / 4 : ℝ) ^ 16 := by
        apply pow_le_pow_left₀ (by unfold U11M7.Bfun; positivity) Bfun_one_le
    _ ≤ 0.0012 := by norm_num

end Numeric

end U11N29

end
