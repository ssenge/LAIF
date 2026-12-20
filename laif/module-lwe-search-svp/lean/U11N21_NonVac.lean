import Mathlib
import U11N18_NonVac
import U11N21_Main

/-!
# Concrete examples on `ℤ` and `exExpOffset`, and failing cases

Instantiates `U11N21.Data` and every main theorem of `U11N21_Data` and `U11N21_Main` on the
concrete `ℤ` instance of `U11N18_NonVac` (`U11N15.latZ`, `U11N18.familyZ16`,
`U11N18.exExpOffset u0`) paired with the scaled integer lattice `bZ16 = (1/8) ℤ^16` in `ℝ^16`:

* `smooth_bZ16` and `smoothAt_bZ16`: explicit Gaussian dual-mass bound proving
  `U11H3.Smooth (1 / 100) bZ16 (1 / 2)` and
  `U11H2.SmoothAt (1 / 100) (1 / 2) (span_ℤ (range bZ16))`;
* `dataZ16 u0 : U11N21.Data 16 2`: concrete pure-noise comparison data backed by
  `U11N18.exExpOffset u0`;
* `nonvac_Z_prop209c`: verifies `Prop209cStmt`, `ExpProp209cEnd`, `ExpProp209cSeg`,
  `slotModel.Prop209c`, `U11N4.I_Prop209c`, `prop209c_of_data`, `prop209c_of_smoothAt`, and
  `prop209c_of_expSmoothSub` jointly with `U11N18.familyZ16` and `U11N18.ExpLink`;
* `nonvac_smooth_bridge`: instantiates `smooth_of_smoothAt` and `smoothAt_of_smooth` on `bZ16`.

The examples at `N = 2` are components (single fields and earlier structures); none of them is an
instance of `U11N25.ClosedSolverInst2`, and for one sample (`m_exp = 1`) `SolverAdv` requires `N_slot ≥ 3`.

Also proves four explicit failing cases demonstrating that the hypotheses cannot be dropped:
* `failing_prop209c_shifted_lnF0`: shifting `lnF0` violates both `ExpProp209cEnd` and
  `ExpProp209cSeg`;
* `failing_smooth_coarse_lattice`: the coarse lattice `bCoarse = 100 ℤ^16` fails both
  `U11H3.Smooth (1 / 3) bCoarse (1 / 2)` and
  `U11H2.SmoothAt (1 / 100) (1 / 2) (span_ℤ (range bCoarse))`;
* `failing_prop209c_beyond_third`: beyond `ε' = 1 / 3`, the bound `3 m' ε'` fails;
* `failing_slotData_neg_eigenvalue`: no continuous linear map satisfies the slot-diagonalization
  equation with a negative entry `m j < 0`.
-/

noncomputable section

open Finset Classical MeasureTheory Real Set
open scoped ENNReal RealInnerProductSpace

namespace U11N21

/-! ## Elementary Gaussian `tsum` bounds over `ℤ` and `Fin d → ℤ` -/

private lemma tsum_int_exp_sq_le {a : ℝ} (ha : 0 < a) :
    (∑' k : ℤ, ENNReal.ofReal (Real.exp (-a * (k : ℝ) ^ 2))) ≤
      ENNReal.ofReal (1 + 2 * Real.exp (-a) / (1 - Real.exp (-a))) := by
  let f : ℤ → ℝ≥0∞ := fun k => ENNReal.ofReal (Real.exp (-a * (k : ℝ) ^ 2))
  have heven : ∀ k : ℤ, f (-k) = f k := fun k => by simp [f]
  have hsplit : ∑' k : ℤ, f k = f 0 + 2 * ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) := by
    rw [← tsum_nat_add_neg_add_one ENNReal.summable, ENNReal.tsum_add,
      tsum_eq_zero_add' ENNReal.summable, add_assoc]
    congr 1
    rw [two_mul]
    congr 1
    refine tsum_congr fun n => ?_
    simpa [Nat.cast_add, Nat.cast_one] using heven ((n + 1 : ℕ) : ℤ)
  have hf0 : f 0 = 1 := by simp [f]
  set q : ℝ := Real.exp (-a)
  have hq0 : 0 < q := Real.exp_pos (-a)
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hterm : ∀ n : ℕ, f ((n + 1 : ℕ) : ℤ) ≤ (ENNReal.ofReal q) ^ (n + 1) := by
    intro n
    rw [← ENNReal.ofReal_pow hq0.le (n + 1)]
    apply ENNReal.ofReal_le_ofReal
    have hpow : q ^ (n + 1) = Real.exp (((n + 1 : ℕ) : ℝ) * (-a)) :=
      (Real.exp_nat_mul (-a) (n + 1)).symm
    rw [hpow]
    apply Real.exp_le_exp.2
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have key : a * ((n : ℝ) + 1) ≤ a * ((n : ℝ) + 1) ^ 2 := by
      nlinarith [mul_nonneg ha.le (mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
        (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1))]
    push_cast
    nlinarith [key]
  have hsum_le : ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) ≤ ENNReal.ofReal (q / (1 - q)) := by
    calc ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)
        ≤ ∑' n : ℕ, (ENNReal.ofReal q) ^ (n + 1) := ENNReal.tsum_le_tsum hterm
      _ = ENNReal.ofReal q * (1 - ENNReal.ofReal q)⁻¹ := ENNReal.tsum_geometric_add_one _
      _ = ENNReal.ofReal (q / (1 - q)) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hq0.le,
          ← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_mul hq0.le, div_eq_mul_inv]
  have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal (q / (1 - q)) = ENNReal.ofReal (2 * q / (1 - q)) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_mul (by norm_num), mul_div_assoc]
  have hnn : 0 ≤ 2 * q / (1 - q) := div_nonneg (by positivity) (by linarith)
  rw [hsplit, hf0]
  calc (1 : ℝ≥0∞) + 2 * ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)
      ≤ 1 + 2 * ENNReal.ofReal (q / (1 - q)) :=
        add_le_add le_rfl (mul_le_mul' le_rfl hsum_le)
    _ = 1 + ENNReal.ofReal (2 * q / (1 - q)) := by rw [h2]
    _ = ENNReal.ofReal (1 + 2 * q / (1 - q)) := by
        rw [ENNReal.ofReal_add zero_le_one hnn, ENNReal.ofReal_one]

private lemma tsum_fin_prod (f : ℤ → ℝ≥0∞) :
    ∀ d : ℕ, (∑' z : Fin d → ℤ, ∏ i : Fin d, f (z i)) = (∑' k : ℤ, f k) ^ d
  | 0 => by
    rw [pow_zero]
    rw [tsum_eq_single (fun i : Fin 0 => i.elim0) (fun z hz => (hz (Subsingleton.elim _ _)).elim)]
    simp
  | d + 1 => by
    rw [pow_succ', ← tsum_fin_prod f d]
    let e : (ℤ × (Fin d → ℤ)) ≃ (Fin (d + 1) → ℤ) :=
      Fin.consEquiv (fun _ : Fin (d + 1) => ℤ)
    rw [← e.tsum_eq]
    calc (∑' p : ℤ × (Fin d → ℤ), ∏ i : Fin (d + 1), f (e p i))
        = ∑' (k : ℤ) (z : Fin d → ℤ), f k * ∏ i : Fin d, f (z i) := by
          rw [ENNReal.tsum_prod']
          refine tsum_congr fun k => tsum_congr fun z => ?_
          rw [Fin.prod_univ_succ]
          simp [e]
      _ = (∑' k : ℤ, f k) * ∑' z : Fin d → ℤ, ∏ i : Fin d, f (z i) := by
          simp_rw [ENNReal.tsum_mul_left]
          rw [ENNReal.tsum_mul_right]

private lemma tsum_fin_exp_sq_eq (d : ℕ) (a : ℝ) :
    (∑' z : Fin d → ℤ, ENNReal.ofReal (Real.exp (-a * ∑ i : Fin d, (z i : ℝ) ^ 2))) =
      (∑' k : ℤ, ENNReal.ofReal (Real.exp (-a * (k : ℝ) ^ 2))) ^ d := by
  rw [← tsum_fin_prod (fun k : ℤ => ENNReal.ofReal (Real.exp (-a * (k : ℝ) ^ 2))) d]
  refine tsum_congr fun z => ?_
  rw [Finset.mul_sum, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]

private lemma tsum_fin_exp_sq_ne_zero (d : ℕ) (a : ℝ) :
    (∑' z : Fin d → ℤ, ENNReal.ofReal (Real.exp (-a * ∑ i : Fin d, (z i : ℝ) ^ 2))) ≠ 0 := by
  have h1 : (1 : ℝ≥0∞) ≤
      ∑' z : Fin d → ℤ, ENNReal.ofReal (Real.exp (-a * ∑ i : Fin d, (z i : ℝ) ^ 2)) := by
    have h0 : ENNReal.ofReal (Real.exp (-a * ∑ i : Fin d, (((0 : Fin d → ℤ) i : ℤ) : ℝ) ^ 2)) = 1 := by
      simp
    exact h0.symm.le.trans (ENNReal.le_tsum
      (f := fun z : Fin d → ℤ => ENNReal.ofReal (Real.exp (-a * ∑ i : Fin d, (z i : ℝ) ^ 2)))
      (0 : Fin d → ℤ))
  intro h
  rw [h] at h1
  exact not_le.2 zero_lt_one h1

private lemma tsum_fin_exp_sq_ne_top (d : ℕ) {a : ℝ} (ha : 0 < a) :
    (∑' z : Fin d → ℤ, ENNReal.ofReal (Real.exp (-a * ∑ i : Fin d, (z i : ℝ) ^ 2))) ≠ ⊤ := by
  rw [tsum_fin_exp_sq_eq]
  have hq0 : 0 < Real.exp (-a) := Real.exp_pos (-a)
  have hq1 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hbase_nn : 0 ≤ 1 + 2 * Real.exp (-a) / (1 - Real.exp (-a)) := by
    have : 0 ≤ 2 * Real.exp (-a) / (1 - Real.exp (-a)) := div_nonneg (by positivity) (by linarith)
    linarith
  have hle : (∑' k : ℤ, ENNReal.ofReal (Real.exp (-a * (k : ℝ) ^ 2))) ^ d ≤
      ENNReal.ofReal ((1 + 2 * Real.exp (-a) / (1 - Real.exp (-a))) ^ d) := by
    rw [ENNReal.ofReal_pow hbase_nn d]
    exact pow_le_pow_left' (tsum_int_exp_sq_le ha) d
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

/-! ## Scaled `ℤ^16` basis `bZ16` and its smoothness -/

/-- Scaled standard basis `(1 / 8) ℤ^16` in `ℝ^16`. -/
def bZ16 : Fin 16 → U11H3.Vn 16 :=
  fun i => (1 / 8 : ℝ) • U11M6.bEx i

/-- Linear independence of `bZ16`. -/
theorem bZ16_li : LinearIndependent ℝ bZ16 := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hli := Fintype.linearIndependent_iff.1
    (U11M6.bEx_li : LinearIndependent ℝ (U11M6.bEx : Fin 16 → U11H3.Vn 16))
    (fun j => g j * (1 / 8 : ℝ))
    (by
      rw [← hg]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [bZ16, smul_smul]) i
  have hli' : g i * (1 / 8 : ℝ) = 0 := hli
  linarith

private lemma bZ16_latPt_apply (z : Fin 16 → ℤ) (i : Fin 16) :
    U11H3.latPt bZ16 z i = (1 / 8 : ℝ) * (z i : ℝ) := by
  have h1 : U11H3.latPt bZ16 z = (1 / 8 : ℝ) • U11H3.latPt U11M6.bEx z := by
    unfold U11H3.latPt bZ16
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm]
  rw [h1, PiLp.smul_apply, smul_eq_mul, U11M6.latPt_apply]

/-- Dual-mass smoothness of `bZ16 = (1 / 8) ℤ^16` at width `1 / 2` and level `1 / 100`. -/
theorem smooth_bZ16 : U11H3.Smooth (1 / 100) bZ16 (1 / 2) := by
  unfold U11H3.Smooth U11H3.dualMass
  let toDualZ : (Fin 16 → ℤ) → U11H3.Vn 16 :=
    fun z => WithLp.toLp 2 (fun i => (8 : ℝ) * (z i : ℝ))
  let ofDualZ : {w : U11H3.Vn 16 // w ∈ U11H3.dualSet bZ16 ∧ w ≠ 0} → (Fin 16 → ℤ) :=
    fun w i => Classical.choose (w.2.1.2 i)
  have hto_of : ∀ w : {w : U11H3.Vn 16 // w ∈ U11H3.dualSet bZ16 ∧ w ≠ 0},
      toDualZ (ofDualZ w) = w.1 := by
    intro w
    ext i
    have hz := Classical.choose_spec (w.2.1.2 i)
    have hinn : ⟪w.1, bZ16 i⟫ = (1 / 8 : ℝ) * w.1 i := by
      unfold bZ16 U11M6.bEx
      rw [real_inner_smul_right, real_inner_comm, EuclideanSpace.inner_single_left]
      simp
    change (8 : ℝ) * (ofDualZ w i : ℝ) = w.1 i
    have hz' : (1 / 8 : ℝ) * w.1 i = (ofDualZ w i : ℝ) := hinn.symm.trans hz
    linarith
  have hof_inj : Function.Injective ofDualZ := by
    intro w1 w2 h
    apply Subtype.ext
    rw [← hto_of w1, ← hto_of w2, h]
  have hof_ne0 : ∀ w, ofDualZ w ≠ 0 := by
    intro w h0
    apply w.2.2
    rw [← hto_of w, h0]
    ext i
    simp [toDualZ]
  have hnorm_toDualZ : ∀ z : Fin 16 → ℤ,
      -π * (1 / 2 : ℝ) ^ 2 * ‖toDualZ z‖ ^ 2 = -(16 * π) * ∑ i : Fin 16, (z i : ℝ) ^ 2 := by
    intro z
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : Fin 16, ‖toDualZ z i‖ ^ 2 = 64 * ∑ i : Fin 16, (z i : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.norm_eq_abs]
      change |(8 : ℝ) * (z i : ℝ)| ^ 2 = 64 * (z i : ℝ) ^ 2
      rw [sq_abs]
      ring
    rw [hsum]
    ring
  have hle_sum :
      1 + ∑' w : {w : U11H3.Vn 16 // w ∈ U11H3.dualSet bZ16 ∧ w ≠ 0},
          ENNReal.ofReal (Real.exp (-π * (1 / 2 : ℝ) ^ 2 * ‖w.1‖ ^ 2)) ≤
        ∑' z : Fin 16 → ℤ, ENNReal.ofReal (Real.exp (-(16 * π) * ∑ i : Fin 16, (z i : ℝ) ^ 2)) := by
    rw [ENNReal.tsum_eq_add_tsum_ite (0 : Fin 16 → ℤ)]
    have hz0 : ENNReal.ofReal (Real.exp (-(16 * π) * ∑ i : Fin 16, (((0 : Fin 16 → ℤ) i : ℤ) : ℝ) ^ 2)) = 1 := by
      simp
    rw [hz0]
    refine add_le_add le_rfl ?_
    refine ENNReal.summable.tsum_le_tsum_of_inj ofDualZ hof_inj (fun _ _ => zero_le)
      (fun w => ?_) ENNReal.summable
    rw [← hnorm_toDualZ (ofDualZ w), hto_of w]
    simp [hof_ne0 w]
  set q : ℝ := Real.exp (-(16 * π))
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have h16pi : 0 < 16 * Real.pi := by linarith
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow : (2 : ℝ) ^ 16 ≤ Real.exp (16 * Real.pi) := by
    calc (2 : ℝ) ^ 16
        ≤ (Real.exp 1) ^ 16 := pow_le_pow_left₀ (by norm_num) h2e 16
      _ = Real.exp (((16 : ℕ) : ℝ) * 1) := (Real.exp_nat_mul 1 16).symm
      _ = Real.exp 16 := by norm_num
      _ ≤ Real.exp (16 * Real.pi) := Real.exp_le_exp.2 (by linarith)
  have hq_le : q ≤ 1 / 65536 := by
    have hq_inv : q = (Real.exp (16 * Real.pi))⁻¹ := Real.exp_neg (16 * Real.pi)
    rw [hq_inv, one_div]
    exact inv_anti₀ (by norm_num) (by norm_num at hpow ⊢; linarith)
  have hfrac : 2 * q / (1 - q) ≤ 1 / 10000 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hbase_nn : 0 ≤ 1 + 2 * q / (1 - q) := by
    have : 0 ≤ 2 * q / (1 - q) := div_nonneg (by positivity) (by linarith)
    linarith
  have hpow16 : (1 + 2 * q / (1 - q)) ^ 16 ≤ 1 + 1 / 100 := by
    calc (1 + 2 * q / (1 - q)) ^ 16
        ≤ (1 + 1 / 10000 : ℝ) ^ 16 := pow_le_pow_left₀ hbase_nn (by linarith) 16
      _ ≤ 1 + 1 / 100 := by norm_num
  have htotal :
      ∑' z : Fin 16 → ℤ, ENNReal.ofReal (Real.exp (-(16 * π) * ∑ i : Fin 16, (z i : ℝ) ^ 2)) ≤
        1 + ENNReal.ofReal (1 / 100) := by
    rw [tsum_fin_exp_sq_eq]
    calc (∑' k : ℤ, ENNReal.ofReal (Real.exp (-(16 * π) * (k : ℝ) ^ 2))) ^ 16
        ≤ (ENNReal.ofReal (1 + 2 * q / (1 - q))) ^ 16 :=
          pow_le_pow_left' (tsum_int_exp_sq_le h16pi) 16
      _ = ENNReal.ofReal ((1 + 2 * q / (1 - q)) ^ 16) := (ENNReal.ofReal_pow hbase_nn 16).symm
      _ ≤ ENNReal.ofReal (1 + 1 / 100) := ENNReal.ofReal_le_ofReal hpow16
      _ = 1 + ENNReal.ofReal (1 / 100) := by
          rw [ENNReal.ofReal_add zero_le_one (by norm_num), ENNReal.ofReal_one]
  exact (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).1 (hle_sum.trans htotal)

/-- Sublattice smoothness of `bZ16` at width `1 / 2` and level `U11N18.epsSmNV = 1 / 100`. -/
theorem smoothAt_bZ16 :
    U11H2.SmoothAt U11N18.epsSmNV (1 / 2) (Submodule.span ℤ (Set.range bZ16)) :=
  smoothAt_of_smooth (by unfold U11N18.epsSmNV; norm_num) (by norm_num) smooth_bZ16

/-- The smoothness error `U11H2.epsP epsSmNV 16` is at most `1 / 3`. -/
theorem epsP_epsSmNV_le_third : U11H2.epsP U11N18.epsSmNV 16 ≤ 1 / 3 := by
  unfold U11H2.epsP U11N18.epsSmNV
  norm_num

/-! ## Concrete `U11N21.Data 16 2` backed by `U11N18.exExpOffset u0` -/

/-- The zero slot datum in dimensions `(16, 2)`: `ip = 0`, `T = 0`, `m = 0`. -/
private def slotDataZ16 : U11H3.SlotData 16 2 := U11N19.zeroSlotData 16 2

private lemma noiseDens_Z16_eq :
    U11H3.noiseDens slotDataZ16 (fun _ => 1) 0 =
      ∑' k : Fin 2 → ℤ, ENNReal.ofReal (Real.exp (-π * ∑ j : Fin 2, (k j : ℝ) ^ 2)) := by
  unfold U11H3.noiseDens
  refine tsum_congr fun k => ?_
  apply congrArg ENNReal.ofReal
  apply congrArg Real.exp
  apply congrArg (-π * ·)
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [slotDataZ16, U11N19.zeroSlotData, U11H3.SlotData.rate, U11H3.liftVec]

private lemma noiseDens_Z16_ne_zero : U11H3.noiseDens slotDataZ16 (fun _ => 1) 0 ≠ 0 := by
  rw [noiseDens_Z16_eq]
  exact tsum_fin_exp_sq_ne_zero 2 π

private lemma noiseDens_Z16_ne_top : U11H3.noiseDens slotDataZ16 (fun _ => 1) 0 ≠ ⊤ := by
  rw [noiseDens_Z16_eq]
  exact tsum_fin_exp_sq_ne_top 2 Real.pi_pos

private lemma expDens_Z16_eq {σ : ℝ} (hσ : 0 < σ) :
    U11H3.expDens slotDataZ16 σ (fun _ => 1) bZ16 0 0 =
      (∑' k : Fin 2 → ℤ, ENNReal.ofReal (Real.exp (-π * ∑ j : Fin 2, (k j : ℝ) ^ 2))) *
      (∑' z : Fin 16 → ℤ,
        ENNReal.ofReal (Real.exp (-(π * (8 * σ)⁻¹ ^ 2) * ∑ i : Fin 16, (z i : ℝ) ^ 2))) := by
  unfold U11H3.expDens U11H3.fiberMass
  have hterm : ∀ (k : Fin 2 → ℤ) (z : Fin 16 → ℤ),
      ENNReal.ofReal (Real.exp (-π * ‖slotDataZ16.J (0 + σ⁻¹ • U11H3.latPt bZ16 z) +
          U11H3.yvec 16 (U11H3.noiseVec (fun _ => 1) (U11H3.liftVec 0 k))‖ ^ 2)) =
        ENNReal.ofReal (Real.exp (-π * ∑ j : Fin 2, (k j : ℝ) ^ 2)) *
        ENNReal.ofReal (Real.exp (-(π * (8 * σ)⁻¹ ^ 2) * ∑ i : Fin 16, (z i : ℝ) ^ 2)) := by
    intro k z
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply congrArg ENNReal.ofReal
    apply congrArg Real.exp
    rw [U11H3.norm_sq_J_add_yvec, zero_add]
    have hip0 : slotDataZ16.ip (σ⁻¹ • U11H3.latPt bZ16 z) = 0 := rfl
    rw [hip0, sub_zero]
    have hnorm_k : ‖U11H3.noiseVec (fun _ => 1) (U11H3.liftVec 0 k)‖ ^ 2 =
        ∑ j : Fin 2, (k j : ℝ) ^ 2 := by
      rw [U11H3.norm_sq_Rn]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [U11H3.noiseVec, U11H3.liftVec]
    have hnorm_z : ‖σ⁻¹ • U11H3.latPt bZ16 z‖ ^ 2 =
        (8 * σ)⁻¹ ^ 2 * ∑ i : Fin 16, (z i : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [PiLp.smul_apply, smul_eq_mul, bZ16_latPt_apply, Real.norm_eq_abs, sq_abs]
      have hσne : σ ≠ 0 := hσ.ne'
      field_simp
    rw [hnorm_k, hnorm_z]
    ring
  simp_rw [hterm, ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right]

private lemma expDens_Z16_ne_zero {σ : ℝ} (hσ : 0 < σ) :
    U11H3.expDens slotDataZ16 σ (fun _ => 1) bZ16 0 0 ≠ 0 := by
  rw [expDens_Z16_eq hσ]
  exact mul_ne_zero (tsum_fin_exp_sq_ne_zero 2 π)
    (tsum_fin_exp_sq_ne_zero 16 (π * (8 * σ)⁻¹ ^ 2))

private lemma expDens_Z16_ne_top {σ : ℝ} (hσ : 0 < σ) :
    U11H3.expDens slotDataZ16 σ (fun _ => 1) bZ16 0 0 ≠ ⊤ := by
  rw [expDens_Z16_eq hσ]
  have ha : 0 < π * (8 * σ)⁻¹ ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos (inv_pos.2 (by positivity)))
  exact ENNReal.mul_ne_top (tsum_fin_exp_sq_ne_top 2 Real.pi_pos)
    (tsum_fin_exp_sq_ne_top 16 ha)

private lemma accProb_const_one {S : Type*} [MeasurableSpace S] {m : ℕ}
    (P : Measure S) [IsProbabilityMeasure P] :
    U11H3.accProb (m := m) P (fun _ => (1 : ℝ)) = 1 := by
  unfold U11H3.accProb
  rw [integral_const, probReal_univ, smul_eq_mul, mul_one]

private lemma expLaw_Z16_prob {σ : ℝ} (hσ : 0 < σ) :
    IsProbabilityMeasure (U11H3.expLaw (Measure.dirac ())
      (U11H3.expDens slotDataZ16 σ (fun _ => 1) bZ16 0 0)⁻¹
      slotDataZ16 σ (fun _ => 1) bZ16 (fun _ => 0) (fun _ => 0)) := by
  have hZ0 : ∫⁻ _ : Unit, U11H3.expDens slotDataZ16 σ (fun _ => 1) bZ16 0 0
      ∂(Measure.dirac ()) ≠ 0 := by
    rw [lintegral_dirac]; exact expDens_Z16_ne_zero hσ
  have hZtop : ∫⁻ _ : Unit, U11H3.expDens slotDataZ16 σ (fun _ => 1) bZ16 0 0
      ∂(Measure.dirac ()) ≠ ⊤ := by
    rw [lintegral_dirac]; exact expDens_Z16_ne_top hσ
  have hp := isProbabilityMeasure_expLaw_inv (Measure.dirac ()) slotDataZ16
    σ (fun _ => 1) bZ16 (pa := fun _ => 0) (bt := fun _ => 0) hZ0 hZtop
  rwa [lintegral_dirac] at hp

private lemma noiseLaw_Z16_prob :
    IsProbabilityMeasure (U11H3.noiseLaw (Measure.dirac ())
      (U11H3.noiseDens slotDataZ16 (fun _ => 1) 0)⁻¹
      slotDataZ16 (fun _ => 1) (fun _ => 0)) := by
  have hZ0 : ∫⁻ _ : Unit, U11H3.noiseDens slotDataZ16 (fun _ => 1) 0
      ∂(Measure.dirac ()) ≠ 0 := by
    rw [lintegral_dirac]; exact noiseDens_Z16_ne_zero
  have hZtop : ∫⁻ _ : Unit, U11H3.noiseDens slotDataZ16 (fun _ => 1) 0
      ∂(Measure.dirac ()) ≠ ⊤ := by
    rw [lintegral_dirac]; exact noiseDens_Z16_ne_top
  have hp := isProbabilityMeasure_noiseLaw_inv (Measure.dirac ()) slotDataZ16
    (fun _ => 1) (bt := fun _ => 0) hZ0 hZtop
  rwa [lintegral_dirac] at hp

private lemma FLam_const_one {n N : ℕ} (E : U11M6.Exp n N) (μ l : ℝ) (hΦ : ∀ y, E.Φ0 y = 1) :
    U11N18.FLam E μ l = 1 := by
  have hnum : U11N18.FnumLam E μ l = U11N18.FdenLam E μ l := by
    unfold U11N18.FnumLam U11N18.FdenLam
    simp_rw [hΦ, one_mul]
  rw [U11N18.FLam, hnum, div_self (U11N18.FdenLam_pos E μ l).ne']

/-- Concrete pure-noise comparison data `U11N21.Data 16 2` backed by `U11N18.exExpOffset u0`
and the scaled integer lattice `bZ16 = (1 / 8) ℤ^16`. -/
def dataZ16 (u0 : U11G.VS 16) : Data 16 2 where
  E := U11N18.exExpOffset u0
  D := fun _ => slotDataZ16
  hD_ip := fun _ _ _ => rfl
  bX := bZ16
  hbX := bZ16_li
  Pair := Unit
  ν := Measure.dirac ()
  pa := fun _ => 0
  bt := fun _ => 0
  hpa := measurable_const
  hbt := measurable_const
  χ := fun _ _ => 1
  hχ := fun _ _ _ => one_pos
  φ := fun _ => 1
  hφ := measurable_const
  hφ0 := fun _ => zero_le_one
  hφ1 := fun _ => le_rfl
  K := fun _ l => (U11H3.expDens slotDataZ16 (Real.exp l * (U11N18.exExpOffset u0).σ0)
    (fun _ => 1) bZ16 0 0)⁻¹
  K0 := fun _ => (U11H3.noiseDens slotDataZ16 (fun _ => 1) 0)⁻¹
  hP := fun _ _ l _ => expLaw_Z16_prob (mul_pos (Real.exp_pos l) (U11N18.exExpOffset u0).hσ0)
  hP0 := fun _ _ => noiseLaw_Z16_prob
  hF_eq := fun μ _ l _ => by
    haveI := expLaw_Z16_prob (mul_pos (Real.exp_pos l) (U11N18.exExpOffset u0).hσ0)
    exact (FLam_const_one (U11N18.exExpOffset u0) μ l (fun _ => rfl)).trans
      (accProb_const_one _).symm
  hF0_eq := fun μ _ => by
    haveI := noiseLaw_Z16_prob
    have h : U11H3.accProb (m := (U11N18.exExpOffset u0).m) (U11H3.noiseLaw (Measure.dirac ())
        (U11H3.noiseDens slotDataZ16 (fun _ => 1) 0)⁻¹ slotDataZ16 (fun _ => 1) (fun _ => 0))
        (fun _ => (1 : ℝ)) = 1 := accProb_const_one _
    have h0 : (U11N18.exExpOffset u0).lnF0 μ = 0 := rfl
    rw [h0, h, Real.log_one]

/-! ## Examples on the `ℤ` lattice of `U11N18_NonVac` -/

/-- Example for the smoothness bridge `smooth_of_smoothAt` and `smoothAt_of_smooth` on the
concrete lattice `bZ16 = (1 / 8) ℤ^16`. -/
theorem nonvac_smooth_bridge :
    U11H2.SmoothAt U11N18.epsSmNV (1 / 2) (Submodule.span ℤ (Set.range bZ16)) ∧
    U11H3.Smooth (U11H2.epsP U11N18.epsSmNV 16) bZ16 (1 / 2) :=
  ⟨smoothAt_bZ16,
   smooth_of_smoothAt (by unfold U11N18.epsSmNV; norm_num) (by norm_num) smoothAt_bZ16⟩

/-- Example for `Prop209cStmt`, `expProp209cEnd_of_data`, `expProp209cSeg_of_data`,
`slotModel_prop209c_of_data`, `i_prop209c_of_data`, `prop209c_of_data`, `prop209c_of_smoothAt`,
and `prop209c_of_expSmoothSub` on the concrete `ℤ` instance (`U11N15.latZ`, `U11N18.familyZ16`,
`U11N18.exExpOffset`) of `U11N18_NonVac`. -/
theorem nonvac_Z_prop209c
    (hF : U11H3.Fact23a) (hLI : U11H3.LinearImages)
    (u : Fin 1 → U11G.VS 16) (j : Fin 1) :
    let S := dataZ16 (u j)
    let ε' := U11H2.epsP U11N18.epsSmNV 16
    Prop209cStmt S 1 (1 : ℝ) ε' ∧
    (U11N11.slotModel_of_experiment S.E
      (U11N18.exExpOffset_DerivF (u j))
      (U11N18.exExpOffset_EGE (u j))
      (U11N18.exExpOffset_KG (u j))).Prop209c (1 : ℝ) ε' ∧
    U11N4.I_Prop209c True (1 : ℝ) ε' (U11N18.lnFendOfExp S.E 1)
      (fun b => S.E.lnF0 (U11N4.NearOrthModel.mu (N := 2) b)) ∧
    U11N18.ExpLink U11N18.familyZ16 U11N18.EF_Z16
      (fun _ _ _ j' u' => U11N18.exExpOffset_DerivF (u' j'))
      (fun _ _ _ j' u' => U11N18.exExpOffset_EGE (u' j'))
      (fun _ _ _ j' u' => U11N18.exExpOffset_KG (u' j')) := by
  intro S ε'
  have hε0 : 0 ≤ U11N18.epsSmNV := by unfold U11N18.epsSmNV; norm_num
  have hε'0 : 0 ≤ ε' := by
    unfold ε' U11H2.epsP U11N18.epsSmNV
    norm_num
  have hε'3 : ε' ≤ 1 / 3 := epsP_epsSmNV_le_third
  have hSS : U11N18.ExpSmoothSub S.E 1 U11N18.epsSmNV :=
    U11N18.exExpOffset_smoothSub (u j) U11N18.epsSmNV
  have hmain : Prop209cStmt S 1 (1 : ℝ) ε' := by
    simpa only [Nat.cast_one] using
      prop209c_of_expSmoothSub hF hLI S hSS hε0 hε'3 one_pos (fun _ => smoothAt_bZ16) smoothAt_bZ16
  have hsm3 : U11H3.Smooth ε' S.bX (1 / 2) :=
    smooth_of_smoothAt hε0 (by norm_num) smoothAt_bZ16
  have hseg : (U11N11.slotModel_of_experiment S.E
      (U11N18.exExpOffset_DerivF (u j))
      (U11N18.exExpOffset_EGE (u j))
      (U11N18.exExpOffset_KG (u j))).Prop209c (1 : ℝ) ε' :=
    slotModel_prop209c_of_data (cb := Real.sqrt 2) (s_seg := 1 / 2) hF hLI S
      (U11N18.exExpOffset_DerivF (u j))
      (U11N18.exExpOffset_EGE (u j))
      (U11N18.exExpOffset_KG (u j))
      Nat.cast_one (Real.sqrt_pos.2 (by norm_num)) hSS.2.1 hε'0 hε'3
      (by norm_num) (half_le_div_sqrt_two zero_le_one) (fun _ => hsm3)
  have hi : U11N4.I_Prop209c True (1 : ℝ) ε' (U11N18.lnFendOfExp S.E 1)
      (fun b => S.E.lnF0 (U11N4.NearOrthModel.mu (N := 2) b)) :=
    i_prop209c_of_data (cb := Real.sqrt 2) (s_end := 1 / 2) hF hLI S True Nat.cast_one
      (Real.sqrt_pos.2 (by norm_num)) hSS.2.1
      hε'0 hε'3 one_pos (by norm_num) (half_le_div_sqrt_two zero_le_one) hsm3
  have hlink : U11N18.ExpLink U11N18.familyZ16 U11N18.EF_Z16
      (fun _ _ _ j' u' => U11N18.exExpOffset_DerivF (u' j'))
      (fun _ _ _ j' u' => U11N18.exExpOffset_EGE (u' j'))
      (fun _ _ _ j' u' => U11N18.exExpOffset_KG (u' j')) := by
    intro r S' i j' u' _
    dsimp only [U11N18.EF_Z16, U11N18.familyZ16]
    refine ⟨U11N18.exExpOffset_slotModel_Θ (u' j'), ?_, U11N18.exExpOffset_slotEmb_u0 (u' j')⟩
    rw [U11N18.exExpOffset_slotModel_A (u' j'), map_zero]
  exact ⟨hmain, hseg, hi, hlink⟩

/-! ## Failing cases demonstrating necessity of the hypotheses -/

/-- Failing case 1: shifting `lnF0` to the constant `10` (violating `hF0_eq`) causes both
`U11N18.ExpProp209cEnd` and `U11N18.ExpProp209cSeg` to fail at `m' = 1` for every `ε' ≤ 1 / 3`. -/
theorem failing_prop209c_shifted_lnF0 {ε' : ℝ} (hε' : ε' ≤ 1 / 3) :
    let E' : U11M6.Exp 16 2 := { U11M6.exExp with lnF0 := fun _ => 10 }
    ¬ U11N18.ExpProp209cEnd E' 1 1 ε' ∧ ¬ U11N18.ExpProp209cSeg E' 1 ε' := by
  intro E'
  constructor
  · exact U11N18.failing_exExp_prop209c_shifted (by linarith)
  · intro hseg
    have h0 := hseg trivial 0 ⟨le_rfl, (hh_pos_of_exp E').le⟩
    have hln : E'.lnF 0 = 0 := by
      rw [← U11N18.lnFLam_zero E' 0]
      exact U11N18.lnFLam_const E' 0 0 (fun _ => rfl)
    rw [hln] at h0
    change |(0 : ℝ) - 10| ≤ 3 * 1 * ε' at h0
    norm_num at h0
    linarith

/-- Coarse lattice basis `100 ℤ^16` in `ℝ^16`. -/
def bCoarse : Fin 16 → U11H3.Vn 16 :=
  fun i => (100 : ℝ) • U11M6.bEx i

/-- Failing case 2: the coarse lattice `bCoarse = 100 ℤ^16` violates both
`U11H3.Smooth (1 / 3) bCoarse (1 / 2)` and
`U11H2.SmoothAt (1 / 100) (1 / 2) (span_ℤ (range bCoarse))`. -/
theorem failing_smooth_coarse_lattice :
    ¬ U11H3.Smooth (1 / 3) bCoarse (1 / 2) ∧
    ¬ U11H2.SmoothAt U11N18.epsSmNV (1 / 2) (Submodule.span ℤ (Set.range bCoarse)) := by
  have hnot3 : ¬ U11H3.Smooth (1 / 3) bCoarse (1 / 2) := by
    intro hsm
    let w0 : U11H3.Vn 16 := (1 / 100 : ℝ) • EuclideanSpace.single (0 : Fin 16) (1 : ℝ)
    have hw0_ne : w0 ≠ 0 := by
      intro h
      have h0 := congrArg (fun v : U11H3.Vn 16 => v 0) h
      simp only [w0, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ite_true, mul_one,
        PiLp.zero_apply] at h0
      norm_num at h0
    have hw0_dual : w0 ∈ U11H3.dualSet bCoarse := by
      refine ⟨?_, fun i => ?_⟩
      · have hrepr : w0 = (1 / 10000 : ℝ) • bCoarse 0 := by
          change (1 / 100 : ℝ) • U11M6.bEx 0 = (1 / 10000 : ℝ) • ((100 : ℝ) • U11M6.bEx 0)
          rw [smul_smul]
          congr 1
          norm_num
        rw [hrepr]
        exact Submodule.smul_mem _ (1 / 10000 : ℝ) (Submodule.subset_span ⟨0, rfl⟩)
      · by_cases hi : i = 0
        · subst hi
          refine ⟨1, ?_⟩
          simp only [w0, bCoarse, U11M6.bEx, real_inner_smul_left, real_inner_smul_right,
            EuclideanSpace.inner_single_left, PiLp.single_apply, ite_true, map_one, one_mul,
            Int.cast_one]
          norm_num
        · refine ⟨0, ?_⟩
          simp [w0, bCoarse, U11M6.bEx, real_inner_smul_left, real_inner_smul_right,
            EuclideanSpace.inner_single_left, PiLp.single_apply, hi, Ne.symm hi]
    have hnorm : ‖w0‖ ^ 2 = (1 / 100 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single (0 : Fin 16)]
      · simp [w0, PiLp.single_apply, Real.norm_eq_abs, sq_abs]
      · intro i _ hi
        simp [w0, PiLp.single_apply, hi]
      · intro h0
        exact absurd (Finset.mem_univ (0 : Fin 16)) h0
    have hterm_le :
        ENNReal.ofReal (Real.exp (-π * (1 / 2 : ℝ) ^ 2 * ‖w0‖ ^ 2)) ≤ ENNReal.ofReal (1 / 3) :=
      (ENNReal.le_tsum
        (f := fun w : {w : U11H3.Vn 16 // w ∈ U11H3.dualSet bCoarse ∧ w ≠ 0} =>
          ENNReal.ofReal (Real.exp (-π * (1 / 2 : ℝ) ^ 2 * ‖w.1‖ ^ 2)))
        ⟨w0, hw0_dual, hw0_ne⟩).trans hsm
    have hreal : Real.exp (-π * (1 / 2 : ℝ) ^ 2 * ‖w0‖ ^ 2) ≤ 1 / 3 :=
      (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1 / 3)).1 hterm_le
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hexp_ge : (9999 / 10000 : ℝ) ≤ Real.exp (-π * (1 / 2 : ℝ) ^ 2 * ‖w0‖ ^ 2) := by
      have h1 : (9999 / 10000 : ℝ) ≤ Real.exp (-1 / 10000 : ℝ) := by
        linarith [Real.add_one_le_exp (-1 / 10000 : ℝ)]
      have h2 : (-1 / 10000 : ℝ) ≤ -π * (1 / 2 : ℝ) ^ 2 * ‖w0‖ ^ 2 := by
        rw [hnorm]
        linarith
      exact h1.trans (Real.exp_le_exp.2 h2)
    linarith
  refine ⟨hnot3, fun hsmAt => hnot3 ?_⟩
  have h1 := smooth_of_smoothAt (ε := U11N18.epsSmNV) (s := 1 / 2)
    (by unfold U11N18.epsSmNV; norm_num) (by norm_num) hsmAt
  exact h1.trans (ENNReal.ofReal_le_ofReal epsP_epsSmNV_le_third)

/-- Failing case 3: beyond `ε' = 1 / 3`, the logarithmic bound `3 m' ε'` fails even when the
density ratio is `(1 + ε') / (1 - ε')`. -/
theorem failing_prop209c_beyond_third :
    (199 / 200 : ℝ) ≤ (1 + 99 / 100) / (1 - 99 / 100) * (1 / 200) ∧
    (1 / 200 : ℝ) ≤ (1 + 99 / 100) / (1 - 99 / 100) * (199 / 200) ∧
    (199 / 200 : ℝ) + 1 / 200 = 1 ∧
    3 * (1 : ℝ) * (99 / 100) < |Real.log (199 / 200) - Real.log (1 / 200)| := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  have h : Real.log (199 / 200) - Real.log (1 / 200) = Real.log 199 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  rw [h, abs_of_pos (Real.log_pos (by norm_num))]
  have := U11H3.log_ratio_fails
  norm_num at this ⊢
  linarith

/-- Failing case 4: no continuous linear map `ip : VS n →L[ℝ] RN N` can satisfy the
slot-diagonalization relation `ip (ip* t)_j = m j * t_j` with a negative eigenvalue `m j < 0`. -/
theorem failing_slotData_neg_eigenvalue {n N : ℕ} (ip : U11G.VS n →L[ℝ] U11G.RN N)
    (m : Fin N → ℝ) (j : Fin N) (hj : m j < 0) :
    ¬ (∀ (t : U11G.RN N) (k : Fin N),
      ip (ContinuousLinearMap.adjoint ip t) k = m k * t k) := by
  intro hslot
  have hm : 0 ≤ m j := (slotDataOf ip m hslot).hm j
  linarith

end U11N21

end
