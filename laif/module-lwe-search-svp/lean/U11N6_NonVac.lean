import U11N6_Num

/-!
# Non-vacuity and failing cases for the truncation

The lattice `ℤ` in `ℝ^1`: the finite ball, a direct tail computation, and the truncation
statement with an explicit bound. A radius that is too small, and a negative radius, show that
the hypotheses on `t` and `ρ` cannot be dropped.
-/

open MeasureTheory Real

namespace U11N6

open U11M3

/-- The unit vector of `ℝ^1`. -/
noncomputable def e1 : En 1 := EuclideanSpace.single 0 1

/-- The basis of the lattice `ℤ` in `ℝ^1`. -/
noncomputable def bZ : Fin 1 → En 1 := fun _ => e1

/-- The lattice `ℤ` in `ℝ^1`. -/
noncomputable def LZ : Submodule ℤ (En 1) := MlweJ.lat bZ

lemma norm_e1 : ‖e1‖ = 1 := by simp [e1]

lemma e1_ne : e1 ≠ 0 := by
  intro h; have := norm_e1; rw [h] at this; simp at this

lemma isLat_LZ : IsLat LZ := by
  refine ⟨1, bZ, ?_, rfl⟩
  have : LinearIndependent ℝ bZ := by
    rw [linearIndependent_unique_iff]
    exact e1_ne
  exact this

lemma mem_LZ {x : En 1} : x ∈ LZ ↔ ∃ k : ℤ, x = (k : ℝ) • e1 := by
  unfold LZ MlweJ.lat bZ
  rw [Set.range_const, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k, by simp [Int.cast_smul_eq_zsmul]⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, by simp [Int.cast_smul_eq_zsmul]⟩

lemma norm_zsmul_e1 (k : ℤ) : ‖(k : ℝ) • e1‖ = |(k : ℝ)| := by
  rw [norm_smul, norm_e1]; simp

/-- The parametrisation of `ℤ` by integers. -/
noncomputable def zeqv : ℤ ≃ LZ :=
  Equiv.ofBijective (fun k : ℤ => (⟨(k : ℝ) • e1, mem_LZ.mpr ⟨k, rfl⟩⟩ : LZ))
    ⟨fun k k' h => by
        have h' : (k : ℝ) • e1 = (k' : ℝ) • e1 := congrArg Subtype.val h
        exact_mod_cast smul_left_injective ℝ e1_ne h',
      fun ⟨x, hx⟩ => by
        obtain ⟨k, rfl⟩ := mem_LZ.mp hx
        exact ⟨k, rfl⟩⟩

lemma zeqv_coe (k : ℤ) : ((zeqv k : LZ) : En 1) = (k : ℝ) • e1 := rfl

/-- The Gaussian weight of the integer `k`. -/
noncomputable def gz (k : ℤ) : ENNReal := ENNReal.ofReal (Real.exp (-π * (k : ℝ) ^ 2))

lemma gw_zk (k : ℤ) : gw 1 ((k : ℝ) • e1) = gz k := by
  simp [gw, gz, norm_zsmul_e1, sq_abs]

lemma tsum_LZ (G : En 1 → ENNReal) : ∑' x : LZ, G (x : En 1) = ∑' k : ℤ, G ((k : ℝ) • e1) :=
  (zeqv.tsum_eq (fun x : LZ => G (x : En 1))).symm

/-- A tail of the integer Gaussian weights is dominated by a multiple of the total weight when
it embeds injectively with a uniform loss factor. -/
lemma tail_gen (p : ℤ → Prop) [DecidablePred p] (φ : ℤ → ℤ) (hinj : ∀ k k', p k → p k' → φ k = φ k' → k = k')
    (c : ENNReal) (hpt : ∀ k, p k → gz k ≤ c * gz (φ k)) :
    ∑' k : ℤ, (if p k then gz k else 0) ≤ c * ∑' k : ℤ, gz k := by
  have hinj' : Function.Injective (fun k : {k : ℤ // p k} => φ k.1) := fun k k' h =>
    Subtype.ext (hinj _ _ k.2 k'.2 h)
  calc ∑' k : ℤ, (if p k then gz k else 0) = ∑' k : {k : ℤ // p k}, gz k.1 := by
        have h : ∀ k : ℤ, (if p k then gz k else 0) = {k : ℤ | p k}.indicator gz k := by
          intro k
          by_cases h : p k
          · simp only [Set.indicator, Set.mem_ofPred_eq, h, if_true]
          · simp only [Set.indicator, Set.mem_ofPred_eq, h, if_false]
        simp_rw [h]
        exact (tsum_subtype {k : ℤ | p k} gz).symm
    _ ≤ ∑' k : {k : ℤ // p k}, c * gz (φ k.1) := ENNReal.tsum_le_tsum fun k => hpt _ k.2
    _ = c * ∑' k : {k : ℤ // p k}, gz (φ k.1) := ENNReal.tsum_mul_left
    _ ≤ c * ∑' k : ℤ, gz k := by
        gcongr
        exact ENNReal.tsum_comp_le_tsum_of_injective hinj' gz

lemma gz_shift_le {k j : ℤ} (m : ℕ) (hj : (j : ℝ) ^ 2 + (2 * m - 1) ≤ (k : ℝ) ^ 2) :
    gz k ≤ ENNReal.ofReal (Real.exp (-π * (2 * m - 1))) * gz j := by
  unfold gz
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  nlinarith [Real.pi_pos]

lemma pos_tail (m : ℕ) (hm : 1 ≤ m) :
    ∑' k : ℤ, (if (m : ℤ) ≤ k then gz k else 0) ≤
      ENNReal.ofReal (Real.exp (-π * (2 * m - 1))) * ∑' k : ℤ, gz k := by
  refine tail_gen (fun k => (m : ℤ) ≤ k) (fun k => k - 1) (fun k k' _ _ h => by omega) _ ?_
  intro k hk
  refine gz_shift_le m ?_
  have : (m : ℝ) ≤ k := by exact_mod_cast hk
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  push_cast; nlinarith

lemma neg_tail (m : ℕ) (hm : 1 ≤ m) :
    ∑' k : ℤ, (if k ≤ -(m : ℤ) then gz k else 0) ≤
      ENNReal.ofReal (Real.exp (-π * (2 * m - 1))) * ∑' k : ℤ, gz k := by
  refine tail_gen (fun k => k ≤ -(m : ℤ)) (fun k => k + 1) (fun k k' _ _ h => by omega) _ ?_
  intro k hk
  refine gz_shift_le m ?_
  have : (k : ℝ) ≤ -(m : ℝ) := by exact_mod_cast hk
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  push_cast; nlinarith

open Classical in
/-- The integers of absolute value at least `m ≥ 1` carry at most `2 e^{-π (2m-1)}` of the
total Gaussian weight. -/
lemma gz_tail_le (m : ℕ) (hm : 1 ≤ m) :
    ∑' k : ℤ, (if (m : ℝ) ≤ |(k : ℝ)| then gz k else 0) ≤
      (2 * ENNReal.ofReal (Real.exp (-π * (2 * m - 1)))) * ∑' k : ℤ, gz k := by
  calc ∑' k : ℤ, (if (m : ℝ) ≤ |(k : ℝ)| then gz k else 0)
      ≤ ∑' k : ℤ, ((if (m : ℤ) ≤ k then gz k else 0) + (if k ≤ -(m : ℤ) then gz k else 0)) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        by_cases h : (m : ℝ) ≤ |(k : ℝ)|
        · rw [if_pos h]
          rcases le_abs'.mp h with h1 | h1
          · have : k ≤ -(m : ℤ) := by exact_mod_cast h1
            rw [if_pos this]; exact le_add_self
          · have : (m : ℤ) ≤ k := by exact_mod_cast h1
            rw [if_pos this]; exact le_self_add
        · rw [if_neg h]; exact zero_le
    _ = ∑' k : ℤ, (if (m : ℤ) ≤ k then gz k else 0) + ∑' k : ℤ, (if k ≤ -(m : ℤ) then gz k else 0) :=
        ENNReal.tsum_add
    _ ≤ _ := by
        rw [two_mul, add_mul]
        exact add_le_add (pos_tail m hm) (neg_tail m hm)

lemma gz_zero : gz 0 = 1 := by simp [gz]

lemma U_eq : dgRaw LZ 1 0 Set.univ = ∑' k : ℤ, gz k := by
  rw [dgRaw_univ]
  have := tsum_LZ (fun y => gw 1 (y + 0)) 
  simp only [add_zero] at this
  rw [show (∑' x : LZ, gw 1 ((x : En 1) + 0)) = ∑' x : LZ, gw 1 (x : En 1) by simp, this]
  exact tsum_congr fun k => gw_zk k

lemma dgRaw_LZ_apply {A : Set (En 1)} (hA : MeasurableSet A) :
    dgRaw LZ 1 0 A = ∑' k : ℤ, gz k * A.indicator 1 ((k : ℝ) • e1) := by
  rw [dgRaw_apply LZ 1 0 hA]
  have := tsum_LZ (fun y => gw 1 (y + 0) * A.indicator 1 (y + 0))
  simp only [add_zero] at this ⊢
  rw [this]
  exact tsum_congr fun k => by rw [gw_zk]

lemma one_le_U : 1 ≤ ∑' k : ℤ, gz k := by
  rw [← gz_zero]; exact ENNReal.le_tsum (0 : ℤ)

lemma exp_neg_pi_le_Bf : ENNReal.ofReal (Real.exp (-π)) ≤ ENNReal.ofReal (Bf 1) := by
  apply ENNReal.ofReal_le_ofReal
  rw [Bf_one]
  have h1 : (1 : ℝ) ≤ √(2 * π * Real.exp 1) := by
    rw [Real.le_sqrt' one_pos]
    have := Real.pi_gt_three
    have := Real.add_one_le_exp (1 : ℝ)
    nlinarith
  have := Real.exp_pos (-π)
  nlinarith

/-- The mass of `D_{ℤ,1}` outside the closed unit ball is at most `B(1)`, by direct
computation. -/
theorem LZ_tail : dgM LZ 1 0 (Metric.closedBall 0 1)ᶜ ≤ ENNReal.ofReal (Bf 1) := by
  obtain ⟨h0, htop⟩ := dgRaw_univ_pos_ne_top isLat_LZ one_pos (0 : En 1)
  have hm : MeasurableSet (Metric.closedBall (0 : En 1) 1)ᶜ :=
    Metric.isClosed_closedBall.measurableSet.compl
  have hU := U_eq
  have h2 : dgRaw LZ 1 0 (Metric.closedBall 0 1)ᶜ ≤
      (2 * ENNReal.ofReal (Real.exp (-π * (2 * (2 : ℕ) - 1)))) * dgRaw LZ 1 0 Set.univ := by
    rw [dgRaw_LZ_apply hm, hU]
    refine le_trans (ENNReal.tsum_le_tsum fun k => ?_) (gz_tail_le 2 (by norm_num))
    by_cases h : (2 : ℝ) ≤ |(k : ℝ)|
    · rw [if_pos (by exact_mod_cast h)]
      calc _ ≤ gz k * 1 := by gcongr; exact Set.indicator_le_self' (fun _ _ => zero_le) _
        _ = gz k := mul_one _
    · rw [if_neg (by exact_mod_cast h)]
      have : ((k : ℝ) • e1) ∉ (Metric.closedBall (0 : En 1) 1)ᶜ := by
        simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_not]
        rw [norm_zsmul_e1]
        have h2 : |(k : ℝ)| < 2 := not_le.mp h
        rw [← Int.cast_abs] at h2
        have h3 : |k| < 2 := by exact_mod_cast h2
        have h4 : |k| ≤ 1 := by omega
        rw [← Int.cast_abs]
        exact_mod_cast h4
      rw [Set.indicator_of_notMem this, mul_zero]
  rw [dgM_apply]
  calc (dgRaw LZ 1 0 Set.univ)⁻¹ * dgRaw LZ 1 0 (Metric.closedBall 0 1)ᶜ
      ≤ (dgRaw LZ 1 0 Set.univ)⁻¹ * ((2 * ENNReal.ofReal (Real.exp (-π * (2 * (2 : ℕ) - 1)))) *
          dgRaw LZ 1 0 Set.univ) := mul_le_mul_right h2 _
    _ = 2 * ENNReal.ofReal (Real.exp (-π * (2 * (2 : ℕ) - 1))) := by
        rw [mul_left_comm, ENNReal.inv_mul_cancel h0 htop, mul_one]
    _ ≤ ENNReal.ofReal (Real.exp (-π)) := by
        rw [show (2 : ENNReal) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        have h3 : Real.exp (-π * (2 * ((2 : ℕ) : ℝ) - 1)) = Real.exp (-π) * Real.exp (-(2 * π)) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        have h4 : 2 * Real.exp (-(2 * π)) ≤ 1 := by
          rw [Real.exp_neg]
          have : (2 : ℝ) ≤ Real.exp (2 * π) := by
            have := Real.add_one_le_exp (2 * π)
            nlinarith [Real.pi_gt_three]
          have hp : 0 < Real.exp (2 * π) := Real.exp_pos _
          rw [mul_inv_le_iff₀ hp]; linarith
        rw [h3]
        nlinarith [Real.exp_pos (-π), Real.exp_pos (-(2 * π))]
    _ ≤ ENNReal.ofReal (Bf 1) := exp_neg_pi_le_Bf

/-- The finite ball of the lattice `ℤ` of radius `1` has three points. -/
theorem ballFin_LZ : ballFin LZ 1 = {-e1, 0, e1} := by
  ext x
  rw [mem_ballFin isLat_LZ, mem_LZ]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨k, rfl⟩, h⟩
    rw [norm_zsmul_e1, ← Int.cast_abs] at h
    have h1 : |k| ≤ 1 := by exact_mod_cast h
    rw [abs_le] at h1
    have : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl | rfl
    · left; simp
    · right; left; simp
    · right; right; simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨-1, by simp⟩, by simp [norm_e1]⟩
    · exact ⟨⟨0, by simp⟩, by simp⟩
    · exact ⟨⟨1, by simp⟩, by simp [norm_e1]⟩

/-- The truncation statement for the lattice `ℤ` in `ℝ^1` with `σ = 1`, `t = 1` (radius `1`),
where the tail bound is replaced by the direct computation `LZ_tail`. -/
theorem trunc_spec_Z (hcond : I_sd_cond) (hpi : I_sd_pi) :
    ballFin LZ 1 = {-e1, 0, e1} ∧
    condLaw LZ 1 1 ((ballFin LZ 1 : Set (En 1))ᶜ) = 0 ∧
    sdM (dgM LZ 1 0) (condLaw LZ 1 1) ≤ Bf 1 ∧
    (∀ N : ℕ, sdM (Measure.pi fun _ : Fin N => dgM LZ 1 0)
        (Measure.pi fun _ : Fin N => condLaw LZ 1 1) ≤ N * Bf 1) ∧
    Bf 1 < 0.18 := by
  have h := trunc_of_tail hcond hpi isLat_LZ (σ := 1) (ρ := 1) (β := Bf 1) one_pos zero_le_one
    (Bf_nonneg zero_le_one) LZ_tail
  exact ⟨ballFin_LZ, condLaw_supp isLat_LZ 1 1, h.1, h.2, Bf_one_lt⟩

/-! ### Failing cases -/

lemma exp_neg_pi_ge : (0.0184 : ℝ) ≤ Real.exp (-π) := by
  have h1 : 1 - π / 8 ≤ Real.exp (-(π / 8)) := by
    have := Real.add_one_le_exp (-(π / 8)); linarith
  have h2 : (0.607 : ℝ) ≤ 1 - π / 8 := by
    have := Real.pi_lt_d4; linarith
  have h3 : (0.607 : ℝ) ^ 8 ≤ Real.exp (-(π / 8)) ^ 8 :=
    pow_le_pow_left₀ (by norm_num) (le_trans h2 h1) 8
  have h4 : Real.exp (-(π / 8)) ^ 8 = Real.exp (-π) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h4] at h3
  have : (0.0184 : ℝ) ≤ 0.607 ^ 8 := by norm_num
  linarith

lemma exp_neg_pi_lt : Real.exp (-π) < 1 / 23 := by
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) exp_pi_gt

lemma dgRaw_LZ_zero : dgRaw LZ 1 0 {0} = 1 := by
  rw [dgRaw_LZ_apply (measurableSet_singleton _)]
  rw [tsum_eq_single (0 : ℤ)]
  · simp [gz_zero]
  · intro k hk
    have : ((k : ℝ) • e1) ∉ ({0} : Set (En 1)) := by
      intro h
      have h' : (k : ℝ) • e1 = 0 := h
      rcases smul_eq_zero.mp h' with h1 | h1
      · exact hk (by exact_mod_cast h1)
      · exact e1_ne h1
    rw [Set.indicator_of_notMem this, mul_zero]

lemma dgM_LZ_zero : dgM LZ 1 0 {0} = (∑' k : ℤ, gz k)⁻¹ := by
  rw [dgM_apply, dgRaw_LZ_zero, U_eq, mul_one]

lemma U_ge : (1 + 2 * 0.0184 : ℝ) ≤ (∑' k : ℤ, gz k).toReal := by
  obtain ⟨_, htop⟩ := dgRaw_univ_pos_ne_top isLat_LZ one_pos (0 : En 1)
  rw [U_eq] at htop
  rw [← ENNReal.ofReal_le_iff_le_toReal htop]
  have h := ENNReal.sum_le_tsum ({0, 1, -1} : Finset ℤ) (f := gz)
  refine le_trans ?_ h
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have e1' : gz 1 = ENNReal.ofReal (Real.exp (-π)) := by simp [gz]
  have e2' : gz (-1) = ENNReal.ofReal (Real.exp (-π)) := by simp [gz]
  rw [gz_zero, e1', e2', show (1 : ENNReal) = ENNReal.ofReal 1 by simp,
    ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
    ← ENNReal.ofReal_add (by norm_num) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  linarith [exp_neg_pi_ge]

/-- With radius `0` (that is `t = 0`) the truncated law is far from `D_{ℤ,1}`: its distance is
at least `1/40`, yet below `1/2`, and `B(0)^1 = 0`. So the bound `B(t)^n` fails for `t` below
the threshold `1/√(2π)`. -/
theorem trunc_needs_tail (hcond : I_sd_cond) :
    1 / 40 ≤ sdM (dgM LZ 1 0) (condLaw LZ 1 0) ∧
    sdM (dgM LZ 1 0) (condLaw LZ 1 0) < 1 / 2 ∧
    Bf 0 ^ 1 = 0 ∧ ¬ sdM (dgM LZ 1 0) (condLaw LZ 1 0) ≤ Bf 0 ^ 1 := by
  haveI := dgM_prob isLat_LZ one_pos (0 : En 1)
  haveI := condLaw_prob isLat_LZ one_pos (le_refl (0 : ℝ))
  obtain ⟨h0, htop⟩ := dgRaw_univ_pos_ne_top isLat_LZ one_pos (0 : En 1)
  have hBf : Bf 0 ^ 1 = 0 := by simp [Bf]
  have hball : Metric.closedBall (0 : En 1) 0 = {0} := Metric.closedBall_zero
  have hU : (∑' k : ℤ, gz k) ≠ 0 := by rw [← U_eq]; exact h0
  have hUt : (∑' k : ℤ, gz k) ≠ ⊤ := by rw [← U_eq]; exact htop
  -- lower bound
  have hlow : 1 / 40 ≤ sdM (dgM LZ 1 0) (condLaw LZ 1 0) := by
    have hc : condLaw LZ 1 0 {0} = 1 := by
      simp only [condLaw, hball, Measure.smul_apply, smul_eq_mul]
      rw [Measure.restrict_apply (measurableSet_singleton _), Set.inter_self, dgM_LZ_zero]
      exact ENNReal.inv_mul_cancel (by simpa using hUt) (by simpa using hU)
    have h1 := abs_le_sdM (dgM LZ 1 0) (condLaw LZ 1 0) (measurableSet_singleton (0 : En 1))
    have hr1 : (condLaw LZ 1 0).real {0} = 1 := by simp [Measure.real, hc]
    have hr2 : (dgM LZ 1 0).real {0} = ((∑' k : ℤ, gz k).toReal)⁻¹ := by
      simp [Measure.real, dgM_LZ_zero, ENNReal.toReal_inv]
    have hUg := U_ge
    set u := (∑' k : ℤ, gz k).toReal with hu
    have hupos : 0 < u := by linarith
    have : 1 - u⁻¹ ≤ |(dgM LZ 1 0).real {0} - (condLaw LZ 1 0).real {0}| := by
      rw [hr1, hr2, abs_sub_comm]; exact le_abs_self _
    refine le_trans ?_ (le_trans this h1)
    rw [sub_eq_add_neg, ← sub_nonneg]
    have : u⁻¹ ≤ 1 / (1 + 2 * 0.0184) := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hUg
    nlinarith
  -- upper bound
  have hup : sdM (dgM LZ 1 0) (condLaw LZ 1 0) < 1 / 2 := by
    have hpos : 0 < dgM LZ 1 0 (Metric.closedBall 0 0) := dgM_ball_pos isLat_LZ one_pos le_rfl
    have h1 : sdM (dgM LZ 1 0) (condLaw LZ 1 0) ≤ (dgM LZ 1 0 (Metric.closedBall 0 0)ᶜ).toReal :=
      hcond (dgM LZ 1 0) (Metric.closedBall 0 0) Metric.isClosed_closedBall.measurableSet hpos
    have hm : MeasurableSet (Metric.closedBall (0 : En 1) 0)ᶜ :=
      Metric.isClosed_closedBall.measurableSet.compl
    have h2 : dgRaw LZ 1 0 (Metric.closedBall 0 0)ᶜ ≤
        (2 * ENNReal.ofReal (Real.exp (-π * (2 * (1 : ℕ) - 1)))) * dgRaw LZ 1 0 Set.univ := by
      rw [dgRaw_LZ_apply hm, U_eq]
      refine le_trans (ENNReal.tsum_le_tsum fun k => ?_) (gz_tail_le 1 le_rfl)
      by_cases h : ((1 : ℕ) : ℝ) ≤ |(k : ℝ)|
      · rw [if_pos h]
        calc _ ≤ gz k * 1 := by gcongr; exact Set.indicator_le_self' (fun _ _ => zero_le) _
          _ = gz k := mul_one _
      · rw [if_neg h]
        have : ((k : ℝ) • e1) ∉ (Metric.closedBall (0 : En 1) 0)ᶜ := by
          simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_not]
          rw [norm_zsmul_e1]
          have h2 : |(k : ℝ)| < 1 := by simpa using not_le.mp h
          rw [← Int.cast_abs] at h2
          have h3 : |k| < 1 := by exact_mod_cast h2
          have h4 : |k| = 0 := by have := abs_nonneg k; omega
          have hk : k = 0 := abs_eq_zero.mp h4
          simp [hk]
        rw [Set.indicator_of_notMem this, mul_zero]
    have h3 : dgM LZ 1 0 (Metric.closedBall 0 0)ᶜ ≤ ENNReal.ofReal (2 * Real.exp (-π)) := by
      rw [dgM_apply]
      calc (dgRaw LZ 1 0 Set.univ)⁻¹ * dgRaw LZ 1 0 (Metric.closedBall 0 0)ᶜ
          ≤ (dgRaw LZ 1 0 Set.univ)⁻¹ * ((2 * ENNReal.ofReal (Real.exp (-π * (2 * (1 : ℕ) - 1)))) *
              dgRaw LZ 1 0 Set.univ) := mul_le_mul_right h2 _
        _ = 2 * ENNReal.ofReal (Real.exp (-π * (2 * (1 : ℕ) - 1))) := by
            rw [mul_left_comm, ENNReal.inv_mul_cancel h0 htop, mul_one]
        _ = ENNReal.ofReal (2 * Real.exp (-π)) := by
            rw [show (2 : ENNReal) = ENNReal.ofReal 2 by simp,
              ← ENNReal.ofReal_mul (by norm_num)]
            congr 2; push_cast; ring_nf
    have h4 := ENNReal.toReal_le_of_le_ofReal (by positivity) h3
    have := exp_neg_pi_lt
    linarith [lt_of_le_of_lt (le_trans h1 h4) (show 2 * Real.exp (-π) < 1 / 2 by linarith)]
  refine ⟨hlow, hup, hBf, ?_⟩
  rw [hBf]
  intro h
  linarith

/-- A negative radius gives an empty ball: the normalisation breaks and the truncated law is
the zero measure, not a probability measure. -/
theorem condLaw_not_prob_of_empty {n : ℕ} (L : Submodule ℤ (En n)) (σ : ℝ) {ρ : ℝ} (hρ : ρ < 0) :
    condLaw L σ ρ = 0 ∧ ¬ IsProbabilityMeasure (condLaw L σ ρ) := by
  have h : condLaw L σ ρ = 0 := by
    have : Metric.closedBall (0 : En n) ρ = ∅ := Metric.closedBall_eq_empty.mpr hρ
    simp [condLaw, this]
  refine ⟨h, fun hp => ?_⟩
  have := hp.measure_univ
  rw [h] at this
  simp at this

end U11N6
