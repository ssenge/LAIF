import Mathlib
import U11M7_Interface

/-!
# One run of the quantum step: short vectors outside a proper subspace

The numerical inequality and the derivation of the probability bound `0.15` for one run.
-/

open MeasureTheory Real
open scoped RealInnerProductSpace ENNReal

namespace U11M7

open U11M3

variable {P : MlweC.Par} [NeZero P.N]

lemma Bfun_one_le : Bfun 1 ≤ 1 / 4 := by
  unfold Bfun
  have hpi : π ≤ 3.15 := (Real.pi_lt_d2).le
  have he : Real.exp 1 ≤ 2.7182818286 := (Real.exp_one_lt_d9).le
  have hsq : √(2 * π * Real.exp 1) ≤ 4.2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have : 0 ≤ π := Real.pi_pos.le
    nlinarith [Real.exp_pos 1]
  have hexp : Real.exp (-π * 1 ^ 2) ≤ 1 / 20 := by
    have h3 : (3 : ℝ) ≤ π := Real.pi_gt_three.le
    have : Real.exp (-π * 1 ^ 2) ≤ Real.exp (-3) := Real.exp_le_exp.2 (by nlinarith)
    refine this.trans ?_
    rw [Real.exp_neg]
    have : (20 : ℝ) ≤ Real.exp 3 := by
      have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      have := pow_le_pow_left₀ (by norm_num) h1.le 3
      norm_num at this ⊢; linarith
    rw [inv_le_comm₀ (Real.exp_pos 3) (by norm_num)]
    simpa using this
  have h0 : 0 ≤ √(2 * π * Real.exp 1) := Real.sqrt_nonneg _
  have h1 : 0 ≤ Real.exp (-π * 1 ^ 2) := (Real.exp_pos _).le
  calc 1 * √(2 * π * Real.exp 1) * Real.exp (-π * 1 ^ 2) ≤ 4.2 * (1 / 20) := by
        rw [one_mul]; exact mul_le_mul hsq hexp h1 (by norm_num)
    _ ≤ 1 / 4 := by norm_num

lemma Bfun_one_nonneg : 0 ≤ Bfun 1 := by
  unfold Bfun; positivity

/-- The numerical inequality of the argument: `1 - 0.72 - B(1)^n - 3 f - 2^{-n} ≥ 0.15` for
`n ≥ 16`, `f ≤ 0.003`, `B(1) ≤ 1/4`. -/
lemma num_ineq {b f : ℝ} {n : ℕ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 4) (hf : f ≤ 0.003) (hn : 16 ≤ n) :
    0.15 ≤ 1 - 0.72 - b ^ n - (3 * f + ((1 : ℝ) / 2) ^ n) := by
  have h1 : b ^ n ≤ (1 / 4) ^ 16 :=
    (pow_le_pow_left₀ hb0 hb n).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn)
  have h2 : ((1 : ℝ) / 2) ^ n ≤ (1 / 2) ^ 16 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have h3 : ((1 : ℝ) / 4) ^ 16 ≤ 1 / 100 := by norm_num
  have h4 : ((1 : ℝ) / 2) ^ 16 ≤ 1 / 100 := by norm_num
  linarith

lemma rhoMass_eq_one_add {m : ℕ} (s : ℝ) (H : AddSubgroup (U11M2.Eu m)) :
    U11M2.rhoMass s H = 1 + ∑' y : {y : H // y ≠ 0}, ENNReal.ofReal (U11M2.rho s (y.1 : U11M2.Eu m)) := by
  unfold U11M2.rhoMass
  rw [ENNReal.tsum_eq_add_tsum_ite (0 : H)]
  congr 1
  · simpa using U11M2.rhoE_zero (m := m) s
  · have := tsum_subtype ({x : H | x ≠ 0}) (fun x : H => U11M2.rhoE s (x : U11M2.Eu m))
    have h2 : (∑' x : H, if x = 0 then (0 : ℝ≥0∞) else U11M2.rhoE s (x : U11M2.Eu m)) =
        ∑' x : H, ({x : H | x ≠ 0}).indicator (fun x : H => U11M2.rhoE s (x : U11M2.Eu m)) x := by
      refine tsum_congr fun x => ?_
      by_cases hx : x = 0 <;> simp [Set.indicator, hx]
    convert h2.trans this.symm
    rfl

/-- Scaling equivalence on the nonzero dual vectors. -/
noncomputable def dualNzEquiv {n : ℕ} {a : ℝ} (ha : a ≠ 0) (L : Submodule ℤ (En n)) :
    {y : dualSub L // y ≠ 0} ≃ {y : dualSub (smulSub a⁻¹ L) // y ≠ 0} where
  toFun y := ⟨⟨a • (y.1 : En n), by
      rw [mem_dualSub_smulSub (inv_ne_zero ha)]
      simpa [smul_smul, ha] using y.1.2⟩, by
      intro h
      have : a • (y.1 : En n) = 0 := congrArg Subtype.val h
      exact y.2 (Subtype.ext (by simpa [ha] using this))⟩
  invFun y := ⟨⟨a⁻¹ • (y.1 : En n), (mem_dualSub_smulSub (inv_ne_zero ha)).1 y.1.2⟩, by
      intro h
      have : a⁻¹ • (y.1 : En n) = 0 := congrArg Subtype.val h
      exact y.2 (Subtype.ext (by simpa [ha] using this))⟩
  left_inv y := by ext1; ext1; simp [smul_smul, ha]
  right_inv y := by ext1; ext1; simp [smul_smul, ha]

lemma rhoDualNz_smul {n : ℕ} {s : ℝ} (hs : 0 < s) (L : Submodule ℤ (En n)) :
    rhoDualNz (smulSub (√2 / s)⁻¹ L) (√2) =
      ∑' y : {y : dualSub L // y ≠ 0}, ENNReal.ofReal (U11M2.rho s (y.1 : En n)) := by
  have hr : (√2 / s) ≠ 0 := by positivity
  unfold rhoDualNz
  rw [← (dualNzEquiv hr L).tsum_eq]
  refine tsum_congr fun y => ?_
  congr 1
  simp only [dualNzEquiv, Equiv.coe_fn_mk, U11M2.rho]
  congr 1
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
  field_simp

/-- The Gaussian mass of the nonzero dual vectors is at most `0.0031` when the decoder fails
with probability at most `0.003`. -/
lemma dualNz_le {X : ModLat P} {R : ℕ} (Q : QInterface X R) (U : Q.UDec) {s : ℝ} (hs : 0 < s)
    (hR : 0 < R) (hf : (Q.law U).f (groupG X R) s ≤ 0.003) :
    (∑' y : {y : dualX X // y ≠ 0}, ENNReal.ofReal (U11M2.rho s (y.1 : En P.n))) ≤
      ENNReal.ofReal 0.0031 := by
  haveI : DiscreteTopology (dualX X) := dualSub_discrete X.isLat_L
  haveI : DiscreteTopology (groupG X R) := scaledDual_discrete X.isLat_L R hR
  have hSv : (Q.law U).S (groupG X R) s = 1 - (Q.law U).f (groupG X R) s := by
    unfold U11M2.Decoder.f; ring
  have hS : (0.997 : ℝ) ≤ (Q.law U).S (groupG X R) s := by linarith
  have hSpos : 0 < (Q.law U).S (groupG X R) s := by linarith
  have hle : (U11M2.rhoMass s (dualX X)).toReal ≤ ((Q.law U).S (groupG X R) s)⁻¹ :=
    (Q.law U).thm196a_real (Λ := dualX X) (G := groupG X R)
      (dualSub_le_scaledDual X.L R : dualX X ≤ groupG X R) hs hSpos
  have hfin : U11M2.rhoMass s (dualX X) ≠ ⊤ := U11M2.rhoMass_ne_top (dualX X) hs
  have hdec := rhoMass_eq_one_add s (dualX X)
  have hnz : (∑' y : {y : dualX X // y ≠ 0}, ENNReal.ofReal (U11M2.rho s (y.1 : En P.n))) ≠ ⊤ := by
    intro h; rw [h] at hdec; simp at hdec; exact hfin hdec
  have hreal : (∑' y : {y : dualX X // y ≠ 0}, ENNReal.ofReal (U11M2.rho s (y.1 : En P.n))).toReal ≤
      0.0031 := by
    have h1 : (U11M2.rhoMass s (dualX X)).toReal =
        1 + (∑' y : {y : dualX X // y ≠ 0}, ENNReal.ofReal (U11M2.rho s (y.1 : En P.n))).toReal := by
      rw [hdec, ENNReal.toReal_add (by simp) hnz]; simp
    have h2 : ((Q.law U).S (groupG X R) s)⁻¹ ≤ (0.997 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hS
    have h3 : ((0.997 : ℝ))⁻¹ ≤ 1.0031 := by norm_num
    linarith
  exact (ENNReal.le_ofReal_iff_toReal_le hnz (by norm_num)).2 hreal

/-- One run of QSample at width `√2 / s` gives, with probability at least `0.15`, a vector
outside a given proper subspace `V'` of the span of `X` with norm at most `√(2 n) / s`. -/
theorem cor197_run_aux (h53 : Lemma53c) (hB : Fact23bTail)
    {X : ModLat P} {R : ℕ} (Q : QInterface X R) (U : Q.UDec) {s : ℝ} (hs : 0 < s) (hR : 0 < R)
    (hn : 16 ≤ P.n) (hf : (Q.law U).f (groupG X R) s ≤ 0.003)
    (hD : Discr X R (√2 / s)) (V' : Submodule ℝ (En P.n)) (hV' : V' < spanX X) :
    0.15 ≤ (Q.qs U s 1 (fun _ => √2 / s)).real
      {z | z 0 ∉ V' ∧ ‖z 0‖ ≤ √(2 * (P.n : ℝ)) / s} := by
  set r : ℝ := √2 / s with hr_def
  have hr : 0 < r := by positivity
  have hSv : (Q.law U).S (groupG X R) s = 1 - (Q.law U).f (groupG X R) s := by
    unfold U11M2.Decoder.f; ring
  have hSpos : 0 < (Q.law U).S (groupG X R) s := by linarith
  have h1s : 1 / s ≤ r := by
    rw [hr_def, div_le_div_iff_of_pos_right hs]
    have : (1 : ℝ) ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
    exact this
  -- the sampler law and the target law
  haveI : IsProbabilityMeasure (Q.qs U s 1 (fun _ => r)) := Q.qs_prob _ _ _ _
  haveI hdg : IsProbabilityMeasure (dgM X.L r 0) := dgM_prob X.isLat_L hr 0
  set μ := Q.qs U s 1 (fun _ => r) with hμ
  set ν : Measure (Fin 1 → En P.n) := Measure.pi fun _ => dgM X.L r 0 with hν
  have hsd : sdM μ ν ≤ 3 * (Q.law U).f (groupG X R) s + ((1 : ℝ) / 2) ^ P.n := by
    have := Q.thm196b U s 1 (fun _ => r) hs hSpos (fun _ => h1s) (fun _ => hD)
    simpa using this
  -- measurable sets
  have hV'm : MeasurableSet (V' : Set (En P.n)) :=
    (Submodule.closed_of_finiteDimensional V').measurableSet
  set b : ℝ := √(2 * (P.n : ℝ)) / s with hb
  have hbn : 1 * √(P.n : ℝ) * r = b := by
    rw [hb, hr_def, one_mul, Real.sqrt_mul (by norm_num)]
    ring
  have hballm : MeasurableSet {x : En P.n | b < ‖x‖} := measurableSet_lt measurable_const measurable_norm
  have hAm : MeasurableSet {z : Fin 1 → En P.n | z 0 ∉ V' ∧ ‖z 0‖ ≤ b} := by
    have h1 : MeasurableSet {z : Fin 1 → En P.n | z 0 ∈ (V' : Set (En P.n))ᶜ} :=
      (measurable_pi_apply (0 : Fin 1)) hV'm.compl
    have h2 : MeasurableSet {z : Fin 1 → En P.n | ‖z 0‖ ≤ b} :=
      measurableSet_le ((measurable_norm).comp (measurable_pi_apply (0 : Fin 1))) measurable_const
    exact h1.inter h2
  -- the law ν of the ideal samples
  have hν1 : ∀ B : Set (En P.n), MeasurableSet B →
      ν {z : Fin 1 → En P.n | z 0 ∈ B} = dgM X.L r 0 B := by
    intro B hB
    have : {z : Fin 1 → En P.n | z 0 ∈ B} = Set.pi Set.univ (fun _ => B) := by
      ext z; simp [Fin.forall_fin_one]
    rw [this, hν, Measure.pi_pi]; simp
  -- subspace bound from Lemma 5.3(c)
  have hsub : dgM X.L r 0 (V' : Set (En P.n)) ≤ ENNReal.ofReal 0.72 := by
    have hnz := dualNz_le Q U hs hR hf
    have hr' : (r⁻¹) ≠ 0 := inv_ne_zero hr.ne'
    have hlat : IsLat (smulSub r⁻¹ X.L) := isLat_smulSub hr' X.isLat_L
    have hrho : rhoDualNz (smulSub r⁻¹ X.L) (√2) ≤ ENNReal.ofReal 0.0031 := by
      rw [hr_def, rhoDualNz_smul hs]; exact hnz
    have hspan : Submodule.span ℝ (smulSub r⁻¹ X.L : Set (En P.n)) = spanX X :=
      span_smulSub hr' X.L
    have key := h53 P.n (smulSub r⁻¹ X.L) hlat 0.0031 hrho (by norm_num) 0
      (Submodule.zero_mem _) (by norm_num) V'.toAffineSubspace (by
        rw [hspan]
        simpa using hV')
    have heq : dgM (smulSub r⁻¹ X.L) 1 0 (V' : Set (En P.n)) = dgM X.L r 0 (V' : Set (En P.n)) := by
      have := dgM_smul (a := r⁻¹) (inv_pos.2 hr) X.L r hV'm hV'm (fun x => by
        simp only [SetLike.mem_coe]
        constructor
        · intro h
          have := V'.smul_mem r (by simpa using h)
          simpa [smul_smul, hr.ne'] using this
        · intro h; exact V'.smul_mem _ h)
      rw [inv_mul_cancel₀ hr.ne'] at this
      exact this
    rw [← heq]
    simpa using key
  -- tail bound from the Gaussian tail
  have htail : dgM X.L r 0 {x : En P.n | b < ‖x‖} ≤ ENNReal.ofReal (Bfun 1 ^ P.n) := by
    obtain ⟨hne0, hnet⟩ := dgRaw_univ_pos_ne_top X.isLat_L hr 0
    have hT := hB P.n (by omega) X.L X.isLat_L r hr 1 (by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ √(2 * π) := by
        rw [Real.one_le_sqrt]; nlinarith [Real.pi_gt_three]
      exact this) 0
    have hsub' : {x : En P.n | b < ‖x‖} ⊆ {x | 1 * √(P.n : ℝ) * r ≤ ‖x‖} := by
      intro x hx; simp only [Set.mem_setOf_eq] at hx ⊢; rw [hbn]; exact hx.le
    unfold dgM
    simp only [Measure.smul_apply, smul_eq_mul]
    calc (dgRaw X.L r 0 Set.univ)⁻¹ * dgRaw X.L r 0 {x : En P.n | b < ‖x‖}
        ≤ (dgRaw X.L r 0 Set.univ)⁻¹ *
            (ENNReal.ofReal (Bfun 1 ^ P.n) * dgRaw X.L r 0 Set.univ) :=
          mul_le_mul' le_rfl ((measure_mono hsub').trans hT)
      _ = ENNReal.ofReal (Bfun 1 ^ P.n) := by
          rw [mul_left_comm, ENNReal.inv_mul_cancel hne0 hnet, mul_one]
  -- the real-valued estimates
  have hC1 : ν.real {z : Fin 1 → En P.n | z 0 ∈ (V' : Set (En P.n))} ≤ 0.72 := by
    rw [measureReal_def, hν1 _ hV'm]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hsub
  have hC2 : ν.real {z : Fin 1 → En P.n | z 0 ∈ {x : En P.n | b < ‖x‖}} ≤ Bfun 1 ^ P.n := by
    rw [measureReal_def, hν1 _ hballm]
    exact ENNReal.toReal_le_of_le_ofReal (pow_nonneg Bfun_one_nonneg _) htail
  have hcompl : {z : Fin 1 → En P.n | z 0 ∉ V' ∧ ‖z 0‖ ≤ b}ᶜ ⊆
      {z : Fin 1 → En P.n | z 0 ∈ (V' : Set (En P.n))} ∪
        {z : Fin 1 → En P.n | z 0 ∈ {x : En P.n | b < ‖x‖}} := by
    intro z hz
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_and_or, not_not, not_le] at hz
    rcases hz with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hν_prob : IsProbabilityMeasure ν := by rw [hν]; infer_instance
  have hνA : 1 - (0.72 + Bfun 1 ^ P.n) ≤ ν.real {z : Fin 1 → En P.n | z 0 ∉ V' ∧ ‖z 0‖ ≤ b} := by
    have h1 := probReal_compl_eq_one_sub (μ := ν) hAm
    have h2 : ν.real {z : Fin 1 → En P.n | z 0 ∉ V' ∧ ‖z 0‖ ≤ b}ᶜ ≤ 0.72 + Bfun 1 ^ P.n :=
      (measureReal_mono hcompl).trans ((measureReal_union_le _ _).trans (add_le_add hC1 hC2))
    linarith
  have habs := abs_le_sdM μ ν hAm
  have hnum := num_ineq Bfun_one_nonneg Bfun_one_le hf hn
  have := (abs_le.1 habs).1
  linarith

end U11M7
