import Mathlib
import U11M7_Keep

/-!
# Non-vacuity of the interface

A concrete lattice datum in dimension `16`: the rank one lattice `X16` spanned by `e_0 / 100`,
with `N = 1` and `d = 16`.  On it are built
* a decoder of failure probability below `10^{-4}` at width `1`, for which the hypotheses of
  the one-run estimate (`n ≥ 16`, failure at most `0.003`, `R > 0`, (Discretization) at
  `√2`) hold;
* an interface in which the sampler is the ideal one (independent discrete Gaussians);
* an interface with a decoder of success probability `0` whose sampler returns `0`, in which the
  conclusion of the one-run estimate fails.
-/

open MeasureTheory Real
open scoped RealInnerProductSpace ENNReal

namespace U11M7

open U11M3

/-- Parameters with `N = 1`, `d = 16`, so `n = 16`. -/
noncomputable def P16 : MlweC.Par := ⟨1, 16, 1, 1, 2, 1, 1 / 2, 1 / 2⟩

instance : NeZero P16.N := ⟨by decide⟩

lemma P16_n : P16.n = 16 := by simp [MlweC.Par.n, P16]

/-- The first coordinate index. -/
def j0 : Fin P16.n := ⟨0, by rw [P16_n]; norm_num⟩

/-- The basis vector `e_0 / 100`. -/
noncomputable def v100 : En P16.n := (1 / 100 : ℝ) • EuclideanSpace.single j0 (1 : ℝ)

lemma v100_ne : v100 ≠ 0 := by
  intro h
  have := congrFun (congrArg (fun x : En P16.n => (x : Fin P16.n → ℝ)) h) j0
  simp [v100] at this

/-- The rank one lattice spanned by `e_0 / 100`. -/
noncomputable def X16 : ModLat P16 where
  r := 1
  b := fun _ => v100
  indep := by
    rw [linearIndependent_unique_iff]
    exact v100_ne
  ratl := fun _ j => ⟨if j = j0 then 1 / 100 else 0, by
    by_cases h : j = j0 <;> simp [v100, h, Pi.single_apply]⟩
  inv := by
    intro v hv
    have hneg : xmulBlock P16 v = -v := by
      ext i
      simp only [xmulBlock, PiLp.neg_apply]
      haveI : Subsingleton (Fin P16.N) := (inferInstance : Subsingleton (Fin 1))
      have h1 : ∀ c : Fin P16.N, c = 0 := fun c => Subsingleton.elim _ _
      have : (finProdFinEquiv.symm i).1 = 0 := h1 _
      simp only [this, MlweM.sg, ite_true]
      have h2 : ((0 : Fin P16.N) - 1) = 0 := h1 _
      rw [h2]
      have : finProdFinEquiv ((0 : Fin P16.N), (finProdFinEquiv.symm i).2) = i := by
        rw [← this]; exact finProdFinEquiv.apply_symm_apply i
      rw [this]; ring
    rw [hneg]; exact Submodule.neg_mem _ hv

/-- The vector `100 e_0`, a generator of `X16*`. -/
noncomputable def w100 : En P16.n := (100 : ℝ) • EuclideanSpace.single j0 (1 : ℝ)

lemma norm_w100 : ‖w100‖ = 100 := by
  simp [w100, norm_smul]

lemma inner_single_single : inner ℝ (EuclideanSpace.single j0 (1 : ℝ) : En P16.n)
    (EuclideanSpace.single j0 (1 : ℝ)) = 1 := by
  simp

lemma inner_w100_v100 : inner ℝ w100 v100 = (1 : ℝ) := by
  unfold w100 v100
  rw [inner_smul_left, inner_smul_right, inner_single_single]
  simp

lemma inner_v100_v100 : inner ℝ v100 v100 = (1 / 10000 : ℝ) := by
  unfold v100
  rw [inner_smul_left, inner_smul_right, inner_single_single]
  simp; norm_num

lemma w100_eq : w100 = (10000 : ℝ) • v100 := by
  simp [w100, v100, smul_smul]; norm_num

noncomputable instance : NeZero X16.r := ⟨one_ne_zero⟩

noncomputable instance : Unique (Fin X16.r) := inferInstanceAs (Unique (Fin 1))

lemma mem_lat16 {x : En P16.n} : x ∈ X16.L ↔ ∃ k : ℤ, x = (k : ℝ) • v100 := by
  unfold ModLat.L MlweJ.lat
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 h
    refine ⟨c 0, ?_⟩
    rw [← hc]
    have : ∑ i, c i • X16.b i = c 0 • v100 := by rw [Fintype.sum_unique]; rfl
    rw [this]
    simp [Int.cast_smul_eq_zsmul]
  · rintro ⟨k, rfl⟩
    have : (k : ℝ) • v100 = k • (X16.b 0) := by simp [X16, Int.cast_smul_eq_zsmul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

lemma span16 : spanX X16 = Submodule.span ℝ {v100} := by
  have h : spanX X16 = Submodule.span ℝ (Set.range X16.b) := by
    unfold spanX ModLat.L MlweJ.lat
    exact Submodule.span_span_of_tower ℤ ℝ _
  rw [h]
  congr 1
  ext x
  simp [X16]

lemma mem_groupG16 {y : En P16.n} :
    y ∈ groupG X16 1 ↔ ∃ m : ℤ, y = (m : ℝ) • w100 := by
  unfold groupG scaledDual
  simp only [AddSubgroup.mem_mk, Set.mem_setOf_eq, Nat.cast_one, one_smul]
  constructor
  · rintro ⟨hspan, hint⟩
    have hspan' : y ∈ Submodule.span ℝ {v100} := by
      have : y ∈ spanX X16 := hspan
      rwa [span16] at this
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hspan'
    obtain ⟨z, hz⟩ := hint v100 ((mem_lat16).2 ⟨1, by simp⟩)
    rw [inner_smul_left, inner_v100_v100] at hz
    simp only [conj_trivial] at hz
    refine ⟨z, ?_⟩
    rw [w100_eq, smul_smul]
    have : t = (10000 : ℝ) * z := by linarith
    rw [this, mul_comm]
  · rintro ⟨m, rfl⟩
    refine ⟨?_, fun x hx => ?_⟩
    · have : (m : ℝ) • w100 ∈ spanX X16 := by
        rw [span16, w100_eq]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      exact this
    · obtain ⟨k, rfl⟩ := (mem_lat16).1 hx
      refine ⟨m * k, ?_⟩
      rw [inner_smul_left, inner_smul_right, inner_w100_v100]
      simp

/-- The generator `100 e_0` is nonzero. -/
lemma w100_ne : w100 ≠ 0 := by
  intro h; have := norm_w100; rw [h] at this; simp at this

/-- The equivalence `ℤ ≃ G` for `G = X16*`. -/
noncomputable def groupEquiv : ℤ ≃ groupG X16 1 where
  toFun m := ⟨(m : ℝ) • w100, mem_groupG16.2 ⟨m, rfl⟩⟩
  invFun y := (mem_groupG16.1 y.2).choose
  left_inv m := by
    have h := (mem_groupG16.1 (⟨(m : ℝ) • w100, mem_groupG16.2 ⟨m, rfl⟩⟩ : groupG X16 1).2).choose_spec
    have : (((mem_groupG16.1 (⟨(m : ℝ) • w100, mem_groupG16.2 ⟨m, rfl⟩⟩ : groupG X16 1).2).choose : ℤ) : ℝ) = m := by
      have := smul_left_injective ℝ w100_ne h.symm
      exact this
    exact_mod_cast this
  right_inv y := by
    ext1
    exact ((mem_groupG16.1 y.2).choose_spec).symm

lemma norm_smul_w100 (m : ℤ) : ‖(m : ℝ) • w100‖ ^ 2 = 10000 * (m : ℝ) ^ 2 := by
  rw [norm_smul, norm_w100, Real.norm_eq_abs, mul_pow, sq_abs]; ring

/-- The one-dimensional theta sum with huge parameter is close to `1`. -/
lemma theta_sum_le : ∑' m : ℤ, Real.exp (-(π * 10000) * (m : ℝ) ^ 2) ≤ 1.001 := by
  set a : ℝ := π * 10000 with ha
  have hapos : 0 < a := by positivity
  have hsum := U11M3.summable_gauss_int a hapos
  set τ : ℂ := ((10000 : ℝ) : ℂ) * Complex.I with hτ
  have himτ : 0 < τ.im := by simp [hτ]
  have hθ : jacobiTheta τ = ((∑' m : ℤ, Real.exp (-a * (m : ℝ) ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    unfold jacobiTheta
    refine tsum_congr fun m => ?_
    have h1 : (π : ℂ) * Complex.I * (m : ℂ) ^ 2 * τ = ((-a * (m : ℝ) ^ 2 : ℝ) : ℂ) := by
      rw [hτ, ha]
      push_cast
      have : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination ((π : ℂ) * (m : ℂ) ^ 2 * 10000) * this
    rw [h1, Complex.ofReal_exp]
  have hbound := norm_jacobiTheta_sub_one_le himτ
  have hE : Real.exp (-π * τ.im) ≤ 1 / 4000 := by
    have : τ.im = 10000 := by simp [hτ]
    rw [this]
    have h2 : (4001 : ℝ) ≤ 10000 * π + 1 := by nlinarith [Real.pi_gt_d2]
    have h3 : 10000 * π + 1 ≤ Real.exp (π * 10000) := by
      have := Real.add_one_le_exp (π * 10000); linarith
    rw [show -π * 10000 = -(π * 10000) by ring, Real.exp_neg]
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hE0 : 0 < Real.exp (-π * τ.im) := Real.exp_pos _
  have hden : 1 / 2 ≤ 1 - Real.exp (-π * τ.im) := by linarith
  have hb2 : ‖jacobiTheta τ - 1‖ ≤ 0.001 := by
    refine hbound.trans ?_
    have : 2 / (1 - Real.exp (-π * τ.im)) ≤ 4 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    calc 2 / (1 - Real.exp (-π * τ.im)) * Real.exp (-π * τ.im) ≤ 4 * (1 / 4000) :=
          mul_le_mul this hE hE0.le (by norm_num)
      _ = 0.001 := by norm_num
  rw [hθ] at hb2
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hb2
  have := (abs_le.1 hb2).2
  linarith

lemma rhoMass_G16 : U11M2.rhoMass 1 (groupG X16 1) ≤ ENNReal.ofReal 1.001 := by
  unfold U11M2.rhoMass
  rw [← groupEquiv.tsum_eq]
  have hterm : ∀ m : ℤ, U11M2.rhoE 1 ((groupEquiv m : groupG X16 1) : U11M2.Eu P16.n) =
      ENNReal.ofReal (Real.exp (-(π * 10000) * (m : ℝ) ^ 2)) := by
    intro m
    unfold U11M2.rhoE U11M2.rho
    congr 2
    show -π * ‖(m : ℝ) • w100‖ ^ 2 / 1 ^ 2 = _
    rw [norm_smul_w100]; ring
  simp only [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => (Real.exp_pos _).le)
    (U11M3.summable_gauss_int (π * 10000) (by positivity))]
  exact ENNReal.ofReal_le_ofReal theta_sum_le

/-- The decoder that always outputs `0`. -/
noncomputable def zeroDec (X : ModLat P16) : U11M2.Decoder (dualX X) where
  out _ := Measure.dirac 0
  prob _ := inferInstance
  coset _ _ _ := rfl

lemma zeroDec_SE (X : ModLat P16) (G : AddSubgroup (En P16.n)) (s : ℝ) :
    (zeroDec X).SE G s = (U11M2.rhoMass s G)⁻¹ := by
  unfold U11M2.Decoder.SE U11M2.successProb
  rw [tsum_eq_single (0 : G)]
  · simp [U11M2.dGauss, zeroDec, U11M2.Decoder.pE, U11M2.rhoE_zero]
  · intro e he
    have hne : (e : En P16.n) ≠ 0 := fun h => he (Subtype.ext h)
    have : (zeroDec X).pE (e : En P16.n) = 0 := by
      unfold U11M2.Decoder.pE
      show (Measure.dirac (0 : En P16.n)) {(e : En P16.n)} = 0
      rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
      simp [Set.indicator, hne.symm]
    simp [this]

lemma zeroDec_S_le_one (X : ModLat P16) (G : AddSubgroup (En P16.n)) (s : ℝ) :
    (zeroDec X).S G s ≤ 1 := by
  unfold U11M2.Decoder.S
  rw [zeroDec_SE]
  have h1 : 1 ≤ U11M2.rhoMass s G := U11M2.one_le_rhoMass s G
  have : (U11M2.rhoMass s G)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 h1
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top this

lemma zeroDec_f_nonneg (X : ModLat P16) (G : AddSubgroup (En P16.n)) (s : ℝ) :
    0 ≤ (zeroDec X).f G s := by
  unfold U11M2.Decoder.f
  linarith [zeroDec_S_le_one X G s]

lemma zeroDec_f_G16 : (zeroDec X16).f (groupG X16 1) 1 ≤ 0.003 := by
  unfold U11M2.Decoder.f U11M2.Decoder.S
  rw [zeroDec_SE]
  have hρ1 : 1 ≤ U11M2.rhoMass 1 (groupG X16 1) := U11M2.one_le_rhoMass 1 _
  have hρ2 := rhoMass_G16
  have hρtop : U11M2.rhoMass 1 (groupG X16 1) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hρ2
  rw [ENNReal.toReal_inv]
  have h1 : 1 ≤ (U11M2.rhoMass 1 (groupG X16 1)).toReal := by
    simpa using ENNReal.toReal_mono hρtop hρ1
  have h2 : (U11M2.rhoMass 1 (groupG X16 1)).toReal ≤ 1.001 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hρ2
    rwa [ENNReal.toReal_ofReal (by norm_num)] at this
  have h3 : (1 : ℝ) / 1.001 ≤ ((U11M2.rhoMass 1 (groupG X16 1)).toReal)⁻¹ := by
    rw [one_div]; exact inv_anti₀ (by linarith) h2
  have : (1 : ℝ) / 1.001 ≥ 0.997 := by norm_num
  linarith

lemma gs_norm16 (j : Fin X16.r) : ‖InnerProductSpace.gramSchmidt ℝ X16.b j‖ = 1 / 100 := by
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  rw [InnerProductSpace.gramSchmidt_def]
  have : Finset.Iio (0 : Fin X16.r) = ∅ := by
    ext i; simp
  rw [this]
  simp only [Finset.sum_empty, sub_zero]
  show ‖v100‖ = _
  simp [v100, norm_smul]

lemma discr16 : Discr X16 1 (√2 / 1) := by
  intro j
  rw [gs_norm16, P16_n]
  have h2 : √2 ≤ 1.5 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h16 : √((16 : ℕ) : ℝ) = 4 := by
    rw [show (((16 : ℕ) : ℝ)) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h16]
  norm_num
  nlinarith [Real.sqrt_nonneg 2]

/-- The sampler at width `σ`: the discrete Gaussian on `X16` if `σ > 0`, and the point mass
at `0` otherwise. -/
noncomputable def dgMp (σ : ℝ) : Measure (En P16.n) :=
  if 0 < σ then dgM X16.L σ 0 else Measure.dirac 0

instance dgMp_prob (σ : ℝ) : IsProbabilityMeasure (dgMp σ) := by
  unfold dgMp
  split_ifs with h
  · exact dgM_prob X16.isLat_L h 0
  · infer_instance

lemma dgMp_mem (σ : ℝ) : ∀ᵐ x ∂(dgMp σ), x ∈ X16.L := by
  unfold dgMp
  split_ifs with h
  · rw [ae_iff]
    have hm : MeasurableSet {x : En P16.n | ¬ x ∈ X16.L} := (lat_measurable X16).compl
    have h0 : dgRaw X16.L σ 0 {x : En P16.n | ¬ x ∈ X16.L} = 0 := by
      unfold dgRaw
      rw [Measure.sum_apply _ hm]
      refine ENNReal.tsum_eq_zero.2 fun x => ?_
      simp only [Measure.smul_apply, smul_eq_mul, add_zero]
      rw [Measure.dirac_apply' _ hm]
      simp [Set.indicator, x.2]
    unfold dgM
    simp [h0]
  · exact (ae_dirac_iff (p := fun x : En P16.n => x ∈ X16.L) (lat_measurable X16)).2
      X16.L.zero_mem

lemma dgMp_eq {σ : ℝ} (h : 0 < σ) : dgMp σ = dgM X16.L σ 0 := by
  unfold dgMp; rw [if_pos h]

/-- The interface with the ideal sampler: independent discrete Gaussians on `X16`. -/
noncomputable def idealQI : QInterface X16 1 where
  UDec := Unit
  law _ := zeroDec X16
  IsAlg D := D = zeroDec X16
  realize D hD := ⟨(), hD.symm⟩
  qs _ _ N r := Measure.pi fun j => dgMp (r j)
  qs_prob _ _ N r := inferInstance
  qs_mem _ _ N r := by
    refine ae_all_iff.2 fun j => ?_
    exact (measurePreserving_eval (fun j : Fin N => dgMp (r j)) j).quasiMeasurePreserving.ae
      (dgMp_mem (r j))
  indep _ s N r _ _ _ _ := by
    congr 1
    funext j
    exact (measurePreserving_eval (fun _ : Fin 1 => dgMp (r j)) 0).map_eq.symm
  thm196b _ s N r hs _ h1 _ := by
    have hr : ∀ j, 0 < r j := fun j =>
      lt_of_lt_of_le (one_div_pos.2 hs) (h1 j)
    have : (Measure.pi fun j => dgMp (r j)) = Measure.pi fun j => dgM X16.L (r j) 0 := by
      congr 1; funext j; exact dgMp_eq (hr j)
    show sdM (Measure.pi fun j => dgMp (r j)) _ ≤ _
    rw [this, sdM_self]
    have hf := zeroDec_f_nonneg X16 (groupG X16 1) s
    positivity

lemma spanX16_ne_bot : (⊥ : Submodule ℝ (En P16.n)) < spanX X16 := by
  refine bot_lt_iff_ne_bot.2 fun h => v100_ne ?_
  have : v100 ∈ spanX X16 := by
    rw [span16]; exact Submodule.mem_span_singleton_self _
  rw [h] at this
  simpa using this

/-- The hypotheses of the one-run estimate that concern the interface hold for the ideal
interface at width `1`: dimension `16`, `R = 1`, failure probability at most `0.003`, positive
success probability, (Discretization) at `√2`, and a proper subspace exists. -/
theorem ideal_hyps :
    16 ≤ P16.n ∧ 0 < (1 : ℕ) ∧
      (idealQI.law ()).f (groupG X16 1) 1 ≤ 0.003 ∧
      0 < (idealQI.law ()).S (groupG X16 1) 1 ∧
      Discr X16 1 (√2 / 1) ∧ ∃ V' : Submodule ℝ (En P16.n), V' < spanX X16 := by
  have hf : (idealQI.law ()).f (groupG X16 1) 1 ≤ 0.003 := zeroDec_f_G16
  refine ⟨by rw [P16_n], Nat.one_pos, hf, ?_, discr16, ⊥, spanX16_ne_bot⟩
  have : (idealQI.law ()).S (groupG X16 1) 1 = 1 - (idealQI.law ()).f (groupG X16 1) 1 := by
    unfold U11M2.Decoder.f; ring
  rw [this]; linarith

/-- A vector outside the span of `X16`. -/
noncomputable def vbad : En P16.n := EuclideanSpace.single ⟨1, by rw [P16_n]; norm_num⟩ (1 : ℝ)

lemma vbad_not_mem {y : En P16.n} (hy : y ∈ spanX X16) : y ≠ vbad := by
  intro h
  rw [span16] at hy
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have := congrFun (congrArg (fun x : En P16.n => (x : Fin P16.n → ℝ)) h)
    ⟨1, by rw [P16_n]; norm_num⟩
  simp [v100, vbad, Pi.single_apply, j0] at this

/-- A decoder whose output is never the input: its success probability is `0`. -/
noncomputable def badDec : U11M2.Decoder (dualX X16) where
  out _ := Measure.dirac vbad
  prob _ := inferInstance
  coset _ _ _ := rfl

lemma badDec_S (s : ℝ) : badDec.S (groupG X16 1) s = 0 := by
  unfold U11M2.Decoder.S U11M2.Decoder.SE U11M2.successProb
  have : ∀ e : groupG X16 1, badDec.pE (e : En P16.n) = 0 := by
    intro e
    have he : (e : En P16.n) ∈ spanX X16 := by
      have := e.2
      unfold groupG scaledDual at this
      have h : (e : En P16.n) ∈ Submodule.span ℝ (X16.L : Set (En P16.n)) := by simpa using this.1
      exact h
    unfold U11M2.Decoder.pE
    show (Measure.dirac vbad) {(e : En P16.n)} = 0
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp [Set.indicator, (vbad_not_mem he).symm]
  simp [this]

lemma badDec_f (s : ℝ) : badDec.f (groupG X16 1) s = 1 := by
  unfold U11M2.Decoder.f; rw [badDec_S]; ring

/-- An interface in which the sampler returns `0`.  The statement of Theorem 19.6(b) is
satisfied because the decoder has success probability `0`, so its hypothesis `S > 0` fails. -/
noncomputable def badQI : QInterface X16 1 where
  UDec := Unit
  law _ := badDec
  IsAlg _ := False
  realize _ h := h.elim
  qs _ _ N _ := Measure.dirac (fun _ => 0)
  qs_prob _ _ _ _ := inferInstance
  qs_mem _ _ N _ := by
    refine ae_all_iff.2 fun j => ?_
    have h0 : (fun _ : Fin N => (0 : En P16.n)) ∈ {z : Fin N → En P16.n | z j ∈ X16.L} :=
      X16.L.zero_mem
    exact (ae_dirac_iff (p := fun z : Fin N → En P16.n => z j ∈ X16.L)
      ((measurable_pi_apply j) (lat_measurable X16))).2 X16.L.zero_mem
  indep _ s N r hs hS _ _ := by
    exfalso
    have : (badDec.S (groupG X16 1) s) = 0 := badDec_S s
    exact (lt_irrefl _) (this ▸ hS)
  thm196b _ s N r hs hS _ _ := by
    exfalso
    have : (badDec.S (groupG X16 1) s) = 0 := badDec_S s
    exact (lt_irrefl _) (this ▸ hS)

/-- In the interface `badQI` the failure probability is `1`, so the hypotheses `S > 0` and
`f ≤ 0.003` of the one-run estimate fail, and its conclusion fails for every proper subspace:
the probability of an output outside the subspace is `0`. -/
theorem bad_instance (s : ℝ) (V' : Submodule ℝ (En P16.n)) :
    ¬ (0 < (badQI.law ()).S (groupG X16 1) s) ∧ ¬ ((badQI.law ()).f (groupG X16 1) s ≤ 0.003) ∧
      (badQI.qs () s 1 (fun _ => √2 / s)).real
        {z | z 0 ∉ V' ∧ ‖z 0‖ ≤ √(2 * (P16.n : ℝ)) / s} = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · show ¬ (0 < badDec.S (groupG X16 1) s)
    rw [badDec_S]; exact lt_irrefl _
  · show ¬ (badDec.f (groupG X16 1) s ≤ 0.003)
    rw [badDec_f]; norm_num
  · show (Measure.dirac (fun _ : Fin 1 => (0 : En P16.n))).real _ = 0
    have hm : MeasurableSet {z : Fin 1 → En P16.n | z 0 ∈ ((V' : Set (En P16.n))ᶜ)} :=
      (measurable_pi_apply (0 : Fin 1))
        (Submodule.closed_of_finiteDimensional V').measurableSet.compl
    have h0 : (Measure.dirac (fun _ : Fin 1 => (0 : En P16.n)))
        {z : Fin 1 → En P16.n | z 0 ∈ ((V' : Set (En P16.n))ᶜ)} = 0 := by
      rw [Measure.dirac_apply' _ hm]
      simp [Set.indicator]
    have hsub : {z : Fin 1 → En P16.n | z 0 ∉ V' ∧ ‖z 0‖ ≤ √(2 * (P16.n : ℝ)) / s} ⊆
        {z : Fin 1 → En P16.n | z 0 ∈ ((V' : Set (En P16.n))ᶜ)} := fun z hz => hz.1
    rw [measureReal_def, measure_mono_null hsub h0]; simp

end U11M7
