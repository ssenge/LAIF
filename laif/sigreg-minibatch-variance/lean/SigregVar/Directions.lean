import Mathlib
import SigregVar.DoubleSum
import SigregVar.GaussKernel

/-!
# Variance of a sliced double-sum statistic over random directions

A batch `z_1, …, z_N` is i.i.d. standard normal in `ℝ^K`, and `T(a · z) = (1/N) Σ_{j,k} H(a · z_j, a · z_k)` for a
bounded symmetric kernel `H` that is degenerate under `N(0,1)`.

* `cov_slices`: two slices with unit directions `a`, `a'` and `a · a' = r` are jointly normal with correlation `r`, and
  their statistics have covariance `F(r) = 2 (1 - 1/N) C_H(r) + V_H(r)/N`.
* `var_S`: for `M` independent directions with law `ν` on the sphere, independent of the batch,
  `Var S = F(1)/M + (1 - 1/M) E F(a · a')`.
* `moment_two`, `moment_four`, `uniform_fourth_moments`: the moments of `a · a'`.
* `var_S_bound`: if `|F(r) - c r²| ≤ K₀ r⁴` on `[-1, 1]`, then `Var S` equals `F(1)/M + (1 - 1/M) c/K` up to
  `3 K₀/(K (K + 2))`.
-/

open MeasureTheory ProbabilityTheory Matrix

namespace SigregVar

/-! ### Definitions -/

/-- The standard normal law on `ℝ^K`. -/
noncomputable abbrev stdPi (K : ℕ) : Measure (Fin K → ℝ) := Measure.pi fun _ => stdN

/-- `C_H(r) = E H(X, Y) H(X', Y')` for two independent pairs with law `P_r`. -/
noncomputable def cH (H : ℝ → ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ p, ∫ q, H p.1 q.1 * H p.2 q.2 ∂corrLaw r ∂corrLaw r

/-- `V_H(r) = Cov(H(X, X), H(X', X'))` for a pair with law `P_r`. -/
noncomputable def vH (H : ℝ → ℝ → ℝ) (r : ℝ) : ℝ :=
  cov[fun p => H p.1 p.1, fun p => H p.2 p.2; corrLaw r]

/-- `F(r) = 2 (1 - 1/N) C_H(r) + V_H(r)/N`. -/
noncomputable def fH (N : ℕ) (H : ℝ → ℝ → ℝ) (r : ℝ) : ℝ :=
  2 * (1 - 1 / (N : ℝ)) * cH H r + vH H r / N

/-- The sliced statistic `S = (1/M) Σ_m T(a_m · z)` of directions `A` and batch `z`. -/
noncomputable def sliced {K M N : ℕ} (H : ℝ → ℝ → ℝ) (ω : (Fin M → Fin K → ℝ) × (Fin N → Fin K → ℝ)) : ℝ :=
  (1 / (M : ℝ)) * ∑ m, doubleSum H (fun j => ω.1 m ⬝ᵥ ω.2 j)

/-! ### Linear images of the standard normal law -/

/-- Characteristic function of a linear functional of a standard normal vector. -/
lemma charFun_stdPi {K : ℕ} (c : Fin K → ℝ) :
    ∫ z, Complex.exp (((c ⬝ᵥ z : ℝ) : ℂ) * Complex.I) ∂stdPi K
      = Complex.exp (-(((c ⬝ᵥ c : ℝ)) : ℂ) / 2) := by
  have e : ∀ z : Fin K → ℝ, Complex.exp (((c ⬝ᵥ z : ℝ) : ℂ) * Complex.I)
      = ∏ k, Complex.exp ((c k : ℂ) * (z k : ℂ) * Complex.I) := by
    intro z
    rw [← Complex.exp_sum]
    simp [dotProduct, Finset.sum_mul]
  simp_rw [e]
  rw [integral_fintype_prod_eq_prod (E := fun _ : Fin K => ℝ) (μ := fun _ : Fin K => stdN)
    (f := fun k x => Complex.exp ((c k : ℂ) * (x : ℂ) * Complex.I))]
  have h : ∀ k, ∫ x, Complex.exp ((c k : ℂ) * (x : ℂ) * Complex.I) ∂stdN
      = Complex.exp (-((c k : ℂ) * c k) / 2) := by
    intro k
    rw [← charFun_apply_real, charFun_gaussianReal]
    congr 1
    push_cast
    ring
  simp_rw [h]
  rw [← Complex.exp_sum]
  congr 1
  simp [dotProduct, Finset.sum_div, neg_div]

/-- The pair of slices with unit directions at inner product `r` has the law `P_r`. -/
theorem map_pair {K : ℕ} {a a' : Fin K → ℝ} {r : ℝ} (ha : a ⬝ᵥ a = 1) (ha' : a' ⬝ᵥ a' = 1) (hr : a ⬝ᵥ a' = r)
    (hr1 : r ^ 2 ≤ 1) : (stdPi K).map (fun z => (a ⬝ᵥ z, a' ⬝ᵥ z)) = corrLaw r := by
  have hm : Measurable fun z : Fin K → ℝ => (a ⬝ᵥ z, a' ⬝ᵥ z) := by
    unfold dotProduct
    fun_prop
  have := (Measure.isProbabilityMeasure_map_iff (μ := stdPi K) hm.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFunDual ?_
  funext L
  set s := L (1, 0) with hs
  set t := L (0, 1) with ht
  have hL : ∀ p : ℝ × ℝ, L p = p.1 * s + p.2 * t := by
    intro p
    have : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul]
    rfl
  have hc : Measurable fun p : ℝ × ℝ => Complex.exp ((L p : ℂ) * Complex.I) := by fun_prop
  rw [charFunDual_apply, charFunDual_apply, integral_map hm.aemeasurable hc.aestronglyMeasurable]
  unfold corrLaw
  rw [integral_map (by fun_prop) hc.aestronglyMeasurable]
  have h1 : ∀ z : Fin K → ℝ, L (a ⬝ᵥ z, a' ⬝ᵥ z) = (s • a + t • a') ⬝ᵥ z := by
    intro z
    rw [hL, add_dotProduct, smul_dotProduct, smul_dotProduct]
    simp only [smul_eq_mul]
    ring
  simp_rw [h1]
  rw [charFun_stdPi]
  set q := √(1 - r ^ 2) with hq
  have hq2 : q ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by linarith)
  have h2 : ∀ p : ℝ × ℝ, Complex.exp ((L (p.1, r * p.1 + q * p.2) : ℂ) * Complex.I)
      = Complex.exp (((s + t * r : ℝ) : ℂ) * (p.1 : ℂ) * Complex.I)
        * Complex.exp (((t * q : ℝ) : ℂ) * (p.2 : ℂ) * Complex.I) := by
    intro p
    rw [← Complex.exp_add, hL]
    congr 1
    push_cast
    ring
  simp_rw [h2]
  rw [integral_prod_mul (μ := stdN) (ν := stdN)
    (fun x : ℝ => Complex.exp (((s + t * r : ℝ) : ℂ) * (x : ℂ) * Complex.I))
    (fun y : ℝ => Complex.exp (((t * q : ℝ) : ℂ) * (y : ℂ) * Complex.I)),
    ← charFun_apply_real, ← charFun_apply_real, charFun_gaussianReal, charFun_gaussianReal,
    ← Complex.exp_add]
  congr 1
  have h3 : (s • a + t • a') ⬝ᵥ (s • a + t • a') = (s + t * r) ^ 2 + (t * q) ^ 2 := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm a' a, ha, ha', hr]
    rw [mul_pow t q, hq2]
    ring
  rw [h3]
  push_cast
  ring

/-- A slice with a unit direction is standard normal. -/
theorem map_slice {K : ℕ} {a : Fin K → ℝ} (ha : a ⬝ᵥ a = 1) : (stdPi K).map (fun z => a ⬝ᵥ z) = stdN := by
  have hm : Measurable fun z : Fin K → ℝ => (a ⬝ᵥ z, a ⬝ᵥ z) := by
    unfold dotProduct
    fun_prop
  have h := congrArg (fun m : Measure (ℝ × ℝ) => m.map Prod.fst)
    (map_pair ha ha ha (by norm_num : (1 : ℝ) ^ 2 ≤ 1))
  simp only [corrLaw] at h
  rw [Measure.map_map measurable_fst hm, Measure.map_map measurable_fst (by fun_prop)] at h
  exact h.trans measurePreserving_fst.map_eq

/-- Cauchy–Schwarz for unit directions. -/
lemma sq_dot_le_one {K : ℕ} {a a' : Fin K → ℝ} (ha : a ⬝ᵥ a = 1) (ha' : a' ⬝ᵥ a' = 1) : (a ⬝ᵥ a') ^ 2 ≤ 1 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a a'
  have e : ∀ b : Fin K → ℝ, ∑ i, b i ^ 2 = b ⬝ᵥ b := fun b => by simp [dotProduct, sq]
  rw [e, e, ha, ha'] at h
  simpa [dotProduct] using h

/-! ### Covariance of two slices -/

/-- **Covariance of two slices of one batch.** The pair `(a · z, a' · z)` has the law `P_r`, and the statistics of the
two slices have covariance `2 (1 - 1/N) C_H(r) + V_H(r)/N`. -/
theorem cov_slices {K N : ℕ} (hN : 0 < N) {a a' : Fin K → ℝ} (ha : a ⬝ᵥ a = 1) (ha' : a' ⬝ᵥ a' = 1) {r : ℝ}
    (hr : a ⬝ᵥ a' = r) {H : ℝ → ℝ → ℝ} (hH : Measurable (Function.uncurry H)) (hb : ∃ B, ∀ x y, |H x y| ≤ B)
    (hs : ∀ x y, H x y = H y x) (hdeg : ∀ x, ∫ y, H x y ∂stdN = 0) :
    (stdPi K).map (fun z => (a ⬝ᵥ z, a' ⬝ᵥ z)) = corrLaw r ∧
      cov[fun z : Fin N → Fin K → ℝ => doubleSum H (fun j => a ⬝ᵥ z j),
          fun z => doubleSum H (fun j => a' ⬝ᵥ z j); Measure.pi fun _ => stdPi K]
        = 2 * (1 - 1 / (N : ℝ)) * cH H r + vH H r / N := by
  have hr1 : r ^ 2 ≤ 1 := hr ▸ sq_dot_le_one ha ha'
  have hp := map_pair ha ha' hr hr1
  refine ⟨hp, ?_⟩
  have hm : Measurable fun z : Fin K → ℝ => (a ⬝ᵥ z, a' ⬝ᵥ z) := by
    unfold dotProduct
    fun_prop
  have hHx : ∀ x, Measurable (H x) := fun x => hH.comp (measurable_const.prodMk measurable_id)
  have hd1 : ∀ x, ∫ p, H x p.1 ∂corrLaw r = 0 := by
    intro x
    have h1 : (corrLaw r).map Prod.fst = stdN := by
      rw [← hp, Measure.map_map measurable_fst hm]
      exact map_slice ha
    have := integral_map (μ := corrLaw r) measurable_fst.aemeasurable (hHx x).aestronglyMeasurable
    rw [← this, h1, hdeg]
  have hd2 : ∀ x, ∫ p, H x p.2 ∂corrLaw r = 0 := by
    intro x
    have h1 : (corrLaw r).map Prod.snd = stdN := by
      rw [← hp, Measure.map_map measurable_snd hm]
      exact map_slice ha'
    have := integral_map (μ := corrLaw r) measurable_snd.aemeasurable (hHx x).aestronglyMeasurable
    rw [← this, h1, hdeg]
  exact cov_doubleSum (μ := Measure.pi fun _ : Fin N => stdPi K) (P := corrLaw r) hN
    (Z := fun j z => (a ⬝ᵥ z j, a' ⬝ᵥ z j)) (fun j => hm.comp (measurable_pi_apply j))
    (iIndepFun_pi (μ := fun _ : Fin N => stdPi K) (X := fun _ z => (a ⬝ᵥ z, a' ⬝ᵥ z)) fun _ => hm.aemeasurable)
    (fun j => by
      rw [← hp, ← (measurePreserving_eval (fun _ : Fin N => stdPi K) j).map_eq,
        Measure.map_map hm (measurable_pi_apply j),
        (measurePreserving_eval (fun _ : Fin N => stdPi K) j).map_eq]
      rfl)
    hH hH hb hb hs hs hd1 hd2

/-! ### Regularity of `F` -/

lemma cH_eq {H : ℝ → ℝ → ℝ} (hH : Measurable (Function.uncurry H)) (r : ℝ) :
    cH H r = ∫ u, ∫ v, H u.1 v.1 * H (r * u.1 + √(1 - r ^ 2) * u.2) (r * v.1 + √(1 - r ^ 2) * v.2)
      ∂(stdN.prod stdN) ∂(stdN.prod stdN) := by
  have hF : Measurable fun w : (ℝ × ℝ) × (ℝ × ℝ) => H w.1.1 w.2.1 * H w.1.2 w.2.2 :=
    (hH.comp (measurable_fst.fst.prodMk measurable_snd.fst)).mul
      (hH.comp (measurable_fst.snd.prodMk measurable_snd.snd))
  have hT : Measurable fun p : ℝ × ℝ => (p.1, r * p.1 + √(1 - r ^ 2) * p.2) := by fun_prop
  have hin : StronglyMeasurable fun p : ℝ × ℝ => ∫ q, H p.1 q.1 * H p.2 q.2 ∂corrLaw r :=
    hF.stronglyMeasurable.integral_prod_right'
  unfold cH
  conv_lhs => arg 1; rw [corrLaw]
  rw [integral_map hT.aemeasurable (by rw [← corrLaw]; exact hin.aestronglyMeasurable)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [corrLaw, integral_map hT.aemeasurable
    (show Measurable (fun q : ℝ × ℝ => H u.1 q.1 * H (r * u.1 + √(1 - r ^ 2) * u.2) q.2) from
      (hF.comp (measurable_prodMk_left (x := (u.1, r * u.1 + √(1 - r ^ 2) * u.2))) :)).aestronglyMeasurable]

lemma measurable_cH {H : ℝ → ℝ → ℝ} (hH : Measurable (Function.uncurry H)) : Measurable (cH H) := by
  have e : cH H = fun r => ∫ u, ∫ v, H u.1 v.1
      * H (r * u.1 + √(1 - r ^ 2) * u.2) (r * v.1 + √(1 - r ^ 2) * v.2) ∂(stdN.prod stdN) ∂(stdN.prod stdN) :=
    funext (cH_eq hH)
  rw [e]
  have hF : Measurable fun w : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) => H w.1.2.1 w.2.1
      * H (w.1.1 * w.1.2.1 + √(1 - w.1.1 ^ 2) * w.1.2.2) (w.1.1 * w.2.1 + √(1 - w.1.1 ^ 2) * w.2.2) :=
    (hH.comp (measurable_fst.snd.fst.prodMk measurable_snd.fst)).mul
      (hH.comp ((by fun_prop : Measurable fun w : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) =>
        w.1.1 * w.1.2.1 + √(1 - w.1.1 ^ 2) * w.1.2.2).prodMk (by fun_prop)))
  have h1 : StronglyMeasurable fun p : ℝ × (ℝ × ℝ) => ∫ v, H p.2.1 v.1
      * H (p.1 * p.2.1 + √(1 - p.1 ^ 2) * p.2.2) (p.1 * v.1 + √(1 - p.1 ^ 2) * v.2) ∂(stdN.prod stdN) :=
    hF.stronglyMeasurable.integral_prod_right'
  exact h1.integral_prod_right'.measurable

lemma integral_corrLaw {f : ℝ × ℝ → ℝ} (hf : Measurable f) (r : ℝ) :
    ∫ p, f p ∂corrLaw r = ∫ u, f (u.1, r * u.1 + √(1 - r ^ 2) * u.2) ∂(stdN.prod stdN) := by
  rw [corrLaw, integral_map (by fun_prop) hf.aestronglyMeasurable]

lemma vH_eq {H : ℝ → ℝ → ℝ} (hH : Measurable (Function.uncurry H)) (hb : ∃ B, ∀ x y, |H x y| ≤ B) (r : ℝ) :
    vH H r = (∫ p, H p.1 p.1 * H p.2 p.2 ∂corrLaw r)
      - (∫ p, H p.1 p.1 ∂corrLaw r) * ∫ p, H p.2 p.2 ∂corrLaw r := by
  obtain ⟨B, hB⟩ := hb
  have h1 : Measurable fun p : ℝ × ℝ => H p.1 p.1 := hH.comp (measurable_fst.prodMk measurable_fst)
  have h2 : Measurable fun p : ℝ × ℝ => H p.2 p.2 := hH.comp (measurable_snd.prodMk measurable_snd)
  have hL : ∀ f : ℝ × ℝ → ℝ, Measurable f → (∀ p, |f p| ≤ B) → MemLp f 2 (corrLaw r) := fun f hf h =>
    MemLp.of_bound hf.aestronglyMeasurable B (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using h p)
  rw [vH, covariance_eq_sub (hL _ h1 fun _ => hB _ _) (hL _ h2 fun _ => hB _ _)]
  rfl

lemma measurable_vH {H : ℝ → ℝ → ℝ} (hH : Measurable (Function.uncurry H)) (hb : ∃ B, ∀ x y, |H x y| ≤ B) :
    Measurable (vH H) := by
  have key : ∀ f : ℝ × ℝ → ℝ, Measurable f → Measurable fun r => ∫ p, f p ∂corrLaw r := by
    intro f hf
    have e : (fun r => ∫ p, f p ∂corrLaw r)
        = fun r => ∫ u, f (u.1, r * u.1 + √(1 - r ^ 2) * u.2) ∂(stdN.prod stdN) :=
      funext (integral_corrLaw hf)
    rw [e]
    have hF : Measurable fun w : ℝ × (ℝ × ℝ) => f (w.2.1, w.1 * w.2.1 + √(1 - w.1 ^ 2) * w.2.2) :=
      hf.comp (by fun_prop)
    exact hF.stronglyMeasurable.integral_prod_right'.measurable
  have h1 : Measurable fun p : ℝ × ℝ => H p.1 p.1 := hH.comp (measurable_fst.prodMk measurable_fst)
  have h2 : Measurable fun p : ℝ × ℝ => H p.2 p.2 := hH.comp (measurable_snd.prodMk measurable_snd)
  have e : vH H = fun r => (∫ p, H p.1 p.1 * H p.2 p.2 ∂corrLaw r)
      - (∫ p, H p.1 p.1 ∂corrLaw r) * ∫ p, H p.2 p.2 ∂corrLaw r := funext (vH_eq hH hb)
  rw [e]
  exact (key _ (h1.mul h2)).sub ((key _ h1).mul (key _ h2))

lemma measurable_fH (N : ℕ) {H : ℝ → ℝ → ℝ} (hH : Measurable (Function.uncurry H))
    (hb : ∃ B, ∀ x y, |H x y| ≤ B) : Measurable (fH N H) :=
  (measurable_const.mul (measurable_cH hH)).add ((measurable_vH hH hb).div_const _)

lemma abs_fH_le (N : ℕ) {H : ℝ → ℝ → ℝ} (hH : Measurable (Function.uncurry H))
    (hb : ∃ B, ∀ x y, |H x y| ≤ B) : ∃ C, ∀ r, |fH N H r| ≤ C := by
  have hb' := hb
  obtain ⟨B, hB⟩ := hb
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  have hint : ∀ (ρ : Measure (ℝ × ℝ)) [IsProbabilityMeasure ρ] (f : ℝ × ℝ → ℝ) (C : ℝ), (∀ p, |f p| ≤ C) →
      |∫ p, f p ∂ρ| ≤ C := by
    intro ρ _ f C h
    have := norm_integral_le_of_norm_le_const (μ := ρ) (f := f) (C := C)
      (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using h p)
    simpa [Real.norm_eq_abs] using this
  have hmul : ∀ a b c d, |H a b * H c d| ≤ B * B := fun a b c d => by
    rw [abs_mul]
    exact mul_le_mul (hB _ _) (hB _ _) (abs_nonneg _) hB0
  have hc : ∀ r, |cH H r| ≤ B * B := fun r =>
    hint _ _ _ fun p => hint _ _ _ fun q => hmul _ _ _ _
  have hv : ∀ r, |vH H r| ≤ B * B + B * B := by
    intro r
    rw [vH_eq hH hb']
    refine (abs_sub _ _).trans (add_le_add (hint _ _ _ fun p => hmul _ _ _ _) ?_)
    rw [abs_mul]
    exact mul_le_mul (hint _ _ _ fun p => hB _ _) (hint _ _ _ fun p => hB _ _) (abs_nonneg _) hB0
  refine ⟨|2 * (1 - 1 / (N : ℝ))| * (B * B) + (B * B + B * B) / N, fun r => ?_⟩
  unfold fH
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hc r) (abs_nonneg _)
  · rw [abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (hv r) (Nat.cast_nonneg _)

/-! ### Variance over random directions -/

/-- Expectation of a function of two different members of an i.i.d. family. -/
lemma integral_pi_pair {E : Type*} [MeasurableSpace E] {M : ℕ} {ν : Measure E} [IsProbabilityMeasure ν]
    {m n : Fin M} (hmn : m ≠ n) {f : E × E → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ p, |f p| ≤ C) :
    ∫ A, f (A m, A n) ∂(Measure.pi fun _ : Fin M => ν) = ∫ a, ∫ b, f (a, b) ∂ν ∂ν := by
  have hi : iIndepFun (fun (i : Fin M) (A : Fin M → E) => A i) (Measure.pi fun _ => ν) :=
    iIndepFun_pi (μ := fun _ : Fin M => ν) (X := fun _ x => x) fun _ => aemeasurable_id
  have hmap : (Measure.pi fun _ : Fin M => ν).map (fun A => (A m, A n)) = ν.prod ν := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply m).aemeasurable
      (measurable_pi_apply n).aemeasurable).1 (hi.indepFun hmn),
      (measurePreserving_eval (fun _ : Fin M => ν) m).map_eq,
      (measurePreserving_eval (fun _ : Fin M => ν) n).map_eq]
  have h1 : ∫ p, f p ∂((Measure.pi fun _ : Fin M => ν).map (fun A => (A m, A n)))
      = ∫ A, f (A m, A n) ∂(Measure.pi fun _ : Fin M => ν) :=
    integral_map ((measurable_pi_apply m).prodMk (measurable_pi_apply n)).aemeasurable hf.aestronglyMeasurable
  rw [← h1, hmap]
  exact integral_prod _ (integrable_of_abs_le hf C hC)

/-- The mean of the statistic of one slice. -/
lemma integral_slice {K N : ℕ} (hN : 0 < N) {a : Fin K → ℝ} (ha : a ⬝ᵥ a = 1) {H : ℝ → ℝ → ℝ}
    (hH : Measurable (Function.uncurry H)) (hb : ∃ B, ∀ x y, |H x y| ≤ B)
    (hdeg : ∀ x, ∫ y, H x y ∂stdN = 0) :
    ∫ z, doubleSum H (fun j => a ⬝ᵥ z j) ∂(Measure.pi fun _ : Fin N => stdPi K) = ∫ x, H x x ∂stdN := by
  have hm : Measurable fun z : Fin K → ℝ => a ⬝ᵥ z := by
    unfold dotProduct
    fun_prop
  have hmm : Measurable fun z : Fin K → ℝ => (a ⬝ᵥ z, a ⬝ᵥ z) := hm.prodMk hm
  have hlaw : (stdPi K).map (fun z => (a ⬝ᵥ z, a ⬝ᵥ z)) = stdN.map (fun x => (x, x)) := by
    rw [← map_slice ha, Measure.map_map (by fun_prop) hm]
    rfl
  have := (Measure.isProbabilityMeasure_map_iff (μ := stdN) (f := fun x : ℝ => (x, x)) (by fun_prop)).2 inferInstance
  have h := integral_doubleSum (μ := Measure.pi fun _ : Fin N => stdPi K) (P := stdN.map fun x => (x, x)) hN
    (Z := fun j z => (a ⬝ᵥ z j, a ⬝ᵥ z j)) (fun j => hmm.comp (measurable_pi_apply j))
    (iIndepFun_pi (μ := fun _ : Fin N => stdPi K) (X := fun _ z => (a ⬝ᵥ z, a ⬝ᵥ z)) fun _ => hmm.aemeasurable)
    (fun j => by
      rw [← hlaw]
      conv_rhs => rw [← (measurePreserving_eval (fun _ : Fin N => stdPi K) j).map_eq]
      rw [Measure.map_map hmm (measurable_pi_apply j)]
      rfl) hH hb (fun x => by
      rw [integral_map (by fun_prop) (show Measurable (fun p : ℝ × ℝ => H x p.1) from
        hH.comp (measurable_const.prodMk measurable_fst)).aestronglyMeasurable]
      exact hdeg x)
  rw [h, integral_map (by fun_prop) (show Measurable (fun p : ℝ × ℝ => H p.1 p.1) from
    hH.comp (measurable_fst.prodMk measurable_fst)).aestronglyMeasurable]

/-- **Variance of the sliced statistic.** For `M` i.i.d. directions with law `ν` on the unit sphere, independent of
the batch, `Var S = F(1)/M + (1 - 1/M) E F(a · a')`. -/
theorem var_S {K M N : ℕ} (hM : 0 < M) (hN : 0 < N) {ν : Measure (Fin K → ℝ)} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ a ∂ν, a ⬝ᵥ a = 1) {H : ℝ → ℝ → ℝ} (hH : Measurable (Function.uncurry H))
    (hb : ∃ B, ∀ x y, |H x y| ≤ B) (hs : ∀ x y, H x y = H y x) (hdeg : ∀ x, ∫ y, H x y ∂stdN = 0) :
    Var[sliced H; (Measure.pi fun _ : Fin M => ν).prod (Measure.pi fun _ : Fin N => stdPi K)]
      = fH N H 1 / M + (1 - 1 / (M : ℝ)) * ∫ a, ∫ a', fH N H (a ⬝ᵥ a') ∂ν ∂ν := by
  set ρ := Measure.pi fun _ : Fin M => ν with hρ
  set ζ := Measure.pi fun _ : Fin N => stdPi K with hζ
  have hb' := hb
  obtain ⟨B, hB⟩ := hb
  have hunit : ∀ᵐ A ∂ρ, ∀ m, A m ⬝ᵥ A m = 1 := by
    rw [ae_all_iff]
    intro m
    exact (measurePreserving_eval (fun _ : Fin M => ν) m).quasiMeasurePreserving.ae hν
  -- one slice as a function of directions and batch
  have hTm : ∀ m : Fin M, Measurable fun ω : (Fin M → Fin K → ℝ) × (Fin N → Fin K → ℝ) =>
      doubleSum H (fun j => ω.1 m ⬝ᵥ ω.2 j) := by
    intro m
    have hd : ∀ j : Fin N, Measurable fun ω : (Fin M → Fin K → ℝ) × (Fin N → Fin K → ℝ) => ω.1 m ⬝ᵥ ω.2 j := by
      intro j
      unfold dotProduct
      fun_prop
    unfold doubleSum
    exact measurable_const.mul (Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun k _ =>
      hH.comp ((hd j).prodMk (hd k)))
  have hTb : ∀ x : Fin N → ℝ, |doubleSum H x| ≤ |1 / (N : ℝ)| * ∑ _j : Fin N, ∑ _k : Fin N, B := by
    intro x
    unfold doubleSum
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hB _ _)
  have hSm : Measurable (sliced (K := K) (M := M) (N := N) H) :=
    measurable_const.mul (Finset.measurable_sum _ fun m _ => hTm m)
  obtain ⟨C, hC⟩ : ∃ C, ∀ ω : (Fin M → Fin K → ℝ) × (Fin N → Fin K → ℝ), |sliced H ω| ≤ C := by
    refine ⟨|1 / (M : ℝ)| * ∑ _m : Fin M, |1 / (N : ℝ)| * ∑ _j : Fin N, ∑ _k : Fin N, B, fun ω => ?_⟩
    unfold sliced
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => hTb _)) (abs_nonneg _)
  set μ0 := ∫ x, H x x ∂stdN with hμ0
  have hslice : ∀ (A : Fin M → Fin K → ℝ) (m : Fin M),
      MemLp (fun z : Fin N → Fin K → ℝ => doubleSum H (fun j => A m ⬝ᵥ z j)) 2 ζ := fun A m =>
    MemLp.of_bound ((hTm m).comp measurable_prodMk_left).aestronglyMeasurable _
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hTb _)
  have hmean : ∀ᵐ A ∂ρ, ∫ z, sliced H (A, z) ∂ζ = μ0 := by
    filter_upwards [hunit] with A hA
    unfold sliced
    rw [integral_const_mul, integral_finsetSum _ fun m _ => (hslice A m).integrable one_le_two]
    simp only [hζ, integral_slice hN (hA _) hH hb' hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← hμ0]
    have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    field_simp
  have hSi : Integrable (sliced (K := K) (M := M) (N := N) H) (ρ.prod ζ) := integrable_of_abs_le hSm C hC
  have hES : ∫ ω, sliced H ω ∂(ρ.prod ζ) = μ0 := by
    rw [integral_prod _ hSi, integral_congr_ae hmean]
    simp
  have hsq : Integrable (fun ω => (sliced (K := K) (M := M) (N := N) H ω - μ0) ^ 2) (ρ.prod ζ) := by
    refine integrable_of_abs_le ((hSm.sub_const _).pow_const 2) ((C + |μ0|) ^ 2) fun ω => ?_
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hC ω) le_rfl)) 2
  obtain ⟨CF, hCF⟩ := abs_fH_le N hH hb'
  have hFm := measurable_fH N hH hb'
  have hdot : ∀ m n : Fin M, Measurable fun A : Fin M → Fin K → ℝ => A m ⬝ᵥ A n := by
    intro m n
    unfold dotProduct
    fun_prop
  have hFi : ∀ m n : Fin M, Integrable (fun A => fH N H (A m ⬝ᵥ A n)) ρ := fun m n =>
    integrable_of_abs_le (hFm.comp (hdot m n)) CF fun A => hCF _
  have hcond : ∀ᵐ A ∂ρ, ∫ z, (sliced H (A, z) - μ0) ^ 2 ∂ζ
      = (1 / (M : ℝ)) ^ 2 * ∑ m, ∑ n, fH N H (A m ⬝ᵥ A n) := by
    filter_upwards [hunit, hmean] with A hA hAm
    have h1 : ∫ z, (sliced H (A, z) - μ0) ^ 2 ∂ζ = Var[fun z => sliced H (A, z); ζ] := by
      have hm' : AEMeasurable (fun z => sliced H (A, z)) ζ := (hSm.comp measurable_prodMk_left).aemeasurable
      rw [variance_eq_integral hm', hAm]
    rw [h1]
    unfold sliced
    rw [variance_const_mul, variance_fun_sum fun m => hslice A m]
    congr 1
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    exact (cov_slices hN (hA m) (hA n) rfl hH hb' hs hdeg).2
  rw [variance_eq_integral hSm.aemeasurable, hES, integral_prod _ hsq, integral_congr_ae hcond,
    integral_const_mul, integral_finsetSum _ fun m _ => integrable_finsetSum _ fun n _ => hFi m n]
  simp_rw [integral_finsetSum _ fun n _ => hFi _ n]
  set I := ∫ a, ∫ a', fH N H (a ⬝ᵥ a') ∂ν ∂ν with hI
  have hterm : ∀ m n : Fin M, ∫ A, fH N H (A m ⬝ᵥ A n) ∂ρ = I + if m = n then fH N H 1 - I else 0 := by
    intro m n
    split_ifs with h
    · subst h
      have : ∀ᵐ A ∂ρ, fH N H (A m ⬝ᵥ A m) = fH N H 1 := by
        filter_upwards [hunit] with A hA
        rw [hA m]
      rw [integral_congr_ae this]
      simp
    · have hf : Measurable fun p : (Fin K → ℝ) × (Fin K → ℝ) => fH N H (p.1 ⬝ᵥ p.2) := by
        refine hFm.comp ?_
        unfold dotProduct
        fun_prop
      rw [add_zero]
      exact integral_pi_pair h hf CF fun p => hCF _
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  field_simp
  ring

/-! ### Moments of the inner product of two directions -/

/-- A product of coordinates of a unit vector is bounded by one. -/
lemma abs_coord_le {K : ℕ} {a : Fin K → ℝ} (ha : a ⬝ᵥ a = 1) (i : Fin K) : |a i| ≤ 1 := by
  have h : a i * a i ≤ a ⬝ᵥ a :=
    Finset.single_le_sum (f := fun k => a k * a k) (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)
  rw [ha] at h
  exact abs_le_of_sq_le_sq (by simpa [sq] using h) zero_le_one

lemma integrable_coord2 {K : ℕ} {ν : Measure (Fin K → ℝ)} [IsProbabilityMeasure ν] (hν : ∀ᵐ a ∂ν, a ⬝ᵥ a = 1)
    (i j : Fin K) : Integrable (fun a => a i * a j) ν := by
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [hν] with a ha
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_one₀ (abs_coord_le ha i) (abs_nonneg _) (abs_coord_le ha j)

lemma integrable_coord4 {K : ℕ} {ν : Measure (Fin K → ℝ)} [IsProbabilityMeasure ν] (hν : ∀ᵐ a ∂ν, a ⬝ᵥ a = 1)
    (i j k l : Fin K) : Integrable (fun a => a i * a j * a k * a l) ν := by
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [hν] with a ha
  have h := fun i => abs_coord_le ha i
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
  exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (h i) (abs_nonneg _) (h j)) (abs_nonneg _) (h k))
    (abs_nonneg _) (h l)

/-- `E (a · a')² = 1/K` when `E a_i a_j = δ_ij/K`. -/
theorem moment_two {K : ℕ} {ν : Measure (Fin K → ℝ)} [IsProbabilityMeasure ν] (hν : ∀ᵐ a ∂ν, a ⬝ᵥ a = 1)
    (h2 : ∀ i j, ∫ a, a i * a j ∂ν = (if i = j then 1 else 0) / (K : ℝ)) :
    ∫ a, ∫ a', (a ⬝ᵥ a') ^ 2 ∂ν ∂ν = 1 / (K : ℝ) := by
  have e : ∀ a a' : Fin K → ℝ, (a ⬝ᵥ a') ^ 2 = ∑ i, ∑ j, (a i * a j) * (a' i * a' j) := by
    intro a a'
    rw [sq, dotProduct, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hin : ∀ a : Fin K → ℝ, ∫ a', (a ⬝ᵥ a') ^ 2 ∂ν
      = ∑ i, ∑ j, (a i * a j) * ((if i = j then 1 else 0) / (K : ℝ)) := by
    intro a
    simp_rw [e]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (integrable_coord2 hν i j).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (integrable_coord2 hν i j).const_mul _]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, h2]
  simp_rw [hin]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (integrable_coord2 hν i j).mul_const _]
  have : ∀ i : Fin K, ∫ a, ∑ j, a i * a j * ((if i = j then 1 else 0) / (K : ℝ)) ∂ν = (1 / (K : ℝ)) ^ 2 := by
    intro i
    rw [integral_finsetSum _ fun j _ => (integrable_coord2 hν i j).mul_const _]
    simp_rw [integral_mul_const, h2]
    rw [Finset.sum_eq_single i]
    · simp [sq]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  simp_rw [this]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases eq_or_ne (K : ℝ) 0 with h | h
  · simp [h]
  · field_simp

/-- The fourth moments of the uniform law on the unit sphere of `ℝ^K`. -/
def HasUniformFourth {K : ℕ} (ν : Measure (Fin K → ℝ)) : Prop :=
  ∀ i j k l, ∫ a, a i * a j * a k * a l ∂ν
    = ((if i = j then 1 else 0) * (if k = l then 1 else 0) + (if i = k then 1 else 0) * (if j = l then 1 else 0)
      + (if i = l then 1 else 0) * (if j = k then 1 else 0)) / ((K : ℝ) * (K + 2))

/-- The second moments follow from the fourth moments on the unit sphere. -/
lemma second_of_fourth {K : ℕ} {ν : Measure (Fin K → ℝ)} [IsProbabilityMeasure ν] (hν : ∀ᵐ a ∂ν, a ⬝ᵥ a = 1)
    (h4 : HasUniformFourth ν) (i j : Fin K) : ∫ a, a i * a j ∂ν = (if i = j then 1 else 0) / (K : ℝ) := by
  have hK : (0 : ℝ) < K := by exact_mod_cast i.pos
  have e : ∀ᵐ a ∂ν, a i * a j = ∑ k, a i * a j * a k * a k := by
    filter_upwards [hν] with a ha
    simp_rw [mul_assoc (a i * a j)]
    rw [← Finset.mul_sum, ← dotProduct, ha, mul_one]
  rw [integral_congr_ae e, integral_finsetSum _ fun k _ => integrable_coord4 hν i j k k]
  simp_rw [h4 i j]
  rw [← Finset.sum_div]
  rcases eq_or_ne i j with h | h
  · subst h
    simp only [ite_true, mul_one, one_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
    field_simp
    ring
  · have h1 : ∀ k : Fin K, (if i = k then (1 : ℝ) else 0) * (if j = k then 1 else 0) = 0 := by
      intro k
      by_cases hik : i = k
      · subst hik
        simp [Ne.symm h]
      · simp [hik]
    simp [h, h1]

/-- `E (a · a')⁴ = 3/(K (K + 2))` when the fourth moments are those of the uniform law. -/
theorem moment_four {K : ℕ} {ν : Measure (Fin K → ℝ)} [IsProbabilityMeasure ν] (hν : ∀ᵐ a ∂ν, a ⬝ᵥ a = 1)
    (h4 : HasUniformFourth ν) : ∫ a, ∫ a', (a ⬝ᵥ a') ^ 4 ∂ν ∂ν = 3 / ((K : ℝ) * (K + 2)) := by
  have e : ∀ a a' : Fin K → ℝ, (a ⬝ᵥ a') ^ 4
      = ∑ i, ∑ j, ∑ k, ∑ l, (a i * a j * a k * a l) * (a' i * a' j * a' k * a' l) := by
    intro a a'
    have : (a ⬝ᵥ a') ^ 4 = (a ⬝ᵥ a') * (a ⬝ᵥ a') * (a ⬝ᵥ a') * (a ⬝ᵥ a') := by ring
    rw [this, dotProduct]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have swap : ∀ f : Fin K → Fin K → Fin K → Fin K → (Fin K → ℝ) → ℝ, (∀ i j k l, Integrable (f i j k l) ν) →
      ∫ a, ∑ i, ∑ j, ∑ k, ∑ l, f i j k l a ∂ν = ∑ i, ∑ j, ∑ k, ∑ l, ∫ a, f i j k l a ∂ν := by
    intro f hf
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
      integrable_finsetSum _ fun l _ => hf i j k l]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hf i j k l]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hf i j k l]
    exact Finset.sum_congr rfl fun k _ => integral_finsetSum _ fun l _ => hf i j k l
  set m : Fin K → Fin K → Fin K → Fin K → ℝ := fun i j k l => ∫ a, a i * a j * a k * a l ∂ν with hm
  have hin : ∀ a : Fin K → ℝ, ∫ a', (a ⬝ᵥ a') ^ 4 ∂ν
      = ∑ i, ∑ j, ∑ k, ∑ l, (a i * a j * a k * a l) * m i j k l := by
    intro a
    simp_rw [e]
    rw [swap _ fun i j k l => (integrable_coord4 hν i j k l).const_mul _]
    simp only [integral_const_mul, hm]
  simp_rw [hin]
  rw [swap _ fun i j k l => (integrable_coord4 hν i j k l).mul_const _]
  simp_rw [integral_mul_const]
  set d : Fin K → Fin K → ℝ := fun i j => if i = j then 1 else 0 with hd
  have hm4 : ∀ i j k l, m i j k l = (d i j * d k l + d i k * d j l + d i l * d j k) / ((K : ℝ) * (K + 2)) :=
    fun i j k l => h4 i j k l
  have key : ∀ i j k l : Fin K, (∫ a, a i * a j * a k * a l ∂ν) * m i j k l
      = (d i j * d k l + d i k * d j l + d i l * d j k) ^ 2 / ((K : ℝ) * (K + 2)) ^ 2 := by
    intro i j k l
    change m i j k l * m i j k l = _
    rw [hm4, ← sq, div_pow]
  simp_rw [key]
  have hsq : ∀ i j : Fin K, d i j * d i j = d i j := fun i j => by
    simp only [hd]; split_ifs <;> simp
  have expand : ∀ i j k l : Fin K, (d i j * d k l + d i k * d j l + d i l * d j k) ^ 2
      = d i j * d k l + d i k * d j l + d i l * d j k
        + 2 * ((d i j * d k l) * (d i k * d j l) + (d i j * d k l) * (d i l * d j k)
          + (d i k * d j l) * (d i l * d j k)) := by
    intro i j k l
    have h1 := hsq i j
    have h2 := hsq k l
    have h3 := hsq i k
    have h4' := hsq j l
    have h5 := hsq i l
    have h6 := hsq j k
    linear_combination (d k l * d k l) * h1 + d i j * h2 + (d j l * d j l) * h3 + d i k * h4'
      + (d j k * d j k) * h5 + d i l * h6
  have sumd : ∀ (i : Fin K) (f : Fin K → ℝ), ∑ j, d i j * f j = f i := fun i f => by
    simp [hd]
  have sumd' : ∀ i : Fin K, ∑ j, d i j = 1 := fun i => by simp [hd]
  have hdd : ∀ i : Fin K, d i i = 1 := fun i => by simp [hd]
  have hcomm : ∀ i j : Fin K, d i j = d j i := fun i j => by simp only [hd, eq_comm]
  have total : ∑ i, ∑ j, ∑ k, ∑ l, (d i j * d k l + d i k * d j l + d i l * d j k) ^ 2
      = 3 * (K : ℝ) * (K + 2) := by
    have s1 : ∑ i, ∑ j, ∑ k, ∑ l, d i j * d k l = (K : ℝ) * K := by
      simp only [← Finset.mul_sum, sumd', mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have s2 : ∑ i, ∑ j, ∑ k, ∑ l, d i k * d j l = (K : ℝ) * K := by
      simp only [← Finset.mul_sum, sumd', mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have s3 : ∑ i, ∑ j, ∑ k, ∑ l, d i l * d j k = (K : ℝ) * K := by
      have : ∀ i j : Fin K, ∑ k, ∑ l, d i l * d j k = 1 := fun i j => by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, sumd', mul_one]
      simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have c1 : ∑ i, ∑ j, ∑ k, ∑ l, (d i j * d k l) * (d i k * d j l) = (K : ℝ) := by
      have : ∀ i j k l : Fin K, (d i j * d k l) * (d i k * d j l) = d i j * (d i k * (d k l * d j l)) := by
        intros; ring
      simp only [this, ← Finset.mul_sum, sumd, hdd, hsq, mul_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have c2 : ∑ i, ∑ j, ∑ k, ∑ l, (d i j * d k l) * (d i l * d j k) = (K : ℝ) := by
      have : ∀ i j k l : Fin K, (d i j * d k l) * (d i l * d j k) = d i j * (d j k * (d i l * d k l)) := by
        intros; ring
      simp only [this, ← Finset.mul_sum, sumd, hdd, hsq, mul_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have c3 : ∑ i, ∑ j, ∑ k, ∑ l, (d i k * d j l) * (d i l * d j k) = (K : ℝ) := by
      have : ∀ i j k l : Fin K, (d i k * d j l) * (d i l * d j k) = d i k * (d j k * (d i l * d j l)) := by
        intros; ring
      have h1 : ∀ i j : Fin K, ∑ k, ∑ l, (d i k * d j l) * (d i l * d j k) = d i j := by
        intro i j
        simp only [this, ← Finset.mul_sum, sumd, hcomm j i, hsq]
      simp only [h1, sumd', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    simp only [expand, Finset.sum_add_distrib, mul_add, ← Finset.mul_sum (a := (2 : ℝ))]
    rw [s1, s2, s3, c1, c2, c3]
    ring
  simp only [← Finset.sum_div]
  rw [total]
  rcases eq_or_ne (K : ℝ) 0 with h | h
  · simp [h]
  · have : (K : ℝ) + 2 ≠ 0 := by positivity
    field_simp

/-! ### The uniform law on the sphere -/

/-- Normalisation `g ↦ g/|g|`. -/
noncomputable def normalise {K : ℕ} (g : Fin K → ℝ) : Fin K → ℝ := fun i => g i / √(g ⬝ᵥ g)

/-- The uniform law on the unit sphere of `ℝ^K`: the law of `g/|g|` for a standard normal vector `g`. It is invariant
under orthogonal maps (`uniform_map_orthogonal`) and carried by the sphere (`uniform_unit`). -/
noncomputable def uniformSphere (K : ℕ) : Measure (Fin K → ℝ) := (stdPi K).map normalise

lemma measurable_normalise {K : ℕ} : Measurable (normalise (K := K)) := by
  unfold normalise dotProduct
  fun_prop

instance (K : ℕ) : IsProbabilityMeasure (uniformSphere K) :=
  (Measure.isProbabilityMeasure_map_iff measurable_normalise.aemeasurable).2 inferInstance

lemma measurable_mulVec' {K : ℕ} (O : Matrix (Fin K) (Fin K) ℝ) : Measurable fun z => O *ᵥ z := by
  unfold mulVec dotProduct
  fun_prop

/-- The standard normal law on `ℝ^K` is invariant under orthogonal matrices. -/
lemma stdPi_map_orthogonal {K : ℕ} (O : Matrix (Fin K) (Fin K) ℝ) (hO : O * Oᵀ = 1) :
    (stdPi K).map (fun z => O *ᵥ z) = stdPi K := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := stdPi K) (measurable_mulVec' O).aemeasurable).2 inferInstance
  refine Measure.ext_of_charFunDual ?_
  funext L
  set t : Fin K → ℝ := fun i => L (Pi.single i 1) with ht
  have hL : ∀ v : Fin K → ℝ, L v = t ⬝ᵥ v := by
    intro v
    conv_lhs => rw [pi_eq_sum_univ' v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hc : Measurable fun v : Fin K → ℝ => Complex.exp ((L v : ℂ) * Complex.I) := by fun_prop
  rw [charFunDual_apply, charFunDual_apply,
    integral_map (measurable_mulVec' O).aemeasurable hc.aestronglyMeasurable]
  simp_rw [hL, dotProduct_mulVec]
  rw [charFun_stdPi, charFun_stdPi]
  have : (t ᵥ* O) ⬝ᵥ (t ᵥ* O) = t ⬝ᵥ t := by
    conv_lhs => arg 2; rw [← mulVec_transpose]
    rw [dotProduct_mulVec, vecMul_vecMul, hO, vecMul_one]
  rw [this]

/-- The uniform law is invariant under orthogonal matrices. -/
theorem uniform_map_orthogonal {K : ℕ} (O : Matrix (Fin K) (Fin K) ℝ) (hO : O * Oᵀ = 1) :
    (uniformSphere K).map (fun z => O *ᵥ z) = uniformSphere K := by
  have hO' : Oᵀ * O = 1 := mul_eq_one_comm.1 hO
  have e : (fun z => O *ᵥ z) ∘ normalise = normalise ∘ fun z => O *ᵥ z := by
    funext g
    have hn : (O *ᵥ g) ⬝ᵥ (O *ᵥ g) = g ⬝ᵥ g := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hO', one_mulVec]
    have h1 : normalise g = (√(g ⬝ᵥ g))⁻¹ • g := by
      funext i
      simp [normalise, div_eq_inv_mul]
    have h2 : normalise (O *ᵥ g) = (√(g ⬝ᵥ g))⁻¹ • (O *ᵥ g) := by
      funext i
      simp [normalise, hn, div_eq_inv_mul]
    simp only [Function.comp, h1, h2, mulVec_smul]
  unfold uniformSphere
  rw [Measure.map_map (measurable_mulVec' O) measurable_normalise, e,
    ← Measure.map_map measurable_normalise (measurable_mulVec' O), stdPi_map_orthogonal O hO]

/-- The uniform law is carried by the unit sphere. -/
theorem uniform_unit {K : ℕ} (hK : 0 < K) : ∀ᵐ a ∂uniformSphere K, a ⬝ᵥ a = 1 := by
  have hm : MeasurableSet {a : Fin K → ℝ | a ⬝ᵥ a = 1} := by
    refine measurableSet_eq_fun ?_ measurable_const
    unfold dotProduct
    fun_prop
  refine (ae_map_iff measurable_normalise.aemeasurable hm).2 ?_
  have : NullSingletonClass stdN := nullSingletonClass_gaussianReal one_ne_zero
  have h0 : ∀ᵐ g ∂stdPi K, g ⟨0, hK⟩ ≠ 0 := by
    have : ∀ᵐ x ∂stdN, x ≠ (0 : ℝ) := by
      rw [ae_iff]
      simp only [ne_eq, not_not, Set.setOf_eq_eq_singleton]
      exact measure_singleton 0
    exact (measurePreserving_eval (fun _ : Fin K => stdN) ⟨0, hK⟩).quasiMeasurePreserving.ae this
  filter_upwards [h0] with g hg
  have hpos : 0 < g ⬝ᵥ g :=
    Finset.sum_pos' (fun k _ => mul_self_nonneg _) ⟨⟨0, hK⟩, Finset.mem_univ _, mul_self_pos.2 hg⟩
  have : normalise g ⬝ᵥ normalise g = (g ⬝ᵥ g) / (√(g ⬝ᵥ g) * √(g ⬝ᵥ g)) := by
    simp only [normalise, dotProduct, div_mul_div_comm, Finset.sum_div]
  rw [this, Real.mul_self_sqrt hpos.le, div_self hpos.ne']

/-- The uniform law on the unit sphere has the fourth moments `(δδ + δδ + δδ)/(K (K + 2))`. -/
theorem uniform_fourth_moments {K : ℕ} (hK : 0 < K) : HasUniformFourth (uniformSphere K) := by
  set σ := uniformSphere K with hσ
  have hunit := uniform_unit hK
  have inv : ∀ (O : Matrix (Fin K) (Fin K) ℝ), O * Oᵀ = 1 → ∀ f : (Fin K → ℝ) → ℝ, Measurable f →
      ∫ a, f (O *ᵥ a) ∂σ = ∫ a, f a ∂σ := by
    intro O hO f hf
    conv_rhs => rw [hσ, ← uniform_map_orthogonal O hO]
    rw [integral_map (measurable_mulVec' O).aemeasurable hf.aestronglyMeasurable]
  -- sign changes
  have flip : ∀ (p i j k l : Fin K),
      (if i = p then (-1 : ℝ) else 1) * (if j = p then -1 else 1) * (if k = p then -1 else 1)
        * (if l = p then -1 else 1) = -1 → ∫ a, a i * a j * a k * a l ∂σ = 0 := by
    intro p i j k l h
    set ε : Fin K → ℝ := fun q => if q = p then -1 else 1 with hε
    have hO : diagonal ε * (diagonal ε)ᵀ = 1 := by
      rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext q
      simp only [hε]
      split_ifs <;> norm_num
    have h1 := inv _ hO (fun a => a i * a j * a k * a l) (by fun_prop)
    have h2 : ∀ a : Fin K → ℝ, (diagonal ε *ᵥ a) i * (diagonal ε *ᵥ a) j * (diagonal ε *ᵥ a) k
        * (diagonal ε *ᵥ a) l = -(a i * a j * a k * a l) := by
      intro a
      simp only [mulVec_diagonal]
      have : ε i * ε j * ε k * ε l = -1 := h
      linear_combination (a i * a j * a k * a l) * this
    simp_rw [h2] at h1
    rw [integral_neg] at h1
    linarith
  -- permutations of coordinates
  have perm : ∀ (e : Equiv.Perm (Fin K)) (i j k l : Fin K),
      ∫ a, a (e i) * a (e j) * a (e k) * a (e l) ∂σ = ∫ a, a i * a j * a k * a l ∂σ := by
    intro e i j k l
    set O : Matrix (Fin K) (Fin K) ℝ := Matrix.of fun q s => if s = e q then 1 else 0 with hOdef
    have hOv : ∀ (a : Fin K → ℝ) q, (O *ᵥ a) q = a (e q) := by
      intro a q
      simp [hOdef, mulVec, dotProduct]
    have hO : O * Oᵀ = 1 := by
      ext q s
      rw [Matrix.mul_apply]
      simp [hOdef, Matrix.one_apply, e.injective.eq_iff, eq_comm]
    have h1 := inv O hO (fun a => a i * a j * a k * a l) (by fun_prop)
    simpa only [hOv] using h1
  intro i0 j0 k0 l0
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  set p4 : Fin K → ℝ := fun i => ∫ a, a i * a i * a i * a i ∂σ with hp4
  set p22 : Fin K → Fin K → ℝ := fun i j => ∫ a, a i * a i * a j * a j ∂σ with hp22
  have h22 : ∀ i j i' j' : Fin K, i ≠ j → i' ≠ j' → p22 i j = p22 i' j' := by
    intro i j i' j' h h'
    set e1 := Equiv.swap i i' with he1
    have hj1 : e1 j ≠ i' := by
      rw [← Equiv.swap_apply_left i i']
      exact fun c => h (e1.injective c).symm
    set e := e1.trans (Equiv.swap (e1 j) j') with he
    have hi : e i = i' := by
      simp only [he, Equiv.trans_apply, he1, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne (he1 ▸ hj1.symm) h'
    have hj : e j = j' := by simp [he]
    have := perm e i i j j
    rw [hi, hj] at this
    exact this.symm
  have h4eq : ∀ i j : Fin K, p4 i = p4 j := by
    intro i j
    have := perm (Equiv.swap i j) i i i i
    rw [Equiv.swap_apply_left] at this
    exact this.symm
  -- rotation by a quarter of a right angle
  have rot : ∀ i j : Fin K, i ≠ j → p4 i = 3 * p22 i j := by
    intro i j hij
    set c : ℝ := (√2)⁻¹ with hc
    have hc2 : c * c = 1 / 2 := by
      rw [hc, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    set O : Matrix (Fin K) (Fin K) ℝ := Matrix.of fun q s =>
      if q = i then (if s = i then c else if s = j then c else 0)
      else if q = j then (if s = i then c else if s = j then -c else 0)
      else if s = q then 1 else 0 with hOdef
    have two : ∀ (x y : ℝ) (a : Fin K → ℝ),
        ∑ s, (if s = i then x else if s = j then y else 0) * a s = x * a i + y * a j := by
      intro x y a
      have : ∀ s, (if s = i then x else if s = j then y else 0) * a s
          = (if s = i then x * a i else 0) + (if s = j then y * a j else 0) := by
        intro s
        by_cases h1 : s = i
        · subst h1
          simp [hij]
        · by_cases h2 : s = j
          · subst h2
            simp [h1]
          · simp [h1, h2]
      simp [this, Finset.sum_add_distrib]
    have hOi : ∀ a : Fin K → ℝ, (O *ᵥ a) i = c * a i + c * a j := by
      intro a
      simp only [mulVec, dotProduct, hOdef, of_apply, ite_true]
      exact two c c a
    have hOj : ∀ a : Fin K → ℝ, (O *ᵥ a) j = c * a i + -c * a j := by
      intro a
      simp only [mulVec, dotProduct, hOdef, of_apply, if_neg hij.symm, ite_true]
      exact two c (-c) a
    have hO : O * Oᵀ = 1 := by
      ext q s
      have key : (O * Oᵀ) q s = (O *ᵥ (fun t => O s t)) q := rfl
      rw [key]
      by_cases hqi : q = i
      · subst hqi
        rw [hOi]
        by_cases hsi : s = q
        · subst hsi
          simp only [hOdef, of_apply, ite_true, if_neg hij.symm, Matrix.one_apply_eq]
          linear_combination 2 * hc2
        · by_cases hsj : s = j
          · subst hsj
            simp only [hOdef, of_apply, ite_true, if_neg hsi, Matrix.one_apply_ne hij]
            ring
          · simp only [hOdef, of_apply, if_neg hsi, if_neg hsj, if_neg (Ne.symm hsi), if_neg (Ne.symm hsj),
              Matrix.one_apply_ne (Ne.symm hsi)]
            ring
      · by_cases hqj : q = j
        · subst hqj
          rw [hOj]
          by_cases hsi : s = i
          · subst hsi
            simp only [hOdef, of_apply, ite_true, if_neg hij.symm, Matrix.one_apply_ne hij.symm]
            ring
          · by_cases hsj : s = q
            · subst hsj
              simp only [hOdef, of_apply, ite_true, if_neg hsi, Matrix.one_apply_eq]
              linear_combination 2 * hc2
            · simp only [hOdef, of_apply, if_neg hsi, if_neg hsj, if_neg (Ne.symm hsi), if_neg (Ne.symm hsj),
                Matrix.one_apply_ne (Ne.symm hsj)]
              ring
        · have hq : (O *ᵥ fun t => O s t) q = O s q := by
            simp only [mulVec, dotProduct]
            rw [Finset.sum_eq_single q]
            · simp [hOdef, hqi, hqj]
            · intro t _ ht
              simp [hOdef, hqi, hqj, ht]
            · simp
          rw [hq]
          by_cases hsi : s = i
          · subst hsi
            simp [hOdef, hqi, hqj, Matrix.one_apply_ne hqi]
          · by_cases hsj : s = j
            · subst hsj
              simp [hOdef, hqi, hqj, hij.symm, Matrix.one_apply_ne hqj]
            · simp [hOdef, hsi, hsj, Matrix.one_apply]
    have h1 := inv O hO (fun a => a i * a i * a i * a i) (by fun_prop)
    have expand : ∀ a : Fin K → ℝ, (O *ᵥ a) i * (O *ᵥ a) i * (O *ᵥ a) i * (O *ᵥ a) i
        = (1 / 4) * (a i * a i * a i * a i) + (1 / 4) * (a j * a j * a j * a j)
          + (3 / 2) * (a i * a i * a j * a j)
          + (a i * a i * a i * a j) + (a j * a j * a j * a i) := by
      intro a
      rw [hOi]
      have h4c : c * c * c * c = 1 / 4 := by
        linear_combination (c * c + 1 / 2) * hc2
      linear_combination (a i + a j) ^ 4 * h4c
    simp_rw [expand] at h1
    have z1 : ∫ a, a i * a i * a i * a j ∂σ = 0 := flip j i i i j (by simp [hij])
    have z2 : ∫ a, a j * a j * a j * a i ∂σ = 0 := flip i j j j i (by simp [hij.symm])
    have I1 := (integrable_coord4 hunit i i i i).const_mul (1 / 4)
    have I2 := (integrable_coord4 hunit j j j j).const_mul (1 / 4)
    have I3 := (integrable_coord4 hunit i i j j).const_mul (3 / 2)
    have I4 := integrable_coord4 hunit i i i j
    have I5 := integrable_coord4 hunit j j j i
    rw [integral_add, integral_add, integral_add, integral_add, integral_const_mul, integral_const_mul,
      integral_const_mul, z1, z2] at h1
    · have e1 : p4 i = ∫ a, a i * a i * a i * a i ∂σ := rfl
      have e2 : p4 j = ∫ a, a j * a j * a j * a j ∂σ := rfl
      have e3 : p22 i j = ∫ a, a i * a i * a j * a j ∂σ := rfl
      rw [← e1, ← e2, ← e3, h4eq j i] at h1
      linarith
    all_goals first
      | exact I1 | exact I2 | exact I3 | exact I4 | exact I5
      | exact I1.add I2 | exact (I1.add I2).add I3 | exact ((I1.add I2).add I3).add I4
  -- the normalisation `|a|² = 1`
  have norm1 : ∑ i, ∑ j, p22 i j = 1 := by
    have h1 : ∀ᵐ a ∂σ, ∑ i, ∑ j, a i * a i * a j * a j = 1 := by
      filter_upwards [hunit] with a ha
      have : ∑ i, ∑ j, a i * a i * a j * a j = (a ⬝ᵥ a) * (a ⬝ᵥ a) := by
        rw [dotProduct, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [this, ha, one_mul]
    have h2 := integral_congr_ae h1
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrable_coord4 hunit i i j j] at h2
    simp_rw [integral_finsetSum _ fun j _ => integrable_coord4 hunit _ _ j j] at h2
    simpa using h2
  have val22 : ∀ i j : Fin K, i ≠ j → p22 i j = 1 / ((K : ℝ) * (K + 2)) := by
    intro i j hij
    set β := p22 i j with hβ
    have hα : ∀ q : Fin K, p4 q = 3 * β := fun q => by
      rw [h4eq q i]
      exact rot i j hij
    have hall : ∀ q s : Fin K, p22 q s = β + if q = s then 2 * β else 0 := by
      intro q s
      split_ifs with h
      · subst h
        have : p22 q q = p4 q := rfl
        rw [this, hα]
        ring
      · rw [add_zero]
        exact h22 q s i j h hij
    simp only [hall, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at norm1
    rw [eq_div_iff (by positivity)]
    linear_combination norm1
  have val4 : ∀ i : Fin K, p4 i = 3 / ((K : ℝ) * (K + 2)) := by
    intro i
    by_cases h : ∃ j, i ≠ j
    · obtain ⟨j, hj⟩ := h
      rw [rot i j hj, val22 i j hj]
      ring
    · push Not at h
      have hK1 : K = 1 := by
        have : Subsingleton (Fin K) := ⟨fun a b => (h a).symm.trans (h b)⟩
        have := Fintype.card_le_one_iff_subsingleton.2 this
        rw [Fintype.card_fin] at this
        omega
      have hone : ∀ q : Fin K, q = i := fun q => (h q).symm
      have hsum : ∑ q, ∑ s, p22 q s = p4 i := by
        have : ∀ q s : Fin K, p22 q s = p4 i := fun q s => by rw [hone q, hone s]
        simp [this, hK1]
      rw [← hsum, norm1]
      subst hK1
      norm_num
  have same : ∀ x y : Fin K → ℝ, (x = y) → ∫ a, x ⬝ᵥ a ∂σ = ∫ a, y ⬝ᵥ a ∂σ := fun _ _ h => by rw [h]
  have comm4 : ∀ (i j k l : Fin K) (i' j' k' l' : Fin K),
      (∀ a : Fin K → ℝ, a i * a j * a k * a l = a i' * a j' * a k' * a l') →
      ∫ a, a i * a j * a k * a l ∂σ = ∫ a, a i' * a j' * a k' * a l' ∂σ :=
    fun _ _ _ _ _ _ _ _ h => integral_congr_ae (ae_of_all _ h)
  by_cases hij : i0 = j0
  · subst hij
    by_cases hkl : k0 = l0
    · subst hkl
      by_cases hik : i0 = k0
      · subst hik
        rw [show (∫ a, a i0 * a i0 * a i0 * a i0 ∂σ) = p4 i0 from rfl, val4]
        norm_num
      · rw [show (∫ a, a i0 * a i0 * a k0 * a k0 ∂σ) = p22 i0 k0 from rfl, val22 _ _ hik]
        simp [hik]
    · have h0 : ∫ a, a i0 * a i0 * a k0 * a l0 ∂σ = 0 := by
        by_cases h : k0 = i0
        · subst h
          exact flip l0 _ _ _ _ (by simp [hkl])
        · exact flip k0 _ _ _ _ (by simp [Ne.symm h, Ne.symm hkl])
      rw [h0, if_neg hkl]
      have : (if i0 = k0 then (1 : ℝ) else 0) * (if i0 = l0 then 1 else 0) = 0 := by
        by_cases h : i0 = k0
        · subst h
          simp [hkl]
        · simp [h]
      by_cases h : i0 = k0
      · subst h
        simp [hkl]
      · simp [h]
  · by_cases h1 : k0 = i0 ∧ l0 = j0
    · obtain ⟨rfl, rfl⟩ := h1
      rw [comm4 k0 l0 k0 l0 k0 k0 l0 l0 (fun a => by ring),
        show (∫ a, a k0 * a k0 * a l0 * a l0 ∂σ) = p22 k0 l0 from rfl, val22 _ _ hij]
      simp [hij, Ne.symm hij]
    · by_cases h2 : k0 = j0 ∧ l0 = i0
      · obtain ⟨rfl, rfl⟩ := h2
        rw [comm4 l0 k0 k0 l0 l0 l0 k0 k0 (fun a => by ring),
          show (∫ a, a l0 * a l0 * a k0 * a k0 ∂σ) = p22 l0 k0 from rfl, val22 _ _ hij]
        simp [hij, Ne.symm hij]
      · have hji := Ne.symm hij
        have h0 : ∫ a, a i0 * a j0 * a k0 * a l0 ∂σ = 0 := by
          by_cases hk : k0 = i0
          · subst hk
            by_cases hl : l0 = k0
            · subst hl
              exact flip l0 _ _ _ _ (by simp [hji])
            · have hlj : l0 ≠ j0 := fun c => h1 ⟨rfl, c⟩
              exact flip j0 _ _ _ _ (by simp [hij, hlj])
          · by_cases hl : l0 = i0
            · subst hl
              have hkj : k0 ≠ j0 := fun c => h2 ⟨c, rfl⟩
              exact flip j0 _ _ _ _ (by simp [hij, hkj])
            · exact flip i0 _ _ _ _ (by simp [hji, hk, hl])
        rw [h0, if_neg hij]
        have e1 : (if i0 = k0 then (1 : ℝ) else 0) * (if j0 = l0 then 1 else 0) = 0 := by
          by_cases a : i0 = k0
          · by_cases b : j0 = l0
            · exact absurd ⟨a.symm, b.symm⟩ h1
            · simp [b]
          · simp [a]
        have e2 : (if i0 = l0 then (1 : ℝ) else 0) * (if j0 = k0 then 1 else 0) = 0 := by
          by_cases a : i0 = l0
          · by_cases b : j0 = k0
            · exact absurd ⟨b.symm, a.symm⟩ h2
            · simp [b]
          · simp [a]
        rw [e1, e2]
        simp

/-! ### The expansion of the variance -/

/-- **Consequence.** If `|F(r) - c r²| ≤ K₀ r⁴` on `[-1, 1]` and the directions have the fourth moments of the uniform
law, then `|Var S - F(1)/M - (1 - 1/M) c/K| ≤ 3 K₀/(K (K + 2))`. -/
theorem var_S_bound {K M N : ℕ} (hM : 0 < M) (hN : 0 < N) {ν : Measure (Fin K → ℝ)} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ a ∂ν, a ⬝ᵥ a = 1) (h4 : HasUniformFourth ν) {H : ℝ → ℝ → ℝ} (hH : Measurable (Function.uncurry H))
    (hb : ∃ B, ∀ x y, |H x y| ≤ B) (hs : ∀ x y, H x y = H y x) (hdeg : ∀ x, ∫ y, H x y ∂stdN = 0)
    {c K0 : ℝ} (hF : ∀ r ∈ Set.Icc (-1 : ℝ) 1, |fH N H r - c * r ^ 2| ≤ K0 * r ^ 4) :
    |Var[sliced H; (Measure.pi fun _ : Fin M => ν).prod (Measure.pi fun _ : Fin N => stdPi K)]
        - fH N H 1 / M - (1 - 1 / (M : ℝ)) * (c / K)| ≤ 3 * K0 / ((K : ℝ) * (K + 2)) := by
  have hK0 : 0 ≤ K0 := by
    have := (abs_nonneg _).trans (hF 1 (by norm_num))
    simpa using this
  have h2 := moment_two hν (second_of_fourth hν h4)
  have h4' := moment_four hν h4
  rw [var_S hM hN hν hH hb hs hdeg]
  set I := ∫ a, ∫ a', fH N H (a ⬝ᵥ a') ∂ν ∂ν with hI
  have key : |I - c / K| ≤ 3 * K0 / ((K : ℝ) * (K + 2)) := by
    set q := ν.prod ν with hq
    have hdm : Measurable fun p : (Fin K → ℝ) × (Fin K → ℝ) => p.1 ⬝ᵥ p.2 := by
      unfold dotProduct
      fun_prop
    have hu : ∀ᵐ p ∂q, (p.1 ⬝ᵥ p.2) ^ 2 ≤ 1 := by
      have h1 : ∀ᵐ p ∂q, p.1 ⬝ᵥ p.1 = 1 := Measure.quasiMeasurePreserving_fst.ae hν
      have h1' : ∀ᵐ p ∂q, p.2 ⬝ᵥ p.2 = 1 := Measure.quasiMeasurePreserving_snd.ae hν
      filter_upwards [h1, h1'] with p a b
      exact sq_dot_le_one a b
    have hpow : ∀ n : ℕ, Integrable (fun p : (Fin K → ℝ) × (Fin K → ℝ) => (p.1 ⬝ᵥ p.2) ^ n) q := by
      intro n
      refine Integrable.of_bound (hdm.pow_const n).aestronglyMeasurable 1 ?_
      filter_upwards [hu] with p hp
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (by
        have := abs_le_of_sq_le_sq (a := p.1 ⬝ᵥ p.2) (b := 1) (by simpa using hp) zero_le_one
        exact this)
    obtain ⟨CF, hCF⟩ := abs_fH_le N hH hb
    have hFi : Integrable (fun p : (Fin K → ℝ) × (Fin K → ℝ) => fH N H (p.1 ⬝ᵥ p.2)) q :=
      integrable_of_abs_le ((measurable_fH N hH hb).comp hdm) CF fun p => hCF _
    have e1 : I = ∫ p, fH N H (p.1 ⬝ᵥ p.2) ∂q := (integral_prod _ hFi).symm
    have e2 : ∫ p, (p.1 ⬝ᵥ p.2) ^ 2 ∂q = 1 / (K : ℝ) := (integral_prod _ (hpow 2)).trans h2
    have e4 : ∫ p, (p.1 ⬝ᵥ p.2) ^ 4 ∂q = 3 / ((K : ℝ) * (K + 2)) := (integral_prod _ (hpow 4)).trans h4'
    have e3 : I - c / K = ∫ p, (fH N H (p.1 ⬝ᵥ p.2) - c * (p.1 ⬝ᵥ p.2) ^ 2) ∂q := by
      rw [integral_sub hFi ((hpow 2).const_mul c), integral_const_mul, e2, e1, mul_one_div]
    rw [e3]
    have := norm_integral_le_of_norm_le (μ := q) (g := fun p => K0 * (p.1 ⬝ᵥ p.2) ^ 4)
      (f := fun p => fH N H (p.1 ⬝ᵥ p.2) - c * (p.1 ⬝ᵥ p.2) ^ 2) ((hpow 4).const_mul K0) (by
        filter_upwards [hu] with p hp
        rw [Real.norm_eq_abs]
        have := abs_le_of_sq_le_sq' (a := p.1 ⬝ᵥ p.2) (b := 1) (by simpa using hp) zero_le_one
        exact hF _ this)
    rw [Real.norm_eq_abs, integral_const_mul, e4] at this
    exact this.trans (le_of_eq (by ring))
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h0 : 0 ≤ 1 - 1 / (M : ℝ) := by
    have : 1 / (M : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact hM1
    linarith
  have h1 : 1 - 1 / (M : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (M : ℝ) := by positivity
    linarith
  have e : fH N H 1 / M + (1 - 1 / (M : ℝ)) * I - fH N H 1 / M - (1 - 1 / (M : ℝ)) * (c / K)
      = (1 - 1 / (M : ℝ)) * (I - c / K) := by ring
  rw [e, abs_mul, abs_of_nonneg h0]
  exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans key

/-! ### Non-vacuity -/

/-- The kernel `sin x sin y`. -/
noncomputable def sinKer (x y : ℝ) : ℝ := Real.sin x * Real.sin y

lemma sinKer_meas : Measurable (Function.uncurry sinKer) :=
  (Real.measurable_sin.comp measurable_fst).mul (Real.measurable_sin.comp measurable_snd)

lemma sinKer_bdd : ∃ B, ∀ x y, |sinKer x y| ≤ B := ⟨1, fun x y => by
  rw [sinKer, abs_mul]
  exact mul_le_one₀ (Real.abs_sin_le_one x) (abs_nonneg _) (Real.abs_sin_le_one y)⟩

lemma sinKer_symm (x y : ℝ) : sinKer x y = sinKer y x := mul_comm _ _

lemma integral_cos_mul_stdN (t : ℝ) : ∫ x, Real.cos (t * x) ∂stdN = Real.exp (-t ^ 2 / 2) := by
  have h := charFun_gaussianReal (μ := 0) (v := 1) t
  rw [charFun_apply_real] at h
  have hi : Integrable (fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) stdN := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have h2 := congrArg Complex.re h
  rw [← RCLike.re_eq_complex_re, ← integral_re hi] at h2
  have e : ∀ x : ℝ, RCLike.re (Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) = Real.cos (t * x) := by
    intro x
    rw [← Complex.ofReal_mul, RCLike.re_eq_complex_re, Complex.exp_ofReal_mul_I_re]
  simp_rw [e] at h2
  rw [h2]
  have : ((t : ℂ) * ((0 : ℝ) : ℂ) * Complex.I - ((1 : NNReal) : ℂ) * (t : ℂ) ^ 2 / 2)
      = ((-t ^ 2 / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [this, RCLike.re_eq_complex_re, Complex.exp_ofReal_re]

lemma integral_sin_stdN : ∫ x, Real.sin x ∂stdN = 0 := by
  have h : stdN.map (fun x => -x) = stdN := by
    rw [gaussianReal_map_neg, neg_zero]
  have h1 : ∫ x, Real.sin x ∂(stdN.map fun x => -x) = ∫ x, Real.sin (-x) ∂stdN :=
    integral_map measurable_neg.aemeasurable Real.measurable_sin.aestronglyMeasurable
  rw [h] at h1
  simp only [Real.sin_neg, integral_neg] at h1
  linarith

lemma sinKer_deg (x : ℝ) : ∫ y, sinKer x y ∂stdN = 0 := by
  unfold sinKer
  rw [integral_const_mul, integral_sin_stdN, mul_zero]

/-- The fair law on the four coordinate directions `±e_1`, `±e_2` of `ℝ²`. -/
noncomputable def coordLaw : Measure (Fin 2 → ℝ) :=
  (4⁻¹ : ENNReal) • (Measure.dirac ![1, 0] + Measure.dirac ![-1, 0] + Measure.dirac ![0, 1]
    + Measure.dirac ![0, -1])

instance : IsProbabilityMeasure coordLaw := by
  constructor
  have h : (1 : ENNReal) + 1 + 1 + 1 = 4 := by norm_num
  simp only [coordLaw, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul, h]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

lemma integral_coordLaw (f : (Fin 2 → ℝ) → ℝ) :
    ∫ a, f a ∂coordLaw = (f ![1, 0] + f ![-1, 0] + f ![0, 1] + f ![0, -1]) / 4 := by
  have h : ∀ x : Fin 2 → ℝ, Integrable f (Measure.dirac x) := fun x => integrable_dirac (by simp)
  rw [coordLaw, integral_smul_measure, integral_add_measure (((h _).add_measure (h _)).add_measure (h _)) (h _),
    integral_add_measure ((h _).add_measure (h _)) (h _), integral_add_measure (h _) (h _),
    integral_dirac, integral_dirac, integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv]
  ring

lemma coordLaw_ae {p : (Fin 2 → ℝ) → Prop} (h1 : p ![1, 0]) (h2 : p ![-1, 0]) (h3 : p ![0, 1])
    (h4 : p ![0, -1]) : ∀ᵐ a ∂coordLaw, p a := by
  unfold coordLaw
  refine Measure.ae_smul_measure ?_ _
  simp only [ae_add_measure_iff]
  have h : ∀ x : Fin 2 → ℝ, p x → ∀ᵐ a ∂Measure.dirac x, p a := fun x hx => by
    rw [ae_dirac_eq]
    exact hx
  exact ⟨⟨⟨h _ h1, h _ h2⟩, h _ h3⟩, h _ h4⟩

/-- Values of `F` at `0` and `±1` for the kernel `sin x sin y`. -/
lemma corrLaw_sq_one {r : ℝ} (hr : r ^ 2 = 1) {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    ∫ p, f p ∂corrLaw r = ∫ x, f (x, r * x) ∂stdN := by
  have h : √(1 - r ^ 2) = 0 := by rw [hr]; simp
  rw [integral_corrLaw hf]
  simp only [h, zero_mul, add_zero]
  rw [integral_fun_fst (μ := stdN) (ν := stdN) (fun x => f (x, r * x))]
  simp

lemma corrLaw_zero : corrLaw 0 = stdN.prod stdN := by
  have h : (fun p : ℝ × ℝ => (p.1, 0 * p.1 + √(1 - (0 : ℝ) ^ 2) * p.2)) = id := by
    funext p
    simp
  rw [corrLaw, h, Measure.map_id]

lemma fH_sin_nonneg {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : r ^ 2 = 1 ∨ r = 0) : 0 ≤ fH N sinKer r := by
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : 0 ≤ 2 * (1 - 1 / (N : ℝ)) := by
    have : 1 / (N : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact h1
    linarith
  have hc : 0 ≤ cH sinKer r := by
    have e : cH sinKer r = (∫ p, Real.sin p.1 * Real.sin p.2 ∂corrLaw r) ^ 2 := by
      unfold cH sinKer
      have : ∀ p q : ℝ × ℝ, Real.sin p.1 * Real.sin q.1 * (Real.sin p.2 * Real.sin q.2)
          = (Real.sin p.1 * Real.sin p.2) * (Real.sin q.1 * Real.sin q.2) := fun p q => by ring
      simp_rw [this, integral_const_mul, integral_mul_const]
      rw [sq]
    rw [e]
    positivity
  have hv : 0 ≤ vH sinKer r := by
    have hd : Measurable fun x => sinKer x x := by
      unfold sinKer
      fun_prop
    rcases hr with hr | hr
    · have he : ∀ x, sinKer (r * x) (r * x) = sinKer x x := by
        intro x
        have : r = 1 ∨ r = -1 := sq_eq_one_iff.1 hr
        rcases this with h | h <;> simp [h, sinKer]
      have m1 : Measurable fun p : ℝ × ℝ => sinKer p.1 p.1 := hd.comp measurable_fst
      have m2 : Measurable fun p : ℝ × ℝ => sinKer p.2 p.2 := hd.comp measurable_snd
      have m12 : Measurable fun p : ℝ × ℝ => sinKer p.1 p.1 * sinKer p.2 p.2 := m1.mul m2
      rw [vH_eq sinKer_meas sinKer_bdd, corrLaw_sq_one hr m12,
        corrLaw_sq_one hr m1, corrLaw_sq_one hr m2]
      simp only [he]
      have hL : MemLp (fun x => sinKer x x) 2 stdN :=
        MemLp.of_bound hd.aestronglyMeasurable 1 (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, sinKer, abs_mul]
          exact mul_le_one₀ (Real.abs_sin_le_one x) (abs_nonneg _) (Real.abs_sin_le_one x))
      have := variance_nonneg (fun x => sinKer x x) stdN
      rw [variance_eq_sub hL] at this
      simpa [sq] using this
    · subst hr
      rw [vH_eq sinKer_meas sinKer_bdd, corrLaw_zero,
        integral_prod_mul (μ := stdN) (ν := stdN) (fun x => sinKer x x) (fun x => sinKer x x),
        integral_fun_fst (μ := stdN) (ν := stdN) (fun x => sinKer x x),
        integral_fun_snd (μ := stdN) (ν := stdN) (fun x => sinKer x x)]
      simp
  unfold fH
  have : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  positivity

lemma fH_sin_one_pos : 0 < fH 2 sinKer 1 := by
  have hpos : 0 < ∫ x, Real.sin x * Real.sin x ∂stdN := by
    have e : ∀ x : ℝ, Real.sin x * Real.sin x = 1 / 2 - Real.cos (2 * x) / 2 := by
      intro x
      rw [Real.cos_two_mul, Real.cos_sq']
      ring
    have hi : Integrable (fun x => Real.cos (2 * x)) stdN :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    simp_rw [e]
    rw [integral_sub (integrable_const _) (hi.div_const 2), integral_div (2 : ℝ) (fun x => Real.cos (2 * x)),
      integral_cos_mul_stdN]
    have : Real.exp (-(2 : ℝ) ^ 2 / 2) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    simp
    linarith
  have hc : 0 < cH sinKer 1 := by
    have hm : ∀ p : ℝ × ℝ, Measurable fun q : ℝ × ℝ => sinKer p.1 q.1 * sinKer p.2 q.2 := by
      intro p
      unfold sinKer
      fun_prop
    have e : cH sinKer 1 = (∫ x, Real.sin x * Real.sin x ∂stdN) ^ 2 := by
      have e' : cH sinKer 1 = (∫ p, Real.sin p.1 * Real.sin p.2 ∂corrLaw 1) ^ 2 := by
        unfold cH sinKer
        have : ∀ p q : ℝ × ℝ, Real.sin p.1 * Real.sin q.1 * (Real.sin p.2 * Real.sin q.2)
            = (Real.sin p.1 * Real.sin p.2) * (Real.sin q.1 * Real.sin q.2) := fun p q => by ring
        simp_rw [this, integral_const_mul, integral_mul_const]
        rw [sq]
      rw [e', corrLaw_sq_one (by norm_num) (by fun_prop)]
      simp
    rw [e]
    positivity
  have hv : 0 ≤ vH sinKer 1 := by
    have h := fH_sin_nonneg (N := 1) one_pos (r := 1) (Or.inl (by norm_num))
    simpa [fH] using h
  unfold fH
  norm_num
  linarith

/-- All hypotheses of `cov_slices`, `var_S` and `moment_two` hold for the coordinate law in `ℝ²`, `N = M = 2` and the
kernel `sin x sin y`, and the variance of `S` is positive. -/
theorem var_S_content :
    (∀ᵐ a ∂coordLaw, a ⬝ᵥ a = 1) ∧
      (∀ i j : Fin 2, ∫ a, a i * a j ∂coordLaw = (if i = j then 1 else 0) / ((2 : ℕ) : ℝ)) ∧
      Measurable (Function.uncurry sinKer) ∧ (∃ B, ∀ x y, |sinKer x y| ≤ B) ∧
      (∀ x y, sinKer x y = sinKer y x) ∧ (∀ x, ∫ y, sinKer x y ∂stdN = 0) ∧
      0 < Var[sliced sinKer; (Measure.pi fun _ : Fin 2 => coordLaw).prod
        (Measure.pi fun _ : Fin 2 => stdPi 2)] := by
  have hu : ∀ᵐ a ∂coordLaw, a ⬝ᵥ a = 1 := by
    apply coordLaw_ae <;> simp [dotProduct, Fin.sum_univ_two]
  refine ⟨hu, ?_, sinKer_meas, sinKer_bdd, sinKer_symm, sinKer_deg, ?_⟩
  · intro i j
    rw [integral_coordLaw]
    fin_cases i <;> fin_cases j <;> norm_num
  · rw [var_S two_pos two_pos hu sinKer_meas sinKer_bdd sinKer_symm sinKer_deg]
    have h1 := fH_sin_one_pos
    have h2 : 0 ≤ ∫ a, ∫ a', fH 2 sinKer (a ⬝ᵥ a') ∂coordLaw ∂coordLaw := by
      refine integral_nonneg_of_ae ?_
      have key : ∀ a : Fin 2 → ℝ, (∀ a' : Fin 2 → ℝ, a' = ![1, 0] ∨ a' = ![-1, 0] ∨ a' = ![0, 1] ∨ a' = ![0, -1] →
          (a ⬝ᵥ a') ^ 2 = 1 ∨ a ⬝ᵥ a' = 0) → 0 ≤ ∫ a', fH 2 sinKer (a ⬝ᵥ a') ∂coordLaw := by
        intro a ha
        refine integral_nonneg_of_ae ?_
        apply coordLaw_ae <;> exact fH_sin_nonneg two_pos (ha _ (by simp))
      apply coordLaw_ae <;> refine key _ fun a' ha' => ?_ <;> rcases ha' with rfl | rfl | rfl | rfl <;>
        simp [dotProduct, Fin.sum_univ_two]
    have : (1 : ℝ) - 1 / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
    rw [this]
    positivity

/-- The part of `cosh` beyond order two is of order four, uniformly for `|r| ≤ 1`. -/
lemma cosh_rest (x : ℝ) {r : ℝ} (hr : r ^ 2 ≤ 1) :
    |Real.cosh (x * r) - 1 - (x * r) ^ 2 / 2| ≤ (Real.cosh x - 1 - x ^ 2 / 2) * r ^ 4 := by
  have tail : ∀ y : ℝ, HasSum (fun n => y ^ (2 * (n + 2)) / ((2 * (n + 2)).factorial : ℝ))
      (Real.cosh y - 1 - y ^ 2 / 2) := by
    intro y
    have h := (hasSum_nat_add_iff' 2).2 (Real.hasSum_cosh y)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num [Nat.factorial] at h
    convert h using 1
    ring
  have h1 := tail (x * r)
  have h2 := (tail x).mul_right (r ^ 4)
  have hnn : ∀ y : ℝ, ∀ n : ℕ, 0 ≤ y ^ (2 * (n + 2)) / ((2 * (n + 2)).factorial : ℝ) := fun y n => by
    have : 0 ≤ y ^ (2 * (n + 2)) := by rw [pow_mul]; positivity
    positivity
  rw [abs_of_nonneg (h1.nonneg (hnn _))]
  refine hasSum_le (fun n => ?_) h1 h2
  rw [mul_pow, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ ?_) (Nat.cast_nonneg _)
  · rw [pow_mul, show r ^ 4 = (r ^ 2) ^ 2 by ring]
    exact pow_le_pow_of_le_one (sq_nonneg _) hr (by omega)
  · rw [pow_mul]; positivity

/-- `F` for the kernel `sin x sin y`. -/
lemma fH_sin {N : ℕ} {r : ℝ} (hr : r ^ 2 ≤ 1) :
    fH N sinKer r = 2 * (1 - 1 / (N : ℝ)) * (Real.exp (-1) * Real.sinh r) ^ 2
      + (Real.exp (-4) * (Real.cosh (4 * r) - 1) / 4) / N := by
  set q := √(1 - r ^ 2) with hq
  have hq2 : q ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by linarith)
  -- the cosine of a linear form in two independent standard normal variables
  have hcos : ∀ s t : ℝ, ∫ u, Real.cos (s * u.1 + t * u.2) ∂(stdN.prod stdN)
      = Real.exp (-(s ^ 2 + t ^ 2) / 2) := by
    intro s t
    have hi : ∀ (f g : ℝ → ℝ), Measurable f → Measurable g → (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
        Integrable (fun u : ℝ × ℝ => f u.1 * g u.2) (stdN.prod stdN) := fun f g hf hg bf bg =>
      integrable_of_abs_le ((hf.comp measurable_fst).mul (hg.comp measurable_snd)) 1 fun u => by
        rw [abs_mul]
        exact mul_le_one₀ (bf _) (abs_nonneg _) (bg _)
    have hsin : ∫ x, Real.sin (s * x) ∂stdN = 0 := by
      have h : stdN.map (fun x => -x) = stdN := by rw [gaussianReal_map_neg, neg_zero]
      have h1 : ∫ x, Real.sin (s * x) ∂(stdN.map fun x => -x) = ∫ x, Real.sin (s * -x) ∂stdN :=
        integral_map measurable_neg.aemeasurable (by fun_prop)
      rw [h] at h1
      simp only [mul_neg, Real.sin_neg, integral_neg] at h1
      linarith
    simp_rw [Real.cos_add]
    rw [integral_sub (hi _ _ (by fun_prop) (by fun_prop) (fun x => Real.abs_cos_le_one _)
        (fun x => Real.abs_cos_le_one _))
      (hi _ _ (by fun_prop) (by fun_prop) (fun x => Real.abs_sin_le_one _) (fun x => Real.abs_sin_le_one _)),
      integral_prod_mul (μ := stdN) (ν := stdN) (fun x => Real.cos (s * x)) (fun x => Real.cos (t * x)),
      integral_prod_mul (μ := stdN) (ν := stdN) (fun x => Real.sin (s * x)) (fun x => Real.sin (t * x)),
      hsin, integral_cos_mul_stdN, integral_cos_mul_stdN, ← Real.exp_add]
    rw [zero_mul, sub_zero]
    congr 1
    ring
  have hci : ∀ s t : ℝ, Integrable (fun u : ℝ × ℝ => Real.cos (s * u.1 + t * u.2)) (stdN.prod stdN) :=
    fun s t => Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  -- the cross moment of the two sines
  have hss : ∫ p, Real.sin p.1 * Real.sin p.2 ∂corrLaw r = Real.exp (-1) * Real.sinh r := by
    rw [integral_corrLaw (by fun_prop)]
    have e : ∀ u : ℝ × ℝ, Real.sin u.1 * Real.sin (r * u.1 + q * u.2)
        = (Real.cos ((1 - r) * u.1 + (-q) * u.2) - Real.cos ((1 + r) * u.1 + q * u.2)) / 2 := by
      intro u
      have h1 : (1 - r) * u.1 + (-q) * u.2 = u.1 - (r * u.1 + q * u.2) := by ring
      have h2 : (1 + r) * u.1 + q * u.2 = u.1 + (r * u.1 + q * u.2) := by ring
      rw [h1, h2, Real.cos_sub, Real.cos_add u.1]
      ring
    simp only [← hq, e]
    rw [integral_div, integral_sub (hci _ _) (hci _ _), hcos, hcos, Real.sinh_eq]
    have h1 : -((1 - r) ^ 2 + (-q) ^ 2) / 2 = -1 + r := by rw [neg_sq, hq2]; ring
    have h2 : -((1 + r) ^ 2 + q ^ 2) / 2 = -1 + -r := by rw [hq2]; ring
    rw [h1, h2, Real.exp_add, Real.exp_add]
    ring
  have hc : cH sinKer r = (Real.exp (-1) * Real.sinh r) ^ 2 := by
    rw [← hss]
    unfold cH sinKer
    have : ∀ p q : ℝ × ℝ, Real.sin p.1 * Real.sin q.1 * (Real.sin p.2 * Real.sin q.2)
        = (Real.sin p.1 * Real.sin p.2) * (Real.sin q.1 * Real.sin q.2) := fun p q => by ring
    simp_rw [this, integral_const_mul, integral_mul_const]
    rw [sq]
  have hsq : ∀ x, sinKer x x = 1 / 2 - Real.cos (2 * x) / 2 := by
    intro x
    rw [sinKer, Real.cos_two_mul, Real.cos_sq']
    ring
  have hv : vH sinKer r = Real.exp (-4) * (Real.cosh (4 * r) - 1) / 4 := by
    have hd : Measurable fun x => sinKer x x := by
      unfold sinKer
      fun_prop
    have m1 : Measurable fun p : ℝ × ℝ => sinKer p.1 p.1 := hd.comp measurable_fst
    have m2 : Measurable fun p : ℝ × ℝ => sinKer p.2 p.2 := hd.comp measurable_snd
    have m12 : Measurable fun p : ℝ × ℝ => sinKer p.1 p.1 * sinKer p.2 p.2 := m1.mul m2
    rw [vH_eq sinKer_meas sinKer_bdd, integral_corrLaw m12, integral_corrLaw m1, integral_corrLaw m2]
    simp only [hsq, ← hq]
    have c1 : ∫ u, Real.cos (2 * u.1) ∂(stdN.prod stdN) = Real.exp (-2) := by
      have h := hcos 2 0
      simp only [zero_mul, add_zero] at h
      rw [h]
      norm_num
    have c2 : ∫ u, Real.cos (2 * (r * u.1 + q * u.2)) ∂(stdN.prod stdN) = Real.exp (-2) := by
      have e : ∀ u : ℝ × ℝ, 2 * (r * u.1 + q * u.2) = (2 * r) * u.1 + (2 * q) * u.2 := fun u => by ring
      simp_rw [e]
      rw [hcos]
      congr 1
      rw [mul_pow, mul_pow, hq2]
      ring
    have c12 : ∫ u, Real.cos (2 * u.1) * Real.cos (2 * (r * u.1 + q * u.2)) ∂(stdN.prod stdN)
        = Real.exp (-4) * Real.cosh (4 * r) := by
      have e : ∀ u : ℝ × ℝ, Real.cos (2 * u.1) * Real.cos (2 * (r * u.1 + q * u.2))
          = (Real.cos ((2 - 2 * r) * u.1 + (-(2 * q)) * u.2)
            + Real.cos ((2 + 2 * r) * u.1 + (2 * q) * u.2)) / 2 := by
        intro u
        have h1 : (2 - 2 * r) * u.1 + (-(2 * q)) * u.2 = 2 * u.1 - 2 * (r * u.1 + q * u.2) := by ring
        have h2 : (2 + 2 * r) * u.1 + (2 * q) * u.2 = 2 * u.1 + 2 * (r * u.1 + q * u.2) := by ring
        rw [h1, h2, Real.cos_sub, Real.cos_add (2 * u.1)]
        ring
      simp_rw [e]
      rw [integral_div, integral_add (hci _ _) (hci _ _), hcos, hcos, Real.cosh_eq]
      have h1 : -((2 - 2 * r) ^ 2 + (-(2 * q)) ^ 2) / 2 = -4 + 4 * r := by rw [neg_sq, mul_pow, hq2]; ring
      have h2 : -((2 + 2 * r) ^ 2 + (2 * q) ^ 2) / 2 = -4 + -(4 * r) := by rw [mul_pow, hq2]; ring
      rw [h1, h2, Real.exp_add, Real.exp_add]
      ring
    have i1 : Integrable (fun u : ℝ × ℝ => Real.cos (2 * u.1)) (stdN.prod stdN) :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    have i2 : Integrable (fun u : ℝ × ℝ => Real.cos (2 * (r * u.1 + q * u.2))) (stdN.prod stdN) :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    have i12 : Integrable (fun u : ℝ × ℝ => Real.cos (2 * u.1) * Real.cos (2 * (r * u.1 + q * u.2)))
        (stdN.prod stdN) :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _))
    have expand : ∀ u : ℝ × ℝ, (1 / 2 - Real.cos (2 * u.1) / 2) * (1 / 2 - Real.cos (2 * (r * u.1 + q * u.2)) / 2)
        = 1 / 4 - Real.cos (2 * u.1) / 4 - Real.cos (2 * (r * u.1 + q * u.2)) / 4
          + Real.cos (2 * u.1) * Real.cos (2 * (r * u.1 + q * u.2)) / 4 := fun u => by ring
    have j0 : Integrable (fun _ : ℝ × ℝ => (1 / 4 : ℝ)) (stdN.prod stdN) := integrable_const _
    have j1 := j0.sub (i1.div_const 4)
    have j2 := j1.sub (i2.div_const 4)
    have half : Integrable (fun _ : ℝ × ℝ => (1 / 2 : ℝ)) (stdN.prod stdN) := integrable_const _
    have e0 : ∫ u, (1 / 4 - Real.cos (2 * u.1) / 4 - Real.cos (2 * (r * u.1 + q * u.2)) / 4
          + Real.cos (2 * u.1) * Real.cos (2 * (r * u.1 + q * u.2)) / 4) ∂(stdN.prod stdN)
        = 1 / 4 - Real.exp (-2) / 4 - Real.exp (-2) / 4 + Real.exp (-4) * Real.cosh (4 * r) / 4 := by
      rw [integral_add, integral_sub, integral_sub]
      · simp only [integral_div, c1, c2, c12]
        simp
      · exact j0
      · exact i1.div_const 4
      · exact j1
      · exact i2.div_const 4
      · exact j2
      · exact i12.div_const 4
    simp only [expand]
    have h1 : ∫ u, (1 / 2 - Real.cos (2 * u.1) / 2) ∂(stdN.prod stdN) = 1 / 2 - Real.exp (-2) / 2 := by
      rw [integral_sub half (i1.div_const 2)]
      simp only [integral_div, c1]
      simp
    have h2 : ∫ u, (1 / 2 - Real.cos (2 * (r * u.1 + q * u.2)) / 2) ∂(stdN.prod stdN)
        = 1 / 2 - Real.exp (-2) / 2 := by
      rw [integral_sub half (i2.div_const 2)]
      simp only [integral_div, c2]
      simp
    rw [e0, h1, h2]
    have he : Real.exp (-4) = Real.exp (-2) * Real.exp (-2) := by
      rw [← Real.exp_add]; norm_num
    rw [he]
    ring
  unfold fH
  rw [hc, hv]

/-- All hypotheses of `var_S_bound` hold for the uniform law on the circle, `N = M = 2` and the kernel `sin x sin y`,
with a positive coefficient `c` and `F` not identically zero. -/
theorem var_S_bound_content :
    (∀ᵐ a ∂uniformSphere 2, a ⬝ᵥ a = 1) ∧ HasUniformFourth (uniformSphere 2) ∧ 0 < fH 2 sinKer 1 ∧
      ∃ c K0 : ℝ, 0 < c ∧ ∀ r ∈ Set.Icc (-1 : ℝ) 1, |fH 2 sinKer r - c * r ^ 2| ≤ K0 * r ^ 4 := by
  refine ⟨uniform_unit two_pos, uniform_fourth_moments two_pos, fH_sin_one_pos,
    Real.exp (-1) ^ 2 + Real.exp (-4),
    Real.exp (-1) ^ 2 * (Real.cosh 2 - 1 - 2 ^ 2 / 2) / 2 + Real.exp (-4) * (Real.cosh 4 - 1 - 4 ^ 2 / 2) / 8,
    by positivity, fun r hr => ?_⟩
  have hr2 : r ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one]
    exact abs_le.2 hr
  have hs : Real.sinh r ^ 2 = (Real.cosh (2 * r) - 1) / 2 := by
    rw [Real.cosh_two_mul, Real.cosh_sq]
    ring
  have e : fH 2 sinKer r - (Real.exp (-1) ^ 2 + Real.exp (-4)) * r ^ 2
      = Real.exp (-1) ^ 2 / 2 * (Real.cosh (2 * r) - 1 - (2 * r) ^ 2 / 2)
        + Real.exp (-4) / 8 * (Real.cosh (4 * r) - 1 - (4 * r) ^ 2 / 2) := by
    rw [fH_sin hr2, mul_pow, hs]
    push_cast
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ Real.exp (-1) ^ 2 / 2 by positivity),
    abs_of_nonneg (show 0 ≤ Real.exp (-4) / 8 by positivity)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (cosh_rest 2 hr2) (by positivity))
    (mul_le_mul_of_nonneg_left (cosh_rest 4 hr2) (by positivity))).trans (le_of_eq (by ring))

end SigregVar
