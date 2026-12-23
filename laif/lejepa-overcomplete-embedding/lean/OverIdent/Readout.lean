import Mathlib
import OverIdent.Bound

/-!
# Exact SIGReg with real information quantities, and the linear readout bound

Mutual information is the Kullback-Leibler divergence of a joint law from the product of its marginals (`mi`).
The normal world is the law `pairLaw N ρ` of `(z, ρ z + √(1 - ρ²) η)` with independent standard normal `z, η`.

* `mi_gauss`: `I(z; z') = (N/2) log 1/(1 - ρ²)`;
* `theorem1_pair`, `theorem1_full` (Theorem 1): an exactly normal embedding has `L ≥ M exp(-2 I / M)`, in the normal
  world `L ≥ M (1 - ρ²)^{N/M}`;
* `theorem4_full` (Theorem 4): `I + K ≥ (M/2) log (M / L)` with `K` the relative entropy of the embedding;
* `no_exact_readout`: for `N < M` no matrix `A` has `A h(z) = z` almost surely;
* `theorem7` (Theorem 7): a readout error at most `δ` forces `L ≥ (M - N) (1 + ρ² δ / (N (1 - ρ²)))^{-N/(M-N)}`.

The data processing inequality is that of the Kullback-Leibler divergence. The two information bounds needed
(rate distortion of the normal law and superadditivity over independent parts) follow from the variational
inequality `∫ log r dP ≤ KL(P, Q)` for `r ≥ 0` with `∫ r dQ ≤ 1`.
-/

open MeasureTheory ProbabilityTheory InformationTheory Real Matrix
open scoped ENNReal NNReal RealInnerProductSpace unitInterval

namespace OverIdent

/-! ## Definitions -/

/-- Mutual information of the two components of a joint law, in nats. -/
noncomputable def mi {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (P : Measure (α × β)) : ℝ≥0∞ :=
  klDiv P (P.fst.prod P.snd)

/-- The standard normal law on `ℝ^ι`. -/
noncomputable def gam (ι : Type*) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance (ι : Type*) [Fintype ι] : IsProbabilityMeasure (gam ι) := by unfold gam; infer_instance

/-- Squared Euclidean distance. -/
def sqd {ι : Type*} [Fintype ι] (x y : ι → ℝ) : ℝ := ∑ i, (x i - y i) ^ 2

/-- The normal world: the joint law of the two views. -/
noncomputable def pairLaw (N : ℕ) (ρ : ℝ) : Measure ((Fin N → ℝ) × (Fin N → ℝ)) :=
  ((gam (Fin N)).prod (gam (Fin N))).map fun p => (p.1, fun i => ρ * p.1 i + √(1 - ρ ^ 2) * p.2 i)

/-- Alignment loss `E ‖h(z') - h(z)‖²` in the normal world. -/
noncomputable def alignLoss {N M : ℕ} (ρ : ℝ) (h : (Fin N → ℝ) → (Fin M → ℝ)) : ℝ :=
  ∫ p, sqd (h p.1) (h p.2) ∂(pairLaw N ρ)

@[fun_prop]
lemma measurable_sqd {ι α : Type*} [Fintype ι] [MeasurableSpace α] {f g : α → ι → ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun a => sqd (f a) (g a) := by
  unfold sqd; fun_prop

lemma sqd_nonneg {ι : Type*} [Fintype ι] (x y : ι → ℝ) : 0 ≤ sqd x y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-! ## The variational inequality and its consequences -/

/-- `∫ log r dP ≤ KL(P, Q)` whenever `∫ r dQ ≤ 1` and `r` is positive and finite `P`-almost everywhere. -/
lemma integral_log_le_klDiv {α : Type*} [MeasurableSpace α] (P Q : Measure α) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (r : α → ℝ≥0∞) (hr : Measurable r) (h0 : ∀ᵐ x ∂P, r x ≠ 0)
    (ht : ∀ᵐ x ∂P, r x ≠ ∞) (hi : Integrable (fun x => log (r x).toReal) P) (h1 : ∫⁻ x, r x ∂Q ≤ 1) :
    ENNReal.ofReal (∫ x, log (r x).toReal ∂P) ≤ klDiv P Q := by
  by_cases htop : klDiv P Q = ∞
  · rw [htop]; exact le_top
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 htop
  have hreal : (klDiv P Q).toReal = ∫ x, llr P Q x ∂P :=
    toReal_klDiv_of_measure_eq hac (by simp)
  set d := P.rnDeriv Q with hd
  have hdm : Measurable d := Measure.measurable_rnDeriv _ _
  have hd0 : ∀ᵐ x ∂P, 0 < d x := Measure.rnDeriv_pos hac
  have hdt : ∀ᵐ x ∂P, d x < ∞ := hac.ae_le (Measure.rnDeriv_lt_top P Q)
  have qm : Measurable fun x => r x / d x := hr.div hdm
  have hle : ∫⁻ x, r x / d x ∂P ≤ 1 := by
    rw [← lintegral_rnDeriv_mul hac qm.aemeasurable]
    exact (lintegral_mono fun x => ENNReal.mul_div_le).trans h1
  have hne : ∫⁻ x, r x / d x ∂P ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hqi : Integrable (fun x => (r x / d x).toReal) P :=
    integrable_toReal_of_lintegral_ne_top qm.aemeasurable hne
  have hq1 : ∫ x, (r x / d x).toReal ∂P ≤ 1 := by
    rw [integral_toReal qm.aemeasurable (ae_lt_top qm hne)]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle
  have hkey : ∫ x, (log (r x).toReal - llr P Q x) ∂P ≤ ∫ x, ((r x / d x).toReal - 1) ∂P := by
    refine integral_mono_ae (hi.sub hint) (hqi.sub (integrable_const 1)) ?_
    filter_upwards [h0, ht, hd0, hdt] with x a b c e
    have ra : 0 < (r x).toReal := ENNReal.toReal_pos a b
    have da : 0 < (d x).toReal := ENNReal.toReal_pos c.ne' e.ne
    have : llr P Q x = log (d x).toReal := rfl
    rw [this, ← log_div ra.ne' da.ne', ENNReal.toReal_div]
    exact log_le_sub_one_of_pos (div_pos ra da)
  rw [integral_sub hi hint, integral_sub hqi (integrable_const 1)] at hkey
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at hkey
  have : ∫ x, log (r x).toReal ∂P ≤ (klDiv P Q).toReal := by rw [hreal]; linarith
  exact (ENNReal.ofReal_le_ofReal this).trans_eq (ENNReal.ofReal_toReal htop)

section DPI

variable {α β α' β' : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace α'] [MeasurableSpace β']

/-- Data processing inequality for mutual information. -/
lemma mi_map_le (P : Measure (α × β)) [IsProbabilityMeasure P] {f : α → α'} {g : β → β'}
    (hf : Measurable f) (hg : Measurable g) : mi (P.map (Prod.map f g)) ≤ mi P := by
  have hfg : Measurable (Prod.map f g) := hf.prodMap hg
  have h1 : (P.map (Prod.map f g)).fst = P.fst.map f := by
    rw [Measure.fst, Measure.fst, Measure.map_map measurable_fst hfg, Measure.map_map hf measurable_fst]; rfl
  have h2 : (P.map (Prod.map f g)).snd = P.snd.map g := by
    rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd hfg, Measure.map_map hg measurable_snd]; rfl
  unfold mi
  rw [h1, h2, Measure.map_prod_map _ _ hf hg]
  exact klDiv_map_le _ _ hfg

lemma mi_swap_le (R : Measure (α × β)) [IsProbabilityMeasure R] : mi (R.map Prod.swap) ≤ mi R := by
  have h1 : (R.map Prod.swap).fst = R.snd := Measure.fst_map_swap
  have h2 : (R.map Prod.swap).snd = R.fst := Measure.snd_map_swap
  unfold mi
  rw [h1, h2, ← Measure.prod_swap]
  exact klDiv_map_le _ _ measurable_swap

/-- Mutual information is symmetric. -/
lemma mi_swap (P : Measure (α × β)) [IsProbabilityMeasure P] : mi (P.map Prod.swap) = mi P := by
  refine le_antisymm (mi_swap_le P) ?_
  have : IsProbabilityMeasure (P.map Prod.swap) := by infer_instance
  have h := mi_swap_le (P.map Prod.swap)
  rwa [Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id] at h

end DPI

/-- A density of a law of `(x, z)` with respect to `a × c`, where the law has second marginal `c`, integrates to at
most 1 in `x` for `c`-almost every `z`. -/
lemma lintegral_rnDeriv_fiber {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ] (a : Measure α)
    (c : Measure γ) [IsProbabilityMeasure a] [IsProbabilityMeasure c] (Pa : Measure (α × γ))
    [IsProbabilityMeasure Pa] (hac : Pa ≪ a.prod c) (hs : Pa.snd = c) :
    ∀ᵐ z ∂c, ∫⁻ x, Pa.rnDeriv (a.prod c) (x, z) ∂a = 1 := by
  set d := Pa.rnDeriv (a.prod c) with hd
  have hdm : Measurable d := Measure.measurable_rnDeriv _ _
  have hGm : Measurable fun z => ∫⁻ x, d (x, z) ∂a := hdm.lintegral_prod_left'
  have hwd : (a.prod c).withDensity d = Pa := Measure.withDensity_rnDeriv_eq _ _ hac
  have : c.withDensity (fun z => ∫⁻ x, d (x, z) ∂a) = c.withDensity 1 := by
    rw [withDensity_one]
    ext S hS
    rw [withDensity_apply _ hS]
    conv_rhs => rw [← hs, Measure.snd_apply hS, ← hwd, withDensity_apply _ (measurable_snd hS)]
    have e : (Prod.snd ⁻¹' S : Set (α × γ)) = Set.univ ×ˢ S := by ext; simp
    rw [e, ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod_symm _ hdm.aemeasurable]
  have hfin : ∫⁻ z, ∫⁻ x, d (x, z) ∂a ∂c ≠ ∞ := by
    rw [← lintegral_prod_symm _ hdm.aemeasurable]
    exact (Measure.lintegral_rnDeriv_lt_top _ _).ne
  exact (withDensity_eq_iff hGm.aemeasurable aemeasurable_const hfin).1 this

/-- Superadditivity of mutual information over independent parts: if `u` and `v` are independent, then
`I(u; w) + I(v; w) ≤ I((u, v); w)`. -/
lemma mi_superadd {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (P : Measure ((α × β) × γ)) [IsProbabilityMeasure P] (a : Measure α) (b : Measure β)
    [IsProbabilityMeasure a] [IsProbabilityMeasure b] (hab : P.fst = a.prod b) :
    mi (P.map (Prod.map Prod.fst id)) + mi (P.map (Prod.map Prod.snd id)) ≤ mi P := by
  set c := P.snd with hc
  have hcp : IsProbabilityMeasure c := by rw [hc]; infer_instance
  set Pa := P.map (Prod.map Prod.fst id) with hPa
  set Pb := P.map (Prod.map Prod.snd id) with hPb
  have ma : Measurable (Prod.map Prod.fst id : (α × β) × γ → α × γ) := by fun_prop
  have mb : Measurable (Prod.map Prod.snd id : (α × β) × γ → β × γ) := by fun_prop
  have : IsProbabilityMeasure Pa := by infer_instance
  have : IsProbabilityMeasure Pb := by infer_instance
  have hPa1 : Pa.fst = a := by
    have e : Pa.fst = P.fst.map Prod.fst := by
      rw [hPa, Measure.fst, Measure.fst, Measure.map_map measurable_fst ma,
        Measure.map_map measurable_fst measurable_fst]; rfl
    rw [e, hab, ← Measure.fst, Measure.fst_prod]
  have hPb1 : Pb.fst = b := by
    have e : Pb.fst = P.fst.map Prod.snd := by
      rw [hPb, Measure.fst, Measure.fst, Measure.map_map measurable_fst mb,
        Measure.map_map measurable_snd measurable_fst]; rfl
    rw [e, hab, ← Measure.snd, Measure.snd_prod]
  have hPa2 : Pa.snd = c := by
    rw [hc, hPa, Measure.snd, Measure.snd, Measure.map_map measurable_snd ma]; rfl
  have hPb2 : Pb.snd = c := by
    rw [hc, hPb, Measure.snd, Measure.snd, Measure.map_map measurable_snd mb]; rfl
  by_cases htop : mi P = ∞
  · rw [htop]; exact le_top
  have hAtop : mi Pa ≠ ∞ := ne_top_of_le_ne_top htop (mi_map_le P measurable_fst measurable_id)
  have hBtop : mi Pb ≠ ∞ := ne_top_of_le_ne_top htop (mi_map_le P measurable_snd measurable_id)
  have eA : mi Pa = klDiv Pa (a.prod c) := by rw [mi, hPa1, hPa2]
  have eB : mi Pb = klDiv Pb (b.prod c) := by rw [mi, hPb1, hPb2]
  have eP : mi P = klDiv P ((a.prod b).prod c) := by rw [mi, hab]
  obtain ⟨acA, iA⟩ := klDiv_ne_top_iff.1 (eA ▸ hAtop)
  obtain ⟨acB, iB⟩ := klDiv_ne_top_iff.1 (eB ▸ hBtop)
  set g := Pa.rnDeriv (a.prod c) with hg
  set k := Pb.rnDeriv (b.prod c) with hk
  have gm : Measurable g := Measure.measurable_rnDeriv _ _
  have km : Measurable k := Measure.measurable_rnDeriv _ _
  set r : (α × β) × γ → ℝ≥0∞ := fun p => g (p.1.1, p.2) * k (p.1.2, p.2) with hr
  have rm : Measurable r := by fun_prop
  have pos : ∀ᵐ p ∂P, 0 < g (p.1.1, p.2) ∧ g (p.1.1, p.2) < ∞ := by
    have : ∀ᵐ q ∂Pa, 0 < g q ∧ g q < ∞ :=
      (Measure.rnDeriv_pos acA).and (acA.ae_le (Measure.rnDeriv_lt_top _ _))
    exact ae_of_ae_map ma.aemeasurable this
  have pos' : ∀ᵐ p ∂P, 0 < k (p.1.2, p.2) ∧ k (p.1.2, p.2) < ∞ := by
    have : ∀ᵐ q ∂Pb, 0 < k q ∧ k q < ∞ :=
      (Measure.rnDeriv_pos acB).and (acB.ae_le (Measure.rnDeriv_lt_top _ _))
    exact ae_of_ae_map mb.aemeasurable this
  have iA' : Integrable (fun p : (α × β) × γ => llr Pa (a.prod c) (p.1.1, p.2)) P :=
    (integrable_map_measure iA.aestronglyMeasurable ma.aemeasurable).1 iA
  have iB' : Integrable (fun p : (α × β) × γ => llr Pb (b.prod c) (p.1.2, p.2)) P :=
    (integrable_map_measure iB.aestronglyMeasurable mb.aemeasurable).1 iB
  have hlog : (fun p => log (r p).toReal) =ᵐ[P]
      fun p => llr Pa (a.prod c) (p.1.1, p.2) + llr Pb (b.prod c) (p.1.2, p.2) := by
    filter_upwards [pos, pos'] with p h h'
    have x : (g (p.1.1, p.2)).toReal ≠ 0 := (ENNReal.toReal_pos h.1.ne' h.2.ne).ne'
    have y : (k (p.1.2, p.2)).toReal ≠ 0 := (ENNReal.toReal_pos h'.1.ne' h'.2.ne).ne'
    simp only [hr, ENNReal.toReal_mul]
    exact log_mul x y
  have hint : ∫ p, log (r p).toReal ∂P = (mi Pa).toReal + (mi Pb).toReal := by
    rw [integral_congr_ae hlog, integral_add iA' iB', eA, eB,
      toReal_klDiv_of_measure_eq acA (by simp), toReal_klDiv_of_measure_eq acB (by simp)]
    congr 1
    · exact (integral_map ma.aemeasurable iA.aestronglyMeasurable).symm
    · exact (integral_map mb.aemeasurable iB.aestronglyMeasurable).symm
  have h1 : ∫⁻ p, r p ∂((a.prod b).prod c) ≤ 1 := by
    rw [lintegral_prod_symm _ rm.aemeasurable]
    have : ∀ᵐ z ∂c, ∫⁻ q, r (q, z) ∂(a.prod b) = 1 := by
      filter_upwards [lintegral_rnDeriv_fiber a c Pa acA hPa2,
        lintegral_rnDeriv_fiber b c Pb acB hPb2] with z h h'
      simp only [hr]
      rw [lintegral_prod_mul (f := fun x => g (x, z)) (g := fun y => k (y, z))
        (by fun_prop) (by fun_prop), h, h', one_mul]
    rw [lintegral_congr_ae this]; simp
  have key := integral_log_le_klDiv P ((a.prod b).prod c) r rm
    (by filter_upwards [pos, pos'] with p h h' using mul_ne_zero h.1.ne' h'.1.ne')
    (by filter_upwards [pos, pos'] with p h h' using ENNReal.mul_ne_top h.2.ne h'.2.ne)
    ((iA'.add iB').congr hlog.symm) h1
  rw [hint, ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hAtop, ENNReal.ofReal_toReal hBtop, ← eP] at key
  exact key

/-! ## Gaussian densities -/

/-- Density of `N(m, s I)` with respect to `N(0, I)`. -/
noncomputable def gratio {ι : Type*} [Fintype ι] (s : ℝ≥0) (m x : ι → ℝ) : ℝ≥0∞ :=
  ∏ i, gaussianPDF (m i) s (x i) / gaussianPDF 0 1 (x i)

@[fun_prop]
lemma measurable_gratio {ι α : Type*} [Fintype ι] [MeasurableSpace α] (s : ℝ≥0) {m x : α → ι → ℝ}
    (hm : Measurable m) (hx : Measurable x) : Measurable fun a => gratio s (m a) (x a) := by
  unfold gratio gaussianPDF gaussianPDFReal; fun_prop

lemma gratio_ne_zero {ι : Type*} [Fintype ι] {s : ℝ≥0} (hs : s ≠ 0) (m x : ι → ℝ) : gratio s m x ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
  exact (ENNReal.div_pos (gaussianPDF_pos _ hs _).ne' gaussianPDF_ne_top).ne'

lemma gratio_ne_top {ι : Type*} [Fintype ι] (s : ℝ≥0) (m x : ι → ℝ) : gratio s m x ≠ ∞ :=
  ENNReal.prod_ne_top fun _ _ => ENNReal.div_ne_top gaussianPDF_ne_top (gaussianPDF_pos _ one_ne_zero _).ne'

lemma gaussianReal_eq_withDensity (m : ℝ) {s : ℝ≥0} (hs : s ≠ 0) :
    (gaussianReal 0 1).withDensity (fun x => gaussianPDF m s x / gaussianPDF 0 1 x) = gaussianReal m s := by
  have a : gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1) := gaussianReal_of_var_ne_zero 0 one_ne_zero
  have q : Measurable fun x => gaussianPDF m s x / gaussianPDF 0 1 x :=
    (measurable_gaussianPDF _ _).div (measurable_gaussianPDF _ _)
  rw [a, gaussianReal_of_var_ne_zero m hs, ← withDensity_mul _ (measurable_gaussianPDF _ _) q]
  congr 1
  funext x
  exact ENNReal.mul_div_cancel (gaussianPDF_pos _ one_ne_zero _).ne' gaussianPDF_ne_top

lemma gam_withDensity_gratio {ι : Type*} [Fintype ι] {s : ℝ≥0} (hs : s ≠ 0) (m : ι → ℝ) :
    (gam ι).withDensity (gratio s m) = Measure.pi fun i => gaussianReal (m i) s := by
  refine (Measure.pi_eq fun S hS => ?_).symm
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS), ← lintegral_indicator (MeasurableSet.univ_pi hS)]
  set f : ι → ℝ → ℝ≥0∞ := fun i => (S i).indicator fun x => gaussianPDF (m i) s x / gaussianPDF 0 1 x with hf
  have fm : ∀ i, Measurable (f i) := fun i =>
    ((measurable_gaussianPDF _ _).div (measurable_gaussianPDF _ _)).indicator (hS i)
  have e : (Set.univ.pi S).indicator (gratio s m) = fun x => ∏ i, f i (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi S
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [hf, Set.indicator_of_mem (hx i trivial)]
    · rw [Set.indicator_of_notMem hx]
      obtain ⟨i, hi⟩ : ∃ i, x i ∉ S i := by simpa [Set.mem_univ_pi] using hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [e]
  have ind : iIndepFun (fun i (x : ι → ℝ) => f i (x i)) (gam ι) :=
    iIndepFun_pi fun i => (fm i).aemeasurable
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ ind fun i => (fm i).comp (measurable_pi_apply i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).lintegral_comp (fm i)
  unfold gam
  rw [show (∫⁻ x : ι → ℝ, f i (x i) ∂Measure.pi fun _ => gaussianReal 0 1) = ∫⁻ t, f i t ∂gaussianReal 0 1 from h,
    hf]
  simp only
  rw [lintegral_indicator (hS i), ← withDensity_apply _ (hS i), gaussianReal_eq_withDensity _ hs]

lemma lintegral_gratio {ι : Type*} [Fintype ι] {s : ℝ≥0} (hs : s ≠ 0) (m : ι → ℝ) :
    ∫⁻ x, gratio s m x ∂(gam ι) = 1 := by
  have h := congrArg (fun μ : Measure (ι → ℝ) => μ Set.univ) (gam_withDensity_gratio hs m)
  simpa [withDensity_apply _ MeasurableSet.univ] using h

lemma log_gratio {ι : Type*} [Fintype ι] {s : ℝ≥0} (hs : s ≠ 0) (m x : ι → ℝ) :
    log (gratio s m x).toReal =
      -((Fintype.card ι : ℝ) / 2 * log s) - sqd x m / (2 * s) + sqd x 0 / 2 := by
  have hs' : (0 : ℝ) < s := by positivity
  have h1 : ∀ i, log (gaussianPDF (m i) s (x i) / gaussianPDF 0 1 (x i)).toReal
      = -(log s / 2) - (x i - m i) ^ 2 / (2 * s) + (x i) ^ 2 / 2 := by
    intro i
    have a := gaussianPDFReal_pos (m i) s (x i) hs
    have b := gaussianPDFReal_pos 0 1 (x i) one_ne_zero
    rw [ENNReal.toReal_div, toReal_gaussianPDF, toReal_gaussianPDF, log_div a.ne' b.ne']
    unfold gaussianPDFReal
    have p : (0 : ℝ) < 2 * π := by positivity
    rw [log_mul (by positivity) (exp_pos _).ne', log_mul (by positivity) (exp_pos _).ne', log_exp, log_exp,
      log_inv, log_inv, log_sqrt (by positivity), log_sqrt (by positivity)]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [log_mul p.ne' hs'.ne']
    ring
  unfold gratio
  rw [ENNReal.toReal_prod, log_prod]
  · simp_rw [h1]
    simp only [sqd, Pi.zero_apply, sub_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div]
    ring
  · intro i _
    refine (ENNReal.toReal_pos (ENNReal.div_pos (gaussianPDF_pos _ hs _).ne' gaussianPDF_ne_top).ne'
      (ENNReal.div_ne_top gaussianPDF_ne_top (gaussianPDF_pos _ one_ne_zero _).ne')).ne'

/-! ## Moments of the standard normal law -/

lemma memLp_eval_gam {ι : Type*} [Fintype ι] (i : ι) : MemLp (fun x => x i) 2 (gam ι) :=
  (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).comp_measurePreserving
    (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i)

lemma integral_eval_gam {ι : Type*} [Fintype ι] (i : ι) : ∫ x, x i ∂(gam ι) = 0 := by
  have h := integral_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i) (f := id)
    aestronglyMeasurable_id
  simp only [id] at h
  unfold gam; rw [h, integral_id_gaussianReal]

lemma integral_sq_eval_gam {ι : Type*} [Fintype ι] (i : ι) : ∫ x, (x i) ^ 2 ∂(gam ι) = 1 := by
  have h := integral_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i) (f := fun t : ℝ => t ^ 2)
    (by fun_prop)
  unfold gam; rw [h]
  have v := variance_eq_sub (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp))
  rw [variance_id_gaussianReal] at v
  simpa [integral_id_gaussianReal] using v.symm

lemma integrable_sqd_of_memLp {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α} {f g : α → ι → ℝ}
    (hf : ∀ i, MemLp (fun a => f a i) 2 μ) (hg : ∀ i, MemLp (fun a => g a i) 2 μ) :
    Integrable (fun a => sqd (f a) (g a)) μ :=
  integrable_finsetSum _ fun i _ => ((hf i).sub (hg i)).integrable_sq

lemma integrable_sqd_zero (ι : Type*) [Fintype ι] : Integrable (fun x : ι → ℝ => sqd x 0) (gam ι) :=
  integrable_sqd_of_memLp memLp_eval_gam fun _ => by simp

lemma integral_sqd_zero (ι : Type*) [Fintype ι] : ∫ x, sqd x 0 ∂(gam ι) = Fintype.card ι := by
  unfold sqd
  simp only [Pi.zero_apply, sub_zero]
  rw [integral_finsetSum _ fun i _ => (memLp_eval_gam i).integrable_sq]
  simp [integral_sq_eval_gam]

/-! ## Rate distortion bound -/

/-- Lower bound on mutual information: `X` with relative entropy `KL(X, N(0, I))` and second moment at least the
dimension `n`, predicted from `Y` by `m(Y)` with `E ‖X - m(Y)‖² ≤ D`, has
`I(X; Y) + KL ≥ (n/2) log (n / D)`. -/
lemma mi_add_kl_ge {ι β : Type*} [Fintype ι] [MeasurableSpace β] (P : Measure ((ι → ℝ) × β))
    [IsProbabilityMeasure P] (hac : P.fst ≪ gam ι) (hllr : Integrable (llr P.fst (gam ι)) P.fst)
    (h2 : Integrable (fun p : (ι → ℝ) × β => sqd p.1 0) P)
    (h2' : (Fintype.card ι : ℝ) ≤ ∫ p, sqd p.1 0 ∂P) (m : β → ι → ℝ) (hm : Measurable m) {D : ℝ} (hD : 0 < D)
    (hint : Integrable (fun p : (ι → ℝ) × β => sqd p.1 (m p.2)) P) (hle : ∫ p, sqd p.1 (m p.2) ∂P ≤ D) :
    ENNReal.ofReal ((Fintype.card ι : ℝ) / 2 * log (Fintype.card ι / D)) ≤ mi P + klDiv P.fst (gam ι) := by
  set n := Fintype.card ι with hn
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · simp [h0]
  have n0 : (0 : ℝ) < n := by exact_mod_cast h0
  set s : ℝ≥0 := Real.toNNReal (D / n) with hs
  have sD : (s : ℝ) = D / n := Real.coe_toNNReal _ (by positivity)
  have s0 : s ≠ 0 := (Real.toNNReal_pos.2 (by positivity)).ne'
  set w := P.fst.rnDeriv (gam ι) with hw
  have wm : Measurable w := Measure.measurable_rnDeriv _ _
  have : IsProbabilityMeasure P.fst := inferInstance
  have wpos : ∀ᵐ p ∂P, 0 < w p.1 ∧ w p.1 < ∞ := by
    have : ∀ᵐ x ∂P.fst, 0 < w x ∧ w x < ∞ :=
      (Measure.rnDeriv_pos hac).and (hac.ae_le (Measure.rnDeriv_lt_top _ _))
    exact ae_of_ae_map measurable_fst.aemeasurable this
  set r : (ι → ℝ) × β → ℝ≥0∞ := fun p => gratio s (m p.2) p.1 / w p.1 with hr
  have rm : Measurable r := by fun_prop
  have illr : Integrable (fun p : (ι → ℝ) × β => llr P.fst (gam ι) p.1) P :=
    (integrable_map_measure hllr.aestronglyMeasurable measurable_fst.aemeasurable).1 hllr
  have hlog : (fun p => log (r p).toReal) =ᵐ[P] fun p =>
      (-((n : ℝ) / 2 * log s) - sqd p.1 (m p.2) / (2 * s) + sqd p.1 0 / 2) - llr P.fst (gam ι) p.1 := by
    filter_upwards [wpos] with p h
    have a : (gratio s (m p.2) p.1).toReal ≠ 0 :=
      (ENNReal.toReal_pos (gratio_ne_zero s0 _ _) (gratio_ne_top _ _ _)).ne'
    have b : (w p.1).toReal ≠ 0 := (ENNReal.toReal_pos h.1.ne' h.2.ne).ne'
    simp only [hr, ENNReal.toReal_div]
    rw [log_div a b, log_gratio s0]
    rfl
  have i1 : Integrable (fun _ : (ι → ℝ) × β => -((n : ℝ) / 2 * log s)) P := integrable_const _
  have i2 : Integrable (fun p : (ι → ℝ) × β => sqd p.1 (m p.2) / (2 * s)) P := hint.div_const _
  have i3 : Integrable (fun p : (ι → ℝ) × β => sqd p.1 0 / 2) P := h2.div_const _
  have i12 : Integrable (fun p : (ι → ℝ) × β => -((n : ℝ) / 2 * log s) - sqd p.1 (m p.2) / (2 * s)) P :=
    i1.sub i2
  have i123 : Integrable (fun p : (ι → ℝ) × β =>
      -((n : ℝ) / 2 * log s) - sqd p.1 (m p.2) / (2 * s) + sqd p.1 0 / 2) P := i12.add i3
  have ir : Integrable (fun p => log (r p).toReal) P := (i123.sub illr).congr hlog.symm
  have eK : (klDiv P.fst (gam ι)).toReal = ∫ p, llr P.fst (gam ι) p.1 ∂P := by
    rw [toReal_klDiv_of_measure_eq hac (by simp)]
    exact integral_map measurable_fst.aemeasurable hllr.aestronglyMeasurable
  have Ktop : klDiv P.fst (gam ι) ≠ ∞ := klDiv_ne_top hac hllr
  have hval : (n : ℝ) / 2 * log (n / D) - (klDiv P.fst (gam ι)).toReal ≤ ∫ p, log (r p).toReal ∂P := by
    rw [integral_congr_ae hlog, integral_sub i123 illr, integral_add i12 i3, integral_sub i1 i2,
      integral_div, integral_div, eK]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have l : log (n / D) = -log s := by rw [sD, ← log_inv, inv_div]
    have a : (∫ p, sqd p.1 (m p.2) ∂P) / (2 * s) ≤ (n : ℝ) / 2 := by
      rw [sD, div_le_iff₀ (by positivity)]
      have : (n : ℝ) / 2 * (2 * (D / n)) = D := by field_simp
      rw [this]; exact hle
    rw [l]; nlinarith
  have h1 : ∫⁻ p, r p ∂(P.fst.prod P.snd) ≤ 1 := by
    rw [lintegral_prod_symm _ rm.aemeasurable]
    have : ∀ y, ∫⁻ x, r (x, y) ∂P.fst ≤ 1 := by
      intro y
      have f : Measurable fun x => gratio s (m y) x / w x := by fun_prop
      simp only [hr]
      rw [← lintegral_rnDeriv_mul hac f.aemeasurable, ← lintegral_gratio s0 (m y)]
      exact lintegral_mono fun x => ENNReal.mul_div_le
    exact (lintegral_mono this).trans (by simp)
  have key := integral_log_le_klDiv P (P.fst.prod P.snd) r rm
    (by filter_upwards [wpos] with p h using (ENNReal.div_pos (gratio_ne_zero s0 _ _) h.2.ne).ne')
    (by filter_upwards [wpos] with p h using ENNReal.div_ne_top (gratio_ne_top _ _ _) h.1.ne')
    ir h1
  calc ENNReal.ofReal ((n : ℝ) / 2 * log (n / D))
      = ENNReal.ofReal (((n : ℝ) / 2 * log (n / D) - (klDiv P.fst (gam ι)).toReal)
          + (klDiv P.fst (gam ι)).toReal) := by rw [sub_add_cancel]
    _ ≤ ENNReal.ofReal ((n : ℝ) / 2 * log (n / D) - (klDiv P.fst (gam ι)).toReal)
          + ENNReal.ofReal (klDiv P.fst (gam ι)).toReal := ENNReal.ofReal_add_le
    _ ≤ mi P + klDiv P.fst (gam ι) :=
        add_le_add ((ENNReal.ofReal_le_ofReal hval).trans key) (ENNReal.ofReal_toReal_le)

/-- Rate distortion bound for the standard normal law: if `X` is standard normal in dimension `n` and
`E ‖X - m(Y)‖² ≤ D`, then `I(X; Y) ≥ (n/2) log (n / D)`. -/
lemma mi_ge_rd {ι β : Type*} [Fintype ι] [MeasurableSpace β] (P : Measure ((ι → ℝ) × β))
    [IsProbabilityMeasure P] (hX : P.fst = gam ι) (m : β → ι → ℝ) (hm : Measurable m) {D : ℝ} (hD : 0 < D)
    (hint : Integrable (fun p : (ι → ℝ) × β => sqd p.1 (m p.2)) P) (hle : ∫ p, sqd p.1 (m p.2) ∂P ≤ D) :
    ENNReal.ofReal ((Fintype.card ι : ℝ) / 2 * log (Fintype.card ι / D)) ≤ mi P := by
  have mp : MeasurePreserving Prod.fst P (gam ι) := ⟨measurable_fst, hX⟩
  have hac : P.fst ≪ gam ι := by rw [hX]
  have hllr : Integrable (llr P.fst (gam ι)) P.fst := by
    rw [hX]; exact (integrable_zero _ _ _).congr (llr_self _).symm
  have h2 : Integrable (fun p : (ι → ℝ) × β => sqd p.1 0) P :=
    mp.integrable_comp_of_integrable (integrable_sqd_zero ι)
  have h2' : ∫ p, sqd p.1 0 ∂P = Fintype.card ι := by
    rw [← integral_sqd_zero ι, ← hX]
    exact (integral_map (f := fun x : ι → ℝ => sqd x 0) measurable_fst.aemeasurable
      (measurable_sqd measurable_id measurable_const).aestronglyMeasurable).symm
  have := mi_add_kl_ge P hac hllr h2 h2'.ge m hm hD hint hle
  rwa [hX, klDiv_self, add_zero] at this

/-- From the rate distortion bound at every level `D ≥ E`: `I ≤ J` gives `E ≥ n exp(-2 J / n)`. -/
lemma le_of_rd {n : ℕ} (hn : 0 < n) {E J : ℝ} (hE : 0 ≤ E)
    (h : ∀ D, 0 < D → E ≤ D → (n : ℝ) / 2 * log (n / D) ≤ J) : n * exp (-2 * J / n) ≤ E := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  by_contra hc
  rw [not_le] at hc
  set B := (n : ℝ) * exp (-2 * J / n) with hB
  have B0 : 0 < B := by positivity
  have D0 : 0 < (E + B) / 2 := by linarith
  have h1 := h _ D0 (by linarith)
  have h2 : log (n / B) < log (n / ((E + B) / 2)) :=
    log_lt_log (by positivity) (div_lt_div_of_pos_left n0 D0 (by linarith))
  have h3 : (n : ℝ) / 2 * log (n / B) = J := by
    have : (n : ℝ) / B = exp (2 * J / n) := by
      rw [hB, div_mul_cancel_left₀ n0.ne', ← exp_neg]; congr 1; ring
    rw [this, log_exp]; field_simp
  nlinarith [mul_lt_mul_of_pos_left h2 (by positivity : (0 : ℝ) < n / 2)]

/-! ## The normal world -/

lemma measurable_view (N : ℕ) (ρ : ℝ) : Measurable fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
    (p.1, fun i => ρ * p.1 i + √(1 - ρ ^ 2) * p.2 i) := by fun_prop

instance (N : ℕ) (ρ : ℝ) : IsProbabilityMeasure (pairLaw N ρ) := by
  unfold pairLaw; infer_instance

lemma pairLaw_fst (N : ℕ) (ρ : ℝ) : (pairLaw N ρ).fst = gam (Fin N) := by
  rw [pairLaw, Measure.fst, Measure.map_map measurable_fst (measurable_view N ρ)]
  exact Measure.fst_prod

lemma map_view_coord (ρ : ℝ) (hρ : ρ ^ 2 ≤ 1) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p => ρ * p.1 + √(1 - ρ ^ 2) * p.2)
      = gaussianReal 0 1 := by
  have e : (fun p : ℝ × ℝ => ρ * p.1 + √(1 - ρ ^ 2) * p.2)
      = (fun q : ℝ × ℝ => q.1 + q.2) ∘ Prod.map (ρ * ·) (√(1 - ρ ^ 2) * ·) := rfl
  rw [e, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), ← Measure.conv,
    gaussianReal_map_const_mul, gaussianReal_map_const_mul, gaussianReal_conv_gaussianReal]
  congr 1
  · ring
  · ext
    simp only [mul_one, NNReal.coe_add, NNReal.coe_mk, NNReal.coe_one]
    rw [sq_sqrt (by linarith)]; ring

lemma pairLaw_snd (N : ℕ) {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) : (pairLaw N ρ).snd = gam (Fin N) := by
  rw [pairLaw, Measure.snd, Measure.map_map measurable_snd (measurable_view N ρ)]
  have mp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin N) (fun _ => gaussianReal 0 1)
    (fun _ => gaussianReal 0 1)
  unfold gam
  rw [← mp.map_eq, Measure.map_map (measurable_snd.comp (measurable_view N ρ)) (MeasurableEquiv.measurable _)]
  have := Measure.pi_map_pi (μ := fun _ : Fin N => (gaussianReal 0 1).prod (gaussianReal 0 1))
    (f := fun _ (p : ℝ × ℝ) => ρ * p.1 + √(1 - ρ ^ 2) * p.2) (fun _ => by fun_prop)
  simp only [map_view_coord ρ hρ] at this
  exact this

lemma one_sub_sq_pos {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) : 0 < 1 - ρ ^ 2 := by nlinarith

lemma pairLaw_eq_withDensity (N : ℕ) {ρ : ℝ} (hs : 0 < 1 - ρ ^ 2) :
    pairLaw N ρ = ((gam (Fin N)).prod (gam (Fin N))).withDensity
      (fun p => gratio (Real.toNNReal (1 - ρ ^ 2)) (fun i => ρ * p.1 i) p.2) := by
  set s := Real.toNNReal (1 - ρ ^ 2) with hsdef
  have s0 : s ≠ 0 := (Real.toNNReal_pos.2 hs).ne'
  have gm : Measurable fun p : (Fin N → ℝ) × (Fin N → ℝ) => gratio s (fun i => ρ * p.1 i) p.2 := by fun_prop
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_withDensity_eq_lintegral_mul _ gm hf, lintegral_prod _ (gm.mul hf).aemeasurable, pairLaw,
    lintegral_map hf (measurable_view N ρ)]
  have hfv : Measurable fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
      f (p.1, fun i => ρ * p.1 i + √(1 - ρ ^ 2) * p.2 i) := hf.comp (measurable_view N ρ)
  rw [lintegral_prod _ hfv.aemeasurable]
  refine lintegral_congr fun x => ?_
  have hfx : Measurable fun y => f (x, y) := by fun_prop
  have gx : Measurable (gratio s (fun i => ρ * x i)) := measurable_gratio s measurable_const measurable_id
  have e : (gam (Fin N)).map (fun η i => ρ * x i + √(1 - ρ ^ 2) * η i)
      = Measure.pi fun i => gaussianReal (ρ * x i) s := by
    unfold gam
    rw [Measure.pi_map_pi (f := fun i (t : ℝ) => ρ * x i + √(1 - ρ ^ 2) * t) (fun _ => by fun_prop)]
    congr 1
    funext i
    have e' : (fun t : ℝ => ρ * x i + √(1 - ρ ^ 2) * t) = (ρ * x i + ·) ∘ (√(1 - ρ ^ 2) * ·) := rfl
    rw [e', ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add]
    congr 1
    · ring
    · ext
      simp only [mul_one, NNReal.coe_mk, hsdef, Real.coe_toNNReal _ hs.le]
      exact sq_sqrt hs.le
  simp only [Pi.mul_apply]
  rw [← lintegral_map (μ := gam (Fin N)) (g := fun η i => ρ * x i + √(1 - ρ ^ 2) * η i) hfx (by fun_prop), e,
    ← gam_withDensity_gratio s0, lintegral_withDensity_eq_lintegral_mul _ gx hfx]
  rfl

/-- **Mutual information of the two views** in the normal world: `I(z; z') = (N/2) log 1/(1 - ρ²)`. -/
theorem mi_gauss (N : ℕ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    mi (pairLaw N ρ) = ENNReal.ofReal ((N : ℝ) / 2 * log (1 / (1 - ρ ^ 2))) := by
  have hs := one_sub_sq_pos h0 h1
  have hρ : ρ ^ 2 ≤ 1 := by linarith
  set s := Real.toNNReal (1 - ρ ^ 2) with hsdef
  have s0 : s ≠ 0 := (Real.toNNReal_pos.2 hs).ne'
  have sc : (s : ℝ) = 1 - ρ ^ 2 := Real.coe_toNNReal _ hs.le
  set Q := (gam (Fin N)).prod (gam (Fin N)) with hQ
  set r := fun p : (Fin N → ℝ) × (Fin N → ℝ) => gratio s (fun i => ρ * p.1 i) p.2 with hr
  have rm : Measurable r := by fun_prop
  have hP : pairLaw N ρ = Q.withDensity r := pairLaw_eq_withDensity N hs
  have hac : pairLaw N ρ ≪ Q := by rw [hP]; exact withDensity_absolutelyContinuous _ _
  have hd : (pairLaw N ρ).rnDeriv Q =ᵐ[Q] r := by rw [hP]; exact Measure.rnDeriv_withDensity _ rm
  have hllr : llr (pairLaw N ρ) Q =ᵐ[pairLaw N ρ] fun p => log (r p).toReal := by
    filter_upwards [hac.ae_le hd] with p hp
    rw [llr, hp]
  -- the three terms of the log density
  have m1 : MeasurePreserving Prod.fst (pairLaw N ρ) (gam (Fin N)) := ⟨measurable_fst, pairLaw_fst N ρ⟩
  have m2 : MeasurePreserving Prod.snd (pairLaw N ρ) (gam (Fin N)) := ⟨measurable_snd, pairLaw_snd N hρ⟩
  have i0 : Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => sqd p.2 0) (pairLaw N ρ) :=
    m2.integrable_comp_of_integrable (integrable_sqd_zero _)
  have zm : Measurable fun x : Fin N → ℝ => sqd x 0 := measurable_sqd measurable_id measurable_const
  have v0 : ∫ p, sqd p.2 0 ∂(pairLaw N ρ) = N := by
    rw [← integral_map (f := fun x : Fin N → ℝ => sqd x 0) measurable_snd.aemeasurable zm.aestronglyMeasurable,
      m2.map_eq, integral_sqd_zero, Fintype.card_fin]
  have em : Measurable fun p : (Fin N → ℝ) × (Fin N → ℝ) => sqd p.2 (fun i => ρ * p.1 i) := by fun_prop
  have hη : ∀ i : Fin N, MemLp (fun p : (Fin N → ℝ) × (Fin N → ℝ) => p.2 i) 2 Q := fun i =>
    (memLp_eval_gam i).comp_measurePreserving measurePreserving_snd
  have eq2 : (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
      sqd (fun i => ρ * p.1 i + √(1 - ρ ^ 2) * p.2 i) (fun i => ρ * p.1 i))
      = fun p => (1 - ρ ^ 2) * sqd p.2 0 := by
    funext p
    simp only [sqd, Pi.zero_apply, sub_zero, add_sub_cancel_left, mul_pow, sq_sqrt hs.le, Finset.mul_sum]
  have iQ : Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => sqd p.2 0) Q :=
    integrable_sqd_of_memLp hη fun _ => by simp
  have i1 : Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => sqd p.2 (fun i => ρ * p.1 i)) (pairLaw N ρ) := by
    rw [pairLaw, integrable_map_measure em.aestronglyMeasurable (measurable_view N ρ).aemeasurable]
    exact (iQ.const_mul (1 - ρ ^ 2)).congr (Filter.EventuallyEq.of_eq eq2.symm)
  have v1 : ∫ p, sqd p.2 (fun i => ρ * p.1 i) ∂(pairLaw N ρ) = (1 - ρ ^ 2) * N := by
    rw [pairLaw, integral_map (measurable_view N ρ).aemeasurable em.aestronglyMeasurable]
    rw [integral_congr_ae (Filter.EventuallyEq.of_eq eq2), integral_const_mul]
    have mq : MeasurePreserving Prod.snd Q (gam (Fin N)) := measurePreserving_snd
    have : ∫ p, sqd p.2 0 ∂Q = N := by
      rw [← integral_map (f := fun x : Fin N → ℝ => sqd x 0) measurable_snd.aemeasurable zm.aestronglyMeasurable,
        mq.map_eq, integral_sqd_zero, Fintype.card_fin]
    rw [this]
  have j1 : Integrable (fun _ : (Fin N → ℝ) × (Fin N → ℝ) => -((N : ℝ) / 2 * log s)) (pairLaw N ρ) :=
    integrable_const _
  have j2 : Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => sqd p.2 (fun i => ρ * p.1 i) / (2 * s))
      (pairLaw N ρ) := i1.div_const _
  have j12 : Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
      -((N : ℝ) / 2 * log s) - sqd p.2 (fun i => ρ * p.1 i) / (2 * s)) (pairLaw N ρ) := j1.sub j2
  have j3 : Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => sqd p.2 0 / 2) (pairLaw N ρ) := i0.div_const _
  have hlog : (fun p => log (r p).toReal) = fun p =>
      -((N : ℝ) / 2 * log s) - sqd p.2 (fun i => ρ * p.1 i) / (2 * s) + sqd p.2 0 / 2 := by
    funext p
    simp only [hr]
    rw [log_gratio s0, Fintype.card_fin]
  have ir : Integrable (llr (pairLaw N ρ) Q) (pairLaw N ρ) :=
    ((j12.add j3).congr (Filter.EventuallyEq.of_eq hlog.symm)).congr hllr.symm
  have hprod : (pairLaw N ρ).fst.prod (pairLaw N ρ).snd = Q := by rw [pairLaw_fst, pairLaw_snd N hρ]
  rw [mi, hprod, klDiv_of_ac_of_integrable hac ir, integral_congr_ae hllr, hlog, integral_add j12 j3,
    integral_sub j1 j2, integral_div, integral_div, v0, v1]
  congr 1
  have pq : IsProbabilityMeasure Q := by rw [hQ]; infer_instance
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, add_sub_cancel_right, sc]
  have hne : (1 - ρ ^ 2) ≠ 0 := hs.ne'
  rw [one_div, log_inv]
  field_simp
  ring

/-! ## Theorem 1 -/

/-- **Theorem 1**, any pair of identically distributed views with finite mutual information: if the embedding of a
view is standard normal, then `E ‖h(x) - h(x')‖² ≥ M exp(-2 I / M)`. -/
theorem theorem1_pair {α : Type*} [MeasurableSpace α] (P : Measure (α × α)) [IsProbabilityMeasure P]
    (heq : P.snd = P.fst) (hI : mi P ≠ ∞) {M : ℕ} (h : α → Fin M → ℝ) (hh : Measurable h)
    (hn : P.fst.map h = gam (Fin M)) :
    M * exp (-2 * (mi P).toReal / M) ≤ ∫ p, sqd (h p.1) (h p.2) ∂P := by
  have E0 : 0 ≤ ∫ p, sqd (h p.1) (h p.2) ∂P := integral_nonneg fun _ => sqd_nonneg _ _
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM; simpa using E0
  have mf : MeasurePreserving (fun p : α × α => h p.1) P (gam (Fin M)) := by
    refine ⟨by fun_prop, ?_⟩
    rw [← hn, Measure.fst, Measure.map_map hh measurable_fst]; rfl
  have ms : MeasurePreserving (fun p : α × α => h p.2) P (gam (Fin M)) := by
    refine ⟨by fun_prop, ?_⟩
    rw [← hn, ← heq, Measure.snd, Measure.map_map hh measurable_snd]; rfl
  have hint : Integrable (fun p => sqd (h p.1) (h p.2)) P :=
    integrable_sqd_of_memLp (fun i => (memLp_eval_gam i).comp_measurePreserving mf)
      (fun i => (memLp_eval_gam i).comp_measurePreserving ms)
  refine le_of_rd hM E0 fun D hD hle => ?_
  set R := P.map (Prod.map h h) with hR
  have hhm : Measurable (Prod.map h h) := hh.prodMap hh
  have : IsProbabilityMeasure R := by infer_instance
  have hRf : R.fst = gam (Fin M) := by
    rw [← mf.map_eq, hR, Measure.fst, Measure.map_map measurable_fst hhm]; rfl
  have sm : Measurable fun p : (Fin M → ℝ) × (Fin M → ℝ) => sqd p.1 (id p.2) := by
    simp only [id]; fun_prop
  have hRi : Integrable (fun p : (Fin M → ℝ) × (Fin M → ℝ) => sqd p.1 (id p.2)) R := by
    rw [hR, integrable_map_measure sm.aestronglyMeasurable hhm.aemeasurable]
    exact hint
  have hRv : ∫ p, sqd p.1 (id p.2) ∂R = ∫ p, sqd (h p.1) (h p.2) ∂P := by
    rw [hR, integral_map hhm.aemeasurable sm.aestronglyMeasurable]; rfl
  have k := mi_ge_rd R hRf id measurable_id hD hRi (hRv.trans_le hle)
  rw [Fintype.card_fin] at k
  have k' := k.trans (mi_map_le P hh hh)
  exact (ENNReal.ofReal_le_iff_le_toReal hI).1 k'

/-- **Theorem 1** in the normal world: every measurable `h` with `h(z) ∼ N(0, I_M)` has
`E ‖h(z) - h(z')‖² ≥ M (1 - ρ²)^{N/M}`. -/
theorem theorem1_full {N M : ℕ} {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (h : (Fin N → ℝ) → (Fin M → ℝ))
    (hh : Measurable h) (hn : (gam (Fin N)).map h = gam (Fin M)) :
    M * (1 - ρ ^ 2) ^ ((N : ℝ) / M) ≤ alignLoss ρ h := by
  have hs := one_sub_sq_pos h0 h1
  have hρ : ρ ^ 2 ≤ 1 := by linarith
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM; simpa [alignLoss] using integral_nonneg fun p => sqd_nonneg _ _
  have I0 : 0 ≤ (N : ℝ) / 2 * log (1 / (1 - ρ ^ 2)) := by
    refine mul_nonneg (by positivity) (log_nonneg ?_)
    rw [le_div_iff₀ hs]; nlinarith
  have hI := mi_gauss N h0 h1
  have := theorem1_pair (pairLaw N ρ) (by rw [pairLaw_fst, pairLaw_snd N hρ])
    (by rw [hI]; exact ENNReal.ofReal_ne_top) h hh (by rw [pairLaw_fst]; exact hn)
  rw [hI, ENNReal.toReal_ofReal I0, exp_gauss hM h0 h1] at this
  exact this

/-! ## Theorem 4 -/

/-- **Theorem 4**: if the embedding `X = h(x)` has `E ‖X‖² = M` and relative entropy `K` with respect to
`N(0, I_M)`, and the views are identically distributed, then `I + K ≥ (M/2) log (M / D)` for every `D > 0` with
`D ≥ E ‖h(x) - h(x')‖²`. -/
theorem theorem4_full {α : Type*} [MeasurableSpace α] (P : Measure (α × α)) [IsProbabilityMeasure P]
    (heq : P.snd = P.fst) {M : ℕ} (h : α → Fin M → ℝ) (hh : Measurable h)
    (h2 : Integrable (fun x => sqd (h x) 0) P.fst) (h2' : ∫ x, sqd (h x) 0 ∂P.fst = M) {D : ℝ} (hD : 0 < D)
    (hle : ∫ p, sqd (h p.1) (h p.2) ∂P ≤ D) :
    ENNReal.ofReal ((M : ℝ) / 2 * log (M / D)) ≤ mi P + klDiv (P.fst.map h) (gam (Fin M)) := by
  by_cases htop : klDiv (P.fst.map h) (gam (Fin M)) = ∞
  · rw [htop, add_top]; exact le_top
  obtain ⟨hac, hllr⟩ := klDiv_ne_top_iff.1 htop
  have hhm : Measurable (Prod.map h h) := hh.prodMap hh
  set R := P.map (Prod.map h h) with hR
  have : IsProbabilityMeasure R := by infer_instance
  have hRf : R.fst = P.fst.map h := by
    rw [hR, Measure.fst, Measure.fst, Measure.map_map measurable_fst hhm, Measure.map_map hh measurable_fst]; rfl
  have hsq : ∀ (q : α × α → α), Measurable q → P.map q = P.fst → ∀ i,
      MemLp (fun p => h (q p) i) 2 P := by
    intro q hq hqm i
    have him : AEStronglyMeasurable (fun x => h x i) P.fst :=
      ((measurable_pi_apply i).comp hh).aestronglyMeasurable
    have : MemLp (fun x => h x i) 2 P.fst := by
      rw [memLp_two_iff_integrable_sq him]
      refine h2.mono' (((measurable_pi_apply i).comp hh).pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simp only [sqd, Pi.zero_apply, sub_zero]
      exact Finset.single_le_sum (f := fun j => h x j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    exact this.comp_measurePreserving ⟨hq, hqm⟩
  have hint : Integrable (fun p => sqd (h p.1) (h p.2)) P :=
    integrable_sqd_of_memLp (hsq Prod.fst measurable_fst rfl) (hsq Prod.snd measurable_snd heq)
  have z : Measurable fun p : (Fin M → ℝ) × (Fin M → ℝ) => sqd p.1 0 := by fun_prop
  have sm : Measurable fun p : (Fin M → ℝ) × (Fin M → ℝ) => sqd p.1 (id p.2) := by
    simp only [id]; fun_prop
  have mf : MeasurePreserving Prod.fst P P.fst := ⟨measurable_fst, rfl⟩
  have a1 : Integrable (fun p : (Fin M → ℝ) × (Fin M → ℝ) => sqd p.1 0) R := by
    rw [hR, integrable_map_measure z.aestronglyMeasurable hhm.aemeasurable]
    exact mf.integrable_comp_of_integrable h2
  have a2 : ∫ p, sqd p.1 0 ∂R = M := by
    rw [hR, integral_map hhm.aemeasurable z.aestronglyMeasurable, ← h2', Measure.fst,
      integral_map measurable_fst.aemeasurable
        (measurable_sqd hh measurable_const).aestronglyMeasurable]
    rfl
  have a3 : Integrable (fun p : (Fin M → ℝ) × (Fin M → ℝ) => sqd p.1 (id p.2)) R := by
    rw [hR, integrable_map_measure sm.aestronglyMeasurable hhm.aemeasurable]
    exact hint
  have a4 : ∫ p, sqd p.1 (id p.2) ∂R ≤ D := by
    rw [hR, integral_map hhm.aemeasurable sm.aestronglyMeasurable]; exact hle
  have k := mi_add_kl_ge R (hRf ▸ hac) (hRf ▸ hllr) a1 (by rw [Fintype.card_fin, a2]) id measurable_id hD a3 a4
  rw [Fintype.card_fin, hRf] at k
  exact k.trans (add_le_add (mi_map_le P hh hh) le_rfl)

/-! ## Linear readout -/

/-- Coordinates of a standard normal vector in an orthonormal basis are standard normal. -/
lemma map_coords_gam {J : Type*} [Fintype J] {M : ℕ} (b : OrthonormalBasis J ℝ (EuclideanSpace ℝ (Fin M))) :
    (gam (Fin M)).map (fun w j => ⟪b j, WithLp.toLp 2 w⟫) = gam J := by
  have cm : Measurable fun (x : EuclideanSpace ℝ (Fin M)) (j : J) => ⟪b j, x⟫ := by fun_prop
  have h1 : (gam (Fin M)).map (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ (Fin M)) := map_pi_eq_stdGaussian
  have e : (fun w j => ⟪b j, WithLp.toLp 2 w⟫)
      = (fun (x : EuclideanSpace ℝ (Fin M)) (j : J) => ⟪b j, x⟫) ∘ (WithLp.toLp 2) := rfl
  rw [e, ← Measure.map_map cm (by fun_prop), h1, stdGaussian_eq_map_pi_orthonormalBasis b,
    Measure.map_map cm (by fun_prop)]
  have : ((fun (x : EuclideanSpace ℝ (Fin M)) (j : J) => ⟪b j, x⟫) ∘ fun x : J → ℝ => ∑ i, x i • b i)
      = id := by
    funext x j
    exact b.orthonormal.inner_right_fintype x j
  rw [this, Measure.map_id]
  rfl

/-- A frame adapted to a linear readout `A`: an orthogonal change of coordinates `w ↦ (q, v)` of `ℝ^M` such that
`A w` depends on `q` only, `(q, v)` is standard normal when `w` is, `v` has dimension `k ≥ M - N`, and the map
`w ↦ v` does not increase distances. -/
lemma frame {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    ∃ (l k : ℕ) (q : (Fin M → ℝ) → Fin l → ℝ) (v : (Fin M → ℝ) → Fin k → ℝ) (G : (Fin l → ℝ) → Fin N → ℝ),
      Measurable q ∧ Measurable v ∧ Measurable G ∧ M - N ≤ k ∧ (∀ w, A *ᵥ w = G (q w)) ∧
      (gam (Fin M)).map (fun w => (q w, v w)) = (gam (Fin l)).prod (gam (Fin k)) ∧
      ∀ x y, sqd (v x) (v y) ≤ sqd x y := by
  set L : EuclideanSpace ℝ (Fin M) →ₗ[ℝ] (Fin N → ℝ) :=
    A.mulVecLin ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin M → ℝ)).toLinearMap with hL
  set K := LinearMap.ker L with hK
  set k := Module.finrank ℝ K
  set l := Module.finrank ℝ Kᗮ
  have hdim : k + l = M := by
    have := K.finrank_add_finrank_orthogonal
    simpa using this
  have hk : M - N ≤ k := by
    have a := L.finrank_range_add_finrank_ker
    rw [finrank_euclideanSpace_fin] at a
    have b : Module.finrank ℝ (LinearMap.range L) ≤ N := by
      simpa using (LinearMap.range L).finrank_le
    change _ + k = M at a
    omega
  set bK := stdOrthonormalBasis ℝ K
  set bC := stdOrthonormalBasis ℝ Kᗮ
  set e : Fin l ⊕ Fin k → EuclideanSpace ℝ (Fin M) :=
    Sum.elim (fun j => (bC j : EuclideanSpace ℝ (Fin M))) (fun i => (bK i : EuclideanSpace ℝ (Fin M))) with he
  have on : Orthonormal ℝ e := by
    refine ⟨?_, ?_⟩
    · rintro (j | i)
      · simp only [he, Sum.elim_inl, Submodule.norm_coe]; exact bC.orthonormal.1 j
      · simp only [he, Sum.elim_inr, Submodule.norm_coe]; exact bK.orthonormal.1 i
    · rintro (j | i) (j' | i') hne
      · simp only [he, Sum.elim_inl]
        exact bC.orthonormal.2 fun c => hne (by rw [c])
      · simp only [he, Sum.elim_inl, Sum.elim_inr]
        exact Submodule.inner_left_of_mem_orthogonal (bK i').2 (bC j).2
      · simp only [he, Sum.elim_inl, Sum.elim_inr]
        exact Submodule.inner_right_of_mem_orthogonal (bK i).2 (bC j').2
      · simp only [he, Sum.elim_inr]
        exact bK.orthonormal.2 fun c => hne (by rw [c])
  have sp : ⊤ ≤ Submodule.span ℝ (Set.range e) := by
    refine (on.linearIndependent.span_eq_top_of_card_eq_finrank' ?_).ge
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, finrank_euclideanSpace_fin]; omega
  set b := OrthonormalBasis.mk on sp with hb
  have hbe : ∀ j, b j = e j := fun j => by rw [hb, OrthonormalBasis.coe_mk]
  set q : (Fin M → ℝ) → Fin l → ℝ := fun w j => ⟪b (.inl j), WithLp.toLp 2 w⟫ with hq
  set v : (Fin M → ℝ) → Fin k → ℝ := fun w i => ⟪b (.inr i), WithLp.toLp 2 w⟫ with hv
  set G : (Fin l → ℝ) → Fin N → ℝ := fun c => ∑ j, c j • L (b (.inl j)) with hG
  have qm : Measurable q := by rw [hq]; fun_prop
  have vm : Measurable v := by rw [hv]; fun_prop
  refine ⟨l, k, q, v, G, qm, vm, by rw [hG]; fun_prop, hk, ?_, ?_, ?_⟩
  · intro w
    have h1 : L (WithLp.toLp 2 w) = A *ᵥ w := rfl
    have h2 := b.sum_repr' (WithLp.toLp 2 w)
    rw [← h1]
    conv_lhs => rw [← h2]
    rw [map_sum, Fintype.sum_sum_type]
    have z : ∀ i : Fin k, L (b (.inr i)) = 0 := fun i => by
      rw [hbe]; exact LinearMap.mem_ker.1 (bK i).2
    simp only [map_smul, z, smul_zero, Finset.sum_const_zero, add_zero, hG, hq]
  · have m := map_coords_gam b
    have mp := measurePreserving_sumPiEquivProdPi (ι := Fin l) (ι' := Fin k) (X := fun _ => ℝ)
      (fun _ => gaussianReal 0 1)
    have e1 : (fun w => (q w, v w)) = (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin l ⊕ Fin k => ℝ) ∘
        (fun w j => ⟪b j, WithLp.toLp 2 w⟫) := rfl
    rw [e1, ← Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop), m]
    exact mp.map_eq
  · intro x y
    have h2 := b.sum_sq_inner_right (WithLp.toLp 2 x - WithLp.toLp 2 y)
    rw [Fintype.sum_sum_type, EuclideanSpace.real_norm_sq_eq] at h2
    simp only [inner_sub_right] at h2
    have a : (0 : ℝ) ≤ ∑ j : Fin l, (⟪b (.inl j), WithLp.toLp 2 x⟫ - ⟪b (.inl j), WithLp.toLp 2 y⟫) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have c : sqd x y = ∑ i, (WithLp.toLp 2 x - WithLp.toLp 2 y) i ^ 2 := rfl
    rw [c, ← h2]
    exact le_add_of_nonneg_left a

/-- **No exact linear readout.** For `N < M` and `h(z) ∼ N(0, I_M)`, no matrix `A` has `A h(z) = z` almost
surely. -/
theorem no_exact_readout {N M : ℕ} (hNM : N < M) (h : (Fin N → ℝ) → (Fin M → ℝ)) (hh : Measurable h)
    (hn : (gam (Fin N)).map h = gam (Fin M)) (A : Matrix (Fin N) (Fin M) ℝ) :
    ¬ ∀ᵐ z ∂(gam (Fin N)), A *ᵥ h z = z := by
  intro hA
  obtain ⟨l, k, q, v, G, qm, vm, Gm, hk, hAG, hlaw, -⟩ := frame A
  have k0 : 0 < k := by omega
  set f : (Fin l → ℝ) → Fin k → ℝ := fun c => v (h (G c)) with hf
  have fm : Measurable f := vm.comp (hh.comp Gm)
  have h1 : ∀ᵐ z ∂(gam (Fin N)), v (h z) = f (q (h z)) := by
    filter_upwards [hA] with z hz
    simp only [hf]
    rw [← hAG, hz]
  have S : MeasurableSet {p : (Fin l → ℝ) × (Fin k → ℝ) | p.2 = f p.1} :=
    measurableSet_eq_fun measurable_snd (fm.comp measurable_fst)
  have h2 : ∀ᵐ w ∂(gam (Fin M)), v w = f (q w) := by
    rw [← hn]
    exact (ae_map_iff hh.aemeasurable (measurableSet_eq_fun vm (fm.comp qm))).2 h1
  have h3 : ∀ᵐ p ∂(gam (Fin l)).prod (gam (Fin k)), p.2 = f p.1 := by
    rw [← hlaw]
    exact (ae_map_iff (qm.prodMk vm).aemeasurable S).2 h2
  have h4 := Measure.ae_ae_of_ae_prod h3
  obtain ⟨c, hc⟩ := h4.exists
  have i0 : Fin k := ⟨0, k0⟩
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have h5 : ∀ᵐ y ∂(gam (Fin k)), y i0 ≠ f c i0 := by
    have m := measurePreserving_eval (fun _ : Fin k => gaussianReal 0 1) i0
    have : ∀ᵐ t ∂gaussianReal 0 1, t ≠ f c i0 := by
      rw [ae_iff]
      simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]
      exact measure_singleton _
    exact m.quasiMeasurePreserving.ae this
  obtain ⟨y, y1, y2⟩ := (hc.and h5).exists
  have y3 : y = f c := y1
  exact y2 (by rw [y3])

/-- **Theorem 7.** For `N < M`, `h(z) ∼ N(0, I_M)` and a linear readout with `E ‖A h(z) - z‖² ≤ δ`,
`L(h) ≥ (M - N) (1 + ρ² δ / (N (1 - ρ²)))^{-N/(M-N)}`. -/
theorem theorem7 {N M : ℕ} (hNM : N < M) {ρ δ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (h : (Fin N → ℝ) → (Fin M → ℝ))
    (hh : Measurable h) (hn : (gam (Fin N)).map h = gam (Fin M)) (A : Matrix (Fin N) (Fin M) ℝ)
    (hδ : ∫ z, sqd (A *ᵥ h z) z ∂(gam (Fin N)) ≤ δ) :
    ((M : ℝ) - N) * (1 + ρ ^ 2 * δ / (N * (1 - ρ ^ 2))) ^ (-((N : ℝ) / ((M : ℝ) - N))) ≤ alignLoss ρ h := by
  have hs := one_sub_sq_pos h0 h1
  have hρ : ρ ^ 2 ≤ 1 := by linarith
  obtain ⟨l, k, q, v, G, qm, vm, Gm, hk, hAG, hlaw, hlip⟩ := frame A
  have k0 : 0 < k := by omega
  have δ0 : 0 ≤ δ := (integral_nonneg fun z => sqd_nonneg _ _).trans hδ
  set a := 1 + ρ ^ 2 * δ / (N * (1 - ρ ^ 2)) with ha
  have a1 : 1 ≤ a := le_add_of_nonneg_right (div_nonneg (by positivity) (mul_nonneg (by positivity) hs.le))
  set P := pairLaw N ρ with hP
  have m1 : MeasurePreserving Prod.fst P (gam (Fin N)) := ⟨measurable_fst, pairLaw_fst N ρ⟩
  have m2 : MeasurePreserving Prod.snd P (gam (Fin N)) := ⟨measurable_snd, pairLaw_snd N hρ⟩
  have mh : MeasurePreserving h (gam (Fin N)) (gam (Fin M)) := ⟨hh, hn⟩
  -- the joint law of `(q, v)` of the first view and the second view
  set F : (Fin N → ℝ) → (Fin l → ℝ) × (Fin k → ℝ) := fun z => (q (h z), v (h z)) with hF
  have Fm : Measurable F := (qm.comp hh).prodMk (vm.comp hh)
  have Flaw : (gam (Fin N)).map F = (gam (Fin l)).prod (gam (Fin k)) := by
    rw [← hlaw, ← hn, Measure.map_map (qm.prodMk vm) hh]; rfl
  set R := P.map (Prod.map F id) with hR
  have Rm : Measurable (Prod.map F (id : (Fin N → ℝ) → _)) := Fm.prodMap measurable_id
  have : IsProbabilityMeasure R := by infer_instance
  have Rfst : R.fst = (gam (Fin l)).prod (gam (Fin k)) := by
    rw [← Flaw, ← m1.map_eq, hR, Measure.fst, Measure.map_map measurable_fst Rm,
      Measure.map_map Fm measurable_fst]
    rfl
  set Ru := R.map (Prod.map Prod.fst id) with hRu
  set Rv := R.map (Prod.map Prod.snd id) with hRv
  have mu' : Measurable (Prod.map Prod.fst id : ((Fin l → ℝ) × (Fin k → ℝ)) × (Fin N → ℝ) → _) := by fun_prop
  have mv' : Measurable (Prod.map Prod.snd id : ((Fin l → ℝ) × (Fin k → ℝ)) × (Fin N → ℝ) → _) := by fun_prop
  have : IsProbabilityMeasure Ru := by infer_instance
  have : IsProbabilityMeasure Rv := by infer_instance
  set c := (N : ℝ) / 2 * log (1 / (1 - ρ ^ 2)) with hc
  have c0 : 0 ≤ c := by
    refine mul_nonneg (by positivity) (log_nonneg ?_)
    rw [le_div_iff₀ hs]; nlinarith
  have chain : mi Ru + mi Rv ≤ ENNReal.ofReal c := by
    refine (mi_superadd R _ _ Rfst).trans ?_
    rw [← mi_gauss N h0 h1]
    exact mi_map_le P Fm measurable_id
  -- the second view is predicted by the readout of the first
  set Ru' := Ru.map Prod.swap with hRu'
  have : IsProbabilityMeasure Ru' := by infer_instance
  have Ru'eq : Ru' = P.map (fun p => (p.2, q (h p.1))) := by
    rw [hRu', hRu, hR, Measure.map_map measurable_swap mu', Measure.map_map (measurable_swap.comp mu') Rm]
    rfl
  have qh : Measurable fun p : (Fin N → ℝ) × (Fin N → ℝ) => (p.2, q (h p.1)) :=
    measurable_snd.prodMk (qm.comp (hh.comp measurable_fst))
  have Ru'fst : Ru'.fst = gam (Fin N) := by
    rw [← m2.map_eq, Ru'eq, Measure.fst, Measure.map_map measurable_fst qh]; rfl
  set m : (Fin l → ℝ) → Fin N → ℝ := fun y i => ρ * G y i with hm
  have mm : Measurable m := by rw [hm]; fun_prop
  -- the readout error
  have uL : ∀ i, MemLp (fun z => (A *ᵥ h z) i) 2 (gam (Fin N)) := by
    intro i
    have : ∀ j, MemLp (fun z => A i j * h z j) 2 (gam (Fin N)) := fun j =>
      ((memLp_eval_gam j).comp_measurePreserving mh).const_mul _
    have s := memLp_finsetSum Finset.univ (fun j (_ : j ∈ Finset.univ) => this j)
    exact s
  have dL : ∀ i, MemLp (fun z => z i - (A *ᵥ h z) i) 2 (gam (Fin N)) := fun i => (memLp_eval_gam i).sub (uL i)
  set Q := (gam (Fin N)).prod (gam (Fin N)) with hQ
  have dQ : ∀ i, MemLp (fun p : (Fin N → ℝ) × (Fin N → ℝ) => p.1 i - (A *ᵥ h p.1) i) 2 Q := fun i =>
    (dL i).comp_measurePreserving measurePreserving_fst
  have eQ : ∀ i, MemLp (fun p : (Fin N → ℝ) × (Fin N → ℝ) => p.2 i) 2 Q := fun i =>
    (memLp_eval_gam i).comp_measurePreserving measurePreserving_snd
  have term : ∀ i, Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
        (ρ * (p.1 i - (A *ᵥ h p.1) i) + √(1 - ρ ^ 2) * p.2 i) ^ 2) Q ∧
      ∫ p, (ρ * (p.1 i - (A *ᵥ h p.1) i) + √(1 - ρ ^ 2) * p.2 i) ^ 2 ∂Q
        = ρ ^ 2 * (∫ z, (z i - (A *ᵥ h z) i) ^ 2 ∂(gam (Fin N))) + (1 - ρ ^ 2) := by
    intro i
    refine ⟨(((dQ i).const_mul ρ).add ((eQ i).const_mul _)).integrable_sq, ?_⟩
    have j1 : Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => ρ ^ 2 * (p.1 i - (A *ᵥ h p.1) i) ^ 2) Q :=
      (dQ i).integrable_sq.const_mul _
    have j2 : Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
        (2 * ρ * √(1 - ρ ^ 2)) * ((p.1 i - (A *ᵥ h p.1) i) * p.2 i)) Q :=
      ((dQ i).integrable_mul (eQ i)).const_mul _
    have j3 : Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => (1 - ρ ^ 2) * (p.2 i) ^ 2) Q :=
      (eQ i).integrable_sq.const_mul _
    have j12 : Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => ρ ^ 2 * (p.1 i - (A *ᵥ h p.1) i) ^ 2
        + (2 * ρ * √(1 - ρ ^ 2)) * ((p.1 i - (A *ᵥ h p.1) i) * p.2 i)) Q := j1.add j2
    have e : (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
        (ρ * (p.1 i - (A *ᵥ h p.1) i) + √(1 - ρ ^ 2) * p.2 i) ^ 2)
        = fun p => ρ ^ 2 * (p.1 i - (A *ᵥ h p.1) i) ^ 2
          + (2 * ρ * √(1 - ρ ^ 2)) * ((p.1 i - (A *ᵥ h p.1) i) * p.2 i) + (1 - ρ ^ 2) * (p.2 i) ^ 2 := by
      funext p
      have := sq_sqrt hs.le
      linear_combination (p.2 i) ^ 2 * this
    have f1 : ∫ p, (p.1 i - (A *ᵥ h p.1) i) ^ 2 ∂Q = ∫ z, (z i - (A *ᵥ h z) i) ^ 2 ∂(gam (Fin N)) := by
      simpa using integral_fun_fst (μ := gam (Fin N)) (ν := gam (Fin N)) (fun z => (z i - (A *ᵥ h z) i) ^ 2)
    have f2 : ∫ p, (p.1 i - (A *ᵥ h p.1) i) * p.2 i ∂Q = 0 := by
      rw [hQ, integral_prod_mul (fun z : Fin N → ℝ => z i - (A *ᵥ h z) i) (fun y : Fin N → ℝ => y i),
        integral_eval_gam, mul_zero]
    have f3 : ∫ p, (p.2 i) ^ 2 ∂Q = 1 := by
      have := integral_fun_snd (μ := gam (Fin N)) (ν := gam (Fin N)) (fun z => (z i) ^ 2)
      simpa [integral_sq_eval_gam] using this
    rw [e, integral_add j12 j3, integral_add j1 j2, integral_const_mul, integral_const_mul,
      integral_const_mul, f1, f2, f3]
    ring
  have em : Measurable fun p : (Fin N → ℝ) × (Fin l → ℝ) => sqd p.1 (m p.2) := by fun_prop
  have eq2 : (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
        sqd (fun i => ρ * p.1 i + √(1 - ρ ^ 2) * p.2 i) (m (q (h p.1))))
      = fun p => ∑ i, (ρ * (p.1 i - (A *ᵥ h p.1) i) + √(1 - ρ ^ 2) * p.2 i) ^ 2 := by
    funext p
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hm, ← hAG]; ring
  have viewm : Measurable fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
      (fun i => ρ * p.1 i + √(1 - ρ ^ 2) * p.2 i, q (h p.1)) :=
    (measurable_view N ρ).snd.prodMk (qm.comp (hh.comp measurable_fst))
  have Ru'Q : Ru' = Q.map (fun p => (fun i => ρ * p.1 i + √(1 - ρ ^ 2) * p.2 i, q (h p.1))) := by
    rw [Ru'eq, hP, pairLaw, Measure.map_map qh (measurable_view N ρ)]; rfl
  have eI : Integrable (fun p : (Fin N → ℝ) × (Fin l → ℝ) => sqd p.1 (m p.2)) Ru' := by
    rw [Ru'Q, integrable_map_measure em.aestronglyMeasurable viewm.aemeasurable]
    exact (integrable_finsetSum _ fun i _ => (term i).1).congr (Filter.EventuallyEq.of_eq eq2.symm)
  have eV : ∫ p, sqd p.1 (m p.2) ∂Ru' ≤ ρ ^ 2 * δ + N * (1 - ρ ^ 2) := by
    rw [Ru'Q, integral_map viewm.aemeasurable em.aestronglyMeasurable,
      integral_congr_ae (Filter.EventuallyEq.of_eq eq2), integral_finsetSum _ fun i _ => (term i).1]
    simp_rw [fun i => (term i).2]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have : ∑ i, ∫ z, (z i - (A *ᵥ h z) i) ^ 2 ∂(gam (Fin N)) = ∫ z, sqd (A *ᵥ h z) z ∂(gam (Fin N)) := by
      rw [← integral_finsetSum _ fun i _ => (dL i).integrable_sq]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => Finset.sum_congr rfl fun i _ => ?_)
      ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hδ (sq_nonneg ρ)
    linarith
  -- the information bound for `v`
  set J := c - (N : ℝ) / 2 * log (N / (ρ ^ 2 * δ + N * (1 - ρ ^ 2))) with hJ
  have Jlog : J = (N : ℝ) / 2 * log a := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · simp [hJ, hc, hN]
    have n0 : (0 : ℝ) < N := by exact_mod_cast hN
    have D0 : 0 < ρ ^ 2 * δ + N * (1 - ρ ^ 2) :=
      add_pos_of_nonneg_of_pos (by positivity) (mul_pos n0 hs)
    have ea : a = (ρ ^ 2 * δ + N * (1 - ρ ^ 2)) / (N * (1 - ρ ^ 2)) := by
      rw [ha]; field_simp; ring
    rw [hJ, hc, ea, one_div, log_inv, log_div n0.ne' D0.ne', log_div D0.ne' (mul_pos n0 hs).ne',
      log_mul n0.ne' hs.ne']
    ring
  have J0 : 0 ≤ J := by rw [Jlog]; exact mul_nonneg (by positivity) (log_nonneg a1)
  have hv : mi Rv ≤ ENNReal.ofReal J := by
    have hvc : mi Rv ≤ ENNReal.ofReal c := le_add_self.trans chain
    set d := (N : ℝ) / 2 * log (N / (ρ ^ 2 * δ + N * (1 - ρ ^ 2))) with hd
    rcases le_total d 0 with d0 | d0
    · exact hvc.trans (ENNReal.ofReal_le_ofReal (by rw [hJ]; linarith))
    have hu : ENNReal.ofReal d ≤ mi Ru := by
      rcases Nat.eq_zero_or_pos N with hN | hN
      · simp [hd, hN]
      have n0 : (0 : ℝ) < N := by exact_mod_cast hN
      have D0 : 0 < ρ ^ 2 * δ + N * (1 - ρ ^ 2) :=
        add_pos_of_nonneg_of_pos (by positivity) (mul_pos n0 hs)
      have := mi_ge_rd Ru' Ru'fst m mm D0 eI eV
      rwa [Fintype.card_fin, hRu', mi_swap] at this
    rw [hJ, ENNReal.ofReal_sub _ d0]
    refine ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top ?_
    exact (add_le_add hu le_rfl).trans chain
  -- the two embeddings of `v`
  set W := Rv.map (Prod.map id (fun z => v (h z))) with hW
  have wm : Measurable (Prod.map (id : (Fin k → ℝ) → _) (fun z => v (h z))) :=
    measurable_id.prodMap (vm.comp hh)
  have : IsProbabilityMeasure W := by infer_instance
  have vv : Measurable fun p : (Fin N → ℝ) × (Fin N → ℝ) => (v (h p.1), v (h p.2)) :=
    (vm.comp (hh.comp measurable_fst)).prodMk (vm.comp (hh.comp measurable_snd))
  have Weq : W = P.map (fun p => (v (h p.1), v (h p.2))) := by
    rw [hW, hRv, hR, Measure.map_map wm mv', Measure.map_map (wm.comp mv') Rm]; rfl
  have vlaw : (gam (Fin N)).map (fun z => v (h z)) = gam (Fin k) := by
    have e : (fun z => v (h z)) = Prod.snd ∘ F := rfl
    rw [e, ← Measure.map_map measurable_snd Fm, Flaw, ← Measure.snd, Measure.snd_prod]
  have mvh : MeasurePreserving (fun z => v (h z)) (gam (Fin N)) (gam (Fin k)) := ⟨vm.comp hh, vlaw⟩
  have Wfst : W.fst = gam (Fin k) := by
    rw [← (mvh.comp m1).map_eq, Weq, Measure.fst, Measure.map_map measurable_fst vv]; rfl
  have vint : Integrable (fun p => sqd (v (h p.1)) (v (h p.2))) P :=
    integrable_sqd_of_memLp (fun i => (memLp_eval_gam i).comp_measurePreserving (mvh.comp m1))
      (fun i => (memLp_eval_gam i).comp_measurePreserving (mvh.comp m2))
  have hint : Integrable (fun p => sqd (h p.1) (h p.2)) P :=
    integrable_sqd_of_memLp (fun i => (memLp_eval_gam i).comp_measurePreserving (mh.comp m1))
      (fun i => (memLp_eval_gam i).comp_measurePreserving (mh.comp m2))
  set E := ∫ p, sqd (v (h p.1)) (v (h p.2)) ∂P with hE
  have EL : E ≤ alignLoss ρ h := integral_mono vint hint fun p => hlip _ _
  have E0 : 0 ≤ E := integral_nonneg fun _ => sqd_nonneg _ _
  have rd : (k : ℝ) * exp (-2 * J / k) ≤ E := by
    refine le_of_rd k0 E0 fun D hD hle => ?_
    have sm : Measurable fun p : (Fin k → ℝ) × (Fin k → ℝ) => sqd p.1 (id p.2) := by
      simp only [id]; fun_prop
    have a3 : Integrable (fun p : (Fin k → ℝ) × (Fin k → ℝ) => sqd p.1 (id p.2)) W := by
      rw [Weq, integrable_map_measure sm.aestronglyMeasurable vv.aemeasurable]; exact vint
    have a4 : ∫ p, sqd p.1 (id p.2) ∂W ≤ D := by
      rw [Weq, integral_map vv.aemeasurable sm.aestronglyMeasurable]; exact hle
    have t := mi_ge_rd W Wfst id measurable_id hD a3 a4
    rw [Fintype.card_fin] at t
    have t' := t.trans ((mi_map_le Rv measurable_id (vm.comp hh)).trans hv)
    exact (ENNReal.ofReal_le_ofReal_iff J0).1 t'
  have pw : (k : ℝ) * exp (-2 * J / k) = k * a ^ (-((N : ℝ) / k)) := by
    rw [rpow_def_of_pos (lt_of_lt_of_le one_pos a1), Jlog]; congr 2; ring
  -- monotonicity in the dimension
  have MN : (0 : ℝ) < (M : ℝ) - N := by
    have : (N : ℝ) < M := by exact_mod_cast hNM
    linarith
  have kMN : (M : ℝ) - N ≤ k := by
    have : (M : ℝ) ≤ k + N := by exact_mod_cast (show M ≤ k + N by omega)
    linarith
  have mono : ((M : ℝ) - N) * a ^ (-((N : ℝ) / ((M : ℝ) - N))) ≤ k * a ^ (-((N : ℝ) / k)) := by
    refine mul_le_mul kMN (rpow_le_rpow_of_exponent_le a1 ?_) (rpow_nonneg (by linarith) _) (by positivity)
    exact neg_le_neg (div_le_div_of_nonneg_left (by positivity) MN kMN)
  exact mono.trans (pw ▸ rd.trans EL)

/-! ## Non-vacuity -/

/-- A measurable map sends the standard normal law on the line to the uniform law on the unit interval. -/
lemma exists_gaussian_to_uniform : ∃ F : ℝ → I, Measurable F ∧ (gaussianReal 0 1).map F = volume := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  set c := cdf (gaussianReal 0 1) with hc
  have mono : Monotone c := monotone_cdf _
  have cont : Continuous c := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    have h1 : c.measure {x} = 0 := by rw [hc, measure_cdf]; exact measure_singleton x
    rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero, sub_nonpos] at h1
    have h2 : Function.leftLim c x = c x := le_antisymm (mono.leftLim_le le_rfl) h1
    rw [mono.continuousAt_iff_leftLim_eq_rightLim, h2, c.rightLim_eq]
  have mem : ∀ x, c x ∈ I := fun x => ⟨cdf_nonneg _ x, cdf_le_one _ x⟩
  set F : ℝ → I := fun x => ⟨c x, mem x⟩ with hF
  have Fm : Measurable F := cont.measurable.subtype_mk
  refine ⟨F, Fm, ?_⟩
  have : IsProbabilityMeasure ((gaussianReal 0 1).map F) := by infer_instance
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply Fm measurableSet_Iic, unitInterval.volume_Iic]
  have pre : F ⁻¹' Set.Iic t = c ⁻¹' Set.Iic (t : ℝ) := rfl
  rw [pre]
  have mIic : ∀ x, gaussianReal 0 1 (Set.Iic x) = ENNReal.ofReal (c x) := fun x => (ofReal_cdf _ x).symm
  have low : ∀ s : ℝ, 0 < s → s < 1 → ∃ x, c x = s := by
    intro s s0 s1
    obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot (gaussianReal 0 1)).eventually (gt_mem_nhds s0)).exists
    obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop (gaussianReal 0 1)).eventually (lt_mem_nhds s1)).exists
    exact mem_range_of_exists_le_of_exists_ge cont ⟨a, ha.le⟩ ⟨b, hb.le⟩
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun u hu => ?_
    by_cases hu1 : 1 ≤ u
    · exact prob_le_one.trans hu1
    have ut : u ≠ ∞ := ne_top_of_lt (not_le.1 hu1)
    have a1 : (t : ℝ) < u.toReal := by
      have := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top ut).2 hu
      rwa [ENNReal.toReal_ofReal t.2.1] at this
    have a2 : u.toReal < 1 := by
      simpa using (ENNReal.toReal_lt_toReal ut ENNReal.one_ne_top).2 (not_le.1 hu1)
    obtain ⟨x, hx⟩ := low u.toReal (t.2.1.trans_lt a1) a2
    have sub : c ⁻¹' Set.Iic (t : ℝ) ⊆ Set.Iic x := by
      intro y hy
      by_contra hn
      have := mono (not_le.1 hn).le
      exact absurd (this.trans hy) (not_le.2 (hx ▸ a1))
    refine (measure_mono sub).trans_eq ?_
    rw [mIic, hx, ENNReal.ofReal_toReal ut]
  · refine le_of_forall_lt_imp_le_of_dense fun u hu => ?_
    have ut : u ≠ ∞ := ne_top_of_lt hu
    rcases eq_or_ne u 0 with u0 | u0
    · rw [u0]; exact zero_le
    have a0 : 0 < u.toReal := ENNReal.toReal_pos u0 ut
    have a1 : u.toReal < t := by
      have := (ENNReal.toReal_lt_toReal ut ENNReal.ofReal_ne_top).2 hu
      rwa [ENNReal.toReal_ofReal t.2.1] at this
    obtain ⟨x, hx⟩ := low u.toReal a0 (a1.trans_le t.2.2)
    have sub : Set.Iic x ⊆ c ⁻¹' Set.Iic (t : ℝ) := fun y hy => (mono hy).trans (hx ▸ a1.le)
    refine le_trans ?_ (measure_mono sub)
    rw [mIic, hx, ENNReal.ofReal_toReal ut]

/-- For `N ≥ 1` and every `M` some measurable encoder has an exactly normal embedding. -/
lemma exists_exact_encoder {N : ℕ} (hN : 0 < N) (M : ℕ) :
    ∃ h : (Fin N → ℝ) → (Fin M → ℝ), Measurable h ∧ (gam (Fin N)).map h = gam (Fin M) := by
  obtain ⟨F, Fm, hF⟩ := exists_gaussian_to_uniform
  obtain ⟨f, fm, hf⟩ := Measure.exists_measurable_map_eq (gam (Fin M))
  let i : Fin N := ⟨0, hN⟩
  refine ⟨fun z => f (F (z i)), fm.comp (Fm.comp (measurable_pi_apply i)), ?_⟩
  have m := measurePreserving_eval (fun _ : Fin N => gaussianReal 0 1) i
  have e : (fun z : Fin N → ℝ => f (F (z i))) = f ∘ F ∘ Function.eval i := rfl
  rw [e, ← Measure.map_map fm (Fm.comp (measurable_pi_apply i)),
    ← Measure.map_map Fm (measurable_pi_apply i)]
  unfold gam at *
  rw [m.map_eq, hF, hf]

/-- Non-vacuity of Theorem 1: the identity encoder is exactly normal and the bound `N (1 - ρ²)` is positive. -/
lemma theorem1_nonvacuous {N : ℕ} (hN : 0 < N) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    (gam (Fin N)).map id = gam (Fin N) ∧ 0 < (N : ℝ) * (1 - ρ ^ 2) ^ ((N : ℝ) / N) := by
  have hs := one_sub_sq_pos h0 h1
  have : (0 : ℝ) < N := by exact_mod_cast hN
  exact ⟨Measure.map_id, mul_pos this (rpow_pos_of_pos hs _)⟩

/-- Without the normality of the embedding the bound of Theorem 1 fails: the zero encoder has loss 0. -/
lemma theorem1_needs_normal {N M : ℕ} (hM : 0 < M) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    alignLoss ρ (fun _ : Fin N → ℝ => (0 : Fin M → ℝ)) < M * (1 - ρ ^ 2) ^ ((N : ℝ) / M) := by
  have hs := one_sub_sq_pos h0 h1
  have : (0 : ℝ) < M := by exact_mod_cast hM
  have z : alignLoss ρ (fun _ : Fin N → ℝ => (0 : Fin M → ℝ)) = 0 := by simp [alignLoss, sqd]
  rw [z]; exact mul_pos this (rpow_pos_of_pos hs _)

/-- Non-vacuity of `mi_gauss`: the mutual information is positive for `N ≥ 1` and `0 < ρ < 1`. -/
lemma mi_gauss_pos {N : ℕ} (hN : 0 < N) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) : 0 < mi (pairLaw N ρ) := by
  have hs := one_sub_sq_pos h0.le h1
  have : (0 : ℝ) < N := by exact_mod_cast hN
  rw [mi_gauss N h0.le h1, ENNReal.ofReal_pos]
  refine mul_pos (by positivity) (log_pos ?_)
  rw [lt_div_iff₀ hs]; nlinarith

/-- Non-vacuity of Theorem 7 and of `no_exact_readout`: for `1 ≤ N < M` there are an exactly normal encoder, a
matrix `A` and a readout error `δ = N` satisfying all hypotheses, with a positive bound. -/
lemma theorem7_nonvacuous {N M : ℕ} (hN : 0 < N) (hNM : N < M) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    ∃ (h : (Fin N → ℝ) → (Fin M → ℝ)) (A : Matrix (Fin N) (Fin M) ℝ), Measurable h ∧
      (gam (Fin N)).map h = gam (Fin M) ∧ ∫ z, sqd (A *ᵥ h z) z ∂(gam (Fin N)) ≤ N ∧
      0 < ((M : ℝ) - N) * (1 + ρ ^ 2 * N / (N * (1 - ρ ^ 2))) ^ (-((N : ℝ) / ((M : ℝ) - N))) := by
  have hs := one_sub_sq_pos h0 h1
  obtain ⟨h, hh, hn⟩ := exists_exact_encoder hN M
  refine ⟨h, 0, hh, hn, ?_, ?_⟩
  · have e : (fun z => sqd ((0 : Matrix (Fin N) (Fin M) ℝ) *ᵥ h z) z) = fun z : Fin N → ℝ => sqd z 0 := by
      funext z
      simp [sqd]
    rw [e, integral_sqd_zero, Fintype.card_fin]
  · have : (N : ℝ) < M := by exact_mod_cast hNM
    have n0 : (0 : ℝ) < N := by exact_mod_cast hN
    refine mul_pos (by linarith) (rpow_pos_of_pos ?_ _)
    exact add_pos_of_pos_of_nonneg one_pos (div_nonneg (by positivity) (mul_pos n0 hs).le)

/-- Non-vacuity of Theorem 4: the identity embedding of the normal world satisfies the hypotheses. -/
lemma theorem4_nonvacuous (N : ℕ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    (pairLaw N ρ).snd = (pairLaw N ρ).fst ∧ Integrable (fun x => sqd (id x) 0) (pairLaw N ρ).fst ∧
      ∫ x, sqd (id x) 0 ∂(pairLaw N ρ).fst = N := by
  have hρ : ρ ^ 2 ≤ 1 := by nlinarith
  rw [pairLaw_fst, pairLaw_snd N hρ]
  refine ⟨rfl, integrable_sqd_zero _, ?_⟩
  simpa using integral_sqd_zero (Fin N)

end OverIdent
