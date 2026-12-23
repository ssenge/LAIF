import LVUnique.Homog

namespace LVUnique

open Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped NNReal RealInnerProductSpace

/-- Gordon's comparison inequality for finite centred Gaussian families (Y. Gordon, Israel J. Math. 50 (1985)): equal variances, smaller covariances within rows and larger covariances between different rows give a larger probability. -/
def GordonComparison : Prop :=
  ∀ (m n : ℕ) (μ ν : Measure (Fin m × Fin n → ℝ)), IsGaussian μ → IsGaussian ν →
    (∀ p, ∫ x, x p ∂μ = 0) → (∀ p, ∫ x, x p ∂ν = 0) →
    (∀ p, ∫ x, x p ^ 2 ∂μ = ∫ x, x p ^ 2 ∂ν) →
    (∀ i j k, ∫ x, x (i, j) * x (i, k) ∂ν ≤ ∫ x, x (i, j) * x (i, k) ∂μ) →
    (∀ i l j k, i ≠ l → ∫ x, x (i, j) * x (l, k) ∂μ ≤ ∫ x, x (i, j) * x (l, k) ∂ν) →
    ∀ c : Fin m → Fin n → ℝ, μ.real {x | ∀ i, ∃ j, c i j ≤ x (i, j)} ≤ ν.real {x | ∀ i, ∃ j, c i j ≤ x (i, j)}

/-- Norm of a square Gaussian matrix with entries `N(0, 1/S)` (Davidson and Szarek, 2001). -/
def NormBound : Prop :=
  ∀ (n S : ℕ), 0 < S → ∀ r : ℝ, 0 ≤ r →
    (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => gaussianReal 0 (1 / (S : NNReal))).real
      {G | 2 * √((n : ℝ) / S) + r < ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of G)‖} ≤ Real.exp (-(S : ℝ) * r ^ 2 / 2)

/-- Tails of the chi-square distribution (Laurent and Massart, 2000). -/
def ChiSquareTails : Prop :=
  ∀ (n : ℕ) (x : ℝ), 0 < n → 0 ≤ x →
    (Measure.pi fun _ : Fin n => gaussianReal 0 1).real {g | (n : ℝ) + 2 * √(n * x) + 2 * x ≤ ∑ i, g i ^ 2} ≤ Real.exp (-x) ∧
    (Measure.pi fun _ : Fin n => gaussianReal 0 1).real {g | ∑ i, g i ^ 2 ≤ (n : ℝ) - 2 * √(n * x)} ≤ Real.exp (-x)

noncomputable section

namespace DetProof

variable {n S r : ℕ}
abbrev E (ι : Type) := EuclideanSpace ℝ ι
abbrev V (n : ℕ) := E (Fin n)
abbrev M (n : ℕ) := Fin n → Fin n → ℝ
abbrev X (n : ℕ) := E (Fin n ⊕ Fin n)
abbrev Y (n : ℕ) := E ((Fin n × Fin n) ⊕ Fin 1)
abbrev law (n S : ℕ) : Measure (M n) :=
  Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 (1 / (S : NNReal))
abbrev op (A : Matrix (Fin n) (Fin n) ℝ) := toEuclideanCLM (𝕜 := ℝ) A
def Dm (j : Fin n) (m : ℝ) := diagonal (Function.update (1 : Fin n → ℝ) j m)
def scale (S : ℕ) := √(1 / (S : ℝ))
def rate (e : ℝ) (S : ℕ) := e ^ 2 / 16 * S
def cost (e : ℝ) (S : ℕ) := Real.exp (-rate e S)

variable {ι β : Type} [Fintype ι] [Fintype β]

lemma pre_le {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
    {μ : Measure Ω} {ν : Measure Z} [IsProbabilityMeasure ν] {f : Ω → Z}
    (hf : MeasurePreserving f μ ν) (s : Set Z) : μ.real (f ⁻¹' s) ≤ ν.real s := by
  apply ENNReal.toReal_mono (measure_ne_top ν s)
  rw [← hf.map_eq]
  exact Measure.le_map_apply hf.measurable.aemeasurable s

lemma select {Z : Type} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    {f : β → ι} (hf : Function.Injective f) :
    MeasurePreserving (fun x : ι → Z => fun i => x (f i))
      (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  refine ⟨by fun_prop, ?_⟩
  have h : iIndepFun (fun i (x : ι → Z) => x i) (Measure.pi fun _ => μ) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have he := (h.precomp hf).map_fun_eq_pi_map (fun i => (measurable_pi_apply (f i)).aemeasurable)
  refine he.trans ?_
  exact congrArg Measure.pi (funext fun i => (measurePreserving_eval (fun _ : ι => μ) (f i)).map_eq)

lemma raw : MeasurePreserving (fun z : E ι => ofLp z)
    (stdGaussian (E ι)) (Measure.pi fun _ => gaussianReal 0 1) := by
  refine ⟨by fun_prop, ?_⟩
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.map_id

def mat (S : ℕ) (z : Y n) : M n := fun i j => scale S * z (.inl (i,j))
def extra (S : ℕ) (z : Y n) : ℝ := scale S * z (.inr 0)

lemma matLaw (n S : ℕ) : MeasurePreserving (mat S) (stdGaussian (Y n)) (law n S) := by
  let μ := gaussianReal 0 (1 / (S : NNReal))
  have hs : MeasurePreserving (fun x : ℝ => scale S * x) (gaussianReal 0 1) μ := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    unfold μ
    congr 1
    rw [← NNReal.coe_inj]
    change scale S ^ 2 = _
    rw [show scale S ^ 2 = 1 / (S : ℝ) from Real.sq_sqrt (by positivity)]
    simp
  have hc : MeasurePreserving (fun f : Fin n × Fin n → ℝ => fun i j => f (i,j))
      (Measure.pi fun _ => μ) (law n S) := by
    refine ⟨by fun_prop, ?_⟩
    have hcurry := Measure.infinitePi_map_curry (fun (_ _ : Fin n) => μ)
    simp only [Measure.infinitePi_eq_pi, MeasurableEquiv.coe_curry] at hcurry
    exact hcurry
  exact hc.comp ((measurePreserving_pi (fun _ : Fin n × Fin n => gaussianReal 0 1)
    (fun _ => μ) (f := fun _ x => scale S * x) (fun _ => hs)).comp
      ((select (gaussianReal 0 1) (f := (Sum.inl : Fin n × Fin n → (Fin n × Fin n) ⊕ Fin 1)) Sum.inl_injective).comp raw))

def pair (x : E ι) (y : E β) : E (ι ⊕ β) := toLp 2 (Sum.elim (ofLp x) (ofLp y))
def left (z : E (ι ⊕ β)) : E ι := toLp 2 fun i => z (.inl i)
def right (z : E (ι ⊕ β)) : E β := toLp 2 fun i => z (.inr i)

lemma ip (x y : E ι) : ⟪x,y⟫ = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

lemma pair_ip (x : E ι) (y : E β) (z : E (ι ⊕ β)) :
    ⟪pair x y,z⟫ = ⟪x,left z⟫ + ⟪y,right z⟫ := by
  simp only [ip, Fintype.sum_sum_type] <;> rfl

lemma pair_pair (x x' : E ι) (y y' : E β) :
    ⟪pair x y,pair x' y'⟫ = ⟪x,x'⟫ + ⟪y,y'⟫ := pair_ip _ _ _

def mix (a b : ℝ) (z : X n) : V n := a • left z + b • right z

lemma mixLaw {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    MeasurePreserving (mix a b) (stdGaussian (X n)) (stdGaussian (V n)) := by
  have hm : Measurable (mix a b : X n → _) := by unfold mix left right; fun_prop
  refine ⟨hm, Measure.ext_of_charFun ?_⟩
  funext u
  let v := pair (a • u) (b • u)
  have hi (z : X n) : ⟪mix a b z,u⟫ = ⟪z,v⟫ := by
    rw [real_inner_comm u, real_inner_comm v]
    simp [v, mix, pair_ip, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  have hv : ‖v‖ = ‖u‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq u]
    unfold v
    rw [pair_pair]
    simp only [real_inner_smul_left, real_inner_smul_right]
    linear_combination ⟪u,u⟫ * hab
  calc
    _ = charFun (stdGaussian (X n)) v := by
      rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop), charFun_apply]
      simp_rw [hi]
    _ = _ := by rw [charFun_stdGaussian, charFun_stdGaussian, hv]

def fieldMap {P : Type} [Fintype P] (f : P → E ι) : E ι →L[ℝ] (P → ℝ) :=
  ContinuousLinearMap.pi fun p => innerSL ℝ (f p)

abbrev fieldLaw {P : Type} [Fintype P] (f : P → E ι) :=
  (stdGaussian (E ι)).map (fieldMap f)

lemma fieldMean {P : Type} [Fintype P] (f : P → E ι) (p : P) :
    ∫ x, x p ∂(fieldLaw f) = 0 := by
  have hp : Measurable (fun x : P → ℝ => x p) := measurable_pi_apply p
  rw [fieldLaw, integral_map (by fun_prop) hp.aestronglyMeasurable]
  exact integral_strongDual_stdGaussian (innerSL ℝ (f p))

lemma fieldCov {P : Type} [Fintype P] (f : P → E ι) (p q : P) :
    ∫ x, x p * x q ∂(fieldLaw f) = ⟪f p,f q⟫ := by
  rw [fieldLaw, integral_map (by fun_prop) (by fun_prop)]
  have he := covarianceBilin_apply (μ := stdGaussian (E ι)) IsGaussian.memLp_two_id (f p) (f q)
  rw [covarianceBilin_stdGaussian, innerSL_apply_apply] at he
  simp only [id_eq, integral_id_stdGaussian, sub_zero] at he
  exact he.symm

def tensor (w v : V n) : E (Fin n × Fin n) := toLp 2 fun p => -(w p.1 * v p.2)
def ones : V 1 := toLp 2 fun _ => 1
def fx (a : ℝ) (V' W : Fin r → V n) (p : Fin r × Fin r) :=
  a • pair (W p.2) (V' p.1)
def fy (a : ℝ) (V' W : Fin r → V n) (p : Fin r × Fin r) :=
  a • pair (tensor (W p.2) (V' p.1)) ones

lemma tensor_ip (w v w' v' : V n) :
    ⟪tensor w v,tensor w' v'⟫ = ⟪w,w'⟫ * ⟪v,v'⟫ := by
  rw [ip, ip w w', ip v v', Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp [tensor]
  <;> ring

lemma diff (a : ℝ) (U : Fin r → V n) (p q : Fin r × Fin r) :
    ⟪fy a U U p,fy a U U q⟫ - ⟪fx a U U p,fx a U U q⟫ =
      a ^ 2 * (1 - ⟪U p.1,U q.1⟫) * (1 - ⟪U p.2,U q.2⟫) := by
  have ho : ⟪ones,ones⟫ = 1 := by
    rw [ip, Fin.sum_univ_one]
    exact one_mul (1 : ℝ)
  simp only [fy, fx, real_inner_smul_left, real_inner_smul_right, pair_pair, tensor_ip, ho]
  ring

lemma compare (hG : GordonComparison) (a : ℝ) (U : Fin r → V n) (hu : ∀ i, ‖U i‖ = 1)
    (c : Fin r → Fin r → ℝ) :
    (fieldLaw (fx a U U)).real {x | ∀ i, ∃ j, c i j ≤ x (i,j)} ≤
    (fieldLaw (fy a U U)).real {x | ∀ i, ∃ j, c i j ≤ x (i,j)} := by
  have same (i j k : Fin r) :
      ⟪fy a U U (i,j),fy a U U (i,k)⟫ = ⟪fx a U U (i,j),fx a U U (i,k)⟫ :=
    sub_eq_zero.mp (by rw [diff]; simp [real_inner_self_eq_norm_sq, hu])
  refine hG r r (fieldLaw (fx a U U)) (fieldLaw (fy a U U)) (by infer_instance)
    (by infer_instance) (fieldMean (fx a U U)) (fieldMean (fy a U U)) ?_ ?_ ?_ c
  · rintro ⟨i,j⟩
    simp only [sq, fieldCov, same]
  · intro i j k
    rw [fieldCov, fieldCov, same]
  · intro i l j k _
    rw [fieldCov, fieldCov, ← sub_nonneg, diff]
    have h (i j : Fin r) : 0 ≤ 1 - ⟪U i,U j⟫ :=
      sub_nonneg.mpr (by simpa [hu] using real_inner_le_norm (U i) (U j))
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (h _ _)) (h _ _)

def Likely {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (b : ℝ) (P : Ω → Prop) :=
  μ.real {x | ¬ P x} ≤ b

section
variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Z} [IsProbabilityMeasure ν]
  {b d : ℝ} {P Q : Ω → Prop}

lemma Likely.and (h : Likely μ b P) (k : Likely μ d Q) :
    Likely μ (b + d) (fun x => P x ∧ Q x) := by
  apply le_trans _ (add_le_add (show μ.real {x | ¬ P x} ≤ b from h)
    (show μ.real {x | ¬ Q x} ≤ d from k))
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_ (measure_ne_top μ _)
  intro x
  simp only [mem_setOf_eq, mem_union]
  tauto

lemma Likely.imp (h : Likely μ b P) (f : ∀ x, P x → Q x) : Likely μ b Q := by
  refine le_trans ?_ (show μ.real {x | ¬ P x} ≤ b from h)
  refine measureReal_mono ?_ (measure_ne_top μ _)
  intro x hx hp
  exact hx (f x hp)

lemma Likely.pull {R : Z → Prop} (h : Likely ν b R) {f : Ω → Z}
    (hf : MeasurePreserving f μ ν) : Likely μ b (fun x => R (f x)) :=
  (pre_le hf {x | ¬ R x}).trans h

lemma Likely.weaken (h : Likely μ b P) (hb : b ≤ d) : Likely μ d P :=
  le_trans (show μ.real {x | ¬ P x} ≤ b from h) hb

lemma Likely.allFin {P : Fin r → Ω → Prop} (h : ∀ i, Likely μ b (P i)) :
    Likely μ (r * b) (fun x => ∀ i, P i x) := by
  let s := fun i => {x | ¬ P i x}
  have hh : ∑ i, μ.real (s i) ≤ ∑ _ : Fin r, b := Finset.sum_le_sum fun i _ => h i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  apply le_trans _ ((measureReal_iUnion_fintype_le s).trans hh)
  refine measureReal_mono ?_ (measure_ne_top μ _)
  intro x hx
  exact mem_iUnion.mpr (not_forall.mp hx)

lemma likely_good {s : Set Ω} (hs : MeasurableSet s) :
    Likely μ b (fun x => x ∈ s) ↔ 1 - b ≤ μ.real s := by
  change μ.real sᶜ ≤ b ↔ _
  rw [measureReal_compl hs, probReal_univ]
  constructor <;> intro h <;> linarith

end

variable {e t u k m m₀ τ : ℝ}

lemma scale_sq (S : ℕ) : scale S ^ 2 = 1 / (S : ℝ) := Real.sq_sqrt (by positivity)

lemma chi (hC : ChiSquareTails) (hS : 0 < S) (hn : n ≤ S) (hn' : 0 < n)
    (he : 0 ≤ e) (he' : e ≤ 1) :
    Likely (stdGaussian (V n)) (2 * cost e S)
      (fun z => |‖scale S • z‖ ^ 2 - (n : ℝ) / S| ≤ e) := by
  let x := rate e S
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hnS : (n : ℝ) ≤ S := by exact_mod_cast hn
  have hx : 0 ≤ x := by unfold x rate; positivity
  have hr : √((n : ℝ) * x) ≤ e * S / 4 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    unfold x rate
    nlinarith only [mul_nonneg (sub_nonneg.mpr hnS) (mul_nonneg (sq_nonneg e) hs.le)]
  have hd : 2 * √((n : ℝ) * x) + 2 * x ≤ e * S := by
    have hh : 2 * x ≤ e * S / 8 := by
      unfold x rate
      nlinarith only [mul_nonneg (mul_nonneg he (sub_nonneg.mpr he')) hs.le]
    linarith [mul_nonneg he hs.le]
  obtain ⟨ha,hb⟩ := hC n x hn' hx
  rw [two_mul]
  apply le_trans _ (add_le_add ((pre_le raw _).trans ha) ((pre_le raw _).trans hb))
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_ (measure_ne_top (stdGaussian (V n)) _)
  intro z hz
  change ¬ |‖scale S • z‖ ^ 2 - (n : ℝ) / S| ≤ e at hz
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, scale_sq, EuclideanSpace.real_norm_sq_eq,
    one_div, inv_mul_eq_div, ← sub_div, abs_div, abs_of_pos hs, div_le_iff₀ hs, abs_le] at hz
  change (n : ℝ) + 2 * √((n : ℝ) * x) + 2 * x ≤ ∑ i, z i ^ 2 ∨
    ∑ i, z i ^ 2 ≤ (n : ℝ) - 2 * √((n : ℝ) * x)
  by_contra! h
  exact hz ⟨by linarith, by linarith⟩

lemma singleTail (hC : ChiSquareTails) (hS : 0 < S) (hx : 1 / 2 ≤ rate e S)
    (he : 0 ≤ e) (i : ι) :
    Likely (stdGaussian (E ι)) (cost e S) (fun z => |scale S * z i| ≤ e) := by
  let x := rate e S
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hx' : 1 / 2 ≤ x := hx
  have hr : √x ≤ 2 * x := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> nlinarith
  have hb := (hC 1 x (by decide) (by linarith)).1
  let f : Fin 1 → ι := fun _ => i
  have hf : Function.Injective f := fun _ _ _ => Subsingleton.elim _ _
  apply le_trans _ ((pre_le ((select (gaussianReal 0 1) hf).comp raw) _).trans hb)
  refine measureReal_mono ?_ (measure_ne_top (stdGaussian (E ι)) _)
  intro z hz
  have hh := lt_of_not_ge (show ¬ |scale S * z i| ≤ e from hz)
  have hh' := (sq_lt_sq₀ he (abs_nonneg _)).mpr hh
  rw [sq_abs, mul_pow, scale_sq, one_div, inv_mul_eq_div, lt_div_iff₀ hs] at hh'
  change (↑(1 : ℕ) : ℝ) + 2 * √(↑(1 : ℕ) * x) + 2 * x ≤ ∑ j : Fin 1, (z (f j)) ^ 2
  simp only [Nat.cast_one, one_mul, Fin.sum_univ_one, f]
  have hxe : e ^ 2 * S = 16 * x := by unfold x rate; ring
  linarith

def gv (t : ℝ) (S : ℕ) (z : X n) := (t * scale S) • left z
def hv (t : ℝ) (S : ℕ) (z : X n) := (t * scale S) • right z

lemma mixedTail (hC : ChiSquareTails) (hS : 0 < S) (hn : n ≤ S) (hn' : 0 < n)
    (he : 0 ≤ e) (he' : e ≤ 1) (ht : t ^ 2 ≤ 2)
    (hu : u ^ 2 = t ^ 2 * ((n : ℝ) / S)) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    Likely (stdGaussian (X n)) (2 * cost e S) (fun z =>
      |‖a • gv t S z + b • hv t S z‖ ^ 2 - u ^ 2| ≤ 2 * e) := by
  apply ((chi hC hS hn hn' he he').pull (mixLaw hab)).imp
  intro z hz
  have eq : a • gv t S z + b • hv t S z = t • scale S • mix a b z := by
    unfold gv hv mix
    simp only [smul_add, smul_smul, mul_assoc, mul_comm, mul_left_comm]
  rw [eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu, ← mul_sub, abs_mul, abs_sq]
  exact mul_le_mul ht hz (abs_nonneg _) (by norm_num)

structure Good (j : Fin n) (g h : V n) (u e : ℝ) : Prop where
  gnorm : |‖g‖ ^ 2 - u ^ 2| ≤ 2 * e
  hnorm : |‖h‖ ^ 2 - u ^ 2| ≤ 2 * e
  cross : |⟪g,h⟫| ≤ 2 * e
  gj : |g j| ≤ 2 * e
  hj : |h j| ≤ 2 * e

lemma crossBound {g h : V n} {a : ℝ} (ha : a ^ 2 = 1 / 2)
    (h₁ : |‖a • g + a • h‖ ^ 2 - u ^ 2| ≤ 2 * e)
    (h₂ : |‖a • g + (-a) • h‖ ^ 2 - u ^ 2| ≤ 2 * e) : |⟪g,h⟫| ≤ 2 * e := by
  rw [← smul_add, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ha, norm_add_sq_real, abs_le] at h₁
  rw [neg_smul, ← sub_eq_add_neg, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    ha, norm_sub_sq_real, abs_le] at h₂
  rw [abs_le]
  constructor <;> linarith

lemma goodTail (hC : ChiSquareTails) (hS : 0 < S) (hn : n ≤ S) (j : Fin n)
    (he : 0 ≤ e) (he' : e ≤ 1) (hx : 1 / 2 ≤ rate e S)
    (ht : t ^ 2 ≤ 2) (hu : u ^ 2 = t ^ 2 * ((n : ℝ) / S)) :
    Likely (stdGaussian (X n)) (10 * cost e S)
      (fun z => Good j (gv t S z) (hv t S z) u e) := by
  let a := √(1 / 2 : ℝ)
  have ha : a ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have h {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :=
    mixedTail hC hS hn (lt_of_le_of_lt (Nat.zero_le j.val) j.isLt) he he' ht hu hab
  have h₁ := h (a := 1) (b := 0) (by norm_num)
  have h₂ := h (a := 0) (b := 1) (by norm_num)
  have h₃ := h (a := a) (b := a) (by linarith)
  have h₄ := h (a := a) (b := -a) (by nlinarith)
  have hj := singleTail hC hS hx he (Sum.inl j : Fin n ⊕ Fin n)
  have hl := singleTail hC hS hx he (Sum.inr j : Fin n ⊕ Fin n)
  have hall := ((h₁.and h₂).and (h₃.and h₄)).and (hj.and hl)
  apply (hall.weaken (d := 10 * cost e S) (by linarith)).imp
  rintro z ⟨⟨⟨hg,hh⟩,hp,hm⟩,hj',hl'⟩
  have aux (x : ℝ) (hhx : |scale S * x| ≤ e) : |t * scale S * x| ≤ 2 * e := by
    rw [mul_assoc, abs_mul]
    exact mul_le_mul (by rw [abs_le]; constructor <;> nlinarith) hhx (abs_nonneg _) (by norm_num)
  exact ⟨by simpa using hg, by simpa using hh, crossBound ha hp hm,
    aux _ hj', aux _ hl'⟩

structure Params (k e m τ : ℝ) : Prop where
  kp : 0 < k
  ks : k ≤ 1 / 4
  ep : 0 ≤ e
  es : e ≤ k / 676
  eq : e = k ^ 2 / 676
  mp : 0 < m
  ms : m ≤ 1
  tp : 0 ≤ τ
  ts : τ < 1
  gap : 4 * k ≤ m ^ 2 * (1 - τ) ^ 2

lemma parameters (hm₀ : 0 < m₀) (hm : m₀ ≤ m) (hm1 : m ≤ 1)
    (ht : 0 ≤ τ) (ht1 : τ < 1) (hk : k = m₀ ^ 2 * (1 - τ) ^ 2 / 4) :
    Params k (k ^ 2 / 676) m τ := by
  have hp : 0 < k := by rw [hk]; have := sub_pos.mpr ht1; positivity
  have h1 : k ≤ 1 / 4 := by
    have hh : m₀ ^ 2 * (1 - τ) ^ 2 ≤ 1 ^ 2 * (1 : ℝ) ^ 2 := by
      have := sub_nonneg.mpr ht1.le
      gcongr <;> linarith
    linarith
  refine ⟨hp,h1,by positivity,by nlinarith,rfl,hm₀.trans_le hm,hm1,ht,ht1,?_⟩
  rw [hk, mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
  gcongr

lemma gram (j : Fin n) {g h : V n} (hg : Good j g h u e) (he : 0 ≤ e) (p : V n) :
    ⟪p,g⟫ ^ 2 + ⟪p,h⟫ ^ 2 ≤ ‖p‖ ^ 2 * (u ^ 2 + 4 * e) := by
  let A := ⟪p,g⟫
  let B := ⟪p,h⟫
  let z := A • g + B • h
  have hx : 2 * A * B * ⟪g,h⟫ ≤ (A ^ 2 + B ^ 2) * (2 * e) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul (by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (A+B),sq_nonneg (A-B)])
      hg.cross (abs_nonneg _) (by positivity)
  have hz : ‖z‖ ^ 2 ≤ (A ^ 2 + B ^ 2) * (u ^ 2 + 4 * e) := by
    unfold z
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    nlinarith only [hx, mul_le_mul_of_nonneg_left (abs_le.mp hg.gnorm).2 (sq_nonneg A),
      mul_le_mul_of_nonneg_left (abs_le.mp hg.hnorm).2 (sq_nonneg B)]
  have hi : ⟪p,z⟫ = A ^ 2 + B ^ 2 := by
    simp [z, inner_add_right, real_inner_smul_right, A, B, sq]
  have hc := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg p) (norm_nonneg z))).mpr
    (abs_real_inner_le_norm p z)
  rw [sq_abs, hi, mul_pow] at hc
  change A ^ 2 + B ^ 2 ≤ _
  by_cases hh : 0 < A ^ 2 + B ^ 2
  · apply le_of_mul_le_mul_left _ hh
    nlinarith only [hc, mul_le_mul_of_nonneg_left hz (sq_nonneg ‖p‖)]
  · exact (le_of_not_gt hh).trans (by positivity)

lemma scalarGap (hp : Params k e m τ) (hu : 0 ≤ u) (hut : u ≤ τ)
    {w A B R : ℝ} (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hab : A ^ 2 + B ^ 2 ≤ w ^ 2 * (u ^ 2 + 4 * e))
    (hr : w ^ 2 + m ^ 2 * (1 - w ^ 2) + 2 * A + u ^ 2 - 6 * e ≤ R ^ 2) :
    B ^ 2 + 3 * k ≤ R ^ 2 := by
  have hk := hp.kp
  have he := hp.ep
  have hu1 := hut.trans hp.ts.le
  have hw2 : 0 ≤ 1 - w ^ 2 := by nlinarith
  have hab' : A ^ 2 + B ^ 2 ≤ (w*u) ^ 2 + 4 * e := by
    nlinarith only [hab, mul_nonneg hw2 he]
  have ha : -w*u - k/13 ≤ A := by
    by_contra! h
    have hneg : 0 ≤ -A := by linarith [mul_nonneg hw hu]
    have h' : (w*u + k/13) ^ 2 < (-A) ^ 2 :=
      (sq_lt_sq₀ (by positivity) hneg).mpr (by linarith)
    nlinarith only [hab', h', hp.eq, sq_nonneg B, mul_nonneg (mul_nonneg hw hu) hk.le]
  have hwu : 0 ≤ 1 - w*u := by nlinarith
  have hs : (1 - w*u) ^ 2 - 2*k/13 ≤ (1+A) ^ 2 := by
    nlinarith only [sq_nonneg (A+w*u),
      mul_nonneg hwu (show 0 ≤ A+w*u+k/13 by linarith), mul_nonneg (mul_nonneg hw hu) hk.le]
  have hgap : 4*k ≤ (w-u)^2 + m^2 * (1-w^2) := by
    have hm : 0 ≤ 1 - m ^ 2 := by nlinarith only [hp.mp, hp.ms]
    have ht : (1-τ)^2 ≤ (1-u)^2 := by
      exact pow_le_pow_left₀ (sub_nonneg.mpr hp.ts.le) (sub_le_sub_left hut 1) 2
    have h' : (1-u)^2 ≤ (w-u)^2 + (1-w^2) := by nlinarith
    exact hp.gap.trans ((mul_le_mul_of_nonneg_left (ht.trans h') (sq_nonneg m)).trans
      (by nlinarith only [mul_nonneg hm (sq_nonneg (w-u))]))
  nlinarith only [hgap, hr, hab', hs, hp.es, hk]

def cut (j : Fin n) (v : V n) := v - EuclideanSpace.single j (v j)

lemma cut_eq (j : Fin n) (v : V n) :
    op (Dm j m) v = cut j v + EuclideanSpace.single j (m * v j) := by
  ext i
  change (diagonal (Function.update (1 : Fin n → ℝ) j m) *ᵥ ofLp v) i = _
  rw [mulVec_diagonal]
  by_cases h : i = j
  · subst i; simp [cut]
  · simp [cut, h, PiLp.single_apply]

lemma cut_sq (j : Fin n) (v : V n) :
    ‖cut j v‖ ^ 2 = ‖v‖ ^ 2 - (v j) ^ 2 := by
  rw [cut, norm_sub_sq_real, EuclideanSpace.inner_single_right]
  simp [Real.norm_eq_abs]
  <;> ring

lemma diag_sq (j : Fin n) (v : V n) :
    ‖op (Dm j m) v‖ ^ 2 = ‖cut j v‖ ^ 2 + m ^ 2 * (v j) ^ 2 := by
  rw [cut_eq, norm_add_sq_real, EuclideanSpace.inner_single_right]
  simp [cut, Real.norm_eq_abs, mul_pow]

lemma contraction (j : Fin n) (hm : 0 < m) (hm1 : m ≤ 1) (v : V n) :
    ‖op (Dm j m) v‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [diag_sq, cut_sq]
  nlinarith only [mul_nonneg (show 0 ≤ 1 - m^2 by nlinarith) (sq_nonneg (v j))]

lemma smallTerm {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 2*e) : |x*y| ≤ 2*e := by
  rw [abs_mul]
  simpa using mul_le_mul hx hy (abs_nonneg _) zero_le_one

lemma qBound (hp : Params k e m τ) (hu : 0 ≤ u) (hut : u ≤ τ)
    (j : Fin n) {g h : V n} (hg : Good j g h u e) (v : V n) (hv' : ‖v‖ = 1) :
    ‖op (Dm j m) v + g‖ ≤ 3 ∧ k/3 ≤ ‖op (Dm j m) v + g‖ + ⟪v,h⟫ := by
  let p := cut j v
  let R := ‖op (Dm j m) v + g‖
  have hvi : ‖p‖ ^ 2 = 1 - (v j)^2 := by unfold p; rw [cut_sq, hv', one_pow]
  have hw : ‖p‖ ≤ 1 := (sq_le_sq₀ (norm_nonneg p) zero_le_one).mp
    (by linarith [sq_nonneg (v j)])
  have hj : |v j| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs]
    linarith [sq_nonneg ‖p‖]
  have hjm : |m * v j| ≤ 1 := by
    rw [abs_mul, abs_of_pos hp.mp]
    simpa using mul_le_mul hp.ms hj (abs_nonneg _) zero_le_one
  have hr : ‖p‖ ^ 2 + m ^ 2 * (1 - ‖p‖ ^ 2) + 2 * ⟪p,g⟫ + u ^ 2 - 6 * e ≤ R ^ 2 := by
    unfold R
    rw [norm_add_sq_real, diag_sq, cut_eq, inner_add_left, EuclideanSpace.inner_single_left,
      conj_trivial]
    change ‖p‖ ^ 2 + _ + _ + _ - _ ≤ ‖p‖ ^ 2 + _ + 2 * (⟪p,g⟫ + _) + _
    rw [show 1 - ‖p‖ ^ 2 = (v j) ^ 2 by linarith]
    linarith [(abs_le.mp hg.gnorm).1, (abs_le.mp (smallTerm hjm hg.gj)).1]
  have hgap := scalarGap hp hu hut (norm_nonneg p) hw (gram j hg hp.ep p) hr
  have hgn : ‖g‖ ≤ 2 := by
    have hu1 := hut.trans hp.ts.le
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).mp
    linarith [(abs_le.mp hg.gnorm).2, hp.es, hp.ks, pow_le_pow_left₀ hu hu1 2]
  have hr3 : R ≤ 3 := (norm_add_le _ _).trans
    (by linarith [contraction j hp.mp hp.ms v])
  refine ⟨hr3, ?_⟩
  have hk := hp.kp
  have hdiff : k/3 + 2*e ≤ R + ⟪p,h⟫ := by
    by_contra! hlt
    have hr0 : 0 ≤ R := norm_nonneg _
    have hab : |⟪p,h⟫| ≤ R := by
      apply (sq_le_sq₀ (abs_nonneg _) hr0).mp
      rw [sq_abs]
      linarith
    have h1 : R - ⟪p,h⟫ ≤ 6 := by linarith [(abs_le.mp hab).1]
    have h2 : 0 ≤ R - ⟪p,h⟫ := sub_nonneg.mpr (abs_le.mp hab).2
    nlinarith only [mul_le_mul_of_nonneg_left hlt.le h2, hgap,
      mul_nonneg (show 0 ≤ 6 - (R - ⟪p,h⟫) by linarith)
        (show 0 ≤ k/3+2*e by have := hp.ep; positivity), hp.es, hk]
  have hh : ⟪p,h⟫ = ⟪v,h⟫ - v j * h j := by
    simp [p, cut, inner_sub_left, EuclideanSpace.inner_single_left]
  change k/3 ≤ R + _
  linarith [(abs_le.mp (smallTerm hj hg.hj)).1]

structure Net (k : ℝ) (U : Fin r → V n) : Prop where
  unit : ∀ i, ‖U i‖ = 1
  near : ∀ v : V n, ‖v‖ = 1 → ∃ i, ‖v - U i‖ ≤ k/100

lemma netExists (n : ℕ) (hk : 0 < k) : ∃ r, ∃ U : Fin r → V n, Net k U := by
  obtain ⟨s,hs,hf,hc⟩ := finite_cover_balls_of_compact (isCompact_sphere (0 : V n) 1)
    (show 0 < k/100 by positivity)
  letI := hf.fintype
  let f := (Fintype.equivFin s).symm
  refine ⟨_, fun i => (f i).val, fun i => ?_, fun v hv => ?_⟩
  · simpa [Metric.mem_sphere] using hs (f i).property
  · obtain ⟨w, hw⟩ := mem_iUnion.mp (hc (show v ∈ Metric.sphere (0 : V n) 1 by
      simpa [Metric.mem_sphere] using hv))
    obtain ⟨hw',hb⟩ := mem_iUnion.mp hw
    refine ⟨f.symm ⟨w,hw'⟩, ?_⟩
    rw [f.apply_symm_apply]
    exact (show ‖v-w‖ < k/100 by simpa [Metric.mem_ball, dist_eq_norm] using hb).le

variable {U : Fin r → V n}

lemma Net.support (hn : Net k U) (hk : 0 < k) (v x : V n) (hv : ‖v‖ = 1) (hx : ‖x‖ ≤ 3) :
    ∃ i, ‖x‖ - 3*k/100 ≤ ⟪U i,x⟫ := by
  by_cases hz : x = 0
  · obtain ⟨i,_⟩ := hn.near v hv
    exact ⟨i, by simp [hz] <;> linarith⟩
  obtain ⟨i,hi⟩ := hn.near _ (NormedSpace.norm_normalize hz)
  have he : ⟪NormedSpace.normalize x,x⟫ = ‖x‖ := by
    rw [NormedSpace.normalize, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.mpr hz]
  have hh := (real_inner_le_norm _ x).trans (mul_le_mul hi hx (norm_nonneg x) (by positivity))
  rw [inner_sub_left, he] at hh
  exact ⟨i,by linarith⟩

lemma xEval (U : Fin r → V n) (i l : Fin r) (z : X n) :
    fieldMap (fx (t * scale S) U U) z (i,l) =
      ⟪U l,gv t S z⟫ + ⟪U i,hv t S z⟫ := by
  change ⟪fx (t * scale S) U U (i,l),z⟫ = _
  rw [fx, real_inner_smul_left, pair_ip, gv, hv, real_inner_smul_right, real_inner_smul_right,
    mul_add]

lemma tensorEval (w v : V n) (z : Y n) :
    ⟪w,op (Matrix.of (mat S z)) v⟫ = -(scale S * ⟪tensor w v,left z⟫) := by
  rw [op, inner_toEuclideanCLM, ip, Fintype.sum_prod_type, dotProduct, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mulVec, dotProduct, of_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro l _
  change w i * (scale S * z (.inl (i,l)) * v l) = -(scale S * (-(w i * v l) * z (.inl (i,l))))
  ring

lemma yEval (U : Fin r → V n) (i l : Fin r) (z : Y n) :
    fieldMap (fy (t * scale S) U U) z (i,l) =
      -t * ⟪U l,op (Matrix.of (mat S z)) (U i)⟫ + t * extra S z := by
  change ⟪fy (t * scale S) U U (i,l),z⟫ = _
  have ho : ⟪ones,right z⟫ = z (.inr 0) := by simp [ip, ones, right]
  rw [fy, real_inner_smul_left, pair_ip, ho, tensorEval, extra]
  ring

lemma finiteMeas (c : Fin r → Fin r → ℝ) :
    MeasurableSet {x : Fin r × Fin r → ℝ | ∀ i, ∃ j, c i j ≤ x (i,j)} := by
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun j => measurableSet_le measurable_const (measurable_pi_apply _)

lemma finiteCompare (hG : GordonComparison) (a : ℝ) (hn : Net k U)
    (c : Fin r → Fin r → ℝ) {b : ℝ}
    (h : Likely (stdGaussian (X n)) b (fun z => ∀ i, ∃ j, c i j ≤ fieldMap (fx a U U) z (i,j))) :
    Likely (stdGaussian (Y n)) b (fun z => ∀ i, ∃ j, c i j ≤ fieldMap (fy a U U) z (i,j)) := by
  have hx : MeasurePreserving (fieldMap (fx a U U)) (stdGaussian (X n)) (fieldLaw (fx a U U)) :=
    ⟨by fun_prop,rfl⟩
  have hy : MeasurePreserving (fieldMap (fy a U U)) (stdGaussian (Y n)) (fieldLaw (fy a U U)) :=
    ⟨by fun_prop,rfl⟩
  apply Likely.pull _ hy (R := fun x => ∀ i, ∃ j, c i j ≤ x (i,j))
  apply (likely_good (finiteMeas c)).mpr
  apply le_trans _ (compare hG a U hn.unit c)
  rw [← hx.measureReal_preimage (finiteMeas c).nullMeasurableSet]
  exact (likely_good ((finiteMeas c).preimage hx.measurable)).mp h

def acts (j : Fin n) (m t : ℝ) (G : M n) (v : V n) :=
  op (Dm j m) v - t • op (Matrix.of G) v

private lemma continuous_op_apply (v : V n) :
    Continuous (fun G : M n => op (Matrix.of G) v) := by
  have hm : Continuous (fun G : M n => Matrix.of G) :=
    (continuous_id' : Continuous (fun G : M n => G)).matrixOf
  have hv : Continuous (fun _ : M n => v) := continuous_const
  have hc := (Matrix.continuous_uncurry_toEuclideanCLM (𝕜 := ℝ) (n := Fin n)).comp'
    (hm.prodMk hv)
  exact hc

lemma acts_meas (j : Fin n) (m t k : ℝ) (U : Fin r → V n) :
    MeasurableSet {G : M n | ∀ i, k/5 ≤ ‖acts j m t G (U i)‖} := by
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => measurableSet_le measurable_const ?_
  have hd : Continuous (fun _ : M n => op (Dm j m) (U i)) := continuous_const
  have ht : Continuous (fun _ : M n => t) := continuous_const
  exact (hd.sub (ht.smul (continuous_op_apply (U i)))).norm.measurable

lemma fixed (hG : GordonComparison) (hC : ChiSquareTails) (hS : 0 < S) (hn : n ≤ S)
    (hp : Params k e m τ) (hn' : Net k U) (j : Fin n)
    (hx : 1 / 2 ≤ rate e S) (ht : t ^ 2 ≤ 2) (hu : 0 ≤ u) (hut : u ≤ τ)
    (hu' : u ^ 2 = t ^ 2 * ((n : ℝ) / S)) :
    Likely (law n S) (11 * cost e S) (fun G => ∀ i, k/5 ≤ ‖acts j m t G (U i)‖) := by
  let c := fun i l => k/4 - ⟪U l,op (Dm j m) (U i)⟫
  have hh := goodTail hC hS hn j hp.ep (by linarith [hp.ks,hp.es]) hx ht hu'
  have hy : Likely (stdGaussian (Y n)) (10 * cost e S)
      (fun z => ∀ i, ∃ l, c i l ≤ fieldMap (fy (t * scale S) U U) z (i,l)) := by
    apply finiteCompare hG _ hn' c
    apply hh.imp
    intro z hz i
    obtain ⟨h₁,h₂⟩ := qBound hp hu hut j hz (U i) (hn'.unit i)
    obtain ⟨l,hl⟩ := hn'.support hp.kp (U i) _ (hn'.unit i) h₁
    refine ⟨l,?_⟩
    rw [xEval]
    rw [inner_add_right] at hl
    unfold c
    linarith [hp.kp]
  have ha := singleTail hC hS hx hp.ep (Sum.inr 0 : (Fin n × Fin n) ⊕ Fin 1)
  have hz : Likely (stdGaussian (Y n)) (11 * cost e S)
      (fun z => ∀ i, k/5 ≤ ‖acts j m t (mat S z) (U i)‖) := by
    apply ((hy.and ha).weaken (d := 11 * cost e S) (by linarith)).imp
    rintro z ⟨hz,he⟩ i
    obtain ⟨l,hl⟩ := hz i
    rw [yEval] at hl
    unfold c at hl
    have hte : t * extra S z ≤ 2*e := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul (by rw [abs_le]; constructor <;> nlinarith) he (abs_nonneg _) (by norm_num)
    have hle := real_inner_le_norm (U l) (acts j m t (mat S z) (U i))
    rw [hn'.unit, one_mul] at hle
    apply le_trans _ hle
    rw [acts, inner_sub_right, real_inner_smul_right]
    linarith [hp.es,hp.kp]
  apply (likely_good (acts_meas j m t k U)).mpr
  rw [← (matLaw n S).measureReal_preimage (acts_meas j m t k U).nullMeasurableSet]
  exact (likely_good ((acts_meas j m t k U).preimage (matLaw n S).measurable)).mp hz

variable {T₀ : ℝ}

lemma timeGrid (hk : 0 < k) (hk' : k ≤ 1/4) (ht : 0 ≤ T₀) (ht' : T₀ ≤ √2) :
    ∃ q : ℕ, ∃ f : Fin q → ℝ, (q : ℝ) * k ≤ 151 ∧ (∀ i, f i ∈ Icc 0 T₀) ∧
      ∀ t ∈ Icc 0 T₀, ∃ i, |t - f i| ≤ k/100 := by
  let d := k/100
  have hd : 0 < d := by unfold d; positivity
  let q := ⌊T₀ / d⌋₊ + 1
  refine ⟨q,fun i => (i.val : ℝ) * d,?_,?_,?_⟩
  · have hh := (le_div_iff₀ hd).mp (Nat.floor_le (show 0 ≤ T₀/d by positivity))
    have ht2 : T₀ ≤ 3/2 := ht'.trans (Real.sqrt_le_iff.mpr (by norm_num))
    unfold q
    push_cast
    unfold d at hh ⊢
    linarith
  · intro i
    refine ⟨by positivity, (le_div_iff₀ hd).mp ?_⟩
    exact (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)).trans (Nat.floor_le (by positivity))
  · rintro t ⟨ha,hb⟩
    refine ⟨⟨⌊t/d⌋₊,Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right hb hd.le))⟩,?_⟩
    change |t - (⌊t/d⌋₊ : ℝ) * d| ≤ d
    rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hd).mp (Nat.floor_le (by positivity))))]
    linarith [(div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (t/d))]

lemma kernelVec (j : Fin n) (G : M n)
    (h : (Dm j m - t • Matrix.of G).det = 0) :
    ∃ v : V n, ‖v‖ = 1 ∧ op (Dm j m) v = t • op (Matrix.of G) v := by
  obtain ⟨x,hx,hx'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  let v : V n := toLp 2 x
  have hv : v ≠ 0 := fun hh => hx (congrArg ofLp hh)
  have he : op (Dm j m) v = t • op (Matrix.of G) v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero] at hx'
    exact congrArg (toLp 2) hx'
  refine ⟨NormedSpace.normalize v, NormedSpace.norm_normalize hv, ?_⟩
  rw [NormedSpace.normalize, map_smul, map_smul, he, smul_comm]

lemma noRoot (hp : Params k e m τ) (hn' : Net k U) (j : Fin n) (G : M n)
    (hg : ‖op (Matrix.of G)‖ ≤ 3) {s : ℝ} (hs : s ∈ Icc 0 T₀) (ht : T₀ ≤ √2)
    (hclose : |t - s| ≤ k/100) (hb : ∀ i, k/5 ≤ ‖acts j m s G (U i)‖) :
    (Dm j m - t • Matrix.of G).det ≠ 0 := by
  intro h
  obtain ⟨v,hv',he⟩ := kernelVec j G h
  obtain ⟨i,hi⟩ := hn'.near v hv'
  let A := op (Dm j m)
  let B := op (Matrix.of G)
  have hk := hp.kp
  have hs2 : |s| ≤ 2 := by
    rw [abs_of_nonneg hs.1]
    exact hs.2.trans (ht.trans (Real.sqrt_le_iff.mpr (by norm_num)))
  have hbv (w : V n) : ‖B w‖ ≤ 3 * ‖w‖ :=
    (B.le_opNorm w).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  have h₁ : ‖(t-s) • B v‖ ≤ k/100 * 3 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hclose (by simpa [hv'] using hbv v) (norm_nonneg _) (by positivity)
  have h₂ : ‖s • B (v-U i)‖ ≤ 2 * (3 * (k/100)) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hs2 ((hbv _).trans (by gcongr)) (norm_nonneg _) (by norm_num)
  have h₃ : ‖A (v-U i)‖ ≤ k/100 := (contraction j hp.mp hp.ms _).trans hi
  have hid : acts j m s G (U i) = (t-s) • B v + s • B (v-U i) - A (v-U i) := by
    change A (U i) - s • B (U i) = _
    change A v = t • B v at he
    rw [map_sub, map_sub, he, sub_smul, smul_sub]
    abel
  have hh := hb i
  rw [hid] at hh
  have hz := hh.trans (norm_sub_le _ _)
  linarith [norm_add_le ((t-s) • B v) (s • B (v-U i))]

def bad (j : Fin n) (m T₀ : ℝ) : Set (M n) :=
  {G | ∃ t ∈ Icc (0 : ℝ) T₀, (Dm j m - t • Matrix.of G).det ≤ 0}

lemma avoid (hp : Params k e m τ) (hn' : Net k U) (j : Fin n) (G : M n)
    (hg : ‖op (Matrix.of G)‖ ≤ 3) (ht : T₀ ≤ √2)
    {q : ℕ} {f : Fin q → ℝ} (hf : ∀ i, f i ∈ Icc 0 T₀)
    (hc : ∀ t ∈ Icc 0 T₀, ∃ i, |t - f i| ≤ k/100)
    (hb : ∀ a i, k/5 ≤ ‖acts j m (f a) G (U i)‖) : G ∉ bad j m T₀ := by
  rintro ⟨s,hs,hs'⟩
  have h0 : 0 ≤ (Dm j m - (0 : ℝ) • Matrix.of G).det := by
    rw [zero_smul, sub_zero, Dm, det_diagonal]
    apply Finset.prod_nonneg
    intro i _
    by_cases h : i = j
    · simpa [h] using hp.mp.le
    · simp [h]
  have hcont : Continuous (fun t : ℝ => (Dm j m - t • Matrix.of G).det) :=
    (continuous_const.sub (continuous_id.smul continuous_const)).matrix_det
  obtain ⟨t,htt,he⟩ := intermediate_value_Icc' hs.1 hcont.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨hs',h0⟩)
  obtain ⟨a,ha⟩ := hc t ⟨htt.1,htt.2.trans hs.2⟩
  exact noRoot hp hn' j G hg (hf a) ht ha (hb a) he

lemma normTail (hN : NormBound) (hS : 0 < S) (hn : n ≤ S) (he : 0 ≤ e) (he' : e ≤ 1) :
    Likely (law n S) (cost e S) (fun G => ‖op (Matrix.of G)‖ ≤ 3) := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hnS : (n : ℝ) ≤ S := by exact_mod_cast hn
  have hr : √((n : ℝ) / S) ≤ 1 := Real.sqrt_le_iff.mpr
    ⟨zero_le_one,(div_le_iff₀ hs).mpr (by simpa using hnS)⟩
  refine le_trans ?_ ((hN n S hS 1 zero_le_one).trans ?_)
  · refine measureReal_mono ?_ (measure_ne_top (law n S) _)
    intro G h
    change ¬ ‖op (Matrix.of G)‖ ≤ 3 at h
    exact lt_of_le_of_lt (show 2 * √((n : ℝ) / S) + 1 ≤ 3 by linarith) (lt_of_not_ge h)
  · unfold cost
    apply Real.exp_le_exp.mpr
    unfold rate
    nlinarith only [mul_nonneg (show 0 ≤ 8 - e^2 by nlinarith) hs.le]

lemma atTime (hG : GordonComparison) (hC : ChiSquareTails) (hS : 0 < S) (hn : n ≤ S)
    (hp : Params k e m τ) (hn' : Net k U) (j : Fin n) (hx : 1/2 ≤ rate e S)
    (ht : t ∈ Icc 0 T₀) (ht' : T₀ ≤ √2) (hTn : T₀^2 * n ≤ τ^2 * S) :
    Likely (law n S) (11 * cost e S) (fun G => ∀ i, k/5 ≤ ‖acts j m t G (U i)‖) := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have ht2 : t^2 ≤ 2 := by
    exact (pow_le_pow_left₀ ht.1 (ht.2.trans ht') 2).trans_eq (Real.sq_sqrt (by norm_num))
  have hu : t^2 * ((n : ℝ) / S) ≤ τ^2 := by
    rw [← mul_div_assoc, div_le_iff₀ hs]
    exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 2) (by positivity)) hTn
  exact fixed hG hC hS hn hp hn' j hx ht2 (Real.sqrt_nonneg _)
    (Real.sqrt_le_iff.mpr ⟨hp.tp,hu⟩) (Real.sq_sqrt (by positivity))

lemma main (hG : GordonComparison) (hN : NormBound) (hC : ChiSquareTails)
    (hS : 0 < S) (hn : n ≤ S) (hp : Params k e m τ) (j : Fin n)
    (ht : 0 ≤ T₀) (ht' : T₀ ≤ √2) (hTn : T₀^2 * n ≤ τ^2 * S) :
    (law n S).real (bad j m T₀) ≤ 2053 / k * cost e S := by
  have hk := hp.kp
  have hk' := hp.ks
  have hc : 0 < cost e S := Real.exp_pos _
  by_cases hx : 1/2 ≤ rate e S
  · obtain ⟨r,U,hU⟩ := netExists n hk
    obtain ⟨q,f,hq,hf,hclose⟩ := timeGrid hk hk' ht ht'
    have h₁ := normTail hN hS hn hp.ep (by linarith [hp.es])
    have h₂ := Likely.allFin (P := fun a G => ∀ i, k/5 ≤ ‖acts j m (f a) G (U i)‖)
      (fun a => atTime hG hC hS hn hp hU j hx (hf a) ht' hTn)
    have h₃ := (h₁.and h₂).imp (Q := fun G => G ∉ bad j m T₀)
      (fun G h => avoid hp hU j G h.1 ht' hf hclose h.2)
    unfold Likely at h₃
    simp only [not_not, setOf_mem_eq] at h₃
    apply h₃.trans
    have hb : 1 + (q : ℝ) * 11 ≤ 2053 / k := (le_div_iff₀ hk).mpr (by linarith)
    linarith only [mul_le_mul_of_nonneg_right hb hc.le]
  · have hh : 1/2 ≤ cost e S := by
      unfold cost
      linarith [Real.add_one_le_exp (-rate e S)]
    have hb : 2 ≤ 2053 / k := (le_div_iff₀ hk).mpr (by linarith)
    exact measureReal_le_one.trans ((show (1 : ℝ) ≤ 2 * (1/2) by norm_num).trans
      (mul_le_mul hb hh (by norm_num) (by positivity)))

end DetProof

open DetProof

theorem det_prob (hG : GordonComparison) (hN : NormBound) (hC : ChiSquareTails) {n S : ℕ} (hS : 0 < S) (hn : n ≤ S)
    {m0 m T0 τ0 : ℝ} (hm0 : 0 < m0) (hm : m0 ≤ m) (hm1 : m ≤ 1) (hT : 0 ≤ T0) (hT2 : T0 ≤ √2)
    (hτ : 0 ≤ τ0) (hτ1 : τ0 < 1) (hTn : T0 ^ 2 * n ≤ τ0 ^ 2 * S) (j : Fin n) :
    (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => gaussianReal 0 (1 / (S : NNReal))).real
      {G | ∃ t ∈ Set.Icc (0 : ℝ) T0,
        (Matrix.diagonal (Function.update (1 : Fin n → ℝ) j m) - t • Matrix.of G).det ≤ 0} ≤
      2053 / (m0 ^ 2 * (1 - τ0) ^ 2 / 4) * Real.exp (-(((m0 ^ 2 * (1 - τ0) ^ 2 / 4) ^ 2 / 676) ^ 2 / 16) * S) := by
  rw [neg_mul]
  exact DetProof.main hG hN hC hS hn (parameters hm0 hm hm1 hτ hτ1 rfl) j hT hT2 hTn

theorem det_prob_nonvacuous :
    ∃ G G' : Fin 1 → Fin 1 → ℝ, G ∈ bad 0 1 1 ∧ G' ∉ bad 0 1 1 := by
  refine ⟨fun _ _ => 1, fun _ _ => 0, ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩, ?_⟩
  · simp [Dm, Matrix.det_fin_one]
  · rintro ⟨t, _, ht⟩
    norm_num [Dm, Matrix.det_fin_one] at ht

namespace DetProof

variable {S n : ℕ}

lemma blockLaw {f : Fin n → Fin S} (hf : Function.Injective f) :
    MeasurePreserving (fun G : M S => fun i j => G (f i) (f j)) (gaussMat S) (law n S) := by
  let μ := gaussianReal 0 (1 / (S : NNReal))
  let ν := Measure.pi fun _ : Fin S => μ
  exact (measurePreserving_pi (fun _ : Fin n => ν) (fun _ => Measure.pi fun _ : Fin n => μ)
    (f := fun _ x j => x (f j)) (fun _ => select μ hf)).comp (select ν hf)

lemma blockBound (hG : GordonComparison) (hN : NormBound) (hC : ChiSquareTails)
    (hS : 0 < S) {K τ : ℝ} (hK : 0 < K) (hK2 : K < √2) (ht : 0 ≤ τ) (ht' : τ < 1)
    (A : Finset (Fin S)) (hA : A.Nonempty) (ha : K^2 * A.card ≤ τ^2 * S) :
    (gaussMat S).real {G | ∃ t ∈ Icc (0 : ℝ) K,
        ((1 : Matrix A A ℝ) - t • (Matrix.of G).submatrix Subtype.val Subtype.val).det = 0} ≤
      2053 / ((1 - τ)^2 / 4) * Real.exp (-((((1 - τ)^2 / 4)^2 / 676)^2 / 16) * S) := by
  let e : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let f := fun i => (e i).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  let j : Fin A.card := ⟨0, Finset.card_pos.mpr hA⟩
  have hcard : A.card ≤ S := by simpa using Finset.card_le_univ A
  have hh : (law A.card S).real (bad j 1 K) ≤
      2053 / ((1 - τ)^2 / 4) * Real.exp (-((((1 - τ)^2 / 4)^2 / 676)^2 / 16) * S) := by
    simpa only [law, bad, Dm, one_pow, one_mul] using det_prob hG hN hC hS hcard
      (m0 := 1) (m := 1) zero_lt_one le_rfl le_rfl hK.le hK2.le ht ht' ha j
  letI : IsProbabilityMeasure (gaussMat S) := by unfold gaussMat; infer_instance
  apply le_trans _ ((pre_le (blockLaw hf) _).trans hh)
  refine measureReal_mono ?_ (measure_ne_top (gaussMat S) _)
  rintro G ⟨t,ht,he⟩
  have hd : Dm j 1 = 1 := by
    have hu : Function.update (1 : Fin A.card → ℝ) j 1 = 1 := by
      funext i
      by_cases h : i = j <;> simp [h]
    rw [Dm,hu,diagonal_one']
  refine ⟨t,ht,?_⟩
  rw [← Matrix.det_submatrix_equiv_self e] at he
  change ((1 : Matrix A A ℝ).submatrix e e - t •
    Matrix.of (fun i l => G (f i) (f l))).det = 0 at he
  rw [Matrix.submatrix_one_equiv] at he
  change (Dm j 1 - t • Matrix.of (fun i l => G (f i) (f l))).det ≤ 0
  rw [hd]
  exact he.le

lemma choice {K : ℝ} (hK : 0 < K) (hK2 : K < √2) :
    ∃ a τ : ℝ, 1/2 < a ∧ 0 ≤ τ ∧ τ < 1 ∧ K^2 * a = τ^2 := by
  let a := 1/2 + (1/(2*K^2) - 1/4)
  have hk : K^2 < 2 :=
    ((sq_lt_sq₀ hK.le (Real.sqrt_nonneg _)).mpr hK2).trans_eq (Real.sq_sqrt (by norm_num))
  have he : K^2 * a = (2+K^2)/4 := by unfold a; field_simp; ring
  refine ⟨a,√((2+K^2)/4), ?_,Real.sqrt_nonneg _, ?_, ?_⟩
  · apply lt_of_mul_lt_mul_left _ (sq_nonneg K)
    linarith
  · exact (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
  · rw [Real.sq_sqrt (by positivity),he]

lemma combine {A a b : ℝ} (hA : 0 < A) (S : ℕ) :
    2 * S * (A * Real.exp (-a * S) + Real.exp (-b * S)) ≤
      (2 * (A + 1)) * S * Real.exp (-min a b * S) := by
  have h₁ : Real.exp (-a * S) ≤ Real.exp (-min a b * S) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (by positivity))
  have h₂ : Real.exp (-b * S) ≤ Real.exp (-min a b * S) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₁ hA.le) h₂)
    (show (0 : ℝ) ≤ 2 * S by positivity))
  exact le_of_eq (by ring)

end DetProof

theorem homog_small (hG : GordonComparison) (hN : NormBound) (hC : ChiSquareTails) {K : ℝ} (hK : 0 < K) (hK2 : K < √2) :
    ∃ C > 0, ∃ c > 0, ∀ S : ℕ, 0 < S →
      (gaussMat S).real {G | Homog K (Matrix.of G)} ≤ C * S * Real.exp (-c * S) := by
  obtain ⟨a,τ,ha,ht,ht',he⟩ := DetProof.choice hK hK2
  let k := (1-τ)^2 / 4
  let A := 2053 / k
  let b := (k^2 / 676)^2 / 16
  let d := 2 * (a - 1/2)^2
  have hk : 0 < k := by unfold k; have := sub_pos.mpr ht'; positivity
  have hA : 0 < A := by unfold A; positivity
  have hb : 0 < b := by unfold b; positivity
  have hd : 0 < d := by unfold d; have := sub_pos.mpr ha; positivity
  refine ⟨2 * (A+1),by positivity,min b d,lt_min hb hd,?_⟩
  intro S hS
  have hp := homog_prob (p := A * Real.exp (-b*S)) hS hK ha.le (by positivity)
    (fun B hB hs => blockBound hG hN hC hS hK hK2 ht ht' B hB (by
      rw [← he,mul_assoc]
      exact mul_le_mul_of_nonneg_left hs (sq_nonneg K)))
  apply hp.trans
  simpa only [d, neg_mul] using DetProof.combine (a := b) (b := d) hA S

theorem homog_small_nonvacuous :
    ∃ K : ℝ, 0 < K ∧ K < √2 ∧ ∃ G G' : Fin 1 → Fin 1 → ℝ,
      Homog K (Matrix.of G) ∧ ¬ Homog K (Matrix.of G') := by
  obtain ⟨G,hG,G',hG'⟩ := homog_nonvacuous
  exact ⟨1, zero_lt_one, Real.one_lt_sqrt_two, G, G', hG, hG'⟩

end

end LVUnique
