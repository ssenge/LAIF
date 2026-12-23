import LVUnique.DetLemma
import LVUnique.Tails
import LVUnique.GordonShift

namespace LVUnique

open Matrix MeasureTheory ProbabilityTheory Set
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace DetProof

variable {n S r : ℕ} {k e t m τ u T₀ : ℝ} {U : Fin r → V n}
variable {ι : Type} [Fintype ι]

/-- The negative of the finite minimum of row maxima. -/
def score (c : Fin r → Fin r → ℝ) (x : Fin r → Fin r → E ι) (z : E ι) : ℝ :=
  ⨆ i, (-1 : ℝ) * ⨆ l, (c i l + ⟪x i l,z⟫)

section
variable [Nonempty (Fin r)] (c : Fin r → Fin r → ℝ) (x : Fin r → Fin r → E ι)

lemma score_le (z : E ι) (b : ℝ) :
    score c x z ≤ -b ↔ ∀ i, ∃ l, b ≤ c i l + ⟪x i l,z⟫ := by
  unfold score
  rw [ciSup_le_iff (Finite.bddAbove_range _)]
  simp only [neg_one_mul, neg_le_neg_iff]
  constructor
  · intro h i
    obtain ⟨l,hl⟩ := exists_eq_ciSup_of_finite (f := fun l => c i l + ⟪x i l,z⟫)
    exact ⟨l, (h i).trans_eq hl.symm⟩
  · intro h i
    obtain ⟨l,hl⟩ := h i
    exact le_ciSup_of_le (Finite.bddAbove_range _) l hl

lemma score_lipschitz {L : NNReal} (hx : ∀ i l, ‖x i l‖ ≤ (L : ℝ)) :
    LipschitzWith L (score c x) := by
  refine LipschitzWith.of_le_add_mul L fun z w => ?_
  let row := fun (g : E ι) i => ⨆ l, (c i l + ⟪x i l,g⟫)
  change (⨆ i, (-1 : ℝ) * row z i) ≤ (⨆ i, (-1 : ℝ) * row w i) + (L : ℝ) * dist z w
  refine ciSup_le fun i => ?_
  have hi := le_ciSup (Finite.bddAbove_range (fun j => (-1 : ℝ) * row w j)) i
  have hr : row w i ≤ row z i + (L : ℝ) * dist z w := by
    refine ciSup_le fun l => ?_
    have hl : c i l + ⟪x i l,z⟫ ≤ row z i :=
      le_ciSup (Finite.bddAbove_range (fun j => c i j + ⟪x i j,z⟫)) l
    have hd := (real_inner_le_norm (x i l) (w-z)).trans
      (mul_le_mul_of_nonneg_right (hx i l) (norm_nonneg _))
    rw [inner_sub_right, ← dist_eq_norm, dist_comm w z] at hd
    linarith only [hl, hd]
  linarith only [hi, hr]

end

def lipScale (S : ℕ) : NNReal := ⟨2 * scale S, by unfold scale; positivity⟩

lemma tailCost (hS : 0 < S) (e : ℝ) :
    Real.exp (-e ^ 2 / (2 * ((lipScale S ^ 2 : NNReal) : ℝ))) ≤ cost e S := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  unfold cost rate
  apply Real.exp_le_exp.mpr
  rw [NNReal.coe_pow, show (lipScale S : ℝ) = 2 * scale S from rfl, mul_pow, scale_sq]
  have heq : -e ^ 2 / (2 * (2 ^ 2 * (1 / (S : ℝ)))) = -(e ^ 2 / 8 * S) := by
    field_simp
    <;> ring
  rw [heq]
  linarith [mul_nonneg (sq_nonneg e) hs.le]

/-- A high probability upper bound on the score bounds its mean by lower tail concentration. -/
lemma score_mean {f : E ι → ℝ} {b : ℝ} (hS : 0 < S) (he : 0 ≤ e)
    (hf : LipschitzWith (lipScale S) f) (hsmall : 11 * cost e S < 1)
    (h : Likely (stdGaussian (E ι)) (10 * cost e S) (fun z => f z ≤ b)) :
    (∫ z, f z ∂stdGaussian (E ι)) ≤ b + e := by
  let a := ∫ z, f z ∂stdGaussian (E ι)
  have hl : Likely (stdGaussian (E ι)) (cost e S) (fun z => a - e < f z) := by
    refine le_trans ?_ (((hasSubgaussianMGF_stdGaussian hf).neg.measure_ge_le he).trans
      (tailCost hS e))
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro z hz
    change ¬ a - e < f z at hz
    change e ≤ -(f z - a)
    linarith
  by_contra! hbad
  change b + e < a at hbad
  have hfalse := (h.and hl).imp (Q := fun _ => False) (fun z hz => by
    linarith [hz.1,hz.2])
  have h1 : 1 ≤ 10 * cost e S + cost e S := by
    simpa only [Likely, not_false_eq_true, Set.ofPred_true, probReal_univ] using hfalse
  linarith

lemma score_tail {f : E ι → ℝ} (hS : 0 < S) (he : 0 ≤ e)
    (hf : LipschitzWith (lipScale S) f) :
    Likely (stdGaussian (E ι)) (cost e S)
      (fun z => f z ≤ (∫ w, f w ∂stdGaussian (E ι)) + e) := by
  refine le_trans ?_ (((hasSubgaussianMGF_stdGaussian hf).measure_ge_le he).trans (tailCost hS e))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro z hz
  change ¬ f z ≤ (∫ w, f w ∂stdGaussian (E ι)) + e at hz
  change e ≤ f z - (∫ w, f w ∂stdGaussian (E ι))
  linarith

/-- The last coordinate of the matrix Gaussian has zero coefficient. -/
def matrixCoeff (a : ℝ) (U : Fin r → V n) (i l : Fin r) : Y n :=
  a • pair (tensor (U l) (U i)) (0 : V 1)

def vectorCoeff (a : ℝ) (U : Fin r → V n) (i l : Fin r) : X n :=
  fx a U U (i,l)

lemma coeff_sq (hU : Net k U) (a : ℝ) (i l : Fin r) :
    ‖matrixCoeff a U i l‖ ^ 2 = a ^ 2 ∧ ‖vectorCoeff a U i l‖ ^ 2 = 2 * a ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [matrixCoeff, vectorCoeff, fx, real_inner_smul_left, real_inner_smul_right,
    pair_pair, tensor_ip, inner_zero_right]
  simp only [real_inner_self_eq_norm_sq, hU.unit]
  constructor <;> ring

lemma coeff_gap (hU : Net k U) (a : ℝ) (i l i' l' : Fin r) :
    ‖vectorCoeff a U i l - vectorCoeff a U i' l'‖ ^ 2 -
      ‖matrixCoeff a U i l - matrixCoeff a U i' l'‖ ^ 2 =
        2 * a ^ 2 * (1 - ⟪U l,U l'⟫) * (1 - ⟪U i,U i'⟫) := by
  rw [norm_sub_sq_real, norm_sub_sq_real, (coeff_sq hU a i l).1, (coeff_sq hU a i' l').1,
    (coeff_sq hU a i l).2, (coeff_sq hU a i' l').2]
  simp only [matrixCoeff, vectorCoeff, fx, real_inner_smul_left, real_inner_smul_right,
    pair_pair, tensor_ip, inner_zero_right]
  ring

lemma score_compare [Nonempty (Fin r)] (hU : Net k U) (a : ℝ) (c : Fin r → Fin r → ℝ) :
    (∫ z, score c (matrixCoeff a U) z ∂stdGaussian (Y n)) ≤
      ∫ z, score c (vectorCoeff a U) z ∂stdGaussian (X n) := by
  refine gordon_shift_finite (ε := -1) (by simp) c (matrixCoeff a U) (vectorCoeff a U) ?_ ?_
  · intro i l l'
    have h := coeff_gap hU a i l i l'
    rw [real_inner_self_eq_norm_sq, hU.unit, one_pow, sub_self, mul_zero] at h
    simp only [neg_one_mul, neg_le_neg_iff]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (le_of_eq (sub_eq_zero.mp h))
  · intro i l i' l' _
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← sub_nonneg, coeff_gap hU]
    have h (p q : Fin r) : 0 ≤ 1 - ⟪U p,U q⟫ :=
      sub_nonneg.mpr (by simpa [hU.unit] using real_inner_le_norm (U p) (U q))
    exact mul_nonneg (mul_nonneg (by positivity) (h _ _)) (h _ _)

lemma coeff_bound (hU : Net k U) (ht : t ^ 2 ≤ 2) (S : ℕ) (i l : Fin r) :
    ‖matrixCoeff (t * scale S) U i l‖ ≤ (lipScale S : ℝ) ∧
    ‖vectorCoeff (t * scale S) U i l‖ ≤ (lipScale S : ℝ) := by
  have hh := mul_le_mul_of_nonneg_right ht (sq_nonneg (scale S))
  have hs : (0 : ℝ) ≤ lipScale S := (lipScale S).property
  have he : (lipScale S : ℝ) ^ 2 = 4 * scale S ^ 2 := by
    change (2 * scale S) ^ 2 = _
    ring
  obtain ⟨hx,hy⟩ := coeff_sq hU (t * scale S) i l
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) hs).mp
    rw [hx, he, mul_pow]
    linarith [sq_nonneg (scale S)]
  · apply (sq_le_sq₀ (norm_nonneg _) hs).mp
    rw [hy, he, mul_pow]
    linarith

lemma score_transfer [Nonempty (Fin r)] (hS : 0 < S) (hp : Params k e m τ)
    (hU : Net k U) (ht : t ^ 2 ≤ 2) (c : Fin r → Fin r → ℝ)
    (h : Likely (stdGaussian (X n)) (10 * cost e S)
      (fun z => score c (vectorCoeff (t * scale S) U) z ≤ -(k/4))) :
    Likely (stdGaussian (Y n)) (11 * cost e S)
      (fun z => score c (matrixCoeff (t * scale S) U) z ≤ -(k/5)) := by
  by_cases hsmall : 11 * cost e S < 1
  · have hl := score_lipschitz c (vectorCoeff (t * scale S) U)
      (L := lipScale S) (fun i l => (coeff_bound hU ht S i l).2)
    have hr := score_lipschitz c (matrixCoeff (t * scale S) U)
      (L := lipScale S) (fun i l => (coeff_bound hU ht S i l).1)
    have hm := (score_compare hU (t * scale S) c).trans (score_mean hS hp.ep hl hsmall h)
    have hc : 0 < cost e S := Real.exp_pos _
    apply ((score_tail hS hp.ep hr).weaken (d := 11 * cost e S) (by linarith)).imp
    intro z hz
    exact hz.trans (by linarith only [hm, hp.es, hp.kp])
  · exact measureReal_le_one.trans (le_of_not_gt hsmall)

def diagonalShift (j : Fin n) (m : ℝ) (U : Fin r → V n) (i l : Fin r) :=
  ⟪U l,op (Dm j m) (U i)⟫

lemma vector_good [Nonempty (Fin r)] (hp : Params k e m τ) (hU : Net k U) (j : Fin n)
    (hu : 0 ≤ u) (hut : u ≤ τ) (z : X n) (hz : Good j (gv t S z) (hv t S z) u e) :
    score (diagonalShift j m U) (vectorCoeff (t * scale S) U) z ≤ -(k/4) := by
  apply (score_le (diagonalShift j m U) (vectorCoeff (t * scale S) U) z (k/4)).mpr
  intro i
  obtain ⟨h₁,h₂⟩ := qBound hp hu hut j hz (U i) (hU.unit i)
  obtain ⟨l,hl⟩ := hU.support hp.kp (U i) _ (hU.unit i) h₁
  refine ⟨l,?_⟩
  change k/4 ≤ ⟪U l,op (Dm j m) (U i)⟫ + fieldMap (fx (t * scale S) U U) z (i,l)
  rw [xEval]
  rw [inner_add_right] at hl
  linarith only [hl,h₂,hp.kp]

lemma matrix_good [Nonempty (Fin r)] (hU : Net k U) (j : Fin n) (z : Y n)
    (hz : score (diagonalShift j m U) (matrixCoeff (t * scale S) U) z ≤ -(k/5)) :
    ∀ i, k/5 ≤ ‖acts j m t (mat S z) (U i)‖ := by
  intro i
  obtain ⟨l,hl⟩ := (score_le (diagonalShift j m U) (matrixCoeff (t * scale S) U) z (k/5)).mp hz i
  have hle := real_inner_le_norm (U l) (acts j m t (mat S z) (U i))
  rw [hU.unit, one_mul] at hle
  apply le_trans _ hle
  rw [acts, inner_sub_right, real_inner_smul_right, tensorEval, mul_neg, sub_neg_eq_add,
    ← mul_assoc]
  rw [diagonalShift, matrixCoeff, real_inner_smul_left, pair_ip, inner_zero_left, add_zero] at hl
  exact hl

lemma fixedFull (hS : 0 < S) (hn : n ≤ S)
    (hp : Params k e m τ) (hU : Net k U) (j : Fin n)
    (hx : 1 / 2 ≤ rate e S) (ht : t ^ 2 ≤ 2) (hu : 0 ≤ u) (hut : u ≤ τ)
    (hu' : u ^ 2 = t ^ 2 * ((n : ℝ) / S)) :
    Likely (law n S) (11 * cost e S) (fun G => ∀ i, k/5 ≤ ‖acts j m t G (U i)‖) := by
  haveI : Nonempty (Fin r) := by
    obtain ⟨i,_⟩ := hU.near (EuclideanSpace.single j 1) (by simp)
    exact ⟨i⟩
  have hh := goodTail chi_square_tails hS hn j hp.ep (by linarith [hp.ks,hp.es]) hx ht hu'
  have hy := score_transfer hS hp hU ht (diagonalShift j m U)
    (hh.imp (fun z hz => vector_good hp hU j hu hut z hz))
  have hz : Likely (stdGaussian (Y n)) (11 * cost e S)
      (fun z => ∀ i, k/5 ≤ ‖acts j m t (mat S z) (U i)‖) :=
    hy.imp (fun z hz => matrix_good hU j z hz)
  apply (likely_good (acts_meas j m t k U)).mpr
  rw [← (matLaw n S).measureReal_preimage (acts_meas j m t k U).nullMeasurableSet]
  exact (likely_good ((acts_meas j m t k U).preimage (matLaw n S).measurable)).mp hz

lemma atTimeFull (hS : 0 < S) (hn : n ≤ S)
    (hp : Params k e m τ) (hn' : Net k U) (j : Fin n) (hx : 1/2 ≤ rate e S)
    (ht : t ∈ Icc 0 T₀) (ht' : T₀ ≤ √2) (hTn : T₀^2 * n ≤ τ^2 * S) :
    Likely (law n S) (11 * cost e S) (fun G => ∀ i, k/5 ≤ ‖acts j m t G (U i)‖) := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have ht2 : t^2 ≤ 2 := by
    exact (pow_le_pow_left₀ ht.1 (ht.2.trans ht') 2).trans_eq (Real.sq_sqrt (by norm_num))
  have hu : t^2 * ((n : ℝ) / S) ≤ τ^2 := by
    rw [← mul_div_assoc, div_le_iff₀ hs]
    exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 2) (by positivity)) hTn
  exact fixedFull hS hn hp hn' j hx ht2 (Real.sqrt_nonneg _)
    (Real.sqrt_le_iff.mpr ⟨hp.tp,hu⟩) (Real.sq_sqrt (by positivity))

lemma mainFull
    (hS : 0 < S) (hn : n ≤ S) (hp : Params k e m τ) (j : Fin n)
    (ht : 0 ≤ T₀) (ht' : T₀ ≤ √2) (hTn : T₀^2 * n ≤ τ^2 * S) :
    (law n S).real (bad j m T₀) ≤ 2053 / k * cost e S := by
  have hk := hp.kp
  have hk' := hp.ks
  have hc : 0 < cost e S := Real.exp_pos _
  by_cases hx : 1/2 ≤ rate e S
  · obtain ⟨r,U,hU⟩ := netExists n hk
    obtain ⟨q,f,hq,hf,hclose⟩ := timeGrid hk hk' ht ht'
    have h₁ := normTail norm_bound hS hn hp.ep (by linarith [hp.es])
    have h₂ := Likely.allFin (P := fun a G => ∀ i, k/5 ≤ ‖acts j m (f a) G (U i)‖)
      (fun a => atTimeFull hS hn hp hU j hx (hf a) ht' hTn)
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

theorem det_prob_full {m0 τ0 : ℝ} (hm0 : 0 < m0) (hm01 : m0 ≤ 1) (hτ : 0 ≤ τ0) (hτ1 : τ0 < 1) :
    ∃ C > 0, ∃ c > 0, ∀ (n S : ℕ), 0 < S → n ≤ S → ∀ m T0 : ℝ, m0 ≤ m → m ≤ 1 → 0 ≤ T0 → T0 ≤ √2 → T0 ^ 2 * n ≤ τ0 ^ 2 * S → ∀ j : Fin n,
    (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => gaussianReal 0 (1 / (S : NNReal))).real
      {G | ∃ t ∈ Set.Icc (0 : ℝ) T0, (Matrix.diagonal (Function.update (1 : Fin n → ℝ) j m) - t • Matrix.of G).det ≤ 0} ≤ C * Real.exp (-c * S) := by
  let k := m0 ^ 2 * (1 - τ0) ^ 2 / 4
  have hk : 0 < k := (parameters hm0 le_rfl hm01 hτ hτ1 (k := k) rfl).kp
  refine ⟨2053 / k, by positivity, (k ^ 2 / 676) ^ 2 / 16, by positivity, ?_⟩
  intro n S hS hn m T0 hm hm1 hT hT2 hTn j
  rw [neg_mul]
  exact mainFull hS hn (parameters hm0 hm hm1 hτ hτ1 (k := k) rfl) j hT hT2 hTn

theorem det_prob_full_nonvacuous :
    ∃ G G' : Fin 1 → Fin 1 → ℝ, G ∈ bad 0 1 1 ∧ G' ∉ bad 0 1 1 :=
  det_prob_nonvacuous

namespace DetProof

variable {S : ℕ}

lemma blockBoundFull {K p : ℝ} (A : Finset (Fin S)) (hA : A.Nonempty)
    (h : ∀ j : Fin A.card, (law A.card S).real (bad j 1 K) ≤ p) :
    (gaussMat S).real {G | ∃ t ∈ Icc (0 : ℝ) K,
        ((1 : Matrix A A ℝ) - t • (Matrix.of G).submatrix Subtype.val Subtype.val).det = 0} ≤ p := by
  let e : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let f := fun i => (e i).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  let j : Fin A.card := ⟨0, Finset.card_pos.mpr hA⟩
  letI : IsProbabilityMeasure (gaussMat S) := by unfold gaussMat; infer_instance
  apply le_trans _ ((pre_le (blockLaw hf) _).trans (h j))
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

end DetProof

theorem homog_small_full {K : ℝ} (hK : 0 < K) (hK2 : K < √2) :
    ∃ C > 0, ∃ c > 0, ∀ S : ℕ, 0 < S →
      (gaussMat S).real {G | Homog K (Matrix.of G)} ≤ C * S * Real.exp (-c * S) := by
  obtain ⟨a,τ,ha,ht,ht',he⟩ := DetProof.choice hK hK2
  obtain ⟨A,hA,b,hb,hdet⟩ := det_prob_full (m0 := 1) zero_lt_one le_rfl ht ht'
  let d := 2 * (a - 1/2)^2
  have hd : 0 < d := by unfold d; have := sub_pos.mpr ha; positivity
  refine ⟨2 * (A+1),by positivity,min b d,lt_min hb hd,?_⟩
  intro S hS
  refine le_trans (homog_prob (p := A * Real.exp (-b*S)) hS hK ha.le (by positivity) ?_) ?_
  · intro B hB hs
    have hcard : B.card ≤ S := by simpa using Finset.card_le_univ B
    have hsize : K^2 * B.card ≤ τ^2 * S := by
      rw [← he,mul_assoc]
      exact mul_le_mul_of_nonneg_left hs (sq_nonneg K)
    exact blockBoundFull B hB (hdet B.card S hS hcard 1 K le_rfl le_rfl hK.le hK2.le hsize)
  · simpa only [d, neg_mul] using DetProof.combine (a := b) (b := d) hA S

theorem homog_small_full_nonvacuous :
    ∃ K : ℝ, 0 < K ∧ K < √2 ∧ ∃ G G' : Fin 1 → Fin 1 → ℝ,
      Homog K (Matrix.of G) ∧ ¬ Homog K (Matrix.of G') :=
  homog_small_nonvacuous

end

end LVUnique
