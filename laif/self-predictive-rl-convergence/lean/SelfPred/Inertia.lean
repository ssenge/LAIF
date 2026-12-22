import SelfPred.Limit
import SelfPred.Turn
import SelfPred.Interlace

/-!
# Linear self-predictive learning: signs of the limit predictor and local maxima

* `eigenvalues₀_dist_le`: the sorted eigenvalues of symmetric matrices satisfy
  `|λᵢ(A) - λᵢ(B)| ≤ Σ_{a,b} |A a b - B a b|`, hence they depend continuously on the matrix
  (`tendsto_eigenvalues`);
* `limit_signs`, `limit_counts` (Theorem 2): from a nonsingular predictor the limit of the flow has a predictor with
  the same numbers of positive and negative eigenvalues, and a `T`-invariant span;
* `attains_F`, `local_max` (Theorem 3 (i)): the invariant frames of the `p` largest and `k - p` smallest eigenvalues
  attain the bound and are local maxima of `f` among orthonormal frames.
-/

set_option linter.unusedSectionVars false

open Matrix Finset Filter Topology

namespace SelfPred

section Perturb

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The `a`-th eigenvector in the order of decreasing eigenvalues. -/
noncomputable def sortedVec {A : Matrix m m ℝ} (hA : A.IsHermitian) (a : Fin (Fintype.card m)) : m → ℝ :=
  (hA.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin _) a)).ofLp

lemma mulVec_sortedVec {A : Matrix m m ℝ} (hA : A.IsHermitian) (a : Fin (Fintype.card m)) :
    A *ᵥ sortedVec hA a = hA.eigenvalues₀ a • sortedVec hA a := by
  unfold sortedVec
  rw [hA.mulVec_eigenvectorBasis]
  simp [IsHermitian.eigenvalues]

lemma sortedVec_dot {A : Matrix m m ℝ} (hA : A.IsHermitian) (a b : Fin (Fintype.card m)) :
    sortedVec hA a ⬝ᵥ sortedVec hA b = if a = b then 1 else 0 := by
  have h := orthonormal_iff_ite.1 hA.eigenvectorBasis.orthonormal
    (Fintype.equivOfCardEq (Fintype.card_fin _) b) (Fintype.equivOfCardEq (Fintype.card_fin _) a)
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  unfold sortedVec
  rw [h]
  simp [eq_comm]

/-- The quadratic form and the square norm of a combination of eigenvectors. -/
lemma quad_comb {A : Matrix m m ℝ} (hA : A.IsHermitian) (s : Finset (Fin (Fintype.card m)))
    (c : Fin (Fintype.card m) → ℝ) :
    (∑ a ∈ s, c a • sortedVec hA a) ⬝ᵥ (∑ a ∈ s, c a • sortedVec hA a) = ∑ a ∈ s, c a ^ 2 ∧
    (∑ a ∈ s, c a • sortedVec hA a) ⬝ᵥ (A *ᵥ ∑ a ∈ s, c a • sortedVec hA a) =
      ∑ a ∈ s, hA.eigenvalues₀ a * c a ^ 2 := by
  have h2 : A *ᵥ (∑ a ∈ s, c a • sortedVec hA a) = ∑ a ∈ s, (c a * hA.eigenvalues₀ a) • sortedVec hA a := by
    rw [mulVec_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mulVec_smul, mulVec_sortedVec, smul_smul]
  have key : ∀ d : Fin (Fintype.card m) → ℝ,
      (∑ a ∈ s, c a • sortedVec hA a) ⬝ᵥ (∑ a ∈ s, d a • sortedVec hA a) = ∑ a ∈ s, c a * d a := by
    intro d
    rw [sum_dotProduct]
    refine sum_congr rfl fun a ha => ?_
    simp [dotProduct_sum, sortedVec_dot, ha, mul_comm]
  constructor
  · rw [key]; exact sum_congr rfl fun a _ => by ring
  · rw [h2, key]; exact sum_congr rfl fun a _ => by ring

/-- A quadratic form is bounded by the sum of the absolute values of the entries times the square norm. -/
lemma abs_quad_le (E : Matrix m m ℝ) (x : m → ℝ) :
    |x ⬝ᵥ (E *ᵥ x)| ≤ (∑ a, ∑ b, |E a b|) * (x ⬝ᵥ x) := by
  have hx : ∀ a, x a ^ 2 ≤ x ⬝ᵥ x := fun a => by
    rw [sq]
    exact single_le_sum (f := fun a => x a * x a) (fun b _ => mul_self_nonneg _) (mem_univ a)
  have h0 : 0 ≤ x ⬝ᵥ x := sum_nonneg fun b _ => mul_self_nonneg _
  have hxy : ∀ a b, |x a| * |x b| ≤ x ⬝ᵥ x := fun a b => by
    have h1 := hx a
    have h2 := hx b
    rw [← sq_abs] at h1 h2
    nlinarith [sq_nonneg (|x a| - |x b|)]
  have h3 : x ⬝ᵥ (E *ᵥ x) = ∑ a, ∑ b, x a * (E a b * x b) :=
    sum_congr rfl fun a _ => by simp only [mulVec, dotProduct, mul_sum]
  rw [h3, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
  rw [abs_mul, abs_mul]
  calc |x a| * (|E a b| * |x b|) = |E a b| * (|x a| * |x b|) := by ring
    _ ≤ |E a b| * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_left (hxy a b) (abs_nonneg _)

/-- One side of the perturbation bound. -/
lemma eigenvalues₀_sub_le {A B : Matrix m m ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (i : Fin (Fintype.card m)) :
    hA.eigenvalues₀ i - hB.eigenvalues₀ i ≤ ∑ a, ∑ b, |A a b - B a b| := by
  let f : ({a // a ∈ Iic i} → ℝ) × ({a // a ∈ Ici i} → ℝ) →ₗ[ℝ] (m → ℝ) :=
    (Fintype.linearCombination ℝ fun a : {a // a ∈ Iic i} => sortedVec hA a).coprod
      (-(Fintype.linearCombination ℝ fun a : {a // a ∈ Ici i} => sortedVec hB a))
  have hker : LinearMap.ker f ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe, Fin.card_Iic, Fin.card_Ici]
    have := i.2
    omega
  obtain ⟨⟨c, d⟩, hcd, hne⟩ := (Submodule.ne_bot_iff _).1 hker
  let c' : Fin (Fintype.card m) → ℝ := fun a => if h : a ∈ Iic i then c ⟨a, h⟩ else 0
  let d' : Fin (Fintype.card m) → ℝ := fun a => if h : a ∈ Ici i then d ⟨a, h⟩ else 0
  have hc' : ∑ a : {a // a ∈ Iic i}, c a • sortedVec hA a = ∑ a ∈ Iic i, c' a • sortedVec hA a := by
    rw [← sum_coe_sort (Iic i)]
    exact sum_congr rfl fun a _ => by simp only [c', dite_eq_left a.2, Subtype.coe_eta]
  have hd' : ∑ a : {a // a ∈ Ici i}, d a • sortedVec hB a = ∑ a ∈ Ici i, d' a • sortedVec hB a := by
    rw [← sum_coe_sort (Ici i)]
    exact sum_congr rfl fun a _ => by simp only [d', dite_eq_left a.2, Subtype.coe_eta]
  have heq : ∑ a ∈ Iic i, c' a • sortedVec hA a = ∑ a ∈ Ici i, d' a • sortedVec hB a := by
    rw [← hc', ← hd']
    have h := LinearMap.mem_ker.1 hcd
    simp only [f, LinearMap.coprod_apply, LinearMap.neg_apply, Fintype.linearCombination_apply] at h
    rwa [← sub_eq_add_neg, sub_eq_zero] at h
  set x := ∑ a ∈ Iic i, c' a • sortedVec hA a with hx
  obtain ⟨nA, qA⟩ := quad_comb hA (Iic i) c'
  obtain ⟨nB, qB⟩ := quad_comb hB (Ici i) d'
  rw [← hx] at nA qA
  rw [← heq] at nB qB
  have hpos : 0 < x ⬝ᵥ x := by
    refine lt_of_le_of_ne (sum_nonneg fun b _ => mul_self_nonneg _) fun h0 => hne ?_
    have hc0 : ∀ a ∈ Iic i, c' a ^ 2 = 0 :=
      (sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _).1 (nA ▸ h0.symm)
    have hd0 : ∀ a ∈ Ici i, d' a ^ 2 = 0 :=
      (sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _).1 (nB ▸ h0.symm)
    refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
    · show c a = 0
      have := pow_eq_zero_iff two_ne_zero |>.1 (hc0 a a.2)
      simpa only [c', dite_eq_left a.2, Subtype.coe_eta] using this
    · show d a = 0
      have := pow_eq_zero_iff two_ne_zero |>.1 (hd0 a a.2)
      simpa only [d', dite_eq_left a.2, Subtype.coe_eta] using this
  have hlow : hA.eigenvalues₀ i * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := by
    rw [qA, nA, mul_sum]
    exact sum_le_sum fun a ha => mul_le_mul_of_nonneg_right
      (hA.eigenvalues₀_antitone (mem_Iic.1 ha)) (sq_nonneg _)
  have hup : x ⬝ᵥ (B *ᵥ x) ≤ hB.eigenvalues₀ i * (x ⬝ᵥ x) := by
    rw [qB, nB, mul_sum]
    exact sum_le_sum fun a ha => mul_le_mul_of_nonneg_right
      (hB.eigenvalues₀_antitone (mem_Ici.1 ha)) (sq_nonneg _)
  have hE := (le_abs_self _).trans (abs_quad_le (A - B) x)
  rw [sub_mulVec, dotProduct_sub] at hE
  simp only [Matrix.sub_apply] at hE
  refine le_of_mul_le_mul_right ?_ hpos
  rw [sub_mul]
  linarith

/-- **Perturbation of sorted eigenvalues.** `|λᵢ(A) - λᵢ(B)| ≤ Σ_{a,b} |A a b - B a b|` for symmetric `A`, `B`. -/
theorem eigenvalues₀_dist_le {A B : Matrix m m ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (i : Fin (Fintype.card m)) :
    |hA.eigenvalues₀ i - hB.eigenvalues₀ i| ≤ ∑ a, ∑ b, |A a b - B a b| := by
  refine abs_sub_le_iff.2 ⟨eigenvalues₀_sub_le hA hB i, ?_⟩
  have h := eigenvalues₀_sub_le hB hA i
  simpa only [abs_sub_comm] using h

/-- Continuity of the sorted eigenvalues along a convergent family of symmetric matrices. -/
theorem tendsto_eigenvalues₀ {α : Type*} {l : Filter α} {M : α → Matrix m m ℝ} {N : Matrix m m ℝ}
    (hM : ∀ x, (M x).IsHermitian) (hN : N.IsHermitian) (h : Tendsto M l (𝓝 N)) (i : Fin (Fintype.card m)) :
    Tendsto (fun x => (hM x).eigenvalues₀ i) l (𝓝 (hN.eigenvalues₀ i)) := by
  have hc : Continuous fun X : Matrix m m ℝ => ∑ a, ∑ b, |X a b - N a b| :=
    continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      ((continuous_id.matrix_elem a b).sub continuous_const).abs
  have h0 : Tendsto (fun x => ∑ a, ∑ b, |M x a b - N a b|) l (𝓝 0) := by
    have h1 := (hc.tendsto N).comp h
    simp only [sub_self, abs_zero, sum_const_zero] at h1
    exact h1
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun x => norm_nonneg _) (fun x => ?_) h0)
  exact eigenvalues₀_dist_le (hM x) hN i

theorem tendsto_eigenvalues {α : Type*} {l : Filter α} {M : α → Matrix m m ℝ} {N : Matrix m m ℝ}
    (hM : ∀ x, (M x).IsHermitian) (hN : N.IsHermitian) (h : Tendsto M l (𝓝 N)) (i : m) :
    Tendsto (fun x => (hM x).eigenvalues i) l (𝓝 (hN.eigenvalues i)) :=
  tendsto_eigenvalues₀ hM hN h _

end Perturb

/-! ### Theorem 2: the signs of the limit predictor -/

section Limit

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]

/-- **Theorem 2, signs.** From a nonsingular `Q(s)`, the limit of the flow has a `T`-invariant span, and every
ordered eigenvalue of its predictor keeps the sign of that of `Q(s)` and does not decrease in absolute value. -/
theorem limit_signs (hlin : LinearODEGlobal k) (host : OstrowskiCongruence k) {T : Matrix n n ℝ}
    (hT : Tᵀ = T) {Φ : ℝ → Matrix n k ℝ} (hΦ : IsFlow T Φ) (hloj : LojasiewiczLimit T Φ) {s : ℝ}
    (hs : (Φ s)ᵀ * Φ s = 1) (hdet : (Qm T (Φ s)).det ≠ 0) :
    ∃ Φinf : Matrix n k ℝ, Tendsto Φ atTop (𝓝 Φinf) ∧ T * Φinf = Φinf * Qm T Φinf ∧
      ∀ i, |(Qm_isHermitian hT (Φ s)).eigenvalues i| ≤ |(Qm_isHermitian hT Φinf).eigenvalues i| ∧
        (0 < (Qm_isHermitian hT (Φ s)).eigenvalues i ↔ 0 < (Qm_isHermitian hT Φinf).eigenvalues i) ∧
        ((Qm_isHermitian hT (Φ s)).eigenvalues i < 0 ↔ (Qm_isHermitian hT Φinf).eigenvalues i < 0) := by
  obtain ⟨Φinf, hlim, -, hinv⟩ := limit_of_flow hlin host hT hΦ hloj hs hdet
  refine ⟨Φinf, hlim, hinv, fun i => ?_⟩
  have hQlim : Tendsto (fun t => Qm T (Φ t)) atTop (𝓝 (Qm T Φinf)) := ((continuous_Qm T).tendsto Φinf).comp hlim
  have hev := tendsto_eigenvalues (fun t => Qm_isHermitian hT (Φ t)) (Qm_isHermitian hT Φinf) hQlim i
  have hmono : ∀ᶠ t in atTop, _ := eventually_atTop.2 ⟨s, fun t ht => eig_abs_mono hlin host hT hΦ hs ht i⟩
  have hne : (Qm_isHermitian hT (Φ s)).eigenvalues i ≠ 0 := by
    intro h0
    apply hdet
    rw [(Qm_isHermitian hT (Φ s)).det_eq_prod_eigenvalues]
    exact prod_eq_zero (mem_univ i) (by simp [h0])
  have habs : |(Qm_isHermitian hT (Φ s)).eigenvalues i| ≤ |(Qm_isHermitian hT Φinf).eigenvalues i| :=
    ge_of_tendsto hev.abs (hmono.mono fun t ht => ht.1)
  have hP : 0 < (Qm_isHermitian hT (Φ s)).eigenvalues i → 0 < (Qm_isHermitian hT Φinf).eigenvalues i := by
    intro hp
    refine hp.trans_le (ge_of_tendsto hev (hmono.mono fun t ht => ?_))
    have h1 := ht.1
    rwa [abs_of_pos hp, abs_of_pos (ht.2.1.1 hp)] at h1
  have hN : (Qm_isHermitian hT (Φ s)).eigenvalues i < 0 → (Qm_isHermitian hT Φinf).eigenvalues i < 0 := by
    intro hn
    refine (le_of_tendsto hev (hmono.mono fun t ht => ?_)).trans_lt hn
    have h1 := ht.1
    rw [abs_of_neg hn, abs_of_neg (ht.2.2.1 hn)] at h1
    exact neg_le_neg_iff.1 h1
  refine ⟨habs, ⟨hP, fun h => ?_⟩, ⟨hN, fun h => ?_⟩⟩
  · rcases lt_or_gt_of_ne hne with hn | hp
    · exact absurd (hN hn) (not_lt.2 h.le)
    · exact hp
  · rcases lt_or_gt_of_ne hne with hn | hp
    · exact hn
    · exact absurd (hP hp) (not_lt.2 h.le)

/-- **Theorem 2, counts.** The limit frame is orthonormal, its predictor has as many positive and as many negative
eigenvalues (with multiplicity) as `Q(s)`, these add up to `k`, and the span of its columns is `T`-invariant. -/
theorem limit_counts (hlin : LinearODEGlobal k) (host : OstrowskiCongruence k) {T : Matrix n n ℝ}
    (hT : Tᵀ = T) {Φ : ℝ → Matrix n k ℝ} (hΦ : IsFlow T Φ) (hloj : LojasiewiczLimit T Φ) {s : ℝ}
    (hs : (Φ s)ᵀ * Φ s = 1) (hdet : (Qm T (Φ s)).det ≠ 0) :
    ∃ Φinf : Matrix n k ℝ, Tendsto Φ atTop (𝓝 Φinf) ∧ Φinfᵀ * Φinf = 1 ∧
      #{i | 0 < (Qm_isHermitian hT Φinf).eigenvalues i} = #{i | 0 < (Qm_isHermitian hT (Φ s)).eigenvalues i} ∧
      #{i | (Qm_isHermitian hT Φinf).eigenvalues i < 0} = #{i | (Qm_isHermitian hT (Φ s)).eigenvalues i < 0} ∧
      #{i | 0 < (Qm_isHermitian hT Φinf).eigenvalues i} + #{i | (Qm_isHermitian hT Φinf).eigenvalues i < 0} =
        Fintype.card k ∧
      ∀ v ∈ LinearMap.range Φinf.mulVecLin, T *ᵥ v ∈ LinearMap.range Φinf.mulVecLin := by
  obtain ⟨Φinf, hlim, hinv, h⟩ := limit_signs hlin host hT hΦ hloj hs hdet
  have horth : Φinfᵀ * Φinf = 1 := by
    have hc : Continuous fun X : Matrix n k ℝ => Xᵀ * X := continuous_id.matrix_transpose.matrix_mul continuous_id
    have h1 : Tendsto (fun t => (Φ t)ᵀ * Φ t) atTop (𝓝 (Φinfᵀ * Φinf)) := (hc.tendsto Φinf).comp hlim
    have h2 : (fun t => (Φ t)ᵀ * Φ t) = fun _ => 1 := funext fun t => stiefel hlin hT hΦ hs t
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hne : ∀ i, (Qm_isHermitian hT (Φ s)).eigenvalues i ≠ 0 := by
    intro i h0
    apply hdet
    rw [(Qm_isHermitian hT (Φ s)).det_eq_prod_eigenvalues]
    exact prod_eq_zero (mem_univ i) (by simp [h0])
  refine ⟨Φinf, hlim, horth, ?_, ?_, ?_, ?_⟩
  · exact congrArg card (filter_congr fun i _ => (h i).2.1.symm)
  · exact congrArg card (filter_congr fun i _ => (h i).2.2.symm)
  · have hcompl : ({i | (Qm_isHermitian hT Φinf).eigenvalues i < 0} : Finset k) =
        ({i | ¬ 0 < (Qm_isHermitian hT Φinf).eigenvalues i} : Finset k) := by
      refine filter_congr fun i _ => ⟨fun hi => not_lt.2 hi.le, fun hi => ?_⟩
      rcases lt_or_gt_of_ne (hne i) with hn | hp
      · exact (h i).2.2.1 hn
      · exact absurd ((h i).2.1.1 hp) hi
    rw [hcompl, card_filter_add_card_filter_not, card_univ]
  · rintro v ⟨w, rfl⟩
    refine ⟨Qm T Φinf *ᵥ w, ?_⟩
    simp only [mulVecLin_apply, mulVec_mulVec, hinv]

end Limit

/-! ### Theorem 3 (i): the bound is attained at a local maximum -/

/-- The bound is attained at an invariant frame of the `p` largest and the `k - p` smallest eigenvalues. -/
theorem attains_F {n k p : ℕ} (_hkn : k ≤ n) (hp : p ≤ k) {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.IsHermitian)
    {U : Matrix (Fin n) (Fin k) ℝ} (hU : Uᵀ * U = 1) {m : Fin k → ℝ} (hTU : T * U = U * diagonal m)
    (hm : ∀ i : Fin k, m i = if (i : ℕ) < p then sortedEig hT i else sortedEig hT (n - 1 - (i - p))) :
    fobj T U = ∑ i ∈ range p, sortedEig hT i ^ 2 + ∑ j ∈ range (k - p), sortedEig hT (n - 1 - j) ^ 2 := by
  rw [f_of_invariant hU hTU]
  simp only [hm]
  rw [Fin.sum_univ_eq_sum_range
    (fun i => (if i < p then sortedEig hT i else sortedEig hT (n - 1 - (i - p))) ^ 2) k]
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [sum_range_add, Nat.add_sub_cancel_left]
  congr 1
  · exact sum_congr rfl fun i hi => by rw [ite_eq_left (mem_range.1 hi)]
  · refine sum_congr rfl fun j _ => ?_
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- If a diagonal matrix has exactly its first `p` entries positive and the others negative, then so do its
eigenvalues in decreasing order. -/
lemma diagonal_sortedEig_signs {k p : ℕ} (hp : p ≤ k) {m : Fin k → ℝ} (hD : (diagonal m).IsHermitian)
    (hpos : ∀ i : Fin k, (i : ℕ) < p → 0 < m i) (hneg : ∀ i : Fin k, p ≤ (i : ℕ) → m i < 0) :
    (∀ i < p, 0 < sortedEig hD i) ∧ (∀ i, p ≤ i → i < k → sortedEig hD i < 0) := by
  have hroots : univ.val.map hD.eigenvalues = univ.val.map m := by
    have h1 := hD.roots_charpoly_eq_eigenvalues
    rw [charpoly_diagonal, Polynomial.roots_prod _ _
      (prod_ne_zero_iff.2 fun i _ => Polynomial.X_sub_C_ne_zero _)] at h1
    simpa [Polynomial.roots_X_sub_C, Multiset.bind_singleton] using h1.symm
  have hcount : ∀ (q : ℝ → Prop) [DecidablePred q], #{i | q (hD.eigenvalues i)} = #{i | q (m i)} := by
    intro q _
    have h := congrArg (Multiset.countP q) hroots
    simpa only [Multiset.countP_map, ← filter_val, card_val] using h
  have hmne : ∀ i, m i ≠ 0 := fun i => by
    rcases lt_or_ge (i : ℕ) p with h | h
    · exact (hpos i h).ne'
    · exact (hneg i h).ne
  have hcardpos : #{i : Fin k | 0 < m i} = p := by
    have : ({i | 0 < m i} : Finset (Fin k)) = ({i | (i : ℕ) < p} : Finset (Fin k)) := by
      refine filter_congr fun i _ => ⟨fun h => ?_, hpos i⟩
      by_contra hc
      exact absurd h (not_lt.2 (hneg i (not_lt.1 hc)).le)
    rw [this, Fin.card_filter_val_lt, min_eq_right hp]
  have hsum : ∀ g : ℝ → ℝ, ∑ i, g (hD.eigenvalues i) = ∑ i ∈ range k, g (sortedEig hD i) := sum_eig_fun hD
  have hcard : #((range k).filter fun i => 0 < sortedEig hD i) = p := by
    have h := hsum (fun x => if 0 < x then 1 else 0)
    simp only [sum_boole, Nat.cast_inj] at h
    rw [← h, hcount (fun x => 0 < x), hcardpos]
  have hne : ∀ i < k, sortedEig hD i ≠ 0 := by
    intro i hi h0
    have h := hsum (fun x => if x = 0 then 1 else 0)
    simp only [sum_boole, Nat.cast_inj] at h
    have hz : #{i | hD.eigenvalues i = 0} = 0 := by
      rw [hcount (fun x => x = 0), card_eq_zero, filter_eq_empty_iff]
      exact fun i _ => hmne i
    rw [hz] at h
    have := filter_eq_empty_iff.1 (card_eq_zero.1 h.symm) (mem_range.2 hi)
    exact this h0
  have hanti : ∀ i j, i ≤ j → j < k → sortedEig hD j ≤ sortedEig hD i := by
    intro i j hij hj
    rw [sortedEig_of_lt hD (by simpa using hj), sortedEig_of_lt hD (by simpa using lt_of_le_of_lt hij hj)]
    exact hD.eigenvalues₀_antitone (Fin.mk_le_mk.2 hij)
  constructor
  · intro i hi
    by_contra hc
    have hsub : (range k).filter (fun i => 0 < sortedEig hD i) ⊆ range i := by
      intro j hj
      rw [mem_filter, mem_range] at hj
      rw [mem_range]
      by_contra hij
      exact hc (hj.2.trans_le (hanti i j (not_lt.1 hij) hj.1))
    have := card_le_card hsub
    rw [hcard, card_range] at this
    omega
  · intro i hpi hik
    refine lt_of_le_of_ne (not_lt.1 fun h => ?_) (hne i hik)
    have hsub : range (i + 1) ⊆ (range k).filter (fun i => 0 < sortedEig hD i) := by
      intro j hj
      rw [mem_range] at hj
      rw [mem_filter, mem_range]
      exact ⟨by omega, h.trans_le (hanti j i (by omega) hik)⟩
    have := card_le_card hsub
    rw [hcard, card_range] at this
    omega

/-- **Theorem 3 (i).** An invariant orthonormal frame of the `p` largest (positive) and the `k - p` smallest
(negative) eigenvalues is a local maximum of `f` among orthonormal frames. -/
theorem local_max (hI : CauchyInterlacing) {n k p : ℕ} (hkn : k ≤ n) (hp : p ≤ k) {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.IsHermitian) {U : Matrix (Fin n) (Fin k) ℝ} (hU : Uᵀ * U = 1) {m : Fin k → ℝ}
    (hTU : T * U = U * diagonal m)
    (hm : ∀ i : Fin k, m i = if (i : ℕ) < p then sortedEig hT i else sortedEig hT (n - 1 - (i - p)))
    (hpos : ∀ i : Fin k, (i : ℕ) < p → 0 < m i) (hneg : ∀ i : Fin k, p ≤ (i : ℕ) → m i < 0) :
    ∀ᶠ Φ in 𝓝 U, Φᵀ * Φ = 1 → fobj T Φ ≤ fobj T U := by
  have hTt : Tᵀ = T := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hT
  have hQU : Qm T U = diagonal m := by
    rw [Qm, Matrix.mul_assoc, hTU, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  have hD : (diagonal m).IsHermitian := hQU ▸ Qm_isHermitian hTt U
  obtain ⟨hDp, hDn⟩ := diagonal_sortedEig_signs hp hD hpos hneg
  have hlim : Tendsto (fun Φ : Matrix (Fin n) (Fin k) ℝ => Qm T Φ) (𝓝 U) (𝓝 (diagonal m)) :=
    hQU ▸ (continuous_Qm T).tendsto U
  have hsign : ∀ᶠ Φ in 𝓝 U, ∀ i : Fin k,
      ((i : ℕ) < p → 0 < sortedEig (Qm_isHermitian hTt Φ) i) ∧
      (p ≤ (i : ℕ) → sortedEig (Qm_isHermitian hTt Φ) i < 0) := by
    rw [eventually_all]
    intro i
    have hi : (i : ℕ) < Fintype.card (Fin k) := by simp
    have ht := tendsto_eigenvalues₀ (fun Φ => Qm_isHermitian hTt Φ) hD hlim ⟨i, hi⟩
    simp only [sortedEig_of_lt _ hi]
    rcases lt_or_ge (i : ℕ) p with h | h
    · have h0 := hDp i h
      rw [sortedEig_of_lt hD hi] at h0
      exact (ht.eventually_const_lt h0).mono fun Φ hΦ => ⟨fun _ => hΦ, fun h' => absurd h (not_lt.2 h')⟩
    · have h0 := hDn i h i.2
      rw [sortedEig_of_lt hD hi] at h0
      exact (ht.eventually_lt_const h0).mono fun Φ hΦ => ⟨fun h' => absurd h' (not_lt.2 h), fun _ => hΦ⟩
  filter_upwards [hsign] with Φ hΦ horth
  rw [attains_F hkn hp hT hU hTU hm]
  refine f_le_of_signs hI hkn hT horth (Qm_isHermitian hTt Φ) hp (fun i hi => ?_) (fun i hpi hik => ?_)
  · exact ((hΦ ⟨i, by omega⟩).1 hi).le
  · exact ((hΦ ⟨i, hik⟩).2 hpi).le

/-! ### Non-vacuity -/

/-- The frame along the second coordinate. -/
def exΨ : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

lemma exΦ_orth : exΦᵀ * exΦ = 1 := by
  ext i j; fin_cases i; fin_cases j; simp [exΦ, Matrix.mul_apply, Fin.sum_univ_two]

lemma exΨ_orth : exΨᵀ * exΨ = 1 := by
  ext i j; fin_cases i; fin_cases j; simp [exΨ, Matrix.mul_apply, Fin.sum_univ_two]

lemma exΦ_inv : exT * exΦ = exΦ * diagonal ![(2 : ℝ)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [exT, exΦ, Matrix.mul_apply, Fin.sum_univ_two]

lemma exΨ_inv : exT * exΨ = exΨ * diagonal ![(-1 : ℝ)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [exT, exΨ, Matrix.mul_apply, Fin.sum_univ_two]

/-- For `T = diag(2, -1)` and `k = 1`, the frames `e₁` (with `p = 1`) and `e₂` (with `p = 0`) satisfy all
hypotheses of `local_max`, and the value at `e₂` is smaller than at `e₁`. -/
theorem local_max_hyps :
    (exΦᵀ * exΦ = 1 ∧ exT * exΦ = exΦ * diagonal ![(2 : ℝ)] ∧
      (∀ i : Fin 1, ![(2 : ℝ)] i =
        if (i : ℕ) < 1 then sortedEig exT_herm i else sortedEig exT_herm (2 - 1 - (i - 1))) ∧
      (∀ i : Fin 1, (i : ℕ) < 1 → 0 < ![(2 : ℝ)] i) ∧ (∀ i : Fin 1, 1 ≤ (i : ℕ) → ![(2 : ℝ)] i < 0)) ∧
    (exΨᵀ * exΨ = 1 ∧ exT * exΨ = exΨ * diagonal ![(-1 : ℝ)] ∧
      (∀ i : Fin 1, ![(-1 : ℝ)] i =
        if (i : ℕ) < 0 then sortedEig exT_herm i else sortedEig exT_herm (2 - 1 - (i - 0))) ∧
      (∀ i : Fin 1, (i : ℕ) < 0 → 0 < ![(-1 : ℝ)] i) ∧ (∀ i : Fin 1, 0 ≤ (i : ℕ) → ![(-1 : ℝ)] i < 0)) ∧
    fobj exT exΨ < fobj exT exΦ := by
  obtain ⟨h0, h1⟩ := exT_eig
  refine ⟨⟨exΦ_orth, exΦ_inv, fun i => ?_, fun i _ => ?_, fun i hi => absurd i.2 (by omega)⟩,
    ⟨exΨ_orth, exΨ_inv, fun i => ?_, fun i hi => absurd hi (by omega), fun i _ => ?_⟩, ?_⟩
  · fin_cases i; simp [h0]
  · fin_cases i; simp
  · fin_cases i; simp [h1]
  · fin_cases i; simp
  · rw [f_of_invariant exΨ_orth exΨ_inv, f_of_invariant exΦ_orth exΦ_inv]
    norm_num

/-- A local maximum that is not global: `e₂` is a local maximum of `f` for `T = diag(2, -1)`, and the orthonormal
frame `e₁` has a larger value. -/
theorem local_max_not_global (hI : CauchyInterlacing) :
    (∀ᶠ Φ in 𝓝 exΨ, Φᵀ * Φ = 1 → fobj exT Φ ≤ fobj exT exΨ) ∧
      ∃ Φ : Matrix (Fin 2) (Fin 1) ℝ, Φᵀ * Φ = 1 ∧ fobj exT exΨ < fobj exT Φ := by
  obtain ⟨-, ⟨hU, hTU, hm, hp, hn⟩, hlt⟩ := local_max_hyps
  exact ⟨local_max hI (by norm_num) (Nat.zero_le _) exT_herm hU hTU hm hp hn, exΦ, exΦ_orth, hlt⟩

lemma exT_transpose : exTᵀ = exT := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [exT]

lemma exΨ_vf : vf exT exΨ = 0 := by
  have h : exT * exΨ = exΨ * diagonal ![(-1 : ℝ)] := exΨ_inv
  unfold vf
  rw [Matrix.mul_assoc (Pm exΨ), h, ← Matrix.mul_assoc (Pm exΨ), Pm_mul_self exΨ_orth,
    Matrix.zero_mul, Matrix.zero_mul]

/-- The constant solution at `e₂` satisfies the hypotheses of `limit_signs` and `limit_counts` on the solution:
it solves the dynamics, converges to a critical point, is orthonormal and has a nonsingular predictor, which is
negative. -/
theorem limit_hyps :
    IsFlow exT (fun _ => exΨ) ∧ LojasiewiczLimit exT (fun _ => exΨ) ∧ exΨᵀ * exΨ = 1 ∧
      (Qm exT exΨ).det ≠ 0 ∧ Qm exT exΨ = diagonal ![(-1 : ℝ)] := by
  have hQ : Qm exT exΨ = diagonal ![(-1 : ℝ)] := by
    rw [Qm, Matrix.mul_assoc, exΨ_inv, ← Matrix.mul_assoc, exΨ_orth, Matrix.one_mul]
  refine ⟨fun t => ?_, ⟨exΨ, tendsto_const_nhds, exΨ_vf⟩, exΨ_orth, ?_, hQ⟩
  · exact (hasMatDeriv_const exΨ t).congr_deriv exΨ_vf.symm
  · rw [hQ]; simp

end SelfPred
