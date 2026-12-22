import SelfPred.Generic
import SelfPred.GlobalMax

/-!
# Linear self-predictive learning: the global maximum for almost every start

For symmetric `T` of rank at least `k` and `p` the number of positive eigenvalues of the predictor at the start:
* `cor4_ae_iff`: for almost every start the limit maximizes `f` over orthonormal frames iff `p = q`;
* `cor4_psd`: for positive semidefinite `T` almost every start reaches the maximum;
* `cor4_wrong_sign`: for almost every start with `p ≠ q` the limit is a local maximum of `f` that is not global;
* `cor4_wrong_open`: the starts with nonsingular predictor and `p ≠ q` form a relatively open set, of positive
  measure when nonempty;
* `wrong_sign_exists`, `no_wrong_sign_of_rank_eq`: for `T` with eigenvalues of both signs such starts exist iff
  `rank T > k`;
* `invariant_start_stays`: a solution from a frame with invariant span is constant.
-/

set_option linter.unusedSectionVars false

open Matrix Finset Filter Topology MeasureTheory
open scoped Matrix.Norms.Elementwise

namespace SelfPred

section General

variable {n k : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}

lemma transpose_of_herm (hT : T.IsHermitian) : Tᵀ = T := by
  rw [← conjTranspose_eq_transpose_of_trivial]; exact hT

/-- The number of positive eigenvalues of the predictor `Φᵀ T Φ`. -/
noncomputable def posCount (hT : T.IsHermitian) (Φ : Matrix (Fin n) (Fin k) ℝ) : ℕ :=
  #{i | 0 < (Qm_isHermitian (transpose_of_herm hT) Φ).eigenvalues i}

/-! ### Signs of the sorted eigenvalues of the predictor -/

lemma count_eq_of_signs {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsHermitian) {p : ℕ} (hp : p ≤ k)
    (hpos : ∀ i < p, 0 < sortedEig hA i) (hneg : ∀ i, p ≤ i → i < k → sortedEig hA i < 0) :
    #{i | 0 < hA.eigenvalues i} = p := by
  have h := sum_eig_fun hA (fun x => if 0 < x then (1 : ℝ) else 0)
  rw [sum_boole, sum_boole] at h
  have e : {i ∈ range k | 0 < sortedEig hA i} = range p := by
    ext i
    rw [mem_filter, Finset.mem_range, Finset.mem_range]
    constructor
    · rintro ⟨hik, hi⟩
      by_contra hip
      exact absurd (hneg i (not_lt.1 hip) hik) (not_lt.2 hi.le)
    · exact fun hi => ⟨by omega, hpos i hi⟩
  rw [e, card_range] at h
  exact_mod_cast h

/-- A nonsingular symmetric matrix has `p` positive sorted eigenvalues followed by negative ones. -/
lemma signs_of_count {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsHermitian) (hdet : A.det ≠ 0) :
    ∃ p ≤ k, #{i | 0 < hA.eigenvalues i} = p ∧ (∀ i < p, 0 < sortedEig hA i) ∧
      ∀ i, p ≤ i → i < k → sortedEig hA i < 0 := by
  have hnz : ∀ i < k, sortedEig hA i ≠ 0 := by
    intro i hi h0
    have hi' : i < Fintype.card (Fin k) := by simpa using hi
    rw [sortedEig_of_lt hA hi'] at h0
    apply hdet
    rw [hA.det_eq_prod_eigenvalues]
    refine prod_eq_zero (mem_univ (Fintype.equivOfCardEq (Fintype.card_fin _) ⟨i, hi'⟩)) ?_
    simp [IsHermitian.eigenvalues, h0]
  obtain ⟨p, hp, hpos, hneg⟩ := sign_split (k := k) (sortedEig hA) fun i j hij hj => sortedEig_anti hA hij hj
  have hpos' : ∀ i < p, 0 < sortedEig hA i := fun i hi => lt_of_le_of_ne (hpos i hi) (hnz i (by omega)).symm
  have hneg' : ∀ i, p ≤ i → i < k → sortedEig hA i < 0 := fun i hi hik => lt_of_le_of_ne (hneg i hi hik) (hnz i hik)
  exact ⟨p, hp, count_eq_of_signs hA hp hpos' hneg', hpos', hneg'⟩

/-- A nonsingular predictor with `p` positive eigenvalues: `p` is admissible for `T`. -/
lemma admissible_of_frame (hI : CauchyInterlacing) (hkn : k ≤ n) (hT : T.IsHermitian)
    {Φ : Matrix (Fin n) (Fin k) ℝ} (hΦ : Φᵀ * Φ = 1) (hdet : (Qm T Φ).det ≠ 0) :
    posCount hT Φ ≤ k ∧ Admissible hT k (posCount hT Φ) := by
  have hQ := Qm_isHermitian (transpose_of_herm hT) Φ
  obtain ⟨p, hp, hc, hpos, hneg⟩ := signs_of_count hQ hdet
  have hc' : posCount hT Φ = p := hc
  rw [hc']
  have hI' := hI n k T Φ hT hQ hΦ
  refine ⟨hp, fun i hi => (hpos i hi).trans_le (hI' i (by omega)).1, fun j hj => ?_⟩
  have h := (hI' (k - 1 - j) (by omega)).2
  rw [show n - k + (k - 1 - j) = n - 1 - j by omega] at h
  exact h.trans_lt (hneg _ (by omega) (by omega))

/-- The bound `f(Φ) ≤ F(T, p)` for a nonsingular predictor with `p` positive eigenvalues. -/
lemma fobj_le_Fsum (hI : CauchyInterlacing) (hkn : k ≤ n) (hT : T.IsHermitian)
    {Φ : Matrix (Fin n) (Fin k) ℝ} (hΦ : Φᵀ * Φ = 1) (hdet : (Qm T Φ).det ≠ 0) :
    fobj T Φ ≤ Fsum hT k (posCount hT Φ) := by
  have hQ := Qm_isHermitian (transpose_of_herm hT) Φ
  obtain ⟨p, hp, hc, hpos, hneg⟩ := signs_of_count hQ hdet
  have hc' : posCount hT Φ = p := hc
  rw [hc']
  exact f_le_of_signs hI hkn hT hΦ hQ hp (fun i hi => (hpos i hi).le) fun i hi hik => (hneg i hi hik).le

/-- The assumption on the `k`-th largest absolute value and the rank condition force it to be nonzero. -/
lemma kthAbs_pos (hkn : k ≤ n) (hT : T.IsHermitian) (hr : k ≤ T.rank) {a : ℝ} (ha : KthAbs hT k a) : 0 < a := by
  have hrank : T.rank = #{i ∈ range n | sortedEig hT i ≠ 0} := by
    have h := sum_eig_fun hT (fun x => if x ≠ 0 then (1 : ℝ) else 0)
    rw [sum_boole, sum_boole] at h
    rw [hT.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    exact_mod_cast h
  obtain ⟨h1, -⟩ := ha
  by_contra h
  rcases lt_or_eq_of_le (not_lt.1 h) with h | h
  · rw [filter_true_of_mem fun i _ => h.trans_le (abs_nonneg _), card_range] at h1
    omega
  · have e : {i ∈ range n | a < |sortedEig hT i|} = {i ∈ range n | sortedEig hT i ≠ 0} :=
      filter_congr fun i _ => by rw [h, abs_pos]
    rw [e, ← hrank] at h1
    omega

lemma rank_eq_pos_add_neg (hT : T.IsHermitian) :
    T.rank = #{i ∈ range n | 0 < sortedEig hT i} + #{i ∈ range n | sortedEig hT i < 0} := by
  have h := sum_eig_fun hT (fun x => if x ≠ 0 then (1 : ℝ) else 0)
  rw [sum_boole, sum_boole] at h
  have hrank : T.rank = #{i ∈ range n | sortedEig hT i ≠ 0} := by
    rw [hT.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    exact_mod_cast h
  rw [hrank, ← card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_union, mem_filter, ne_iff_lt_or_gt]
    tauto
  · exact disjoint_filter.2 fun i _ h1 h2 => lt_asymm h1 h2

/-! ### The limit for almost every start -/

/-- For almost every start the limit of the flow has the predictor signs of the start and attains `F(T, p)`. -/
lemma ae_limit_value (hCS : CenterStableNull) (hA : AnalyticZeroNull n) (hlin : LinearODEGlobal (Fin k))
    (host : OstrowskiCongruence (Fin k)) (hkn : k ≤ n) (hT : T.IsHermitian) (hr : k ≤ T.rank) :
    ∀ᵐ Φ₀ ∂frameLaw hkn, Φ₀ᵀ * Φ₀ = 1 ∧ (Qm T Φ₀).det ≠ 0 ∧
      (∃ Φ : ℝ → Matrix (Fin n) (Fin k) ℝ, IsFlow T Φ ∧ Φ 0 = Φ₀) ∧
      ∀ Φ : ℝ → Matrix (Fin n) (Fin k) ℝ, IsFlow T Φ → Φ 0 = Φ₀ → LojasiewiczLimit T Φ →
        ∃ Φinf : Matrix (Fin n) (Fin k) ℝ, Tendsto Φ atTop (𝓝 Φinf) ∧ Φinfᵀ * Φinf = 1 ∧
          posCount hT Φ₀ ≤ k ∧ Admissible hT k (posCount hT Φ₀) ∧ (Qm T Φinf).det ≠ 0 ∧
          posCount hT Φinf = posCount hT Φ₀ ∧ fobj T Φinf = Fsum hT k (posCount hT Φ₀) := by
  have hTt := transpose_of_herm hT
  have horth : ∀ᵐ Φ₀ ∂frameLaw hkn, Φ₀ᵀ * Φ₀ = 1 :=
    ae_frameLaw hkn (Eventually.of_forall fun O => frame_orth hkn O)
  filter_upwards [horth, ae_limit_form_i hCS hA hlin host hkn hT hTt hr] with Φ₀ h1 h
  obtain ⟨hdet, hex, hlim⟩ := h
  refine ⟨h1, hdet, hex, fun Φ hΦ h0 hloj => ?_⟩
  obtain ⟨Φinf, ht, ho, hinv, -, hsig⟩ := hlim Φ hΦ h0 hloj
  obtain ⟨hpos, hneg⟩ := hsig (posCount hT Φ₀) rfl
  have hp : posCount hT Φ₀ ≤ k := (card_filter_le _ _).trans (by simp)
  set p := posCount hT Φ₀ with hpdef
  have hQ := Qm_isHermitian hTt Φinf
  have hposQ : ∀ i < p, 0 < sortedEig hQ i := fun i hi => by
    rw [(hpos i hi).1]; exact (hpos i hi).2
  have hnegQ : ∀ i, p ≤ i → i < k → sortedEig hQ i < 0 := fun i hi hik => by
    rw [(hneg i hi hik).1]; exact (hneg i hi hik).2
  have hadm : Admissible hT k p := by
    refine ⟨fun i hi => (hpos i hi).2, fun j hj => ?_⟩
    have h := (hneg (k - 1 - j) (by omega) (by omega)).2
    rwa [show n - k + (k - 1 - j) = n - 1 - j by omega] at h
  have hdetinf : (Qm T Φinf).det ≠ 0 := by
    rw [hQ.det_eq_prod_eigenvalues, prod_ne_zero_iff]
    intro i _
    have hne : ∀ j : Fin (Fintype.card (Fin k)), hQ.eigenvalues₀ j ≠ 0 := by
      intro j
      have hj : (j : ℕ) < k := by simpa using j.2
      have e : sortedEig hQ j = hQ.eigenvalues₀ j := sortedEig_of_lt hQ j.2
      rw [← e]
      rcases lt_or_ge (j : ℕ) p with h | h
      exacts [(hposQ _ h).ne', (hnegQ _ h hj).ne]
    simpa [IsHermitian.eigenvalues] using hne _
  have hcount : posCount hT Φinf = p := count_eq_of_signs hQ hp hposQ hnegQ
  refine ⟨Φinf, ht, ho, hp, hadm, hdetinf, hcount, ?_⟩
  rw [fobj, trace_sq_eq hQ, sum_eig_sq hQ, Fsum, ← sum_range_add_sum_Ico _ hp]
  congr 1
  · exact sum_congr rfl fun i hi => by rw [(hpos i (Finset.mem_range.1 hi)).1]
  · rw [sum_Ico_eq_sum_range, ← sum_range_reflect (fun j => sortedEig hT (n - 1 - j) ^ 2)]
    refine sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [(hneg (p + j) (by omega) (by omega)).1]
    congr 2
    omega

/-- The maximum `M` is the greatest value of `f` on orthonormal frames. -/
lemma isGreatest_iff (hI : CauchyInterlacing) (hkn : k ≤ n) (hT : T.IsHermitian) (x : ℝ) :
    IsGreatest (fobj T '' stiefelSet n k) x ↔ x = maxSq hT k hkn := by
  obtain ⟨hle, U, -, hU, -, hf⟩ := f_le_max hT hI hkn
  have h : IsGreatest (fobj T '' stiefelSet n k) (maxSq hT k hkn) := by
    refine ⟨⟨U, hU, hf⟩, ?_⟩
    rintro _ ⟨Φ, hΦ, rfl⟩
    exact hle Φ hΦ
  exact ⟨fun hx => hx.unique h, fun hx => hx ▸ h⟩

/-- **Corollary 4, the equivalence.** For almost every start, a solution exists and every solution that converges to a
critical point has a limit at which `f` is the maximum over orthonormal frames iff `p = q`, where `q` is the number
of positive eigenvalues in a set of `k` eigenvalues of largest absolute value. -/
theorem cor4_ae_iff (hCS : CenterStableNull) (hA : AnalyticZeroNull n) (hlin : LinearODEGlobal (Fin k))
    (host : OstrowskiCongruence (Fin k)) (hI : CauchyInterlacing) (hkn : k ≤ n) (hT : T.IsHermitian)
    (hr : k ≤ T.rank) {a : ℝ} (ha : KthAbs hT k a) (hsep : Separated hT k a) :
    (∃ s, IsTop hT k s) ∧ ∀ᵐ Φ₀ ∂frameLaw hkn,
      (∃ Φ : ℝ → Matrix (Fin n) (Fin k) ℝ, IsFlow T Φ ∧ Φ 0 = Φ₀) ∧
      ∀ Φ : ℝ → Matrix (Fin n) (Fin k) ℝ, IsFlow T Φ → Φ 0 = Φ₀ → LojasiewiczLimit T Φ →
        ∃ Φinf : Matrix (Fin n) (Fin k) ℝ, Tendsto Φ atTop (𝓝 Φinf) ∧ Φinfᵀ * Φinf = 1 ∧
          ∀ s, IsTop hT k s → (IsGreatest (fobj T '' stiefelSet n k) (fobj T Φinf) ↔
            posCount hT Φ₀ = #{i ∈ s | 0 < sortedEig hT i}) := by
  obtain ⟨q, -, hs, hq, -, hF, hlt⟩ := F_eq_max_iff hT hkn (kthAbs_pos hkn hT hr ha) ha hsep
  refine ⟨hs, ?_⟩
  filter_upwards [ae_limit_value hCS hA hlin host hkn hT hr] with Φ₀ h
  obtain ⟨-, -, hex, hlim⟩ := h
  refine ⟨hex, fun Φ hΦ h0 hloj => ?_⟩
  obtain ⟨Φinf, ht, ho, hp, hadm, -, -, hf⟩ := hlim Φ hΦ h0 hloj
  refine ⟨Φinf, ht, ho, fun s hs => ?_⟩
  rw [isGreatest_iff hI hkn hT, hq s hs, hf]
  constructor
  · intro h
    by_contra hne
    exact (hlt _ hp hadm hne).ne h
  · intro h; rw [h, hF]

/-- For positive semidefinite `T`, `F(T, k)` is the maximum. -/
lemma Fsum_psd (hkn : k ≤ n) (hT : T.PosSemidef) : Fsum hT.1 k k = maxSq hT.1 k hkn := by
  have hnn : ∀ i < n, 0 ≤ sortedEig hT.1 i := by
    intro i hi
    have hi' : i < Fintype.card (Fin n) := by simpa using hi
    have h := hT.eigenvalues_nonneg (Fintype.equivOfCardEq (Fintype.card_fin _) ⟨i, hi'⟩)
    rw [sortedEig_of_lt _ hi']
    simpa [IsHermitian.eigenvalues] using h
  refine le_antisymm (Fsum_le_maxSq hT.1 le_rfl hkn) ?_
  obtain ⟨s, hs, hmax⟩ := exists_maxSq hT.1 hkn
  rw [mem_powersetCard] at hs
  rw [hmax, Fsum, Nat.sub_self, sum_range_zero, add_zero]
  refine sum_le_of_exchange _ (by rw [card_range]; exact hs.2) fun i hi j hj => ?_
  rw [Finset.mem_sdiff, Finset.mem_range] at hi hj
  have hjn := Finset.mem_range.1 (hs.1 hj.1)
  exact pow_le_pow_left₀ (hnn j hjn) (sortedEig_anti hT.1 (by omega) hjn) 2

/-- **Corollary 4, positive semidefinite `T`.** For almost every start, a solution exists and every solution that
converges to a critical point reaches the global maximum of `f` over orthonormal frames. -/
theorem cor4_psd (hCS : CenterStableNull) (hA : AnalyticZeroNull n) (hlin : LinearODEGlobal (Fin k))
    (host : OstrowskiCongruence (Fin k)) (hI : CauchyInterlacing) (hkn : k ≤ n) (hT : T.PosSemidef)
    (hr : k ≤ T.rank) :
    ∀ᵐ Φ₀ ∂frameLaw hkn, (∃ Φ : ℝ → Matrix (Fin n) (Fin k) ℝ, IsFlow T Φ ∧ Φ 0 = Φ₀) ∧
      ∀ Φ : ℝ → Matrix (Fin n) (Fin k) ℝ, IsFlow T Φ → Φ 0 = Φ₀ → LojasiewiczLimit T Φ →
        ∃ Φinf : Matrix (Fin n) (Fin k) ℝ, Tendsto Φ atTop (𝓝 Φinf) ∧ Φinfᵀ * Φinf = 1 ∧
          IsGreatest (fobj T '' stiefelSet n k) (fobj T Φinf) := by
  filter_upwards [ae_limit_value hCS hA hlin host hkn hT.1 hr] with Φ₀ h
  obtain ⟨-, hdet, hex, hlim⟩ := h
  refine ⟨hex, fun Φ hΦ h0 hloj => ?_⟩
  obtain ⟨Φinf, ht, ho, -, -, -, -, hf⟩ := hlim Φ hΦ h0 hloj
  refine ⟨Φinf, ht, ho, ?_⟩
  have hp : posCount hT.1 Φ₀ = k := by
    have h := (psd_p_eq_k hT Φ₀ (Qm_isHermitian (transpose_of_herm hT.1) Φ₀) hdet).2
    rwa [Fintype.card_fin] at h
  rw [isGreatest_iff hI hkn hT.1, hf, hp, Fsum_psd hkn hT]

/-- **Corollary 4, wrong sign count.** For almost every start with `p ≠ q` the limit is a local maximum of `f` among
orthonormal frames, and some orthonormal frame has a larger value. -/
theorem cor4_wrong_sign (hCS : CenterStableNull) (hA : AnalyticZeroNull n) (hlin : LinearODEGlobal (Fin k))
    (host : OstrowskiCongruence (Fin k)) (hI : CauchyInterlacing) (hkn : k ≤ n) (hT : T.IsHermitian)
    (hr : k ≤ T.rank) {a : ℝ} (ha : KthAbs hT k a) (hsep : Separated hT k a) :
    (∃ s, IsTop hT k s) ∧ ∀ᵐ Φ₀ ∂frameLaw hkn, ∀ s, IsTop hT k s →
      posCount hT Φ₀ ≠ #{i ∈ s | 0 < sortedEig hT i} →
      (∃ Φ : ℝ → Matrix (Fin n) (Fin k) ℝ, IsFlow T Φ ∧ Φ 0 = Φ₀) ∧
      ∀ Φ : ℝ → Matrix (Fin n) (Fin k) ℝ, IsFlow T Φ → Φ 0 = Φ₀ → LojasiewiczLimit T Φ →
        ∃ Φinf : Matrix (Fin n) (Fin k) ℝ, Tendsto Φ atTop (𝓝 Φinf) ∧ Φinfᵀ * Φinf = 1 ∧
          (∀ᶠ Ψ in 𝓝 Φinf, Ψᵀ * Ψ = 1 → fobj T Ψ ≤ fobj T Φinf) ∧
          ∃ Ψ : Matrix (Fin n) (Fin k) ℝ, Ψᵀ * Ψ = 1 ∧ fobj T Φinf < fobj T Ψ := by
  obtain ⟨q, -, hs, hq, -, -, hlt⟩ := F_eq_max_iff hT hkn (kthAbs_pos hkn hT hr ha) ha hsep
  refine ⟨hs, ?_⟩
  filter_upwards [ae_limit_value hCS hA hlin host hkn hT hr] with Φ₀ h s hs hne
  obtain ⟨-, -, hex, hlim⟩ := h
  refine ⟨hex, fun Φ hΦ h0 hloj => ?_⟩
  obtain ⟨Φinf, ht, ho, hp, hadm, hdet, hc, hf⟩ := hlim Φ hΦ h0 hloj
  rw [hq s hs] at hne
  refine ⟨Φinf, ht, ho, ?_, ?_⟩
  · have hopen := (open_signs (k := Fin k) (transpose_of_herm hT) (posCount hT Φ₀)).mem_nhds
      (show Φinf ∈ _ from ⟨hdet, hc⟩)
    filter_upwards [hopen] with Ψ hΨ hΨo
    have h := fobj_le_Fsum hI hkn hT hΨo hΨ.1
    have e : posCount hT Ψ = posCount hT Φ₀ := hΨ.2
    rwa [e, ← hf] at h
  · obtain ⟨-, U, -, hU, -, hfU⟩ := f_le_max hT hI hkn
    refine ⟨U, hU, ?_⟩
    rw [hf, hfU]
    exact hlt _ hp hadm hne

/-! ### The starts with a wrong sign count -/

/-- Every orthonormal frame consists of the first `k` columns of an orthogonal matrix. -/
lemma exists_frame_eq (hkn : k ≤ n) {Φ : Matrix (Fin n) (Fin k) ℝ} (hΦ : Φᵀ * Φ = 1) :
    ∃ O : On n, frame hkn O = Φ := by
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun i =>
    if h : (i : ℕ) < k then WithLp.toLp 2 fun a => Φ a ⟨i, h⟩ else 0
  let s : Set (Fin n) := {i | (i : ℕ) < k}
  have hv : Orthonormal ℝ (s.restrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hi' : (i : ℕ) < k := hi
    have hj' : (j : ℕ) < k := hj
    have h := congrFun (congrFun hΦ ⟨i, hi'⟩) ⟨j, hj'⟩
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    have e : ∀ x : s, s.restrict v x = v x := fun _ => rfl
    rw [e, e]
    simp only [v, dif_pos hi', dif_pos hj', PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Subtype.mk.injEq]
    simp only [transpose_apply, Fin.mk.injEq, Fin.val_inj] at h
    rw [← h]
    exact sum_congr rfl fun a _ => mul_comm _ _
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (ι := Fin n) (by simp)
  let O : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a j => b j a
  have hO : O ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    change Oᵀ * O = 1
    ext i j
    have h := orthonormal_iff_ite.1 b.orthonormal i j
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h
    rw [Matrix.mul_apply, Matrix.one_apply, ← h]
    exact sum_congr rfl fun a _ => mul_comm _ _
  refine ⟨⟨O, hO⟩, ?_⟩
  ext a j
  have hj : ((Fin.castLE hkn j : Fin n) : ℕ) < k := j.2
  change b (Fin.castLE hkn j) a = Φ a j
  rw [hb _ hj]
  simp only [v, dif_pos hj]
  rfl

/-- **Corollary 4, the set of wrong starts.** For every `q`, the orthonormal frames with nonsingular predictor and
`p ≠ q` positive eigenvalues form a relatively open subset of the orthonormal frames; if it is nonempty it has positive
measure. -/
theorem cor4_wrong_open (hkn : k ≤ n) (hT : T.IsHermitian) (q : ℕ) :
    (∃ V : Set (Matrix (Fin n) (Fin k) ℝ), IsOpen V ∧
      {Φ | Φᵀ * Φ = 1 ∧ (Qm T Φ).det ≠ 0 ∧ posCount hT Φ ≠ q} = V ∩ stiefelSet n k) ∧
    ({Φ : Matrix (Fin n) (Fin k) ℝ | Φᵀ * Φ = 1 ∧ (Qm T Φ).det ≠ 0 ∧ posCount hT Φ ≠ q}.Nonempty →
      0 < frameLaw hkn {Φ | Φᵀ * Φ = 1 ∧ (Qm T Φ).det ≠ 0 ∧ posCount hT Φ ≠ q}) := by
  set V : Set (Matrix (Fin n) (Fin k) ℝ) := ⋃ p ∈ {p : ℕ | p ≠ q},
    {Φ | (Qm T Φ).det ≠ 0 ∧ #{i | 0 < (Qm_isHermitian (transpose_of_herm hT) Φ).eigenvalues i} = p} with hVdef
  have hV : IsOpen V := isOpen_biUnion fun p _ => open_signs (transpose_of_herm hT) p
  have hW : {Φ : Matrix (Fin n) (Fin k) ℝ | Φᵀ * Φ = 1 ∧ (Qm T Φ).det ≠ 0 ∧ posCount hT Φ ≠ q}
      = V ∩ stiefelSet n k := by
    ext Φ
    simp only [hVdef, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_setOf_eq, stiefelSet, posCount]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨_, h3, h2, rfl⟩, h1⟩
    · rintro ⟨⟨p, hp, h2, h3⟩, h1⟩
      exact ⟨h1, h2, h3 ▸ hp⟩
  refine ⟨⟨V, hV, hW⟩, ?_⟩
  rw [hW]
  rintro ⟨Φ, hΦV, hΦ⟩
  have hm : MeasurableSet (V ∩ stiefelSet n k) :=
    hV.measurableSet.inter (isCompact_stiefel n k).isClosed.measurableSet
  rw [frameLaw, Measure.map_apply (continuous_frame hkn).measurable hm]
  have e : frame hkn ⁻¹' (V ∩ stiefelSet n k) = frame hkn ⁻¹' V := by
    ext O
    exact ⟨fun h => h.1, fun h => ⟨h, frame_orth hkn O⟩⟩
  rw [e]
  obtain ⟨O, hO⟩ := exists_frame_eq hkn hΦ
  exact (hV.preimage (continuous_frame hkn)).measure_pos (haarO n) ⟨O, show frame hkn O ∈ V from hO ▸ hΦV⟩

/-- A frame of eigenvectors for a set of `k` indices of nonzero eigenvalues. -/
lemma frame_of_indices (hT : T.IsHermitian) {s : Finset ℕ} (hs : s ⊆ range n) (hc : #s = k)
    (hnz : ∀ i ∈ s, sortedEig hT i ≠ 0) :
    ∃ U : Matrix (Fin n) (Fin k) ℝ, Uᵀ * U = 1 ∧ (Qm T U).det ≠ 0 ∧
      posCount hT U = #{i ∈ s | 0 < sortedEig hT i} := by
  set e := s.orderEmbOfFin hc
  have he : ∀ j, e j < Fintype.card (Fin n) := fun j => by
    simpa using hs (s.orderEmbOfFin_mem hc j)
  set a : Fin k → Fin (Fintype.card (Fin n)) := fun j => ⟨e j, he j⟩
  set U : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j => sortedVec hT (a j) i
  set m : Fin k → ℝ := fun j => hT.eigenvalues₀ (a j)
  have hU : Uᵀ * U = 1 := by
    ext i j
    have h := sortedVec_dot hT (a i) (a j)
    have hiff : a i = a j ↔ i = j := by
      simp only [a, Fin.mk.injEq]
      exact e.injective.eq_iff
    simp only [hiff] at h
    simpa only [Matrix.mul_apply, transpose_apply, U, of_apply, dotProduct, Matrix.one_apply] using h
  have hTU : T * U = U * diagonal m := by
    ext i j
    have h := congrFun (mulVec_sortedVec hT (a j)) i
    rw [mul_diagonal]
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    simpa only [Matrix.mul_apply, U, of_apply, m, mul_comm (sortedVec hT (a j) i)] using h
  have hQ : Qm T U = diagonal m := by
    rw [Qm, Matrix.mul_assoc, hTU, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  have hm : ∀ j, m j = sortedEig hT (e j) := fun j => (sortedEig_of_lt hT (he j)).symm
  refine ⟨U, hU, ?_, ?_⟩
  · rw [hQ, det_diagonal, prod_ne_zero_iff]
    intro j _
    rw [hm]
    exact hnz _ (s.orderEmbOfFin_mem hc j)
  · have hQh := Qm_isHermitian (transpose_of_herm hT) U
    have hroots : (univ : Finset (Fin k)).val.map hQh.eigenvalues = univ.val.map m := by
      have h1 := hQh.roots_charpoly_eq_eigenvalues
      have hcp : (Qm T U).charpoly = ∏ i, (Polynomial.X - Polynomial.C (m i)) := by rw [hQ, charpoly_diagonal]
      rw [hcp, Polynomial.roots_prod _ _ (prod_ne_zero_iff.2 fun i _ => Polynomial.X_sub_C_ne_zero _)] at h1
      simpa only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, RCLike.ofReal_real_eq_id, Function.id_comp]
        using h1.symm
    have h2 := congrArg (Multiset.countP fun x : ℝ => 0 < x) hroots
    rw [Multiset.countP_map, Multiset.countP_map] at h2
    have h3 : posCount hT U = #{j | 0 < m j} := h2
    rw [h3]
    conv_rhs => rw [← s.map_orderEmbOfFin_univ hc, filter_map, card_map]
    exact congrArg card (filter_congr fun j _ => by rw [hm]; rfl)

/-- **Existence of wrong starts.** If `T` has a positive and a negative eigenvalue, `1 ≤ k` and `k < rank T`, then
for every `q` some orthonormal frame has a nonsingular predictor with `p ≠ q` positive eigenvalues. -/
theorem wrong_sign_exists (hT : T.IsHermitian) (hk : 1 ≤ k) (hr : k < T.rank)
    (hpos : ∃ i < n, 0 < sortedEig hT i) (hneg : ∃ j < n, sortedEig hT j < 0) (q : ℕ) :
    {Φ : Matrix (Fin n) (Fin k) ℝ | Φᵀ * Φ = 1 ∧ (Qm T Φ).det ≠ 0 ∧ posCount hT Φ ≠ q}.Nonempty := by
  obtain ⟨i0, hi0, hi0'⟩ := hpos
  obtain ⟨j0, hj0, hj0'⟩ := hneg
  set N := {i ∈ range n | sortedEig hT i ≠ 0} with hN
  have hNc : k < #N := by
    have e : N = {i ∈ range n | 0 < sortedEig hT i} ∪ {i ∈ range n | sortedEig hT i < 0} := by
      ext i
      simp only [hN, Finset.mem_union, mem_filter, ne_iff_lt_or_gt]
      tauto
    rw [e, card_union_of_disjoint (disjoint_filter.2 fun i _ h1 h2 => lt_asymm h1 h2), ← rank_eq_pos_add_neg hT]
    exact hr
  have hij : i0 ≠ j0 := by
    rintro rfl
    exact lt_asymm hi0' hj0'
  have hsub : {i0, j0} ⊆ N := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    exacts [mem_filter.2 ⟨Finset.mem_range.2 hi0, hi0'.ne'⟩, mem_filter.2 ⟨Finset.mem_range.2 hj0, hj0'.ne⟩]
  obtain ⟨S, h1, h2, h3⟩ := exists_subsuperset_card_eq hsub (n := k + 1) (by rw [card_pair hij]; omega) (by omega)
  have hiS : i0 ∈ S := h1 (Finset.mem_insert_self _ _)
  have hjS : j0 ∈ S := h1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have key : ∀ x ∈ S, ∃ U : Matrix (Fin n) (Fin k) ℝ, Uᵀ * U = 1 ∧ (Qm T U).det ≠ 0 ∧
      posCount hT U = #{i ∈ S.erase x | 0 < sortedEig hT i} := by
    intro x hx
    refine frame_of_indices hT (fun i hi => (mem_filter.1 (h2 (Finset.mem_of_mem_erase hi))).1) ?_
      (fun i hi => (mem_filter.1 (h2 (Finset.mem_of_mem_erase hi))).2)
    rw [card_erase_of_mem hx, h3]
    omega
  obtain ⟨U1, o1, d1, c1⟩ := key i0 hiS
  obtain ⟨U2, o2, d2, c2⟩ := key j0 hjS
  have hne : posCount hT U1 ≠ posCount hT U2 := by
    rw [c1, c2, filter_erase, filter_erase, erase_eq_of_notMem (a := j0)]
    · exact (card_erase_lt_of_mem (mem_filter.2 ⟨hiS, hi0'⟩)).ne
    · exact fun h => lt_asymm (mem_filter.1 h).2 hj0'
  by_cases h : posCount hT U1 = q
  · exact ⟨U2, o2, d2, fun h' => hne (h.trans h'.symm)⟩
  · exact ⟨U1, o1, d1, h⟩

/-- **No wrong starts when `rank T = k`.** Then every orthonormal frame with nonsingular predictor has as many
positive eigenvalues as `T`, and this is the number `q` of every set of `k` eigenvalues of largest absolute value. -/
theorem no_wrong_sign_of_rank_eq (hI : CauchyInterlacing) (hkn : k ≤ n) (hT : T.IsHermitian) (hr : T.rank = k) :
    ∀ Φ : Matrix (Fin n) (Fin k) ℝ, Φᵀ * Φ = 1 → (Qm T Φ).det ≠ 0 →
      posCount hT Φ = #{i ∈ range n | 0 < sortedEig hT i} ∧
      ∀ s, IsTop hT k s → posCount hT Φ = #{i ∈ s | 0 < sortedEig hT i} := by
  intro Φ hΦ hdet
  obtain ⟨hp, hadm⟩ := admissible_of_frame hI hkn hT hΦ hdet
  set p := posCount hT Φ
  set P := {i ∈ range n | 0 < sortedEig hT i} with hP
  set N := {i ∈ range n | sortedEig hT i < 0} with hN
  have hPN : #P + #N = k := by rw [hP, hN, ← rank_eq_pos_add_neg hT, hr]
  have h1 : p ≤ #P := by
    have : range p ⊆ P := fun i hi => by
      rw [Finset.mem_range] at hi
      exact mem_filter.2 ⟨Finset.mem_range.2 (by omega), hadm.1 i hi⟩
    simpa using card_le_card this
  have h2 : k - p ≤ #N := by
    have : Ico (n - (k - p)) n ⊆ N := fun i hi => by
      rw [mem_Ico] at hi
      refine mem_filter.2 ⟨Finset.mem_range.2 hi.2, ?_⟩
      have h := hadm.2 (n - 1 - i) (by omega)
      rwa [show n - 1 - (n - 1 - i) = i by omega] at h
    have h := card_le_card this
    rw [Nat.card_Ico] at h
    omega
  have hpP : p = #P := by omega
  refine ⟨hpP, fun s hs => ?_⟩
  have hsc := (mem_powersetCard.1 hs.1)
  -- a set of largest absolute values consists of the nonzero eigenvalues
  have hsub : s ⊆ P ∪ N := by
    intro i hi
    have hin := Finset.mem_range.1 (hsc.1 hi)
    have hne : sortedEig hT i ≠ 0 := by
      intro h0
      have hall : P ∪ N ⊆ s := by
        intro j hj
        by_contra hjs
        have hj' : j ∈ range n ∧ sortedEig hT j ≠ 0 := by
          rcases Finset.mem_union.1 hj with h | h
          exacts [⟨(mem_filter.1 h).1, (mem_filter.1 h).2.ne'⟩, ⟨(mem_filter.1 h).1, (mem_filter.1 h).2.ne⟩]
        have := hs.2 i hi j hj'.1 hjs
        rw [h0, abs_zero] at this
        exact hj'.2 (abs_nonpos_iff.1 this)
      have hcard : #(P ∪ N) = k := by
        rw [card_union_of_disjoint (disjoint_filter.2 fun i _ h1 h2 => lt_asymm h1 h2), hPN]
      have e := eq_of_subset_of_card_le hall (by rw [hcard, hsc.2])
      rw [← e] at hi
      rcases Finset.mem_union.1 hi with h | h
      exacts [(mem_filter.1 h).2.ne' h0, (mem_filter.1 h).2.ne h0]
    rcases lt_or_gt_of_ne hne with h | h
    exacts [Finset.mem_union_right _ (mem_filter.2 ⟨hsc.1 hi, h⟩), Finset.mem_union_left _ (mem_filter.2 ⟨hsc.1 hi, h⟩)]
  have e : s = P ∪ N := eq_of_subset_of_card_le hsub (by
    rw [card_union_of_disjoint (disjoint_filter.2 fun i _ h1 h2 => lt_asymm h1 h2), hPN, hsc.2])
  have e2 : {i ∈ s | 0 < sortedEig hT i} = P := by
    ext i
    rw [e, mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h | h, h'⟩
      exacts [h, absurd h' (lt_asymm (mem_filter.1 h).2)]
    · exact fun h => ⟨Or.inl h, (mem_filter.1 h).2⟩
  rw [e2, hpP]

end General

/-! ### Starts with an invariant span -/

/-- Two solutions of the flow with the same start are equal. -/
lemma flow_unique {n k : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} {Φ Ψ : ℝ → Matrix (Fin n) (Fin k) ℝ}
    (hΦ : IsFlow T Φ) (hΨ : IsFlow T Ψ) (h0 : Φ 0 = Ψ 0) : Φ = Ψ := by
  have hd : ∀ {Φ : ℝ → Matrix (Fin n) (Fin k) ℝ}, IsFlow T Φ → ∀ t, HasDerivAt Φ (vf T (Φ t)) t :=
    fun h t => hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => h t i j
  funext t
  have hcΦ : Continuous Φ := continuous_iff_continuousAt.2 fun t => (hd hΦ t).continuousAt
  have hcΨ : Continuous Ψ := continuous_iff_continuousAt.2 fun t => (hd hΨ t).continuousAt
  set R : ℝ := |t| + 1 with hR
  have hK : IsCompact (Φ '' Set.Icc (-R) R ∪ Ψ '' Set.Icc (-R) R) :=
    (isCompact_Icc.image hcΦ).union (isCompact_Icc.image hcΨ)
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  have hC : ContDiff ℝ 1 fun Φ : Matrix (Fin n) (Fin k) ℝ => vf T Φ := contDiff_vf T
  obtain ⟨L, hL⟩ := hC.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : Matrix (Fin n) (Fin k) ℝ) r) (isCompact_closedBall _ _)
  have hR0 : 0 < R := by positivity
  have h := ODE_solution_unique_of_mem_Icc (v := fun _ => fun Φ => vf T Φ)
    (s := fun _ => Metric.closedBall (0 : Matrix (Fin n) (Fin k) ℝ) r) (K := L) (a := -R) (b := R) (t₀ := 0)
    (f := Φ) (g := Ψ) (fun _ _ => hL) ⟨by linarith, hR0⟩ hcΦ.continuousOn (fun t _ => hd hΦ t)
    (fun u hu => hr (Or.inl ⟨u, Set.Ioo_subset_Icc_self hu, rfl⟩)) hcΨ.continuousOn (fun t _ => hd hΨ t)
    (fun u hu => hr (Or.inr ⟨u, Set.Ioo_subset_Icc_self hu, rfl⟩)) h0
  have h1 := le_abs_self t
  have h2 := neg_abs_le t
  exact h ⟨by linarith, by linarith⟩

/-- **Theorem 3 (iii), starts with an invariant span.** If the columns of `Φ₀` are orthonormal and span a
`T`-invariant subspace, then the constant map is a solution from `Φ₀`, and every solution from `Φ₀` is constant. -/
theorem invariant_start_stays {n k : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} {Φ₀ : Matrix (Fin n) (Fin k) ℝ}
    (h1 : Φ₀ᵀ * Φ₀ = 1) {B : Matrix (Fin k) (Fin k) ℝ} (hB : T * Φ₀ = Φ₀ * B) :
    IsFlow T (fun _ => Φ₀) ∧ ∀ Φ : ℝ → Matrix (Fin n) (Fin k) ℝ, IsFlow T Φ → Φ 0 = Φ₀ → ∀ t, Φ t = Φ₀ := by
  have hvf : vf T Φ₀ = 0 := by
    unfold vf
    rw [Matrix.mul_assoc (Pm Φ₀), hB, ← Matrix.mul_assoc (Pm Φ₀), Pm_mul_self h1, Matrix.zero_mul, Matrix.zero_mul]
  have hc : IsFlow T (fun _ => Φ₀) := fun t => by
    rw [hvf]; exact hasMatDeriv_const _ _
  exact ⟨hc, fun Φ hΦ h0 t => congrFun (flow_unique hΦ hc h0) t⟩

/-! ### Non-vacuity -/

lemma exS_eig : sortedEig exS_herm 0 = 2 ∧ sortedEig exS_herm 1 = 1 := by
  have hs := trace_eq_sum_sorted exS_herm
  have hq := trace_sq_eq exS_herm
  rw [sum_eig_sq exS_herm] at hq
  have h01 := sortedEig_anti exS_herm (i := 0) (j := 1) (by norm_num) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hs hq
  have tr1 : trace exS = 3 := by simp [exS, trace_fin_two]; norm_num
  have tr2 : trace (exS * exS) = 5 := by
    simp [exS, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  rw [tr1] at hs; rw [tr2] at hq
  set a := sortedEig exS_herm 0; set b := sortedEig exS_herm 1
  have hb : b = 3 - a := by linarith
  rw [hb] at hq h01 ⊢
  have : (a - 2) * (a - 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 this with h | h
  · constructor <;> linarith
  · exfalso; linarith

lemma exS_psd : exS.PosSemidef := by
  have e : exS = diagonal ![(1 : ℝ), 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [exS]
  rw [e]
  exact posSemidef_diagonal_iff.2 fun i => by fin_cases i <;> simp

/-- Instance for `cor4_ae_iff` and `cor4_psd`: `T = diag(1, 2)`, `k = 1` is positive semidefinite of rank at least
one with separated `k`-th absolute value `2`, and some orthonormal frame does not reach the maximum. -/
theorem cor4_psd_content : exS.PosSemidef ∧ 1 ≤ exS.rank ∧ KthAbs exS_herm 1 2 ∧ Separated exS_herm 1 2 ∧
    exΦᵀ * exΦ = 1 ∧ fobj exS exΦ < maxSq exS_herm 1 one_le_two := by
  obtain ⟨h0, h1⟩ := exS_eig
  have habs : ∀ i ∈ range 2, (2 : ℝ) ≤ |sortedEig exS_herm i| → i = 0 := by
    intro i hi h
    have : i = 0 ∨ i = 1 := by rw [Finset.mem_range] at hi; omega
    rcases this with rfl | rfl
    · rfl
    · rw [h1, abs_one] at h; norm_num at h
  have e1 : {i ∈ range 2 | (2 : ℝ) < |sortedEig exS_herm i|} = ∅ := by
    rw [filter_eq_empty_iff]
    intro i hi h
    have := habs i hi h.le
    subst this
    rw [h0, abs_two] at h; exact lt_irrefl _ h
  have e2 : {i ∈ range 2 | (2 : ℝ) ≤ |sortedEig exS_herm i|} = {0} := by
    ext i
    rw [mem_filter, Finset.mem_singleton]
    refine ⟨fun h => habs i h.1 h.2, ?_⟩
    rintro rfl
    exact ⟨by simp, by rw [h0, abs_two]⟩
  refine ⟨exS_psd, exS_rank, ⟨by rw [e1]; simp, by rw [e2]; simp⟩, Or.inl (by rw [e2]; simp), exΦ_orth, ?_⟩
  have hf : fobj exS exΦ = 1 := by
    rw [fobj, exS_Q]; simp [trace_fin_one]
  have h := le_maxSq exS_herm (k := 1) one_le_two (s := {0})
    (mem_powersetCard.2 ⟨by simp, by simp⟩)
  rw [sum_singleton, h0] at h
  rw [hf]
  linarith

lemma wT_rank : 1 < wT.rank := by
  have h : wT.det ≠ 0 := by simp [wT, det_fin_two]
  rw [rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h))]
  simp

/-- Instance for `cor4_wrong_sign`, `cor4_wrong_open` and `wrong_sign_exists`: for `T = diag(1, -4/5)`, `k = 1`,
`q = 1`, the starts with `p ≠ q` have positive measure, so the statements about them are not empty. -/
theorem cor4_wrong_content : wT.IsHermitian ∧ 1 ≤ wT.rank ∧ KthAbs wT_herm 1 1 ∧ Separated wT_herm 1 1 ∧
    IsTop wT_herm 1 {0} ∧ #{i ∈ ({0} : Finset ℕ) | 0 < sortedEig wT_herm i} = 1 ∧
    0 < frameLaw one_le_two {Φ : Matrix (Fin 2) (Fin 1) ℝ |
      Φᵀ * Φ = 1 ∧ (Qm wT Φ).det ≠ 0 ∧ posCount wT_herm Φ ≠ 1} := by
  obtain ⟨h0, h1⟩ := wT_eig
  refine ⟨wT_herm, wT_rank.le, wT_kth, wT_sep, wT_top, wT_q, (cor4_wrong_open one_le_two wT_herm 1).2 ?_⟩
  refine wrong_sign_exists wT_herm le_rfl wT_rank ⟨0, two_pos, by rw [h0]; norm_num⟩
    ⟨1, one_lt_two, by rw [h1]; norm_num⟩ 1

/-- `diag(1, -4/5, 0)`. -/
noncomputable def zT : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, -(4 / 5), 0]

/-- The rank condition of `wrong_sign_exists` cannot be weakened to `k ≤ rank T`: `diag(1, -4/5, 0)` has eigenvalues
of both signs and rank `2`, and for `k = 2 < 3` no orthonormal frame with nonsingular predictor has `p ≠ 1`, while
some orthonormal frame has a nonsingular predictor. -/
theorem wrong_sign_needs_rank (hI : CauchyInterlacing) : ∃ hT : zT.IsHermitian, zT.rank = 2 ∧
    (∀ Φ : Matrix (Fin 3) (Fin 2) ℝ, Φᵀ * Φ = 1 → (Qm zT Φ).det ≠ 0 → posCount hT Φ = 1) ∧
    ∃ Φ : Matrix (Fin 3) (Fin 2) ℝ, Φᵀ * Φ = 1 ∧ (Qm zT Φ).det ≠ 0 := by
  have hT : zT.IsHermitian := by
    show zTᴴ = zT
    rw [conjTranspose_eq_transpose_of_trivial, zT, diagonal_transpose]
  have hr : zT.rank = 2 := by
    rw [zT, rank_diagonal, Fintype.card_subtype]
    have e : ({i | (![1, -(4 / 5), 0] : Fin 3 → ℝ) i ≠ 0} : Finset (Fin 3)) = {0, 1} := by
      ext i; fin_cases i <;> simp
    rw [e]; rfl
  have hex : ∃ Φ : Matrix (Fin 3) (Fin 2) ℝ, Φᵀ * Φ = 1 ∧ (Qm zT Φ).det ≠ 0 := by
    refine ⟨!![1, 0; 0, 1; 0, 0], ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    · have e : Qm zT !![1, 0; 0, 1; 0, 0] = !![1, 0; 0, -(4 / 5)] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Qm, zT, Matrix.mul_apply, Fin.sum_univ_three]
      rw [e, det_fin_two_of]; norm_num
  refine ⟨hT, hr, fun Φ hΦ hdet => ?_, hex⟩
  rw [(no_wrong_sign_of_rank_eq hI (by norm_num) hT hr Φ hΦ hdet).1]
  have h := sum_eig_fun hT (fun x => if 0 < x then (1 : ℝ) else 0)
  rw [sum_boole, sum_boole] at h
  have h' : #{i | 0 < hT.eigenvalues i} = #{i ∈ range 3 | 0 < sortedEig hT i} := by exact_mod_cast h
  rw [← h']
  have hroots : (univ : Finset (Fin 3)).val.map hT.eigenvalues = univ.val.map (![1, -(4 / 5), 0] : Fin 3 → ℝ) := by
    have h1 := hT.roots_charpoly_eq_eigenvalues
    have e : zT.charpoly = ∏ i, (Polynomial.X - Polynomial.C ((![1, -(4 / 5), 0] : Fin 3 → ℝ) i)) :=
      charpoly_diagonal _
    rw [e, Polynomial.roots_prod _ _ (prod_ne_zero_iff.2 fun i _ => Polynomial.X_sub_C_ne_zero _)] at h1
    simpa only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, RCLike.ofReal_real_eq_id, Function.id_comp]
      using h1.symm
  have h2 := congrArg (Multiset.countP fun x : ℝ => 0 < x) hroots
  rw [Multiset.countP_map, Multiset.countP_map] at h2
  have h3 : #{i | 0 < hT.eigenvalues i} = #{i | 0 < (![1, -(4 / 5), 0] : Fin 3 → ℝ) i} := h2
  have e : ({i | 0 < (![1, -(4 / 5), 0] : Fin 3 → ℝ) i} : Finset (Fin 3)) = {0} := by
    ext i; fin_cases i <;> norm_num
  rw [h3, e, card_singleton]

/-- Instance for `invariant_start_stays`: for `T = diag(1, 2)` the frame `e₁` spans an invariant subspace that is not
a local maximum of `f`, has a nonsingular predictor, and the solution stays there. -/
theorem invariant_start_content : exΦᵀ * exΦ = 1 ∧ exS * exΦ = exΦ * diagonal ![(1 : ℝ)] ∧ (Qm exS exΦ).det ≠ 0 ∧
    UnstablePair exS exΦ :=
  ⟨exΦ_orth, exS_inv, unstable_start.2.2.2.1, unstable_start.2.2.2.2⟩

end SelfPred
