import LatentRotation.RootMeanSquare

/-!
# Proposition 3: a test before the rotation is known

With respect to `h = Q z` the Jacobian is `D z * Qᵀ` (`jac_rotated` in `Worlds.lean`), and the matrices
`H_r = energy μ (fun z => D z * Qᵀ) r` can be computed without knowing `Q`. The norm of a matrix is its operator norm.
-/

open MeasureTheory ProbabilityTheory Matrix Finset WithLp
open scoped Matrix.Norms.L2Operator

namespace LatentRotation

variable {Ω R K : Type*} [MeasurableSpace Ω] [Fintype R] [Fintype K] [DecidableEq K]

/-- The smallest nonzero eigenvalue. -/
noncomputable def minEig (H : Matrix K K ℝ) : ℝ := sInf {t | t ∈ spectrum ℝ H ∧ t ≠ 0}

omit [DecidableEq K] in
theorem ip (x y : K → ℝ) : inner ℝ (toLp 2 x) (toLp 2 y) = ∑ i, x i * y i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

omit [DecidableEq K] in
theorem nm (x : K → ℝ) : ‖toLp 2 x‖ = √(∑ i, x i ^ 2) := by
  rw [EuclideanSpace.norm_eq]; simp

/-- A symmetric matrix enlarges the component of `w` along a unit vector orthogonal to its kernel at least by its
smallest nonzero eigenvalue. -/
theorem spectral_lower {H : Matrix K K ℝ} (hH : H.IsHermitian) {lam : ℝ} (h0 : 0 ≤ lam)
    (hl : ∀ j, hH.eigenvalues j ≠ 0 → lam ≤ |hH.eigenvalues j|) {a : K → ℝ} (ha : ∑ i, a i ^ 2 = 1)
    (hker : ∀ x, H *ᵥ x = 0 → ∑ i, x i * a i = 0) (w : K → ℝ) :
    lam * |∑ i, a i * w i| ≤ ‖toLp 2 (H *ᵥ w)‖ := by
  set b := hH.eigenvectorBasis with hb
  have hbe : ∀ j, b j = toLp 2 (b j).ofLp := fun _ => rfl
  have h1 : ∀ j, inner ℝ (b j) (toLp 2 (H *ᵥ w)) = hH.eigenvalues j * inner ℝ (b j) (toLp 2 w) := by
    intro j
    have hs : ∀ p q, H p q = H q p := fun p q => by simpa using hH.apply q p
    have hv : ∀ q, ∑ p, H q p * b j p = hH.eigenvalues j * b j q := fun q => by
      simpa [mulVec, dotProduct] using congrFun (hH.mulVec_eigenvectorBasis j) q
    rw [hbe j, ip, ip]
    simp only [mulVec, dotProduct, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    have : ∑ p, (b j).ofLp p * (H p q * w q) = (∑ p, H q p * b j p) * w q := by
      rw [sum_mul]; exact sum_congr rfl fun p _ => by rw [hs p q]; ring
    rw [this, hv q]; ring
  have h2 : ∀ j, lam * |inner ℝ (toLp 2 a) (b j) * inner ℝ (b j) (toLp 2 w)|
      ≤ |inner ℝ (toLp 2 a) (b j)| * |inner ℝ (b j) (toLp 2 (H *ᵥ w))| := by
    intro j
    rw [h1, abs_mul, abs_mul]
    by_cases he : hH.eigenvalues j = 0
    · have hz : H *ᵥ (b j).ofLp = 0 := by rw [hb, hH.mulVec_eigenvectorBasis j, he, zero_smul]
      have : inner ℝ (toLp 2 a) (b j) = 0 := by
        rw [hbe j, ip, ← hker _ hz]; exact sum_congr rfl fun _ _ => mul_comm _ _
      simp [this]
    · have := mul_le_mul_of_nonneg_right (hl j he)
        (mul_nonneg (abs_nonneg (inner ℝ (toLp 2 a) (b j))) (abs_nonneg (inner ℝ (b j) (toLp 2 w))))
      linarith
  have h3 : ∑ j, |inner ℝ (toLp 2 a) (b j)| * |inner ℝ (b j) (toLp 2 (H *ᵥ w))| ≤ ‖toLp 2 (H *ᵥ w)‖ := by
    have hc := sum_mul_sq_le_sq_mul_sq univ (fun j => |inner ℝ (toLp 2 a) (b j)|)
      fun j => |inner ℝ (b j) (toLp 2 (H *ᵥ w))|
    have e1 : ∑ j, |inner ℝ (toLp 2 a) (b j)| ^ 2 = 1 := by
      have := b.sum_sq_norm_inner_right (toLp 2 a)
      rw [nm, ha, Real.sqrt_one, one_pow] at this
      rw [← this]
      exact sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, real_inner_comm]
    have e2 : ∑ j, |inner ℝ (b j) (toLp 2 (H *ᵥ w))| ^ 2 = ‖toLp 2 (H *ᵥ w)‖ ^ 2 := b.sum_sq_norm_inner_right _
    rw [e1, e2, one_mul] at hc
    exact abs_le_of_sq_le_sq' hc (norm_nonneg _) |>.2
  rw [← ip, ← b.sum_inner_mul_inner]
  refine le_trans ?_ h3
  calc lam * |∑ j, inner ℝ (toLp 2 a) (b j) * inner ℝ (b j) (toLp 2 w)|
      ≤ lam * ∑ j, |inner ℝ (toLp 2 a) (b j) * inner ℝ (b j) (toLp 2 w)| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) h0
    _ ≤ _ := by rw [mul_sum]; exact sum_le_sum fun j _ => h2 j

variable {μ : Measure Ω} {D : Ω → Matrix R K ℝ} {Q : Matrix K K ℝ}

theorem rotated_apply (D : Ω → Matrix R K ℝ) (Q : Matrix K K ℝ) (z : Ω) (r : R) (i : K) :
    (D z * Qᵀ) r i = ∑ k, D z r k * Q i k := by
  simp [Matrix.mul_apply]

theorem sqInt_rotated (h : SqInt μ D) (Q : Matrix K K ℝ) : SqInt μ fun z => D z * Qᵀ := fun r i => by
  simp_rw [rotated_apply]
  exact memLp_finsetSum _ fun k _ => by simpa only [mul_comm] using (h r k).const_mul (Q i k)

theorem energy_rotated (h : SqInt μ D) (Q : Matrix K K ℝ) (r : R) :
    energy μ (fun z => D z * Qᵀ) r = Q * energy μ D r * Qᵀ := by
  ext i j
  have h1 : energy μ (fun z => D z * Qᵀ) r i j = ∑ k, ∑ l, Q i k * Q j l * energy μ D r k l := by
    rw [← int_bilin h]
    exact integral_congr_ae (ae_of_all _ fun z => by simp only [rotated_apply])
  rw [h1, sum_comm]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_mul]
  exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => by ring

theorem energy_posSemidef (h : SqInt μ D) (r : R) : (energy μ D r).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext k l; simpa using (energy_isGram h r).symm l k
  · have := (energy_isGram h r).nonneg x
    have e : star x ⬝ᵥ (energy μ D r *ᵥ x) = quad (energy μ D r) x := by
      simp only [quad, dotProduct, mulVec, mul_sum, star_trivial]
      exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
    rwa [e]

theorem minEig_pos {H : Matrix K K ℝ} (hH : H.PosSemidef) (h0 : H ≠ 0) :
    0 < minEig H ∧ ∀ j, hH.1.eigenvalues j ≠ 0 → minEig H ≤ |hH.1.eigenvalues j| := by
  have hf : {t | t ∈ spectrum ℝ H ∧ t ≠ 0}.Finite := H.finite_real_spectrum.subset fun t ht => ht.1
  have hn : {t | t ∈ spectrum ℝ H ∧ t ≠ 0}.Nonempty := by
    by_contra hn
    refine h0 (hH.1.eigenvalues_eq_zero_iff.1 (funext fun j => ?_))
    by_contra hj
    exact hn ⟨_, hH.1.eigenvalues_mem_spectrum_real j, hj⟩
  constructor
  · have hm := hn.csInf_mem hf
    have h1 : minEig H ∈ spectrum ℝ H := hm.1
    have h2 : minEig H ≠ 0 := hm.2
    rw [hH.1.spectrum_real_eq_range_eigenvalues] at h1
    obtain ⟨j, hj⟩ := h1
    exact lt_of_le_of_ne (hj ▸ hH.eigenvalues_nonneg j) h2.symm
  · exact fun j hj => (csInf_le hf.bddBelow ⟨hH.1.eigenvalues_mem_spectrum_real j, hj⟩).trans (le_abs_self _)

/-- The estimate for one row in which `k` is active and `l` is not. -/
theorem offdiag_row (h : SqInt μ D) (h2 : A2 μ D) (hQ : Q ∈ orthogonalGroup K ℝ) {r : R} {k l : K}
    (hk : Active μ D r k) (hl : ¬ Active μ D r l) (s : R) :
    energy μ (fun z => D z * Qᵀ) r ≠ 0 ∧ |energy μ D s k l| ≤
      ‖energy μ (fun z => D z * Qᵀ) r * energy μ (fun z => D z * Qᵀ) s
        - energy μ (fun z => D z * Qᵀ) s * energy μ (fun z => D z * Qᵀ) r‖ / minEig (energy μ (fun z => D z * Qᵀ) r) := by
  have hQ1 : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' _ _).1 hQ
  have hHQ : ∀ r, energy μ (fun z => D z * Qᵀ) r * Q = Q * energy μ D r := fun r => by
    rw [energy_rotated h, Matrix.mul_assoc, hQ1, Matrix.mul_one]
  have hb := sqInt_rotated h Q
  set H := energy μ (fun z => D z * Qᵀ) with hHdef
  have hP : (H r).PosSemidef := energy_posSemidef hb r
  have hne : H r ≠ 0 := by
    intro h0
    have h1 := hHQ r
    rw [h0, Matrix.zero_mul] at h1
    have h3 : energy μ D r = 0 := by
      rw [← Matrix.one_mul (energy μ D r), ← hQ1, Matrix.mul_assoc, ← h1, Matrix.mul_zero]
    unfold Active at hk
    rw [h3] at hk
    exact lt_irrefl _ hk
  refine ⟨hne, ?_⟩
  obtain ⟨hpos, hle⟩ := minEig_pos hP hne
  rw [le_div_iff₀ hpos, mul_comm _ (minEig (H r))]
  have hl0 := (not_active_iff h r l).1 hl
  -- the kernel of `H r` is orthogonal to column `k` of `Q`
  have hker : ∀ x, H r *ᵥ x = 0 → ∑ i, x i * Q i k = 0 := by
    intro x hx
    have q0 : quad (H r) x = 0 := by
      have : quad (H r) x = ∑ i, x i * (H r *ᵥ x) i := by
        simp only [quad, mulVec, dotProduct, mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      rw [this, hx]; simp
    set y : K → ℝ := fun j => ∑ i, x i * Q i j with hy
    have hDy : ∀ z, ∑ i, (D z * Qᵀ) r i * x i = ∑ j, D z r j * y j := fun z => by
      simp_rw [rotated_apply, hy, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [hHdef, ← int_sq hb] at q0
    have hm : MemLp (fun z => ∑ i, (D z * Qᵀ) r i * x i) 2 μ :=
      memLp_finsetSum _ fun i _ => by simpa only [mul_comm] using (hb r i).const_mul (x i)
    rw [integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _) hm.integrable_sq] at q0
    classical
    have hc := h2 r (fun j => if Active μ D r j then y j else 0) (fun j hj => if_neg hj) (by
      have hin : ∀ᵐ z ∂μ, ∀ j, ¬ Active μ D r j → D z r j = 0 := by
        refine ae_all_iff.2 fun j => ?_
        by_cases hj : Active μ D r j
        · exact ae_of_all _ fun z hn => absurd hj hn
        · exact (ae_zero h ((not_active_iff h r j).1 hj)).mono fun z hz _ => hz
      filter_upwards [q0, hin] with z hz hz2
      have hz1 : ∑ j, D z r j * y j = 0 := by
        rw [← hDy z]; exact pow_eq_zero_iff two_ne_zero |>.1 hz
      rw [← hz1]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : Active μ D r j
      · rw [if_pos hj]
      · rw [if_neg hj, hz2 j hj]; ring)
    have := congrFun hc k
    simpa only [if_pos hk, Pi.zero_apply] using this
  have hsp := spectral_lower hP.1 hpos.le hle (a := fun i => Q i k) (col_sq hQ k) hker (H s *ᵥ fun i => Q i l)
  have e1 : ∑ i, Q i k * (H s *ᵥ fun i => Q i l) i = energy μ D s k l := by
    have h3 : Qᵀ * (H s * Q) = energy μ D s := by rw [hHQ, ← Matrix.mul_assoc, hQ1, Matrix.one_mul]
    rw [← h3]
    simp [Matrix.mul_apply, mulVec, dotProduct]
  have e2 : (H r *ᵥ fun i => Q i l) = 0 := by
    funext i
    have h3 : (H r * Q) i l = (Q * energy μ D r) i l := by rw [hHQ]
    have h4 : (H r *ᵥ fun i => Q i l) i = (H r * Q) i l := by simp [Matrix.mul_apply, mulVec, dotProduct]
    rw [h4, h3, Matrix.mul_apply]
    exact sum_eq_zero fun j _ => by
      rw [(energy_isGram h r).symm j l, (energy_isGram h r).zero l j hl0, mul_zero]
  have e3 : (H r * H s - H s * H r) *ᵥ (fun i => Q i l) = H r *ᵥ (H s *ᵥ fun i => Q i l) := by
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e2, mulVec_zero, sub_zero]
  rw [e1, ← e3] at hsp
  refine hsp.trans ?_
  have h5 := l2_opNorm_mulVec (H r * H s - H s * H r) (toLp 2 fun i => Q i l)
  have h6 : ‖(toLp 2 fun i => Q i l : EuclideanSpace ℝ K)‖ = 1 := by rw [nm, col_sq hQ l, Real.sqrt_one]
  rw [h6, mul_one] at h5
  exact h5

/-- **Proposition 3**, bound: `|(G_s)_kl| ≤ max_r ‖H_r H_s - H_s H_r‖ / λ_r` for `k ≠ l`, with the maximum over the
nonzero `H_r` and `λ_r` the smallest nonzero eigenvalue of `H_r`. -/
theorem offdiag_le (h : SqInt μ D) (h1 : A1 μ D) (h2 : A2 μ D) (hQ : Q ∈ orthogonalGroup K ℝ) (s : R) {k l : K}
    (hkl : k ≠ l) :
    |energy μ D s k l| ≤ ⨆ r : {r // energy μ (fun z => D z * Qᵀ) r ≠ 0},
      ‖energy μ (fun z => D z * Qᵀ) r * energy μ (fun z => D z * Qᵀ) s
        - energy μ (fun z => D z * Qᵀ) s * energy μ (fun z => D z * Qᵀ) r‖ / minEig (energy μ (fun z => D z * Qᵀ) r) := by
  have hr : ∃ r, ¬ (Active μ D r k ↔ Active μ D r l) := by
    by_contra hn
    push Not at hn
    exact hkl (h1 k l hn)
  obtain ⟨r, hr⟩ := hr
  have hbd := (Set.finite_range fun r : {r // energy μ (fun z => D z * Qᵀ) r ≠ 0} =>
    ‖energy μ (fun z => D z * Qᵀ) r * energy μ (fun z => D z * Qᵀ) s
      - energy μ (fun z => D z * Qᵀ) s * energy μ (fun z => D z * Qᵀ) r‖
        / minEig (energy μ (fun z => D z * Qᵀ) r)).bddAbove
  by_cases hk : Active μ D r k
  · have hl : ¬ Active μ D r l := fun hl => hr ⟨fun _ => hl, fun _ => hk⟩
    obtain ⟨hne, hle⟩ := offdiag_row h h2 hQ hk hl s
    exact hle.trans (le_ciSup hbd ⟨r, hne⟩)
  · have hl : Active μ D r l := by
      by_contra hl
      exact hr ⟨fun h => absurd h hk, fun h => absurd h hl⟩
    obtain ⟨hne, hle⟩ := offdiag_row h h2 hQ hl hk s
    rw [(energy_isGram h s).symm k l]
    exact hle.trans (le_ciSup hbd ⟨r, hne⟩)

/-- **Proposition 3**, test: under (A1) and (A2) all `G_r` are diagonal if and only if the matrices `H_r` commute. -/
theorem diagonal_iff_commute (h : SqInt μ D) (h1 : A1 μ D) (h2 : A2 μ D) (hQ : Q ∈ orthogonalGroup K ℝ) :
    (∀ r k l, k ≠ l → energy μ D r k l = 0) ↔
      ∀ r s, energy μ (fun z => D z * Qᵀ) r * energy μ (fun z => D z * Qᵀ) s
        = energy μ (fun z => D z * Qᵀ) s * energy μ (fun z => D z * Qᵀ) r := by
  constructor
  · intro hd r s
    have hdg : ∀ r, energy μ D r = diagonal fun k => energy μ D r k k := fun r => by
      ext k l
      by_cases hkl : k = l
      · subst hkl; simp
      · rw [hd r k l hkl, diagonal_apply_ne _ hkl]
    have hc : energy μ D r * energy μ D s = energy μ D s * energy μ D r := by
      rw [hdg r, hdg s, diagonal_mul_diagonal, diagonal_mul_diagonal]
      exact congrArg diagonal (funext fun k => mul_comm _ _)
    have hQ1 : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' _ _).1 hQ
    have hm : ∀ A B : Matrix K K ℝ, Q * A * Qᵀ * (Q * B * Qᵀ) = Q * (A * B) * Qᵀ := fun A B => by
      calc Q * A * Qᵀ * (Q * B * Qᵀ) = Q * A * (Qᵀ * Q) * B * Qᵀ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hQ1, Matrix.mul_one, Matrix.mul_assoc Q A B]
    rw [energy_rotated h, energy_rotated h, hm, hm, hc]
  · intro hc r k l hkl
    have hb := offdiag_le h h1 h2 hQ r hkl
    have h0 : (⨆ r' : {r // energy μ (fun z => D z * Qᵀ) r ≠ 0},
      ‖energy μ (fun z => D z * Qᵀ) r' * energy μ (fun z => D z * Qᵀ) r
        - energy μ (fun z => D z * Qᵀ) r * energy μ (fun z => D z * Qᵀ) r'‖
          / minEig (energy μ (fun z => D z * Qᵀ) r')) = 0 := by
      have : ∀ r' : {r // energy μ (fun z => D z * Qᵀ) r ≠ 0},
        ‖energy μ (fun z => D z * Qᵀ) r' * energy μ (fun z => D z * Qᵀ) r
          - energy μ (fun z => D z * Qᵀ) r * energy μ (fun z => D z * Qᵀ) r'‖
            / minEig (energy μ (fun z => D z * Qᵀ) r') = 0 := fun r' => by
        rw [hc, sub_self, norm_zero, zero_div]
      simp_rw [this]
      exact Real.iSup_const_zero
    exact abs_nonpos_iff.1 (hb.trans h0.le)

end LatentRotation
