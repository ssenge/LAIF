import LatentRotation.Growth

/-! # Theorem 4: small correlations and noise -/

open MeasureTheory ProbabilityTheory Matrix Finset WithLp
open scoped Matrix.Norms.L2Operator

namespace LatentRotation

variable {Ω R K : Type*} [MeasurableSpace Ω] [Fintype R] [Fintype K] [DecidableEq K]

/-- `a_rk = ((G_r)_kk)^(1/2)`. -/
noncomputable def amp (μ : Measure Ω) (D : Ω → Matrix R K ℝ) (r : R) (k : K) : ℝ := √(energy μ D r k k)

/-- The matrix of the correlations `(G_r)_kl / (a_rk a_rl)`, `k ≠ l`, with zeros on the diagonal. Rows and columns of
latents that are not active are zero. -/
noncomputable def corr (G : Matrix K K ℝ) : Matrix K K ℝ :=
  Matrix.of fun k l => if k = l then 0 else G k l / (√(G k k) * √(G l l))

/-- `κ_r`, the operator norm of the matrix of correlations. -/
noncomputable def kap (μ : Measure Ω) (D : Ω → Matrix R K ℝ) (r : R) : ℝ := ‖corr (energy μ D r)‖

/-- `Σ_kl x_k y_l C_kl`. -/
def bil (C : Matrix K K ℝ) (x y : K → ℝ) : ℝ := ∑ k, ∑ l, x k * y l * C k l

theorem bil_le (C : Matrix K K ℝ) (x y : K → ℝ) : |bil C x y| ≤ ‖C‖ * √(∑ k, x k ^ 2) * √(∑ k, y k ^ 2) := by
  have hn : ∀ x : K → ℝ, ‖toLp 2 x‖ = √(∑ i, x i ^ 2) := fun x => by rw [EuclideanSpace.norm_eq]; simp
  have e : bil C x y = inner ℝ (toLp 2 x) (toLp 2 (C *ᵥ y)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [bil, dotProduct, mulVec, star_trivial, sum_mul]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  have h1 : ‖toLp 2 (C *ᵥ y)‖ ≤ ‖C‖ * ‖toLp 2 y‖ := l2_opNorm_mulVec C (toLp 2 y)
  rw [e, ← hn, ← hn]
  calc _ ≤ ‖toLp 2 x‖ * ‖toLp 2 (C *ᵥ y)‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖toLp 2 x‖ * (‖C‖ * ‖toLp 2 y‖) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = _ := by ring

/-- The quadratic form splits into the part without correlations and the correlations. -/
theorem quad_split {G : Matrix K K ℝ} (hG : IsGram G) (u : K → ℝ) :
    quad G u = ∑ k, u k ^ 2 * √(G k k) ^ 2 + bil (corr G) (fun k => √(G k k) * u k) fun k => √(G k k) * u k := by
  have h : ∀ k l, u k * u l * G k l = (if k = l then u k ^ 2 * √(G k k) ^ 2 else 0)
      + √(G k k) * u k * (√(G l l) * u l) * corr G k l := by
    intro k l
    simp only [corr, Matrix.of_apply]
    split_ifs with hkl
    · subst hkl; rw [Real.sq_sqrt (hG.diag k)]; ring
    · by_cases h1 : G k k = 0
      · rw [hG.zero k l h1]; simp
      by_cases h2 : G l l = 0
      · rw [hG.symm k l, hG.zero l k h2]; simp
      have h3 : √(G k k) ≠ 0 := (Real.sqrt_pos.2 (lt_of_le_of_ne (hG.diag k) (Ne.symm h1))).ne'
      have h4 : √(G l l) ≠ 0 := (Real.sqrt_pos.2 (lt_of_le_of_ne (hG.diag l) (Ne.symm h2))).ne'
      field_simp
      ring
  unfold quad bil
  simp_rw [h, sum_add_distrib, sum_ite_eq, mem_univ, if_true]

theorem sum_sqrt_le {x : K → ℝ} (hx : ∀ i, 0 ≤ x i) : ∑ i, √(x i) ≤ √(Fintype.card K) * √(∑ i, x i) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.le_sqrt_of_sq_le ?_
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset K)) (f := fun i => √(x i))
  simpa only [Real.sq_sqrt (hx _), card_univ] using h

section

variable {G : R → Matrix K K ℝ} (hG : ∀ r, IsGram (G r)) {U : Matrix K K ℝ} (hU : U ∈ orthogonalGroup K ℝ)
include hG hU

/-- Correlations lower the criterion by at most `d^(1/2) Σ_r κ_r (Σ_k a_rk²)^(1/2)`. -/
theorem crit_lower : F0 (fun r k => √(G r k k)) U
    ≤ crit G U + √(Fintype.card K) * ∑ r, ‖corr (G r)‖ * √(∑ k, √(G r k k) ^ 2) := by
  unfold F0 crit
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  set κ := ‖corr (G r)‖ with hκ
  have hκ0 : 0 ≤ κ := norm_nonneg _
  have h1 : ∀ i, √(∑ k, U k i ^ 2 * √(G r k k) ^ 2)
      ≤ √(quad (G r) fun k => U k i) + κ * √(∑ k, U k i ^ 2 * √(G r k k) ^ 2) := by
    intro i
    set X := ∑ k, U k i ^ 2 * √(G r k k) ^ 2 with hX
    have hX0 : 0 ≤ X := sum_nonneg fun k _ => by positivity
    have hb := bil_le (corr (G r)) (fun k => √(G r k k) * U k i) fun k => √(G r k k) * U k i
    have e : ∑ k, (√(G r k k) * U k i) ^ 2 = X := sum_congr rfl fun k _ => by ring
    rw [e, mul_assoc, Real.mul_self_sqrt hX0] at hb
    have hs := quad_split (hG r) fun k => U k i
    have h2 : (1 - κ) * X ≤ quad (G r) fun k => U k i := by
      rw [hs]; linarith [(abs_le.1 hb).1]
    by_cases hκ1 : 1 ≤ κ
    · nlinarith [Real.sqrt_nonneg X, Real.sqrt_nonneg (quad (G r) fun k => U k i)]
    · push Not at hκ1
      have h3 : (1 - κ) * √X ≤ √(quad (G r) fun k => U k i) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [mul_pow, Real.sq_sqrt hX0]
        refine le_trans ?_ h2
        nlinarith [mul_nonneg (mul_nonneg hκ0 (sub_nonneg.2 hκ1.le)) hX0]
      linarith
  have h2 : ∑ i, √(∑ k, U k i ^ 2 * √(G r k k) ^ 2) ≤ √(Fintype.card K) * √(∑ k, √(G r k k) ^ 2) := by
    refine (sum_sqrt_le fun i => sum_nonneg fun k _ => by positivity).trans (le_of_eq ?_)
    rw [sum_comm]
    simp_rw [← sum_mul, row_sq hU, one_mul]
  calc _ ≤ ∑ i, (√(quad (G r) fun k => U k i) + κ * √(∑ k, U k i ^ 2 * √(G r k k) ^ 2)) := sum_le_sum fun i _ => h1 i
    _ = ∑ i, √(quad (G r) fun k => U k i) + κ * ∑ i, √(∑ k, U k i ^ 2 * √(G r k k) ^ 2) := by
        rw [sum_add_distrib, mul_sum]
    _ ≤ ∑ i, √(quad (G r) fun k => U k i) + κ * (√(Fintype.card K) * √(∑ k, √(G r k k) ^ 2)) := by gcongr
    _ = _ := by ring

omit hU in
/-- Near a permutation the correlations change the criterion by at most `3 d^(3/2) τ Σ_r κ_r max_k a_rk`. -/
theorem crit_near (σ : Equiv.Perm K) {τ : ℝ} (hτ : 0 ≤ τ) (h : ∀ k i, k ≠ σ i → |U k i| ≤ τ) :
    F0 (fun r k => √(G r k k)) U ≤ crit G U
      + 3 * (Fintype.card K * √(Fintype.card K)) * τ * ∑ r, ‖corr (G r)‖ * ⨆ k, √(G r k k) := by
  unfold F0 crit
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  set κ := ‖corr (G r)‖ with hκ
  set A := ⨆ k, √(G r k k) with hA
  have hκ0 : 0 ≤ κ := norm_nonneg _
  have hA0 : 0 ≤ A := Real.iSup_nonneg fun k => Real.sqrt_nonneg _
  have hAk : ∀ k, √(G r k k) ≤ A := fun k => le_ciSup (Set.finite_range fun k => √(G r k k)).bddAbove k
  have h1 : ∀ i, √(∑ k, U k i ^ 2 * √(G r k k) ^ 2)
      ≤ √(quad (G r) fun k => U k i) + 3 * κ * (A * (√(Fintype.card K) * τ)) := by
    intro i
    set X := ∑ k, U k i ^ 2 * √(G r k k) ^ 2 with hX
    have hX0 : 0 ≤ X := sum_nonneg fun k _ => by positivity
    set p : K → ℝ := fun k => √(G r k k) * U k i with hp
    have hpX : ∑ k, p k ^ 2 = X := sum_congr rfl fun k _ => by simp only [hp]; ring
    set e : K → ℝ := fun k => if k = σ i then p k else 0 with he
    set v : K → ℝ := fun k => if k = σ i then 0 else p k with hv
    have hev : p = fun k => e k + v k := by
      funext k; simp only [he, hv]; split_ifs <;> ring
    have hsplit : bil (corr (G r)) p p = bil (corr (G r)) e v + bil (corr (G r)) v e + bil (corr (G r)) v v := by
      have h0 : bil (corr (G r)) e e = 0 := by
        refine sum_eq_zero fun k _ => sum_eq_zero fun l _ => ?_
        simp only [he]
        by_cases hk : k = σ i
        · by_cases hl : l = σ i
          · rw [hk, hl]; simp [corr]
          · rw [if_neg hl]; ring
        · rw [if_neg hk]; ring
      have h2 : bil (corr (G r)) p p = bil (corr (G r)) e e + (bil (corr (G r)) e v + bil (corr (G r)) v e
          + bil (corr (G r)) v v) := by
        conv_lhs => rw [hev]
        unfold bil
        simp_rw [← sum_add_distrib]
        exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
      rw [h2, h0, zero_add]
    set w := √(∑ k, v k ^ 2) with hw
    have hw0 : 0 ≤ w := Real.sqrt_nonneg _
    have hwX : w ≤ √X := Real.sqrt_le_sqrt (by
      rw [← hpX]
      refine sum_le_sum fun k _ => ?_
      simp only [hv]; split_ifs
      · rw [zero_pow two_ne_zero]; positivity
      · exact le_rfl)
    have heX : √(∑ k, e k ^ 2) ≤ √X := Real.sqrt_le_sqrt (by
      rw [← hpX]
      refine sum_le_sum fun k _ => ?_
      simp only [he]; split_ifs
      · exact le_rfl
      · rw [zero_pow two_ne_zero]; positivity)
    have hwτ : w ≤ A * (√(Fintype.card K) * τ) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      calc ∑ k, v k ^ 2 ≤ ∑ _k : K, A ^ 2 * τ ^ 2 := sum_le_sum fun k _ => by
            simp only [hv]
            split_ifs with hk
            · rw [zero_pow two_ne_zero]; positivity
            · simp only [hp]
              rw [mul_pow]
              refine mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hAk k) 2) ?_ (sq_nonneg _) (sq_nonneg _)
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (h k i hk) 2
        _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
    have hy : |bil (corr (G r)) p p| ≤ 3 * κ * w * √X := by
      have b1 : |bil (corr (G r)) e v| ≤ κ * √X * w := (bil_le _ e v).trans (by gcongr)
      have b2 : |bil (corr (G r)) v e| ≤ κ * w * √X := (bil_le _ v e).trans (by gcongr)
      have b3 : |bil (corr (G r)) v v| ≤ κ * w * √X := (bil_le _ v v).trans (by gcongr)
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      have := abs_add_le (bil (corr (G r)) e v) (bil (corr (G r)) v e)
      nlinarith
    have hq := quad_split (hG r) fun k => U k i
    have hq0 := (hG r).nonneg fun k => U k i
    set Y := quad (G r) fun k => U k i with hY
    have hc : √X ≤ √Y + 3 * κ * w := by
      by_contra hn
      push Not at hn
      have s1 := Real.sq_sqrt hX0
      have s2 := Real.sq_sqrt hq0
      have s3 := Real.sqrt_nonneg X
      have s4 := Real.sqrt_nonneg Y
      have s5 : 0 ≤ 3 * κ * w := by positivity
      have s6 : X - Y ≤ 3 * κ * w * √X := by
        have : Y = X + bil (corr (G r)) p p := hq
        linarith [(abs_le.1 hy).1]
      -- `(√X - √Y) √X ≤ X - Y`
      have s7 : 0 < √X := by linarith
      nlinarith [mul_pos (sub_pos.2 hn) s7, mul_nonneg s4 (sub_nonneg.2 (by linarith : √Y ≤ √X))]
    refine hc.trans ?_
    gcongr
  calc _ ≤ ∑ i, (√(quad (G r) fun k => U k i) + 3 * κ * (A * (√(Fintype.card K) * τ))) := sum_le_sum fun i _ => h1 i
    _ = _ := by rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]; ring

omit hU in
/-- Theorem 4 (a) for matrices. -/
theorem crit_robust (h : 11 * (Fintype.card K : ℝ) ^ (3 / 2 : ℝ) * ∑ r, ‖corr (G r)‖ * ⨆ k, √(G r k k)
    < sig fun r k => √(G r k k)) : Correct (crit G) := by
  set a : R → K → ℝ := fun r k => √(G r k k) with ha
  set d : ℝ := (Fintype.card K : ℝ) with hd
  set S := ∑ r, ‖corr (G r)‖ * ⨆ k, √(G r k k) with hS
  have ha0 : ∀ r k, 0 ≤ a r k := fun r k => Real.sqrt_nonneg _
  have hS0 : 0 ≤ S := sum_nonneg fun r _ =>
    mul_nonneg (norm_nonneg _) (Real.iSup_nonneg fun k => Real.sqrt_nonneg _)
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hpow : d ^ (3 / 2 : ℝ) = d * √d := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hd0 (by norm_num), Real.rpow_one]
  rw [hpow] at h
  have hs : 0 < sig a := lt_of_le_of_lt (by positivity) h
  have hne : Nonempty K := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have : sig a = 0 := Real.iInf_of_isEmpty _
    exact hs.ne' this
  have hd1 : 1 ≤ d := by rw [hd]; exact_mod_cast Fintype.card_pos
  have hsd : 1 ≤ √d := Real.one_le_sqrt.2 hd1
  have h1v : ∀ V : Matrix K K ℝ, IsSignedPerm V → crit G V = ∑ r, ∑ i, a r i := fun V hV => crit_signed G hV
  have key : ∀ V ∈ orthogonalGroup K ℝ, crit G V ≤ ∑ r, ∑ i, a r i → IsSignedPerm V := by
    intro V hV hle
    have h2 : √d * ∑ r, ‖corr (G r)‖ * √(∑ k, √(G r k k) ^ 2) ≤ d * S := by
      have : ∑ r, ‖corr (G r)‖ * √(∑ k, √(G r k k) ^ 2) ≤ √d * S := by
        rw [hS, mul_sum]
        refine sum_le_sum fun r _ => ?_
        have hA0 : 0 ≤ ⨆ k, √(G r k k) := Real.iSup_nonneg fun k => Real.sqrt_nonneg _
        have : √(∑ k, √(G r k k) ^ 2) ≤ √d * ⨆ k, √(G r k k) := by
          refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
          rw [mul_pow, Real.sq_sqrt hd0]
          calc ∑ k, √(G r k k) ^ 2 ≤ ∑ _k : K, (⨆ k, √(G r k k)) ^ 2 := sum_le_sum fun k _ =>
                pow_le_pow_left₀ (Real.sqrt_nonneg _)
                  (le_ciSup (Set.finite_range fun k => √(G r k k)).bddAbove k) 2
            _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
        calc _ ≤ ‖corr (G r)‖ * (√d * ⨆ k, √(G r k k)) := mul_le_mul_of_nonneg_left this (norm_nonneg _)
          _ = _ := by ring
      calc _ ≤ √d * (√d * S) := mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)
        _ = _ := by rw [← mul_assoc, Real.mul_self_sqrt hd0]
    have h3 : d * S ≤ d * √d * S := by
      refine mul_le_mul_of_nonneg_right ?_ hS0
      nlinarith
    have hX : F0 a V - ∑ r, ∑ i, a r i < sig a / 8 := by
      have := crit_lower hG hV
      have h4 : 0 ≤ d * √d * S := by positivity
      linarith
    obtain ⟨σ, hσ⟩ := dominant hV ha0 hX
    refine signed_of hV σ ?_
    by_contra hn
    push Not at hn
    obtain ⟨k0, i0, hk0, hne0⟩ := hn
    obtain ⟨p, hp, hmax⟩ := exists_max_image ({p : K × K | p.1 ≠ σ p.2} : Finset (K × K)) (fun p => |V p.1 p.2|)
      ⟨(k0, i0), by simpa using hk0⟩
    simp only [mem_filter, mem_univ, true_and] at hp hmax
    have hτ : 0 < |V p.1 p.2| := lt_of_lt_of_le (abs_pos.2 hne0) (hmax (k0, i0) hk0)
    have h5 := crit_near hG (U := V) σ hτ.le fun k i hk => hmax (k, i) hk
    have h6 := growth_lin hV ha0 σ hσ hp
    have h7 : 3 * (d * √d) * |V p.1 p.2| * S ≤ 3 / 11 * |V p.1 p.2| * sig a := by
      have := mul_le_mul_of_nonneg_left h.le hτ.le
      linarith
    have h8 := mul_pos hτ hs
    have h9 : F0 a V ≤ crit G V + 3 * (d * √d) * |V p.1 p.2| * S := h5
    linarith
  intro U
  constructor
  · intro hU
    exact key U hU.1 (by rw [← h1v 1 one_signed]; exact hU.2 1 one_orth)
  · intro hU
    refine ⟨hU.orth, fun V hV => ?_⟩
    by_contra hn
    push Not at hn
    rw [h1v U hU] at hn
    exact hn.ne (h1v V (key V hV hn.le))

end

/-! ## Theorem 4 (a) -/

variable {μ : Measure Ω} {D : Ω → Matrix R K ℝ}

/-- **Theorem 4 (a)**: if `11 d^(3/2) Σ_r κ_r max_k a_rk < σ`, the minimizers of the root mean square criterion are
exactly the signed permutations. -/
theorem rms_robust (hD : SqInt μ D)
    (h : 11 * (Fintype.card K : ℝ) ^ (3 / 2 : ℝ) * ∑ r, kap μ D r * ⨆ k, amp μ D r k < sig (amp μ D)) :
    Correct (rms μ D) := by
  rw [rms_eq hD]
  exact crit_robust (energy_isGram hD) h

/-! ## Theorem 4 (b) -/

theorem tri {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    √(∫ z, (f z + g z) ^ 2 ∂μ) ≤ √(∫ z, f z ^ 2 ∂μ) + √(∫ z, g z ^ 2 ∂μ) := by
  have i1 := hf.integrable_sq
  have i2 := hg.integrable_sq
  have i3 : Integrable (fun z => f z * g z) μ := hf.integrable_mul hg
  set A := ∫ z, f z ^ 2 ∂μ with hA
  set B := ∫ z, g z ^ 2 ∂μ with hB
  set C := ∫ z, f z * g z ∂μ with hC
  have hA0 : 0 ≤ A := integral_nonneg fun z => sq_nonneg _
  have hB0 : 0 ≤ B := integral_nonneg fun z => sq_nonneg _
  have hq : ∀ t : ℝ, ∫ z, (f z + t * g z) ^ 2 ∂μ = B * (t * t) + 2 * C * t + A := by
    intro t
    have e : ∀ z, (f z + t * g z) ^ 2 = f z ^ 2 + 2 * t * (f z * g z) + t ^ 2 * g z ^ 2 := fun z => by ring
    simp_rw [e]
    have i4 : Integrable (fun z => f z ^ 2 + 2 * t * (f z * g z)) μ := i1.add (i3.const_mul _)
    rw [integral_add i4 (i2.const_mul _), integral_add i1 (i3.const_mul _), integral_const_mul, integral_const_mul]
    ring
  have hdisc := discrim_le_zero (a := B) (b := 2 * C) (c := A) fun t => by
    rw [← hq t]; exact integral_nonneg fun z => sq_nonneg _
  have hCS : C ≤ √A * √B := by
    rw [← Real.sqrt_mul hA0]
    refine Real.le_sqrt_of_sq_le ?_
    unfold discrim at hdisc
    nlinarith
  have h1 : ∫ z, (f z + g z) ^ 2 ∂μ = B + 2 * C + A := by
    have := hq 1
    simpa using this
  rw [h1]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have := Real.sq_sqrt hA0
  have := Real.sq_sqrt hB0
  nlinarith

theorem memLp_row (h : SqInt μ D) (U : Matrix K K ℝ) (r : R) (i : K) : MemLp (fun z => (D z * U) r i) 2 μ :=
  memLp_finsetSum _ fun k _ => by simpa only [mul_comm] using (h r k).const_mul (U k i)

/-- `Σ_i |Δ_r u_i| ≤ d^(1/2) |Δ_r|` for the columns `u_i` of an orthogonal matrix. -/
theorem noise_le {E : Ω → Matrix R K ℝ} (hE : SqInt μ E) {U : Matrix K K ℝ} (hU : U ∈ orthogonalGroup K ℝ) (r : R) :
    ∑ i, √(∫ z, ((E z * U) r i) ^ 2 ∂μ) ≤ √(Fintype.card K) * √(∑ k, energy μ E r k k) := by
  refine (sum_sqrt_le fun i => integral_nonneg fun z => sq_nonneg _).trans (le_of_eq ?_)
  congr 2
  have h1 : ∀ i, ∫ z, ((E z * U) r i) ^ 2 ∂μ = ∑ k, ∑ l, U k i * U l i * energy μ E r k l :=
    fun i => int_sq hE r fun k => U k i
  simp_rw [h1]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  simp_rw [← sum_mul, row_mul hU, ite_mul, zero_mul, one_mul, sum_ite_eq, mem_univ, if_true]

theorem rms_noise {E : Ω → Matrix R K ℝ} (hD : SqInt μ D) (hE : SqInt μ E) {U : Matrix K K ℝ}
    (hU : U ∈ orthogonalGroup K ℝ) :
    rms μ (fun z => D z + E z) U ≤ rms μ D U + √(Fintype.card K) * ∑ r, √(∑ k, energy μ E r k k) ∧
      rms μ D U ≤ rms μ (fun z => D z + E z) U + √(Fintype.card K) * ∑ r, √(∑ k, energy μ E r k k) := by
  unfold rms
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  have e : ∀ z r i, ((D z + E z) * U) r i = (D z * U) r i + (E z * U) r i := fun z r i => by
    rw [Matrix.add_mul, Matrix.add_apply]
  constructor
  · refine sum_le_sum fun r _ => ?_
    refine le_trans ?_ (add_le_add le_rfl (noise_le hE hU r))
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    simp_rw [e]
    exact tri (memLp_row hD U r i) (memLp_row hE U r i)
  · refine sum_le_sum fun r _ => ?_
    refine le_trans ?_ (add_le_add le_rfl (noise_le hE hU r))
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    simp_rw [e]
    have h := tri ((memLp_row hD U r i).add (memLp_row hE U r i)) (memLp_row hE U r i).neg
    simpa using h

/-- **Theorem 4 (b)** for a general law of `z`: `E` is the error of the Jacobian. If
`ε = d^(1/2) Σ_r (κ_r (Σ_k a_rk²)^(1/2) + 2 (E |E_r|²)^(1/2))` is below `σ/8`, every minimizer of the criterion with the
noisy Jacobian is within `3.42 ε/σ` of a signed permutation, outside the entries of this permutation. -/
theorem rms_noisy_general {E : Ω → Matrix R K ℝ} (hD : SqInt μ D) (hE : SqInt μ E) {ε : ℝ}
    (hε : ε = √(Fintype.card K) * ∑ r, (kap μ D r * √(∑ k, amp μ D r k ^ 2) + 2 * √(∑ k, energy μ E r k k)))
    (h : ε < sig (amp μ D) / 8) {U : Matrix K K ℝ} (hU : IsMinimizer (rms μ fun z => D z + E z) U) :
    ∃ P : Matrix K K ℝ, IsSignedPerm P ∧ (∀ k i, P k i = 0 → |U k i| ≤ 3.42 * ε / sig (amp μ D)) ∧
      ∀ k i, P k i ≠ 0 → 0 < P k i * U k i := by
  set a := amp μ D with ha
  have ha0 : ∀ r k, 0 ≤ a r k := fun r k => Real.sqrt_nonneg _
  have h1 := hU.2 1 one_orth
  have h2 := (rms_noise hD hE hU.1).2
  have h3 := (rms_noise hD hE one_orth).1
  have h4 : rms μ D U + √(Fintype.card K) * ∑ r, kap μ D r * √(∑ k, a r k ^ 2) ≥ F0 a U := by
    rw [rms_eq hD]; exact crit_lower (energy_isGram hD) hU.1
  have h5 : rms μ D 1 = ∑ r, ∑ i, a r i := by rw [rms_eq hD]; exact crit_signed _ one_signed
  have h6 : ε = √(Fintype.card K) * ∑ r, kap μ D r * √(∑ k, a r k ^ 2)
      + 2 * (√(Fintype.card K) * ∑ r, √(∑ k, energy μ E r k k)) := by
    rw [hε, sum_add_distrib, ← mul_sum]; ring
  have hX : F0 a U - ∑ r, ∑ i, a r i ≤ ε := by linarith
  have hs : 0 < sig a := by linarith [F0_ge hU.1 a]
  obtain ⟨σ, hσ⟩ := dominant hU.1 ha0 (hX.trans_lt h)
  have hs0 : ∀ i, U (σ i) i ≠ 0 := fun i h0 => by
    have := hσ i
    rw [h0] at this; norm_num at this
  refine ⟨Matrix.of fun k i => if k = σ i then (if 0 < U (σ i) i then 1 else -1) else 0,
    ⟨σ, fun i => if 0 < U (σ i) i then 1 else -1, fun i => ?_, fun k i => rfl⟩, fun k i hk => ?_, fun k i hk => ?_⟩
  · dsimp only
    split_ifs
    exacts [Or.inl rfl, Or.inr rfl]
  · have hne : k ≠ σ i := by
      intro he
      simp only [Matrix.of_apply, if_pos he] at hk
      split_ifs at hk
      · exact one_ne_zero hk
      · norm_num at hk
    have h7 := (growth_lin hU.1 ha0 σ hσ hne).trans hX
    rw [le_div_iff₀ hs]
    have h8 := mul_nonneg (abs_nonneg (U k i)) hs.le
    nlinarith
  · have he : k = σ i := by
      by_contra hne
      exact hk (by simp only [Matrix.of_apply, if_neg hne])
    simp only [Matrix.of_apply, if_pos he]
    rw [he]
    split_ifs with hp
    · linarith
    · have := lt_of_le_of_ne (not_lt.1 hp) (hs0 i)
      linarith

/-- **Theorem 4 (b)**: expectations are means over `m` anchors, `D a` is the Jacobian at the anchor `a`, known with the
error `Δ a`, and `η_r = |Δ_r|_F / m^(1/2)`. -/
theorem rms_noisy {m : ℕ} [NeZero m] (D Δ : Fin m → Matrix R K ℝ) {η : R → ℝ} {ε : ℝ}
    (hη : ∀ r, η r = √(∑ a, ∑ k, Δ a r k ^ 2) / √m)
    (hε : ε = √(Fintype.card K) * ∑ r, (kap (anchors m) D r * √(∑ k, amp (anchors m) D r k ^ 2) + 2 * η r))
    (h : ε < sig (amp (anchors m) D) / 8) {U : Matrix K K ℝ}
    (hU : IsMinimizer (rms (anchors m) fun a => D a + Δ a) U) :
    ∃ P : Matrix K K ℝ, IsSignedPerm P ∧ (∀ k i, P k i = 0 → |U k i| ≤ 3.42 * ε / sig (amp (anchors m) D)) ∧
      ∀ k i, P k i ≠ 0 → 0 < P k i * U k i := by
  have hsq : ∀ A : Fin m → Matrix R K ℝ, SqInt (anchors m) A := fun A r k => MemLp.of_discrete
  refine rms_noisy_general (hsq D) (hsq Δ) ?_ h hU
  rw [hε]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [hη, ← Real.sqrt_div (sum_nonneg fun a _ => sum_nonneg fun k _ => sq_nonneg _)]
  have : ∑ k, energy (anchors m) Δ r k k = (∑ a, ∑ k, Δ a r k ^ 2) / m := by
    simp only [energy, Matrix.of_apply, integral_anchors, ← sum_div]
    rw [sum_comm]
    simp_rw [sq]
  rw [this]

end LatentRotation
