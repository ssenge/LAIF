import U10CM_Circuits

/-! Dyadic product trees and the cost of one independent sample. -/

namespace U10CM
open Filter ShorC Finset
noncomputable section

def dimension (x : ℝ) : ℕ := ⌈Real.sqrt x⌉₊
def runs (n : ℕ) := dimension n + 4
def height (x : ℝ) := Nat.clog 2 (dimension x)
def word (C x : ℝ) : ℝ := (⌈C * Real.log x⌉₊ : ℝ)

lemma dimension_le {x : ℝ} (hx : 3 ≤ x) :
    1 < dimension x ∧ (dimension x : ℝ) ≤ 2 * Real.sqrt x := by
  have h : 1 < Real.sqrt x := by
    nlinarith [Real.sq_sqrt (show 0 ≤ x by linarith), Real.sqrt_nonneg x]
  have hl : (1 : ℝ) < dimension x := h.trans_le (Nat.le_ceil _)
  exact ⟨by exact_mod_cast hl, by
    unfold dimension
    linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg x)]⟩

lemma tree_shape {x : ℝ} (hx : 3 ≤ x) :
    (2 : ℝ) ^ height x ≤ 4 * Real.sqrt x ∧ (height x : ℝ) ≤ 8 * Real.log x := by
  obtain ⟨hd, hd'⟩ := dimension_le hx
  have h : (2 : ℝ) ^ height x ≤ 2 * (dimension x : ℝ) := by exact_mod_cast padded_le hd
  have h' : (2 : ℝ) ^ height x ≤ 4 * Real.sqrt x := by linarith
  refine ⟨h', ?_⟩
  have h0 : 0 < x := by linarith
  have hl := Real.log_le_log (by positivity) h'
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_sqrt h0.le] at hl
  have hb : (height x : ℝ) * (1 / 2) ≤ (height x : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (by positivity)
  linarith [one_le_log_of_three hx, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

lemma word_bounds {C x : ℝ} (hc : 1 ≤ C) (hx : 3 ≤ x) :
    Real.log x ≤ word C x ∧ word C x ≤ (C + 1) * Real.log x := by
  have hl := one_le_log_of_three hx
  have h0 : 0 ≤ C * Real.log x := mul_nonneg (by linarith) (by linarith)
  unfold word
  constructor
  · exact le_trans (by nlinarith : Real.log x ≤ C * Real.log x) (Nat.le_ceil _)
  · linarith [Nat.ceil_lt_add_one h0]

/-- At level i there are 2^h / 2^(i+1) products on w 2^i bits. -/
def tree (M : Cost) (C x : ℝ) :=
  ∑ i ∈ range (height x), (2 : ℝ) ^ height x / 2 ^ (i + 1) *
    block M (word C x * 2 ^ i)

lemma level_bound {M : Cost} {C K N x : ℝ} (hc : 1 ≤ C) (hk : 0 ≤ K)
    (hb : ∀ t ≥ N, block M t ≤ K * t * Real.log t)
    (hx : 3 ≤ x) (hn : N ≤ Real.log x) (i : ℕ) (hi : i < height x) :
    (2 : ℝ) ^ height x / 2 ^ (i + 1) * block M (word C x * 2 ^ i) ≤
      2 * K * (C + 1) * (C + 9) * Real.sqrt x * Real.log x ^ 2 := by
  obtain ⟨hp, hh⟩ := tree_shape hx
  obtain ⟨hw, hw'⟩ := word_bounds hc hx
  have hl := one_le_log_of_three hx
  have hw0 : 0 < word C x := by linarith
  have h2 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have ht : N ≤ word C x * 2 ^ i :=
    (hn.trans hw).trans (le_mul_of_one_le_right hw0.le h2)
  have hlog : Real.log (word C x * 2 ^ i) ≤ (C + 9) * Real.log x := by
    rw [Real.log_mul hw0.ne' (by positivity), Real.log_pow]
    have hi' : (i : ℝ) ≤ height x := by exact_mod_cast hi.le
    have hu : (i : ℝ) * Real.log 2 ≤ i :=
      mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
    linarith [Real.log_le_sub_one_of_pos hw0]
  have hl0 : 0 ≤ Real.log x := by linarith
  have hc0 : 0 ≤ C := by linarith
  calc
    _ ≤ (2 : ℝ) ^ height x / 2 ^ (i + 1) *
        (K * (word C x * 2 ^ i) * ((C + 9) * Real.log x)) :=
      mul_le_mul_of_nonneg_left ((hb _ ht).trans
        (mul_le_mul_of_nonneg_left hlog (by positivity))) (by positivity)
    _ = (2 : ℝ) ^ height x * K * word C x * ((C + 9) * Real.log x) / 2 := by
      rw [pow_succ]
      field_simp
    _ ≤ 4 * Real.sqrt x * K * ((C + 1) * Real.log x) * ((C + 9) * Real.log x) / 2 := by
      gcongr
    _ = _ := by ring

/-- All input widths at the leaves tend to infinity. No regularity of M is needed. -/
lemma tree_cost {M : Cost} (h : Thm1Cost (1 / 2) M) {C : ℝ} (hc : 1 ≤ C) :
    Bnd 1 (1 / 2) (tree M C) := by
  obtain ⟨K, N, hk, hb⟩ := Bnd.exists_nonneg (block_cost h) (1 / 2) (by norm_num)
  have hb' : ∀ t ≥ N, block M t ≤ K * t * Real.log t := by
    intro t ht
    simpa only [show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] using hb t ht
  obtain ⟨P, hp⟩ := polylog_le 3 (1 / 2) (by norm_num)
  let A := 2 * K * (C + 1) * (C + 9)
  have hc0 : 0 ≤ C := by linarith
  have ha : 0 ≤ A := by unfold A; positivity
  refine ((bnd_id (e := 1 / 2) (by norm_num)).const_mul
    (c := 8 * A) (by positivity)).mono (max (max P 3) (Real.exp N)) ?_
  intro x hx
  obtain ⟨hp3, he⟩ := max_le_iff.mp hx
  obtain ⟨hxP, hx3⟩ := max_le_iff.mp hp3
  have hx0 : 0 < x := by linarith
  have hn := (Real.le_log_iff_exp_le hx0).2 he
  have hl : 0 ≤ Real.log x := by linarith [one_le_log_of_three hx3]
  have hpow : Real.log x ^ (3 : ℕ) ≤ Real.sqrt x := by
    have e : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    have := hp x hxP
    rw [e, Real.rpow_natCast, ← Real.sqrt_eq_rpow] at this
    exact this
  unfold tree
  calc
    _ ≤ ∑ _i ∈ range (height x), A * Real.sqrt x * Real.log x ^ 2 :=
      sum_le_sum fun i hi => level_bound hc hk hb' hx3 hn i (mem_range.mp hi)
    _ = (height x : ℝ) * (A * Real.sqrt x * Real.log x ^ 2) := by
      rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ 8 * Real.log x * (A * Real.sqrt x * Real.log x ^ 2) :=
      mul_le_mul_of_nonneg_right (tree_shape hx3).2 (by positivity)
    _ = 8 * A * Real.sqrt x * Real.log x ^ 3 := by ring
    _ ≤ 8 * A * Real.sqrt x * Real.sqrt x :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 8 * A * x := by rw [mul_assoc, Real.mul_self_sqrt hx0.le]

structure Sampling where
  rounds : ℝ → ℕ
  prepare : Cost
  transform : Cost

/-- [3, Theorem 1.1, Sections 2 and 3, equation (6)]. The width constant C
also bounds log D in units of √n. Preparation and Fourier gates exclude products. -/
def SamplingCost (S : Sampling) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∃ k : ℕ, ∀ x ≥ 3,
    (S.rounds x : ℝ) ≤ C * Real.sqrt x ∧
    S.prepare x + S.transform x ≤ C * (Real.sqrt x * (Real.sqrt x * Real.log x) +
      Real.sqrt x * Real.log x ^ k)

def roundGates (M : Cost) (C x : ℝ) :=
  (dimension x : ℝ) * word C x + tree M C x + 2 * reduction M x

def sampleGates (M : Cost) (S : Sampling) (C x : ℝ) :=
  S.prepare x + S.transform x +
    clean (∑ _i ∈ range (S.rounds x), roundGates M C x) x + dimension x

lemma outer_cost (M : Cost) {S : Sampling} {C : ℝ} (hs : SamplingCost S C) :
    RegevCircuitCost (block M) (fun x => S.prepare x + S.transform x) := by
  obtain ⟨hc, k, h⟩ := hs
  refine ⟨C, by linarith, k, fun x hx => ?_⟩
  simp only [← Real.sqrt_eq_rpow]
  have hl : 0 ≤ Real.log x := by linarith [one_le_log_of_three hx]
  have hm : 0 ≤ block M x := le_trans (by linarith : 0 ≤ x) (block_ge M x)
  have hm' : 0 ≤ block M (Real.sqrt x * Real.log x) :=
    le_trans (by positivity) (block_ge M _)
  refine (h x hx).2.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  have h0 := mul_nonneg hl hm'
  have he : Real.sqrt x * Real.log x ≤ block M x +
      Real.log x * block M (Real.sqrt x * Real.log x) + Real.sqrt x * Real.log x := by
    linarith
  exact add_le_add (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)) le_rfl

lemma round_cost {M : Cost} (h : Thm1Cost (1 / 2) M) {C : ℝ} (hc : 1 ≤ C) :
    Bnd 1 (1 / 2) (roundGates M C) := by
  have hc0 : 0 ≤ C := by linarith
  have hsel : Bnd 1 (1 / 2) (fun x => (dimension x : ℝ) * word C x) := by
    obtain ⟨N, hN⟩ := polylog_le 1 (1 / 2) (by norm_num)
    refine ((bnd_id (e := 1 / 2) (by norm_num)).const_mul
      (c := 2 * (C + 1)) (by positivity)).mono (max N 3) ?_
    intro x hx
    obtain ⟨hn, h3⟩ := max_le_iff.mp hx
    have hl := hN x hn
    rw [Real.rpow_one, ← Real.sqrt_eq_rpow] at hl
    have hw := (word_bounds hc h3).2.trans
      (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ C + 1))
    calc
      _ ≤ 2 * Real.sqrt x * ((C + 1) * Real.sqrt x) :=
        mul_le_mul (dimension_le h3).2 hw (by unfold word; positivity) (by positivity)
      _ = 2 * (C + 1) * x := by
        nlinarith [congrArg (fun y : ℝ => 2 * (C + 1) * y)
          (Real.sq_sqrt (show 0 ≤ x by linarith))]
  have hred : Bnd 1 (1 / 2) (reduction M) := by
    refine (Bnd.const_mul (block_cost h) (c := 31) (by norm_num)).mono 1 ?_
    intro x hx
    unfold reduction
    linarith [block_ge M x]
  exact (hsel.add (tree_cost h hc)).add (hred.const_mul (by norm_num : (0 : ℝ) ≤ 2))

/-- Corollary 3(b). Each of the d + 4 calls uses the same gate budget.
The dimension is rounded up off the squares. -/
theorem corollary3b {M : Cost} (h : Thm1Cost (1 / 2) M) {S : Sampling} {C : ℝ}
    (hs : SamplingCost S C) :
    Bnd (3 / 2) (1 / 2) (sampleGates M S C) ∧
    (∀ d : ℕ, runs (d ^ 2) = d + 4) ∧
    (∀ n : ℕ, (∑ _i : Fin (runs n), sampleGates M S C n) =
      (runs n : ℝ) * sampleGates M S C n) := by
  refine ⟨?_, ?_, fun n => by simp [nsmul_eq_mul]⟩
  · have ho := cor3_arith_regev (by norm_num) (block_cost h) (outer_cost M hs)
    have hc := hs.1
    have hc0 : 0 ≤ C := by linarith
    have hr : Bnd (3 / 2) (1 / 2) (fun x => x ^ (1 / 2 : ℝ) * roundGates M C x) :=
      ((round_cost h hc).mul_rpow (1 / 2)).weaken (by norm_num) le_rfl
    have hi : Bnd (3 / 2) (1 / 2) (fun x => x) :=
      (bnd_id (by norm_num : (0 : ℝ) ≤ 1 / 2)).weaken (by norm_num) le_rfl
    refine ((ho.add (hr.const_mul (c := 8 * C) (by positivity))).add
      (hi.const_mul (c := 3) (by norm_num))).mono 3 ?_
    intro x hx
    have hsqrt : Real.sqrt x ≤ x := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
    have hdx : (dimension x : ℝ) ≤ 2 * x :=
      (dimension_le hx).2.trans (mul_le_mul_of_nonneg_left hsqrt (by norm_num))
    obtain ⟨k, hk⟩ := hs.2
    have ht : 0 ≤ tree M C x := by
      unfold tree
      refine sum_nonneg fun i _ => mul_nonneg (by positivity) ?_
      exact (show 0 ≤ word C x * 2 ^ i by unfold word; positivity).trans (block_ge M _)
    have hw : 0 ≤ word C x := by unfold word; positivity
    have hr0 : 0 ≤ roundGates M C x := by
      unfold roundGates reduction
      linarith [block_ge M x, mul_nonneg (Nat.cast_nonneg (α := ℝ) (dimension x)) hw]
    unfold sampleGates clean
    rw [sum_const, card_range, nsmul_eq_mul, ← Real.sqrt_eq_rpow]
    linarith only [hdx, mul_le_mul_of_nonneg_right (hk x hx).1 hr0]
  · intro d
    simp [runs, dimension, Real.sqrt_sq (Nat.cast_nonneg d)]

end
end U10CM
