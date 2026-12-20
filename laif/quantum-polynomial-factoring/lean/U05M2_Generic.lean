import U05CM_Levels

/-!
# Retry counts for a general constant success probability

For a per-trial success probability `p ≥ c0` with `0 < c0 < 1`, the number of
trials `trialsC c0 n = ⌈2 (log₂ n + 2) log 2 / (-log (1 - c0))⌉` makes the probability that
one of `M ≤ D n` independent blocks has no success at most `D / n`.
-/

namespace U05CM
open U05C2

theorem miss_bounds_c0 {c0 p : ℝ} (h0 : 0 < c0) (h1 : c0 < 1) (hp : c0 ≤ p) (hp' : p ≤ 1)
    (k M : ℕ) :
    0 ≤ miss p k M ∧ miss p k M ≤ 1 ∧ miss p k M ≤ M * (1 - c0) ^ k := by
  have ha : 0 ≤ (1 - p) ^ k := pow_nonneg (by linarith) _
  have hb : (1 - p) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hc : (1 - p) ^ k ≤ (1 - c0) ^ k :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  unfold miss
  refine ⟨sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith)), ?_, ?_⟩
  · exact sub_le_self _ (pow_nonneg (by linarith) _)
  · linarith [Op4.bernoulli ha hb M, mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]

/-- Number of trials for success probability at least `c0`. -/
noncomputable def trialsC (c0 : ℝ) (n : ℕ) : ℕ :=
  ⌈(2 * ((Nat.log 2 n : ℝ) + 2) * Real.log 2) / (-Real.log (1 - c0))⌉₊

theorem neg_log_pos {c0 : ℝ} (h0 : 0 < c0) (h1 : c0 < 1) : 0 < -Real.log (1 - c0) := by
  have := Real.log_neg (by linarith : 0 < 1 - c0) (by linarith : 1 - c0 < 1)
  linarith

theorem miss_log_trialsC {c0 p : ℝ} (h0 : 0 < c0) (h1 : c0 < 1) (hp : c0 ≤ p) (hp1 : p ≤ 1)
    {n M D : ℕ} (hn : 1 ≤ n) (hM : M ≤ D * n) :
    miss p (trialsC c0 n) M ≤ (D : ℝ) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : n ≤ 2 ^ (Nat.log 2 n + 2) :=
    (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n).le.trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hb : (n : ℝ) ^ 2 ≤ 2 ^ (2 * (Nat.log 2 n + 2)) := by
    rw [mul_comm 2 (Nat.log 2 n + 2), pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast ha) _
  have hd := neg_log_pos h0 h1
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hk : (1 - c0) ^ trialsC c0 n ≤ (1 / 2 : ℝ) ^ (2 * (Nat.log 2 n + 2)) := by
    have hceil : (2 * ((Nat.log 2 n : ℝ) + 2) * Real.log 2) / (-Real.log (1 - c0)) ≤
        (trialsC c0 n : ℝ) := Nat.le_ceil _
    have hmul := (div_le_iff₀ hd).mp hceil
    have hpos1 : 0 < (1 - c0) ^ trialsC c0 n := pow_pos (by linarith) _
    have hpos2 : (0 : ℝ) < (1 / 2 : ℝ) ^ (2 * (Nat.log 2 n + 2)) := by positivity
    refine (Real.log_le_log_iff hpos1 hpos2).mp ?_
    rw [Real.log_pow, Real.log_pow, one_div, Real.log_inv]
    push_cast
    linarith
  have hh : (1 / 2 : ℝ) ^ (2 * (Nat.log 2 n + 2)) ≤ 1 / (n : ℝ) ^ 2 := by
    rw [div_pow, one_pow]
    exact one_div_le_one_div_of_le (by positivity) hb
  refine (miss_bounds_c0 h0 h1 hp hp1 _ M).2.2.trans ?_
  calc
    _ ≤ ((D : ℝ) * n) * (1 / (n : ℝ) ^ 2) :=
      mul_le_mul (by exact_mod_cast hM) (hk.trans hh) (pow_nonneg (by linarith) _)
        (by positivity)
    _ = _ := by field_simp <;> ring

theorem trialsC_bnd {c0 : ℝ} (h0 : 0 < c0) (h1 : c0 < 1) :
    Bnd 0 (fun n _ => (trialsC c0 n : ℝ)) := by
  have hd := neg_log_pos h0 h1
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2 * Real.log 2 / (-Real.log (1 - c0)) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; exact div_nonneg (by linarith) hd.le
  have hb : Bnd 0 (fun n _ => a * (((Nat.log 2 n : ℝ) + 2) ^ 1) + 1) :=
    Bnd.add (Bnd.const_mul a ha0 (bnd_polylog 1)) (bnd_const 1 zero_le_one)
  refine hb.of_le (fun n L => by positivity) (fun n L _ _ => ?_)
  show (trialsC c0 n : ℝ) ≤ a * (((Nat.log 2 n : ℝ) + 2) ^ 1) + 1
  have hm : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) + 2 := by positivity
  have hx : 0 ≤ (2 * ((Nat.log 2 n : ℝ) + 2) * Real.log 2) / (-Real.log (1 - c0)) :=
    div_nonneg (mul_nonneg (by linarith) hl2.le) hd.le
  have h := Nat.ceil_lt_add_one hx
  have e : (2 * ((Nat.log 2 n : ℝ) + 2) * Real.log 2) / (-Real.log (1 - c0)) =
      a * (((Nat.log 2 n : ℝ) + 2) ^ 1) := by
    rw [ha, pow_one]; ring
  unfold trialsC
  linarith

/-- The fixed count `trials n = 2 (log₂ n + 2)` is the case `c0 = 1/2`. -/
theorem trialsC_half (n : ℕ) : trialsC (1 / 2) n = trials n := by
  have h : -Real.log (1 - (1 / 2 : ℝ)) = Real.log 2 := by
    rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  unfold trialsC trials
  rw [h]
  have e : (2 * ((Nat.log 2 n : ℝ) + 2) * Real.log 2) / Real.log 2 =
      ((2 * (Nat.log 2 n + 2) : ℕ) : ℝ) := by
    push_cast
    rw [mul_div_assoc, div_self hl, mul_one]
  rw [e, Nat.ceil_natCast]

/-- A lower bound for the miss probability: at least `1 - exp (-M (1-p)^k)`. -/
theorem miss_ge {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k M : ℕ) :
    1 - Real.exp ((M : ℝ) * (-((1 - p) ^ k))) ≤ miss p k M := by
  have ha : 0 ≤ (1 - p) ^ k := pow_nonneg (by linarith) _
  have hb : (1 - p) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have h1 : 1 - (1 - p) ^ k ≤ Real.exp (-((1 - p) ^ k)) := by
    linarith [Real.add_one_le_exp (-((1 - p) ^ k))]
  have h2 : (1 - (1 - p) ^ k) ^ M ≤ Real.exp (-((1 - p) ^ k)) ^ M :=
    pow_le_pow_left₀ (by linarith) h1 M
  rw [← Real.exp_nat_mul] at h2
  unfold miss
  linarith

/-- With success probability `1/4` the fixed count `trials n` does not give miss
probability at most `1/n`: the constant-dependent count `trialsC` is needed. -/
theorem old_trials_insufficient :
    ∃ n : ℕ, 2 ≤ n ∧ 1 / (n : ℝ) < miss (1 / 4) (trials n) n := by
  refine ⟨2 ^ 10, by norm_num, ?_⟩
  have hl : Nat.log 2 (2 ^ 10) = 10 := Nat.log_pow (by norm_num) 10
  have htr : trials (2 ^ 10) = 24 := by unfold trials; omega
  rw [htr]
  have h := miss_ge (p := 1 / 4) (by norm_num) (by norm_num) 24 (2 ^ 10)
  have e1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have e2 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
  have e3 := Real.exp_pos (-1)
  have h3 : Real.exp (-1) < 1 / 2 := by nlinarith
  have h4 : Real.exp (((2 ^ 10 : ℕ) : ℝ) * (-((1 - 1 / 4 : ℝ) ^ 24))) ≤ Real.exp (-1) :=
    Real.exp_le_exp.mpr (by push_cast; norm_num)
  have h5 : 1 / (((2 ^ 10 : ℕ)) : ℝ) < 1 / 2 := by norm_num
  linarith

end U05CM
