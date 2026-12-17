import U05CM_RandomCentres

namespace U05CM
open Filter Topology

theorem prod_le_two_sum (l : List ℕ) : l.prod ≤ 2 ^ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by norm_num : 1 < 2)).le ih

theorem prime_le_sum {p : ℕ} (hp : p.Prime) (l : List ℕ)
    (h : ∀ a ∈ l, 0 < a) (hd : p ∣ l.prod) : p ≤ l.sum := by
  induction l with
  | nil =>
    simp only [List.prod_nil, Nat.dvd_one] at hd
    exact (hp.ne_one hd).elim
  | cons a l ih =>
    rw [List.prod_cons] at hd
    rw [List.sum_cons]
    rcases hp.dvd_mul.mp hd with ha | hl
    · exact (Nat.le_of_dvd (h a (by simp)) ha).trans (Nat.le_add_right _ _)
    · exact (ih (fun x hx => h x (by simp [hx])) hl).trans (Nat.le_add_left _ _)

/-- Probability that at least one of M independent blocks has no success in k trials. -/
noncomputable def miss (p : ℝ) (k M : ℕ) := 1 - (1 - (1 - p) ^ k) ^ M

theorem miss_bounds {p : ℝ} (hp : 1 / 2 ≤ p) (hp' : p ≤ 1) (k M : ℕ) :
    0 ≤ miss p k M ∧ miss p k M ≤ 1 ∧ miss p k M ≤ M * (1 / 2 : ℝ) ^ k := by
  have ha : 0 ≤ (1 - p) ^ k := pow_nonneg (by linarith) _
  have hb : (1 - p) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hc : (1 - p) ^ k ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  unfold miss
  refine ⟨sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith)), ?_, ?_⟩
  · exact sub_le_self _ (pow_nonneg (by linarith) _)
  · linarith [Op4.bernoulli ha hb M, mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]

theorem miss_log_trials {p : ℝ} (hp : 1 / 2 ≤ p) (hp' : p ≤ 1)
    {n M D : ℕ} (hn : 1 ≤ n) (hM : M ≤ D * n) :
    miss p (2 * (Nat.log 2 n + 2)) M ≤ (D : ℝ) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : n ≤ 2 ^ (Nat.log 2 n + 2) :=
    (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n).le.trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hb : (n : ℝ) ^ 2 ≤ 2 ^ (2 * (Nat.log 2 n + 2)) := by
    rw [mul_comm 2 (Nat.log 2 n + 2), pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast ha) _
  refine (miss_bounds hp hp' _ M).2.2.trans ?_
  rw [div_pow, one_pow]
  calc
    _ ≤ ((D : ℝ) * n) * (1 / (n : ℝ) ^ 2) :=
      mul_le_mul (by exact_mod_cast hM) (one_div_le_one_div_of_le (by positivity) hb)
        (by positivity) (by positivity)
    _ = _ := by field_simp <;> ring

theorem log_square_threshold {n m : ℕ} (hn : 1 ≤ n)
    (hm : 2 ^ ((Nat.log 2 n + 2) ^ 2) ≤ m) :
    Real.log n ^ 2 < Real.log m := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hu : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have ha : (n : ℝ) < 2 ^ (Nat.log 2 n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  have hb := Real.log_lt_log hn' ha
  have hc : (2 : ℝ) ^ ((Nat.log 2 n + 2) ^ 2) ≤ m := by exact_mod_cast hm
  have hd := Real.log_le_log (by positivity) hc
  rw [Real.log_pow] at hb hd
  push_cast at hb hd
  have he : Real.log n < ((Nat.log 2 n : ℝ) + 2) * Real.log 2 := by linarith
  calc
    _ < (((Nat.log 2 n : ℝ) + 2) * Real.log 2) ^ 2 :=
      pow_lt_pow_left₀ he (Real.log_natCast_nonneg n) (by norm_num)
    _ ≤ ((Nat.log 2 n : ℝ) + 2) ^ 2 * Real.log 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ ≤ _ := hd

theorem cubic_exceeds {e L : ℝ} (he : e ≤ 5 / 3) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (C : ℕ) :
    ∃ n : ℕ, 2 ≤ n ∧ (n : ℝ) ^ (e + ε n) * L ^ C < (n : ℝ) ^ 3 := by
  have h : ∀ᶠ n in atTop, ε n < 1 / 3 :=
    hε.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))
  have hL : ∀ᶠ n : ℕ in atTop, L ^ C < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (L ^ C))
  obtain ⟨n, hn, hl, hs⟩ := ((eventually_ge_atTop (2 : ℕ)).and (hL.and h)).exists
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  have h2 : (n : ℝ) ^ (e + ε n) ≤ (n : ℝ) ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  refine ⟨n, hn, ?_⟩
  calc
    _ < (n : ℝ) ^ (e + ε n) * n := mul_lt_mul_of_pos_left hl (by positivity)
    _ ≤ (n : ℝ) ^ 2 * n := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by ring

end U05CM
