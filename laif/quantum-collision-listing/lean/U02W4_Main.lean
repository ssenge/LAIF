import U02W4_Average

/-!
# Expected cost of the growing schedule

Rounds `k = 0, 1, ...` use the cap `M_k = min ((6/5)^k, sqrt N)` and the integer
`m_k = ⌈M_k⌉`.  Round `k` succeeds with the exact probability `roundProb S m_k`; it costs on
average `(m_k + 1) / 2` oracle calls.  The probability of reaching round `k` is the product of the
failure probabilities of the earlier rounds.  The expected number of calls is
`∑ k, P(reach k) * (cost of round k)`.
-/

open scoped BigOperators

namespace U02W4

/-- Probability of reaching round `k`, given the success probabilities `p i` of the earlier rounds. -/
noncomputable def surv (p : ℕ → ℝ) (k : ℕ) : ℝ := ∏ i ∈ Finset.range k, (1 - p i)

lemma surv_nonneg (p : ℕ → ℝ) (hp1 : ∀ k, p k ≤ 1) (k : ℕ) : 0 ≤ surv p k :=
  Finset.prod_nonneg fun i _ => by linarith [hp1 i]

lemma surv_le_one (p : ℕ → ℝ) (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1) (k : ℕ) :
    surv p k ≤ 1 := by
  induction k with
  | zero => simp [surv]
  | succ k ih =>
    have : surv p (k + 1) = surv p k * (1 - p k) := by unfold surv; rw [Finset.prod_range_succ]
    rw [this]
    have := surv_nonneg p hp1 k
    nlinarith [hp0 k]

lemma surv_tail (p : ℕ → ℝ) (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1) (K0 : ℕ)
    (hK : ∀ k, K0 ≤ k → 1 / 4 ≤ p k) (j : ℕ) : surv p (K0 + j) ≤ (3 / 4) ^ j := by
  induction j with
  | zero => simpa using surv_le_one p hp0 hp1 K0
  | succ j ih =>
    have e : surv p (K0 + (j + 1)) = surv p (K0 + j) * (1 - p (K0 + j)) := by
      unfold surv; rw [← add_assoc, Finset.prod_range_succ]
    rw [e, pow_succ]
    have h1 := hK (K0 + j) (by omega)
    have h2 := surv_nonneg p hp1 (K0 + j)
    nlinarith

/-- Deterministic stage bound: if from round `K0` on the success probability is at least `1/4` and
the cost of round `k` is at most `A (6/5)^k`, the expected total cost is at most
`15 A (6/5)^K0`. -/
theorem stage_bound (p c : ℕ → ℝ) (A : ℝ) (K0 : ℕ) (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    (hK : ∀ k, K0 ≤ k → 1 / 4 ≤ p k) (hc0 : ∀ k, 0 ≤ c k) (hc : ∀ k, c k ≤ A * (6 / 5) ^ k) :
    Summable (fun k => surv p k * c k) ∧
      ∑' k, surv p k * c k ≤ 15 * A * (6 / 5) ^ K0 := by
  have hA : 0 ≤ A := by
    have := hc 0; have := hc0 0; simp at *; linarith
  have hnn : ∀ k, 0 ≤ surv p k * c k := fun k => mul_nonneg (surv_nonneg p hp1 k) (hc0 k)
  have hr : (0 : ℝ) < (6 / 5) ^ K0 := by positivity
  -- geometric sums
  have g1 : ∑ k ∈ Finset.range K0, ((6 : ℝ) / 5) ^ k ≤ 5 * (6 / 5) ^ K0 := by
    rw [geom_sum_eq (by norm_num)]
    have : (0 : ℝ) < (6 / 5) ^ K0 := hr
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  have g2 : ∀ n, ∑ i ∈ Finset.range n, ((9 : ℝ) / 10) ^ i ≤ 10 := by
    intro n
    rw [geom_sum_eq (by norm_num), div_le_iff_of_neg (by norm_num)]
    have : (0 : ℝ) ≤ (9 / 10) ^ n := by positivity
    nlinarith
  -- termwise bounds
  have t1 : ∀ k, k < K0 → surv p k * c k ≤ A * (6 / 5) ^ k := by
    intro k _
    calc surv p k * c k ≤ 1 * c k :=
          mul_le_mul_of_nonneg_right (surv_le_one p hp0 hp1 k) (hc0 k)
      _ ≤ A * (6 / 5) ^ k := by linarith [hc k]
  have t2 : ∀ i, surv p (K0 + i) * c (K0 + i) ≤ A * (6 / 5) ^ K0 * (9 / 10) ^ i := by
    intro i
    calc surv p (K0 + i) * c (K0 + i) ≤ (3 / 4) ^ i * (A * (6 / 5) ^ (K0 + i)) :=
          mul_le_mul (surv_tail p hp0 hp1 K0 hK i) (hc _) (hc0 _) (by positivity)
      _ = A * (6 / 5) ^ K0 * (9 / 10) ^ i := by
          rw [pow_add, show ((9 : ℝ) / 10) = 3 / 4 * (6 / 5) by norm_num, mul_pow]; ring
  have part : ∀ n, ∑ k ∈ Finset.range n, surv p k * c k ≤ 15 * A * (6 / 5) ^ K0 := by
    intro n
    have h1 : ∑ k ∈ Finset.range n, surv p k * c k ≤ ∑ k ∈ Finset.range (K0 + n), surv p k * c k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun k _ _ => hnn k
    rw [Finset.sum_range_add] at h1
    have h2 : ∑ k ∈ Finset.range K0, surv p k * c k ≤ A * (5 * (6 / 5) ^ K0) := by
      calc ∑ k ∈ Finset.range K0, surv p k * c k
          ≤ ∑ k ∈ Finset.range K0, A * (6 / 5) ^ k :=
            Finset.sum_le_sum fun k hk => t1 k (Finset.mem_range.1 hk)
        _ = A * ∑ k ∈ Finset.range K0, ((6 : ℝ) / 5) ^ k := by rw [Finset.mul_sum]
        _ ≤ A * (5 * (6 / 5) ^ K0) := mul_le_mul_of_nonneg_left g1 hA
    have h3 : ∑ i ∈ Finset.range n, surv p (K0 + i) * c (K0 + i) ≤ A * (6 / 5) ^ K0 * 10 := by
      calc ∑ i ∈ Finset.range n, surv p (K0 + i) * c (K0 + i)
          ≤ ∑ i ∈ Finset.range n, A * (6 / 5) ^ K0 * (9 / 10) ^ i :=
            Finset.sum_le_sum fun i _ => t2 i
        _ = A * (6 / 5) ^ K0 * ∑ i ∈ Finset.range n, ((9 : ℝ) / 10) ^ i := by rw [Finset.mul_sum]
        _ ≤ A * (6 / 5) ^ K0 * 10 := mul_le_mul_of_nonneg_left (g2 n) (by positivity)
    nlinarith
  exact ⟨summable_of_sum_range_le hnn part, Real.tsum_le_of_sum_range_le hnn part⟩


section schedule

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The cap of round `k`: `M_k = min ((6/5)^k, sqrt N)`; this is the recursion
`M_0 = 1`, `M_{k+1} = min (6/5 * M_k, sqrt N)`. -/
noncomputable def capM (N k : ℕ) : ℝ := min (((6 : ℝ) / 5) ^ k) (Real.sqrt N)

lemma capM_zero (N : ℕ) (hN : 1 ≤ N) : capM N 0 = 1 := by
  unfold capM
  have : (1 : ℝ) ≤ Real.sqrt N := by
    rw [Real.one_le_sqrt]; exact_mod_cast hN
  simp [this]

lemma capM_succ (N k : ℕ) (hN : 1 ≤ N) :
    capM N (k + 1) = min (6 / 5 * capM N k) (Real.sqrt N) := by
  unfold capM
  have hs : (1 : ℝ) ≤ Real.sqrt N := by rw [Real.one_le_sqrt]; exact_mod_cast hN
  rcases le_total (((6 : ℝ) / 5) ^ k) (Real.sqrt N) with h | h
  · rw [min_eq_left h, pow_succ]
    rw [mul_comm]
  · rw [min_eq_right h]
    have : Real.sqrt N ≤ 6 / 5 * Real.sqrt N := by linarith
    rw [min_eq_right this]
    exact min_eq_right (le_trans h (by
      rw [pow_succ]; have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 6 / 5) k; nlinarith))

lemma one_le_capM (N k : ℕ) (hN : 1 ≤ N) : 1 ≤ capM N k := by
  unfold capM
  refine le_min (one_le_pow₀ (by norm_num)) ?_
  rw [Real.one_le_sqrt]; exact_mod_cast hN

lemma capM_le (N k : ℕ) : capM N k ≤ (6 / 5) ^ k := min_le_left _ _

lemma capM_le_sqrt (N k : ℕ) : capM N k ≤ Real.sqrt N := min_le_right _ _

/-- The integer range `m_k = ⌈M_k⌉` of round `k`. -/
noncomputable def mk (N k : ℕ) : ℕ := ⌈capM N k⌉₊

lemma mk_ge (N k : ℕ) : capM N k ≤ mk N k := Nat.le_ceil _

lemma mk_one_le (N k : ℕ) (hN : 1 ≤ N) : 1 ≤ mk N k := by
  have := mk_ge N k; have := one_le_capM N k hN
  have : (0 : ℝ) < mk N k := by linarith
  exact_mod_cast this

lemma mk_lt (N k : ℕ) : (mk N k : ℝ) < capM N k + 1 := Nat.ceil_lt_add_one (by
  unfold capM; exact le_min (by positivity) (Real.sqrt_nonneg _))

/-- Success probability of round `k`. -/
noncomputable def pRound (S : Finset X) (k : ℕ) : ℝ := roundProb S (mk (Fintype.card X) k)

/-- Expected cost of round `k` once it is reached. -/
noncomputable def cRound (N k : ℕ) : ℝ := roundCalls (mk N k)

/-- Expected number of oracle calls (iterations and check calls) of the whole procedure. -/
noncomputable def expectedCalls (S : Finset X) : ℝ :=
  ∑' k, surv (pRound S) k * cRound (Fintype.card X) k

/-- Variant with one uniformly random classical guess, checked by one call, after every round. -/
noncomputable def pGuess (S : Finset X) (k : ℕ) : ℝ :=
  1 - (1 - pRound S k) * (1 - (S.card : ℝ) / Fintype.card X)

/-- Expected number of calls of the variant with the extra guess. -/
noncomputable def expectedCallsAll (S : Finset X) : ℝ :=
  ∑' k, surv (pGuess S) k * (cRound (Fintype.card X) k + 1)

variable {S : Finset X}

lemma pRound_bounds (h1 : 1 ≤ S.card) (k : ℕ) : 0 ≤ pRound S k ∧ pRound S k ≤ 1 := by
  have hM : (0 : ℝ) < mk (Fintype.card X) k := by
    exact_mod_cast mk_one_le _ k (card_pos h1)
  unfold pRound roundProb
  set M := mk (Fintype.card X) k
  have hb : ∀ j ∈ Finset.range M, 0 ≤ succProb S ((G S)^[j] (unif X)) ∧
      succProb S ((G S)^[j] (unif X)) ≤ 1 := by
    intro j _
    rw [succProb_pow h1]
    have a1 := Real.sin_sq_add_cos_sq ((2 * (j : ℝ) + 1) * theta S)
    have a2 := sq_nonneg (Real.cos ((2 * (j : ℝ) + 1) * theta S))
    exact ⟨sq_nonneg _, by linarith⟩
  constructor
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j hj => (hb j hj).1)
  · have : ∑ j ∈ Finset.range M, succProb S ((G S)^[j] (unif X)) ≤ M := by
      refine le_trans (Finset.sum_le_sum fun j hj => (hb j hj).2) ?_
      simp
    have h2 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))
    have e : 1 / (M : ℝ) * M = 1 := by field_simp
    linarith

lemma cRound_bounds (h1 : 1 ≤ S.card) (k : ℕ) :
    0 ≤ cRound (Fintype.card X) k ∧ cRound (Fintype.card X) k ≤ 2 * (6 / 5) ^ k := by
  have hN := card_pos h1
  unfold cRound
  rw [roundCalls_eq _ (mk_one_le _ k hN)]
  have a := mk_lt (Fintype.card X) k
  have b := one_le_capM (Fintype.card X) k hN
  have c := capM_le (Fintype.card X) k
  have : (0 : ℝ) ≤ mk (Fintype.card X) k := Nat.cast_nonneg _
  constructor <;> linarith


lemma sin_two_theta_ge (h1 : 1 ≤ S.card) (h34 : 4 * S.card ≤ 3 * Fintype.card X) :
    Real.sqrt ((S.card : ℝ) / Fintype.card X) ≤ Real.sin (2 * theta S) := by
  have hN : (0 : ℝ) < Fintype.card X := by exact_mod_cast card_pos h1
  have hc : (1 : ℝ) / 2 ≤ Real.cos (theta S) := by
    rw [cos_theta h1]
    have : Real.sqrt (1 / 4) = (1 : ℝ) / 2 := by
      rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
    refine le_trans (le_of_eq this.symm) (Real.sqrt_le_sqrt ?_)
    rw [le_div_iff₀ hN]
    have : (4 * S.card : ℝ) ≤ 3 * Fintype.card X := by exact_mod_cast h34
    linarith
  rw [Real.sin_two_mul, ← sin_theta h1]
  have : 0 ≤ Real.sin (theta S) := by rw [sin_theta h1]; exact Real.sqrt_nonneg _
  nlinarith

lemma sin_two_theta_pos (h1 : 1 ≤ S.card) (h34 : 4 * S.card ≤ 3 * Fintype.card X) :
    0 < Real.sin (2 * theta S) := by
  refine lt_of_lt_of_le ?_ (sin_two_theta_ge h1 h34)
  apply Real.sqrt_pos.2
  have : (0 : ℝ) < Fintype.card X := by exact_mod_cast card_pos h1
  have : (0 : ℝ) < S.card := by exact_mod_cast h1
  positivity

lemma mstar_le (h1 : 1 ≤ S.card) (h34 : 4 * S.card ≤ 3 * Fintype.card X) :
    1 / Real.sin (2 * theta S) ≤ Real.sqrt ((Fintype.card X : ℝ) / S.card) := by
  have hN : (0 : ℝ) < Fintype.card X := by exact_mod_cast card_pos h1
  have ht : (0 : ℝ) < S.card := by exact_mod_cast h1
  have hp : 0 < Real.sqrt ((S.card : ℝ) / Fintype.card X) := Real.sqrt_pos.2 (by positivity)
  have e : Real.sqrt ((Fintype.card X : ℝ) / S.card) = 1 / Real.sqrt ((S.card : ℝ) / Fintype.card X) := by
    rw [one_div, ← Real.sqrt_inv, inv_div]
  rw [e]
  exact one_div_le_one_div_of_le hp (sin_two_theta_ge h1 h34)

lemma mstar_ge_one (h1 : 1 ≤ S.card) (h34 : 4 * S.card ≤ 3 * Fintype.card X) :
    1 ≤ 1 / Real.sin (2 * theta S) := by
  rw [le_div_iff₀ (sin_two_theta_pos h1 h34)]; simpa using Real.sin_le_one _

lemma sqrt_ratio_le (h1 : 1 ≤ S.card) :
    Real.sqrt ((Fintype.card X : ℝ) / S.card) ≤ Real.sqrt (Fintype.card X) := by
  apply Real.sqrt_le_sqrt
  have : (1 : ℝ) ≤ S.card := by exact_mod_cast h1
  have hN : (0 : ℝ) ≤ Fintype.card X := Nat.cast_nonneg _
  exact div_le_self hN this

/-- The first round index whose cap reaches `1 / sin (2θ)`. -/
lemma exists_K0 (h1 : 1 ≤ S.card) (h34 : 4 * S.card ≤ 3 * Fintype.card X) :
    ∃ K0 : ℕ, 1 / Real.sin (2 * theta S) ≤ (6 / 5) ^ K0 ∧
      ((6 : ℝ) / 5) ^ K0 ≤ 6 / 5 * (1 / Real.sin (2 * theta S)) := by
  have hex : ∃ k : ℕ, 1 / Real.sin (2 * theta S) < ((6 : ℝ) / 5) ^ k :=
    pow_unbounded_of_one_lt _ (by norm_num)
  classical
  refine ⟨Nat.find hex, (Nat.find_spec hex).le, ?_⟩
  have hm := mstar_ge_one h1 h34
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h, pow_zero]; linarith
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    have := Nat.find_min hex (show j < Nat.find hex by omega)
    rw [hj, pow_succ]
    have := not_lt.1 this
    nlinarith

lemma pRound_ge (h1 : 1 ≤ S.card) (h34 : 4 * S.card ≤ 3 * Fintype.card X) (K0 : ℕ)
    (hK : 1 / Real.sin (2 * theta S) ≤ (6 / 5) ^ K0) (k : ℕ) (hk : K0 ≤ k) :
    1 / 4 ≤ pRound S k := by
  have hN := card_pos h1
  have hcap : 1 / Real.sin (2 * theta S) ≤ capM (Fintype.card X) k := by
    unfold capM
    refine le_min ?_ ((mstar_le h1 h34).trans (sqrt_ratio_le h1))
    exact hK.trans (pow_le_pow_right₀ (by norm_num) hk)
  exact (round_success h1 (mk (Fintype.card X) k) (mk_one_le _ k hN)
    (hcap.trans (mk_ge _ k))).1

/-- Expected number of calls of the growing schedule, for `t ≤ 3N/4`:
at most `36 sqrt (N / t)`. -/
theorem expected_calls_le (h1 : 1 ≤ S.card) (h34 : 4 * S.card ≤ 3 * Fintype.card X) :
    Summable (fun k => surv (pRound S) k * cRound (Fintype.card X) k) ∧
      expectedCalls S ≤ 36 * Real.sqrt ((Fintype.card X : ℝ) / S.card) := by
  obtain ⟨K0, hK0, hK1⟩ := exists_K0 h1 h34
  obtain ⟨hs, hb⟩ := stage_bound (pRound S) (cRound (Fintype.card X)) 2 K0
    (fun k => (pRound_bounds h1 k).1) (fun k => (pRound_bounds h1 k).2)
    (fun k hk => pRound_ge h1 h34 K0 hK0 k hk) (fun k => (cRound_bounds h1 k).1)
    (fun k => (cRound_bounds h1 k).2)
  refine ⟨hs, ?_⟩
  unfold expectedCalls
  have := mstar_le h1 h34
  nlinarith

/-- Expected number of calls of the schedule with an extra random guess after each round, for every
`1 ≤ t ≤ N`: at most `54 sqrt (N / t) + 45`. -/
theorem expected_calls_le_all (h1 : 1 ≤ S.card) :
    Summable (fun k => surv (pGuess S) k * (cRound (Fintype.card X) k + 1)) ∧
      expectedCallsAll S ≤ 54 * Real.sqrt ((Fintype.card X : ℝ) / S.card) + 45 := by
  have hN : (0 : ℝ) < Fintype.card X := by exact_mod_cast card_pos h1
  have ht : (0 : ℝ) < S.card := by exact_mod_cast h1
  have hle : (S.card : ℝ) ≤ Fintype.card X := tN_le h1
  have hu0 : 0 ≤ (S.card : ℝ) / Fintype.card X := by positivity
  have hu1 : (S.card : ℝ) / Fintype.card X ≤ 1 := by rw [div_le_one hN]; exact hle
  have hg0 : ∀ k, 0 ≤ pGuess S k := by
    intro k; have := pRound_bounds h1 k; unfold pGuess
    nlinarith [mul_nonneg (sub_nonneg.2 this.2) (sub_nonneg.2 hu1), mul_nonneg this.1 hu0]
  have hg1 : ∀ k, pGuess S k ≤ 1 := by
    intro k; have := pRound_bounds h1 k; unfold pGuess
    nlinarith [mul_nonneg (sub_nonneg.2 this.2) (sub_nonneg.2 hu1)]
  have hgp : ∀ k, pRound S k ≤ pGuess S k := by
    intro k; have := pRound_bounds h1 k; unfold pGuess
    nlinarith [mul_nonneg (sub_nonneg.2 this.2) hu0]
  have hc0 : ∀ k, 0 ≤ cRound (Fintype.card X) k + 1 := fun k => by
    linarith [(cRound_bounds h1 k).1]
  have hc : ∀ k, cRound (Fintype.card X) k + 1 ≤ 3 * (6 / 5) ^ k := fun k => by
    have := (cRound_bounds h1 k).2
    have : (1 : ℝ) ≤ (6 / 5) ^ k := one_le_pow₀ (by norm_num)
    linarith
  by_cases h34 : 4 * S.card ≤ 3 * Fintype.card X
  · obtain ⟨K0, hK0, hK1⟩ := exists_K0 h1 h34
    obtain ⟨hs, hb⟩ := stage_bound (pGuess S) (fun k => cRound (Fintype.card X) k + 1) 3 K0 hg0 hg1
      (fun k hk => (pRound_ge h1 h34 K0 hK0 k hk).trans (hgp k)) hc0 hc
    refine ⟨hs, ?_⟩
    unfold expectedCallsAll
    have := mstar_le h1 h34
    nlinarith
  · push_neg at h34
    have hK : ∀ k, 0 ≤ k → 1 / 4 ≤ pGuess S k := by
      intro k _
      have := pRound_bounds h1 k
      have h3 : (3 : ℝ) / 4 < S.card / Fintype.card X := by
        rw [lt_div_iff₀ hN]
        have : (3 * Fintype.card X : ℝ) < 4 * S.card := by exact_mod_cast h34
        linarith
      unfold pGuess
      nlinarith [mul_nonneg this.1 (sub_nonneg.2 hu1), mul_nonneg (sub_nonneg.2 this.2) hu0]
    obtain ⟨hs, hb⟩ := stage_bound (pGuess S) (fun k => cRound (Fintype.card X) k + 1) 3 0 hg0 hg1
      hK hc0 hc
    refine ⟨hs, ?_⟩
    unfold expectedCallsAll
    have : 0 ≤ Real.sqrt ((Fintype.card X : ℝ) / S.card) := Real.sqrt_nonneg _
    simp only [pow_zero, mul_one] at hb
    linarith

end schedule

/-! ### Non-vacuity of the schedule bounds -/

section nonvac

lemma one0_card (N : ℕ) [NeZero N] : (one0 N).card = 1 := by simp [one0]

/-- A concrete instance (`N = 4`, `t = 1`): the hypotheses hold, and the expected number of calls is
at least `1` and at most `72`. -/
theorem nonvac_expected_calls :
    1 ≤ expectedCalls (one0 4) ∧ expectedCalls (one0 4) ≤ 72 := by
  have h1 : 1 ≤ (one0 4).card := by rw [one0_card]
  have h34 : 4 * (one0 4).card ≤ 3 * Fintype.card (Fin 4) := by rw [one0_card]; simp
  obtain ⟨hs, hb⟩ := expected_calls_le h1 h34
  refine ⟨?_, ?_⟩
  · have h0 : surv (pRound (one0 4)) 0 * cRound 4 0 = 1 := by
      have hm : mk 4 0 = 1 := by
        unfold mk; rw [capM_zero 4 (by norm_num)]; simp
      simp [surv, cRound, hm, roundCalls]
    have := hs.sum_le_tsum {0} (fun k _ => mul_nonneg (surv_nonneg _ (fun k => (pRound_bounds h1 k).2) k)
      (cRound_bounds h1 k).1)
    simp only [Finset.sum_singleton, Fintype.card_fin] at this
    unfold expectedCalls
    simp only [Fintype.card_fin]
    linarith
  · have : Real.sqrt ((Fintype.card (Fin 4) : ℝ) / (one0 4).card) = 2 := by
      rw [one0_card]
      simp only [Fintype.card_fin, Nat.cast_ofNat, Nat.cast_one, div_one]
      rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
    linarith

/-- Concrete instance of the round law: for `N = 4`, `t = 1` a round with `M = 2` succeeds with
probability at least `1/4`. -/
theorem nonvac_round : 1 / 4 ≤ roundProb (one0 4) 2 := by
  have h1 : 1 ≤ (one0 4).card := by rw [one0_card]
  refine (round_success h1 2 (by norm_num) ?_).1
  rw [theta_four, show (2 : ℝ) * (Real.pi / 6) = Real.pi / 3 by ring, Real.sin_pi_div_three]
  have h3 : Real.sqrt 3 ≥ 1 := by rw [ge_iff_le, Real.one_le_sqrt]; norm_num
  rw [div_le_iff₀ (by positivity)]
  push_cast
  nlinarith

end nonvac

end U02W4
