import Targets.Common

/-!
# T15: amplification cost exponent of k-path for every k >= 6

For every `k ≥ 6` there are `k1`, `l2` with `P = 2^{-k} C(k1+1, k-k1-l2) C(k-k1-1, l2) > 0`,
`L = k1 + l2` labels and `4 ^ L / P ≤ (k+1)^4 (8/3)^k`, that is `2 ^ L / √P ≤ (k+1)^2 (8/3)^(k/2)`.
For `k = 6t` this is `QuantumSieve.kpath_cost` (with `k1 = 3t`, `l2 = t`); this statement covers every
`k`.  Proof: README, paragraph "k-path" (`k1 = k/2`, `l2 = k/6`),
with the bounds of `QuantumSieve.choose_lower` and rounding to integers.
-/

namespace Targets

/-- The core estimate for `k = 6t + r`, `k1 = 3t + a` with `a = r / 2` and `l2 = t`: if the
product of binomials is at least `(2/3) C(3t, t)^2`, the cost inequality holds. -/
theorem kpath_core (t r a : ℕ) (ht : 1 ≤ t) (hr : r < 6) (ha : a = r / 2) (P : ℝ)
    (hP : (2 / 3 : ℝ) * (((3 * t).choose t : ℕ) : ℝ) ^ 2 ≤ P) :
    (4 : ℝ) ^ (3 * t + a + t) * 2 ^ (6 * t + r)
      ≤ (((6 * t + r : ℕ) : ℝ) + 1) ^ 4 * (8 / 3 : ℝ) ^ (6 * t + r) * P := by
  have h0 := QuantumSieve.choose_lower t
  have hid := QuantumSieve.exponent_identity t
  set c : ℝ := (((3 * t).choose t : ℕ) : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hsq : (((27 : ℝ) / 4) ^ t) ^ 2 ≤ (3 * (t : ℝ) + 1) ^ 2 * (3 / 2 * P) := by
    have h3 : (((27 : ℝ) / 4) ^ t) ^ 2 ≤ ((3 * (t : ℝ) + 1) * c) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h0 2
    have h4 : c ^ 2 ≤ 3 / 2 * P := by linarith
    calc _ ≤ ((3 * (t : ℝ) + 1) * c) ^ 2 := h3
      _ = (3 * (t : ℝ) + 1) ^ 2 * c ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
  have hLHS : (4 : ℝ) ^ (3 * t + a + t) * 2 ^ (6 * t + r)
      = ((8 : ℝ) / 3) ^ (6 * t) * (((27 : ℝ) / 4) ^ t) ^ 2 * (4 ^ a * 2 ^ r) := by
    have e : 3 * t + a + t = 4 * t + a := by ring
    rw [e, pow_add, pow_add, ← mul_assoc, mul_assoc ((4 : ℝ) ^ (4 * t)) _ _, mul_comm (4 ^ a : ℝ),
      ← mul_assoc, hid]
    ring
  have hpoly : (4 : ℝ) ^ a * 2 ^ r * ((3 * (t : ℝ) + 1) ^ 2 * (3 / 2))
      ≤ (((6 * t + r : ℕ) : ℝ) + 1) ^ 4 * (8 / 3 : ℝ) ^ r := by
    have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
    push_cast
    interval_cases r <;> subst ha <;> norm_num <;> nlinarith [mul_nonneg (sub_nonneg.2 ht') (sub_nonneg.2 ht'),
      pow_nonneg (sub_nonneg.2 ht') 3, pow_nonneg (sub_nonneg.2 ht') 4]
  have hP0 : 0 ≤ P := le_trans (by positivity) hP
  rw [hLHS, pow_add (8 / 3 : ℝ)]
  have hpos : (0 : ℝ) ≤ ((8 : ℝ) / 3) ^ (6 * t) := by positivity
  calc ((8 : ℝ) / 3) ^ (6 * t) * (((27 : ℝ) / 4) ^ t) ^ 2 * (4 ^ a * 2 ^ r)
      ≤ ((8 : ℝ) / 3) ^ (6 * t) * ((3 * (t : ℝ) + 1) ^ 2 * (3 / 2 * P)) * (4 ^ a * 2 ^ r) := by
        gcongr
    _ = ((8 : ℝ) / 3) ^ (6 * t) * ((4 ^ a * 2 ^ r) * ((3 * (t : ℝ) + 1) ^ 2 * (3 / 2))) * P := by ring
    _ ≤ ((8 : ℝ) / 3) ^ (6 * t) * ((((6 * t + r : ℕ) : ℝ) + 1) ^ 4 * (8 / 3 : ℝ) ^ r) * P := by
        gcongr
    _ = _ := by ring

/-- `C(3t, t) ≤ C(3t + i, t)`. -/
theorem base_le_shift (t i : ℕ) : (3 * t).choose t ≤ (3 * t + i).choose t :=
  Nat.choose_le_choose t (by omega)

/-- `C(n, m) ≤ C(n + 1, m + 1)`. -/
theorem choose_le_succ_succ (n m : ℕ) : n.choose m ≤ (n + 1).choose (m + 1) := by
  rw [Nat.choose_succ_succ]; omega

/-- The cost inequality with the nonnegativity of the exponents and the binomial lower bounds
given as hypotheses, for `k = 6t + r`, `k1 = 3t + r/2`, `l2 = t`. -/
theorem kpath_case (t r m j : ℕ) (ht : 1 ≤ t) (hr : r < 6)
    (hm : 6 * t + r - (3 * t + r / 2) - t = m) (hj : 6 * t + r - (3 * t + r / 2) - 1 = j)
    (hA : (3 * t).choose t ≤ (3 * t + r / 2 + 1).choose m)
    (hB : 2 * (3 * t).choose t ≤ 3 * j.choose t) :
    (4 : ℝ) ^ (3 * t + r / 2 + t) * 2 ^ (6 * t + r)
      ≤ (((6 * t + r : ℕ) : ℝ) + 1) ^ 4 * (8 / 3 : ℝ) ^ (6 * t + r)
        * (((3 * t + r / 2 + 1).choose m * j.choose t : ℕ) : ℝ) := by
  apply kpath_core t r (r / 2) ht hr rfl
  have hA' : (((3 * t).choose t : ℕ) : ℝ) ≤ ((3 * t + r / 2 + 1).choose m : ℕ) := by exact_mod_cast hA
  have hB' : 2 * (((3 * t).choose t : ℕ) : ℝ) ≤ 3 * (j.choose t : ℕ) := by exact_mod_cast hB
  push_cast
  have h0 : (0 : ℝ) ≤ (((3 * t).choose t : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_le_mul hA' (show (2 / 3 : ℝ) * (((3 * t).choose t : ℕ) : ℝ) ≤ (j.choose t : ℕ) by linarith)
    (by positivity) (le_trans h0 hA')]

theorem kpath_cost_all_k (k : ℕ) (hk : 6 ≤ k) :
    ∃ k1 l2 : ℕ, 1 ≤ k1 ∧ k1 < k ∧ l2 + 1 ≤ k - k1 ∧ 1 ≤ k - k1 - l2 ∧ k - k1 - l2 ≤ k1 + 1 ∧
      (4 : ℝ) ^ (k1 + l2) * 2 ^ k
        ≤ ((k : ℝ) + 1) ^ 4 * (8 / 3 : ℝ) ^ k
          * (((k1 + 1).choose (k - k1 - l2) * (k - k1 - 1).choose l2 : ℕ) : ℝ) := by
  obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < 6 ∧ k = 6 * t + r := ⟨k / 6, k % 6, by omega, by omega⟩
  have ht : 1 ≤ t := by omega
  refine ⟨3 * t + r / 2, t, by omega, by omega, by omega, by omega, by omega, ?_⟩
  have hb : 3 * (3 * t - 1).choose t = 2 * (3 * t).choose t := QuantumSieve.choose_prev_b t ht
  have sy : ∀ n j : ℕ, j ≤ n → n.choose j = n.choose (n - j) := fun n j h => (Nat.choose_symm h).symm
  obtain ⟨m, hm⟩ : ∃ m, 6 * t + r - (3 * t + r / 2) - t = m := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, 6 * t + r - (3 * t + r / 2) - 1 = j := ⟨_, rfl⟩
  rw [hm, hj]
  have hs := kpath_case t r m j ht hr hm hj
  have h1 := base_le_shift t 1
  have h2 := base_le_shift t 2
  have h3 := choose_le_succ_succ (3 * t + 1) t
  have h4 := choose_le_succ_succ (3 * t + 2) t
  have h5 := base_le_shift t 3
  have e1 : (3 * t + 1).choose (2 * t + 1) = (3 * t + 1).choose t := by
    rw [sy (3 * t + 1) (2 * t + 1) (by omega)]; congr 1; omega
  have e2 : (3 * t + 2).choose (2 * t + 1) = (3 * t + 2).choose (t + 1) := by
    rw [sy (3 * t + 2) (2 * t + 1) (by omega)]; congr 1; omega
  have e3 : (3 * t + 2).choose (2 * t + 2) = (3 * t + 2).choose t := by
    rw [sy (3 * t + 2) (2 * t + 2) (by omega)]; congr 1; omega
  have e4 : (3 * t + 3).choose (2 * t + 2) = (3 * t + 3).choose (t + 1) := by
    rw [sy (3 * t + 3) (2 * t + 2) (by omega)]; congr 1; omega
  have e5 : (3 * t + 3).choose (2 * t + 3) = (3 * t + 3).choose t := by
    rw [sy (3 * t + 3) (2 * t + 3) (by omega)]; congr 1; omega
  have e0 : (3 * t + 1).choose (2 * t) = (3 * t + 1).choose (t + 1) := by
    rw [sy (3 * t + 1) (2 * t) (by omega)]; congr 1; omega
  have f1 : (3 * t).choose t ≤ (3 * t + 1).choose (t + 1) := by
    have := choose_le_succ_succ (3 * t) t; simpa using this
  have f2 : (3 * t).choose t ≤ (3 * t + 1).choose t := base_le_shift t 1
  have f3 : (3 * t + 1).choose t ≤ (3 * t + 2).choose (t + 1) := choose_le_succ_succ (3 * t + 1) t
  have f4 : (3 * t + 2).choose t ≤ (3 * t + 3).choose (t + 1) := choose_le_succ_succ (3 * t + 2) t
  have f5 : (3 * t).choose t ≤ (3 * t + 2).choose t := base_le_shift t 2
  have f6 : (3 * t).choose t ≤ (3 * t + 3).choose t := base_le_shift t 3
  interval_cases r
  · have hm' : m = 2 * t := by omega
    have hj' : j = 3 * t - 1 := by omega
    subst hm' hj'
    exact hs (by rw [e0]; simpa using f1) (by omega)
  · have hm' : m = 2 * t + 1 := by omega
    have hj' : j = 3 * t := by omega
    subst hm' hj'
    exact hs (by simpa [e1] using f2) (by omega)
  · have hm' : m = 2 * t + 1 := by omega
    have hj' : j = 3 * t := by omega
    subst hm' hj'
    exact hs (by simpa [e2] using le_trans f2 f3) (by omega)
  · have hm' : m = 2 * t + 2 := by omega
    have hj' : j = 3 * t + 1 := by omega
    subst hm' hj'
    exact hs (by simpa [e3] using f5) (by have := f2; omega)
  · have hm' : m = 2 * t + 2 := by omega
    have hj' : j = 3 * t + 1 := by omega
    subst hm' hj'
    exact hs (by simpa [e4] using le_trans f5 f4) (by have := f2; omega)
  · have hm' : m = 2 * t + 3 := by omega
    have hj' : j = 3 * t + 2 := by omega
    subst hm' hj'
    exact hs (by simpa [e5] using f6) (by have := f5; omega)

/-- Binomial coefficient through falling factorials, evaluable by the kernel. -/
def fastChoose (n j : ℕ) : ℕ := n.descFactorial j / j.factorial

theorem fastChoose_eq (n j : ℕ) : n.choose j = fastChoose n j :=
  Nat.choose_eq_descFactorial_div_factorial n j

/-- Integer form of the failing inequality for `k = 1000` and base `5/2`. -/
def failsAt (k1 l2 : ℕ) : Bool :=
  decide (1001 ^ 4 * 5 ^ 1000 * (fastChoose (k1 + 1) (1000 - k1 - l2) * fastChoose (999 - k1) l2)
    < 4 ^ (k1 + l2) * 2 ^ 2000)

set_option maxRecDepth 100000 in
theorem fails_chunk_0 : ∀ k1 ∈ Finset.Ico 0 50, ∀ l2 ∈ Finset.range 1000, 1 ≤ k1 → l2 + 1 ≤ 1000 - k1 →
    1 ≤ 1000 - k1 - l2 → 1000 - k1 - l2 ≤ k1 + 1 → failsAt k1 l2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem fails_chunk_1 : ∀ k1 ∈ Finset.Ico 50 100, ∀ l2 ∈ Finset.range 1000, 1 ≤ k1 → l2 + 1 ≤ 1000 - k1 →
    1 ≤ 1000 - k1 - l2 → 1000 - k1 - l2 ≤ k1 + 1 → failsAt k1 l2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem fails_chunk_2 : ∀ k1 ∈ Finset.Ico 100 150, ∀ l2 ∈ Finset.range 1000, 1 ≤ k1 → l2 + 1 ≤ 1000 - k1 →
    1 ≤ 1000 - k1 - l2 → 1000 - k1 - l2 ≤ k1 + 1 → failsAt k1 l2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem fails_chunk_3 : ∀ k1 ∈ Finset.Ico 150 200, ∀ l2 ∈ Finset.range 1000, 1 ≤ k1 → l2 + 1 ≤ 1000 - k1 →
    1 ≤ 1000 - k1 - l2 → 1000 - k1 - l2 ≤ k1 + 1 → failsAt k1 l2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem fails_chunk_4 : ∀ k1 ∈ Finset.Ico 200 250, ∀ l2 ∈ Finset.range 1000, 1 ≤ k1 → l2 + 1 ≤ 1000 - k1 →
    1 ≤ 1000 - k1 - l2 → 1000 - k1 - l2 ≤ k1 + 1 → failsAt k1 l2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem fails_chunk_5 : ∀ k1 ∈ Finset.Ico 250 300, ∀ l2 ∈ Finset.range 1000, 1 ≤ k1 → l2 + 1 ≤ 1000 - k1 →
    1 ≤ 1000 - k1 - l2 → 1000 - k1 - l2 ≤ k1 + 1 → failsAt k1 l2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem fails_chunk_6 : ∀ k1 ∈ Finset.Ico 300 350, ∀ l2 ∈ Finset.range 1000, 1 ≤ k1 → l2 + 1 ≤ 1000 - k1 →
    1 ≤ 1000 - k1 - l2 → 1000 - k1 - l2 ≤ k1 + 1 → failsAt k1 l2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem fails_chunk_7 : ∀ k1 ∈ Finset.Ico 350 400, ∀ l2 ∈ Finset.range 1000, 1 ≤ k1 → l2 + 1 ≤ 1000 - k1 →
    1 ≤ 1000 - k1 - l2 → 1000 - k1 - l2 ≤ k1 + 1 → failsAt k1 l2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem fails_chunk_8 : ∀ k1 ∈ Finset.Ico 400 450, ∀ l2 ∈ Finset.range 1000, 1 ≤ k1 → l2 + 1 ≤ 1000 - k1 →
    1 ≤ 1000 - k1 - l2 → 1000 - k1 - l2 ≤ k1 + 1 → failsAt k1 l2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem fails_chunk_9 : ∀ k1 ∈ Finset.Ico 450 500, ∀ l2 ∈ Finset.range 1000, 1 ≤ k1 → l2 + 1 ≤ 1000 - k1 →
    1 ≤ 1000 - k1 - l2 → 1000 - k1 - l2 ≤ k1 + 1 → failsAt k1 l2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem fails_chunk_10 : ∀ k1 ∈ Finset.Ico 500 550, ∀ l2 ∈ Finset.range 1000, 1 ≤ k1 → l2 + 1 ≤ 1000 - k1 →
    1 ≤ 1000 - k1 - l2 → 1000 - k1 - l2 ≤ k1 + 1 → failsAt k1 l2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem fails_chunk_11 : ∀ k1 ∈ Finset.Ico 550 600, ∀ l2 ∈ Finset.range 1000, 1 ≤ k1 → l2 + 1 ≤ 1000 - k1 →
    1 ≤ 1000 - k1 - l2 → 1000 - k1 - l2 ≤ k1 + 1 → failsAt k1 l2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem fails_chunk_12 : ∀ k1 ∈ Finset.Ico 600 650, ∀ l2 ∈ Finset.range 1000, 1 ≤ k1 → l2 + 1 ≤ 1000 - k1 →
    1 ≤ 1000 - k1 - l2 → 1000 - k1 - l2 ≤ k1 + 1 → failsAt k1 l2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem fails_chunk_13 : ∀ k1 ∈ Finset.Ico 650 700, ∀ l2 ∈ Finset.range 1000, 1 ≤ k1 → l2 + 1 ≤ 1000 - k1 →
    1 ≤ 1000 - k1 - l2 → 1000 - k1 - l2 ≤ k1 + 1 → failsAt k1 l2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem fails_chunk_14 : ∀ k1 ∈ Finset.Ico 700 750, ∀ l2 ∈ Finset.range 1000, 1 ≤ k1 → l2 + 1 ≤ 1000 - k1 →
    1 ≤ 1000 - k1 - l2 → 1000 - k1 - l2 ≤ k1 + 1 → failsAt k1 l2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem fails_chunk_15 : ∀ k1 ∈ Finset.Ico 750 800, ∀ l2 ∈ Finset.range 1000, 1 ≤ k1 → l2 + 1 ≤ 1000 - k1 →
    1 ≤ 1000 - k1 - l2 → 1000 - k1 - l2 ≤ k1 + 1 → failsAt k1 l2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem fails_chunk_16 : ∀ k1 ∈ Finset.Ico 800 850, ∀ l2 ∈ Finset.range 1000, 1 ≤ k1 → l2 + 1 ≤ 1000 - k1 →
    1 ≤ 1000 - k1 - l2 → 1000 - k1 - l2 ≤ k1 + 1 → failsAt k1 l2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem fails_chunk_17 : ∀ k1 ∈ Finset.Ico 850 900, ∀ l2 ∈ Finset.range 1000, 1 ≤ k1 → l2 + 1 ≤ 1000 - k1 →
    1 ≤ 1000 - k1 - l2 → 1000 - k1 - l2 ≤ k1 + 1 → failsAt k1 l2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem fails_chunk_18 : ∀ k1 ∈ Finset.Ico 900 950, ∀ l2 ∈ Finset.range 1000, 1 ≤ k1 → l2 + 1 ≤ 1000 - k1 →
    1 ≤ 1000 - k1 - l2 → 1000 - k1 - l2 ≤ k1 + 1 → failsAt k1 l2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem fails_chunk_19 : ∀ k1 ∈ Finset.Ico 950 1000, ∀ l2 ∈ Finset.range 1000, 1 ≤ k1 → l2 + 1 ≤ 1000 - k1 →
    1 ≤ 1000 - k1 - l2 → 1000 - k1 - l2 ≤ k1 + 1 → failsAt k1 l2 = true := by
  decide +kernel

/-- Finite check over all admissible `(k1, l2)` at `k = 1000`. -/
theorem fails_all : ∀ k1 ∈ Finset.range 1000, ∀ l2 ∈ Finset.range 1000, 1 ≤ k1 → l2 + 1 ≤ 1000 - k1 →
    1 ≤ 1000 - k1 - l2 → 1000 - k1 - l2 ≤ k1 + 1 → failsAt k1 l2 = true := by
  intro k1 hk1
  have hk : k1 < 1000 := Finset.mem_range.1 hk1
  have hc : (k1 ∈ Finset.Ico 0 50) ∨ (k1 ∈ Finset.Ico 50 100) ∨ (k1 ∈ Finset.Ico 100 150) ∨ (k1 ∈ Finset.Ico 150 200) ∨ (k1 ∈ Finset.Ico 200 250) ∨ (k1 ∈ Finset.Ico 250 300) ∨ (k1 ∈ Finset.Ico 300 350) ∨ (k1 ∈ Finset.Ico 350 400) ∨ (k1 ∈ Finset.Ico 400 450) ∨ (k1 ∈ Finset.Ico 450 500) ∨ (k1 ∈ Finset.Ico 500 550) ∨ (k1 ∈ Finset.Ico 550 600) ∨ (k1 ∈ Finset.Ico 600 650) ∨ (k1 ∈ Finset.Ico 650 700) ∨ (k1 ∈ Finset.Ico 700 750) ∨ (k1 ∈ Finset.Ico 750 800) ∨ (k1 ∈ Finset.Ico 800 850) ∨ (k1 ∈ Finset.Ico 850 900) ∨ (k1 ∈ Finset.Ico 900 950) ∨ (k1 ∈ Finset.Ico 950 1000) := by
    simp only [Finset.mem_Ico]; omega
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19
  · exact fails_chunk_0 k1 h0
  · exact fails_chunk_1 k1 h1
  · exact fails_chunk_2 k1 h2
  · exact fails_chunk_3 k1 h3
  · exact fails_chunk_4 k1 h4
  · exact fails_chunk_5 k1 h5
  · exact fails_chunk_6 k1 h6
  · exact fails_chunk_7 k1 h7
  · exact fails_chunk_8 k1 h8
  · exact fails_chunk_9 k1 h9
  · exact fails_chunk_10 k1 h10
  · exact fails_chunk_11 k1 h11
  · exact fails_chunk_12 k1 h12
  · exact fails_chunk_13 k1 h13
  · exact fails_chunk_14 k1 h14
  · exact fails_chunk_15 k1 h15
  · exact fails_chunk_16 k1 h16
  · exact fails_chunk_17 k1 h17
  · exact fails_chunk_18 k1 h18
  · exact fails_chunk_19 k1 h19

set_option exponentiation.threshold 3000 in
/-- Non-vacuity: `k = 6` with `k1 = 3`, `l2 = 1` (count `12`); and with the base `5/2` no
admissible `(k1, l2)` works at `k = 1000`. -/
theorem kpath_cost_all_k_content :
    ((4 : ℝ) ^ (3 + 1) * 2 ^ 6 ≤ ((6 : ℝ) + 1) ^ 4 * (8 / 3 : ℝ) ^ 6
        * (((3 + 1).choose (6 - 3 - 1) * (6 - 3 - 1).choose 1 : ℕ) : ℝ)) ∧
    ¬ ∃ k1 l2 : ℕ, 1 ≤ k1 ∧ k1 < 1000 ∧ l2 + 1 ≤ 1000 - k1 ∧ 1 ≤ 1000 - k1 - l2 ∧
      1000 - k1 - l2 ≤ k1 + 1 ∧
      (4 : ℝ) ^ (k1 + l2) * 2 ^ 1000
        ≤ ((1000 : ℝ) + 1) ^ 4 * (5 / 2 : ℝ) ^ 1000
          * (((k1 + 1).choose (1000 - k1 - l2) * (1000 - k1 - 1).choose l2 : ℕ) : ℝ) := by
  refine ⟨by norm_num [Nat.choose], ?_⟩
  rintro ⟨k1, l2, h1, h2, h3, h4, h5, h⟩
  have hf := fails_all k1 (Finset.mem_range.2 h2) l2 (Finset.mem_range.2 (by omega)) h1 h3 h4 h5
  simp only [failsAt, decide_eq_true_eq] at hf
  have e : 1000 - k1 - 1 = 999 - k1 := by omega
  rw [e, fastChoose_eq, fastChoose_eq] at h
  have h' : (4 : ℝ) ^ (k1 + l2) * 2 ^ 2000
      ≤ 1001 ^ 4 * 5 ^ 1000
        * (((fastChoose (k1 + 1) (1000 - k1 - l2) * fastChoose (999 - k1) l2 : ℕ)) : ℝ) := by
    have h2k : (0 : ℝ) < 2 ^ 1000 := by positivity
    have := mul_le_mul_of_nonneg_right h h2k.le
    have e2 : ((5 : ℝ) / 2) ^ 1000 * 2 ^ 1000 = 5 ^ 1000 := by
      rw [← mul_pow]; norm_num
    calc (4 : ℝ) ^ (k1 + l2) * 2 ^ 2000 = 4 ^ (k1 + l2) * 2 ^ 1000 * 2 ^ 1000 := by ring
      _ ≤ _ := this
      _ = _ := by push_cast at e2 ⊢; rw [← e2]; ring
  have h'' : 4 ^ (k1 + l2) * 2 ^ 2000
      ≤ 1001 ^ 4 * 5 ^ 1000 * (fastChoose (k1 + 1) (1000 - k1 - l2) * fastChoose (999 - k1) l2) := by
    exact_mod_cast h'
  omega

end Targets
