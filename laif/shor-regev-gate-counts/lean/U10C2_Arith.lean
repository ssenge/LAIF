import Mathlib

/-!
# Arithmetic of the Barrett reduction and of ripple subtraction

Natural numbers, little endian bits, and the borrow chain of the schoolbook subtraction.
-/

namespace U10C2

/-- `2^(2n) / N` lies between `2^n` and `2^(n+1)` for an `n`-bit modulus `N`. -/
lemma barrett_mu (n N : ℕ) (hn : 1 ≤ n) (h1 : 2 ^ (n - 1) ≤ N) (h2 : N < 2 ^ n) :
    2 ^ n ≤ 2 ^ (2 * n) / N ∧ 2 ^ (2 * n) / N ≤ 2 ^ (n + 1) := by
  have hN : 0 < N := lt_of_lt_of_le (by positivity) h1
  have e : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [two_mul, pow_add]
  constructor
  · rw [Nat.le_div_iff_mul_le hN, e]
    exact Nat.mul_le_mul_left _ h2.le
  · apply Nat.div_le_of_le_mul
    have : 2 ^ (2 * n) = 2 ^ (n - 1) * 2 ^ (n + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [this]
    exact Nat.mul_le_mul_right _ h1

/-- The Barrett step: the estimate `q̂` of the quotient is at most the quotient, off by at most one,
and below `2^n`. -/
lemma barrett_step (n N a y : ℕ) (hn : 2 ≤ n) (h1 : 2 ^ (n - 1) ≤ N) (h2 : N < 2 ^ n)
    (ha : a < N) (hy : y < N) :
    (a * y) * (2 ^ (2 * n) / N) / 2 ^ (2 * n) * N ≤ a * y ∧
    a * y < ((a * y) * (2 ^ (2 * n) / N) / 2 ^ (2 * n) + 2) * N ∧
    (a * y) * (2 ^ (2 * n) / N) / 2 ^ (2 * n) < 2 ^ n ∧
    a * y < 2 ^ (2 * n) ∧ 2 ^ (2 * n) / N < 2 ^ (2 * n) := by
  have hN : 0 < N := lt_of_lt_of_le (by positivity) h1
  have hM : 0 < 2 ^ (2 * n) := by positivity
  have e : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [two_mul, pow_add]
  obtain ⟨hmu1, hmu2⟩ := barrett_mu n N (by omega) h1 h2
  generalize hM' : 2 ^ (2 * n) = M at *
  generalize hmu : M / N = μ at *
  generalize hp : a * y = p at *
  have hpN : p < N * N := hp ▸ Nat.mul_lt_mul'' ha hy
  have hNM : N * N ≤ M := by rw [e]; exact Nat.mul_le_mul h2.le h2.le
  have hpM : p < M := lt_of_lt_of_le hpN hNM
  generalize hq : p * μ / M = q
  have hq1 : M * q ≤ p * μ := hq ▸ Nat.mul_div_le _ _
  have hq2 : p * μ < M * (q + 1) := hq ▸ Nat.lt_mul_div_succ _ hM
  have hμ1 : μ * N ≤ M := hmu ▸ Nat.div_mul_le_self _ _
  have hμ2 : M < N * (μ + 1) := hmu ▸ Nat.lt_mul_div_succ _ hN
  have hqN : q * N ≤ p := by
    apply Nat.le_of_mul_le_mul_left _ hM
    nlinarith [Nat.mul_le_mul_right N hq1, Nat.mul_le_mul_left p hμ1]
  refine ⟨hqN, ?_, ?_, hpM, ?_⟩
  · by_contra h
    push_neg at h
    have e1 := Nat.mul_lt_mul_of_pos_left hq2 hN
    have e2 := Nat.mul_le_mul_left p hμ2.le
    have e3 := Nat.mul_le_mul_left M h
    have e4 := Nat.mul_lt_mul_of_pos_left hpM hN
    nlinarith [e1, e2, e3, e4]
  · have : q < N := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hqN hpN)
    exact this.trans h2
  · have : μ ≤ 2 ^ (n + 1) := hmu2
    have : 2 ^ (n + 1) < M := by
      rw [← hM', pow_lt_pow_iff_right₀ (by norm_num)]; omega
    omega

/-- Reduction from the estimate: with `r' = p - q̂ N` in `[0, 2N)`, `p mod N` is `r'` or `r' - N`. -/
lemma barrett_mod (N p q : ℕ) (hq : q * N ≤ p) (hp : p < (q + 2) * N) :
    p % N = if p - q * N < N then p - q * N else p - q * N - N := by
  have hp' : p = (p - q * N) + N * q := by rw [Nat.mul_comm N q]; omega
  generalize hr : p - q * N = r at *
  have hr2 : r < 2 * N := by nlinarith
  rw [hp', Nat.add_mul_mod_self_left]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (not_lt.1 h)]
    exact Nat.mod_eq_of_lt (by omega)

/-! ### Ripple subtraction -/

/-- The borrow chain: `rbit x y k` is the borrow into position `k`. -/
def rbit (x y : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | k + 1 => xor (y k) ((!(xor (x k) (y k))) && xor (y k) (rbit x y k))

/-- The difference bit at position `k`. -/
def dbit (x y : ℕ → Bool) (k : ℕ) : Bool := xor (xor (x k) (y k)) (rbit x y k)

/-- The number whose first `k` bits are `f 0, ..., f (k-1)`. -/
def sumBits (f : ℕ → Bool) (k : ℕ) : ℕ := ∑ j ∈ Finset.range k, (f j).toNat * 2 ^ j

lemma sumBits_succ (f : ℕ → Bool) (k : ℕ) :
    sumBits f (k + 1) = 2 ^ k * (f k).toNat + sumBits f k := by
  simp [sumBits, Finset.sum_range_succ]; ring

lemma sumBits_lt (f : ℕ → Bool) : ∀ k, sumBits f k < 2 ^ k
  | 0 => by simp [sumBits]
  | k + 1 => by
    rw [sumBits_succ]
    have := sumBits_lt f k
    cases f k <;> simp <;> omega

lemma testBit_sumBits (f : ℕ → Bool) : ∀ k i, i < k → (sumBits f k).testBit i = f i
  | 0, i, hi => by omega
  | k + 1, i, hi => by
    rw [sumBits_succ, Nat.testBit_two_pow_mul_add _ (sumBits_lt f k)]
    by_cases hik : i < k
    · simp [hik, testBit_sumBits f k i hik]
    · have : i = k := by omega
      subst this
      cases f i <;> simp

lemma rbit_dbit_id (x y : ℕ → Bool) (k : ℕ) :
    (x k).toNat + 2 * (rbit x y (k + 1)).toNat
      = (dbit x y k).toNat + (y k).toNat + (rbit x y k).toNat := by
  simp only [rbit, dbit]
  generalize x k = xk
  generalize y k = yk
  generalize rbit x y k = bk
  cases xk <;> cases yk <;> cases bk <;> decide

lemma ripple_key (X Y : ℕ) (x y : ℕ → Bool) (L : ℕ) (hx : ∀ k < L, x k = X.testBit k)
    (hy : ∀ k < L, y k = Y.testBit k) :
    ∀ k ≤ L, X % 2 ^ k + (rbit x y k).toNat * 2 ^ k = sumBits (dbit x y) k + Y % 2 ^ k
  | 0, _ => by simp [rbit, sumBits, Nat.mod_one]
  | k + 1, hk => by
    have IH := ripple_key X Y x y L hx hy k (by omega)
    have hid := rbit_dbit_id x y k
    have hxk : (x k).toNat = X / 2 ^ k % 2 := by rw [hx k (by omega), Nat.toNat_testBit]
    have hyk : (y k).toNat = Y / 2 ^ k % 2 := by rw [hy k (by omega), Nat.toNat_testBit]
    rw [sumBits_succ, Nat.mod_pow_succ, Nat.mod_pow_succ]
    simp only [Nat.pow_succ] at *
    rw [hxk, hyk] at hid
    generalize 2 ^ k = P at *
    generalize X / P % 2 = u at *
    generalize Y / P % 2 = v at *
    generalize (rbit x y (k + 1)).toNat = b' at *
    generalize (rbit x y k).toNat = b at *
    generalize (dbit x y k).toNat = d at *
    generalize X % P = A at *
    generalize Y % P = B at *
    generalize sumBits (dbit x y) k = S at *
    have : (b' * (P * 2)) = P * (2 * b') := by ring
    rw [this]
    nlinarith [hid, IH]

/-- The ripple subtraction of `L`-bit numbers: the difference bits are the bits of `D` with
`X + b 2^L = D + Y`, the final borrow is `[X < Y]`. -/
lemma ripple_final (L X Y : ℕ) (x y : ℕ → Bool) (hx : ∀ k < L, x k = X.testBit k)
    (hy : ∀ k < L, y k = Y.testBit k) (hX : X < 2 ^ L) (hY : Y < 2 ^ L) :
    sumBits (dbit x y) L < 2 ^ L ∧
    X + (rbit x y L).toNat * 2 ^ L = sumBits (dbit x y) L + Y ∧
    rbit x y L = decide (X < Y) ∧
    ∀ k < L, dbit x y k = (sumBits (dbit x y) L).testBit k := by
  have key := ripple_key X Y x y L hx hy L le_rfl
  rw [Nat.mod_eq_of_lt hX, Nat.mod_eq_of_lt hY] at key
  have hD := sumBits_lt (dbit x y) L
  refine ⟨hD, key, ?_, fun k hk => (testBit_sumBits _ L k hk).symm⟩
  generalize 2 ^ L = P at *
  generalize sumBits (dbit x y) L = D at *
  cases h : rbit x y L <;> simp [h] at key ⊢ <;> omega

/-- Identifying the difference: if `(Y + r) mod M = X` and `r < M`, then `D = r`. -/
lemma ripple_diff (X Y D M r b : ℕ) (hD : D < M) (hr : r < M) (hX : X < M) (hY : Y < M)
    (hb : b ≤ 1) (heq : X + b * M = D + Y) (hmod : (Y + r) % M = X) : D = r := by
  by_cases h : Y + r < M
  · rw [Nat.mod_eq_of_lt h] at hmod
    interval_cases b <;> omega
  · rw [Nat.mod_eq_sub_mod (not_lt.1 h), Nat.mod_eq_of_lt (by omega)] at hmod
    interval_cases b <;> omega

end U10C2
