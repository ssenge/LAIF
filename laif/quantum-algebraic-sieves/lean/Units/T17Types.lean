import Mathlib

/-!
# Type-class bounds for trinomial counts

For `n0 + n1 + n2 = p` the count `C(p,n0) C(p-n0,n1)` of ordered splits satisfies
`1/(p+1)^2 ≤ C(p,n0) C(p-n0,n1) (n0/p)^n0 (n1/p)^n1 (n2/p)^n2 ≤ 1`.
-/

open Finset Nat

namespace T17q3

/-- `n! * n^m ≤ m! * n^n`. -/
lemma fact_pow_le (n m : ℕ) : n ! * n ^ m ≤ m ! * n ^ n := by
  rcases le_total m n with h | h
  · have h1 : (n - (n - m))! * n.descFactorial (n - m) = n ! :=
      Nat.factorial_mul_descFactorial (Nat.sub_le n m)
    have h3 : n - (n - m) = m := by omega
    rw [h3] at h1
    have h2 : n.descFactorial (n - m) ≤ n ^ (n - m) := Nat.descFactorial_le_pow n (n - m)
    calc n ! * n ^ m = m ! * n.descFactorial (n - m) * n ^ m := by rw [h1]
      _ ≤ m ! * n ^ (n - m) * n ^ m := by gcongr
      _ = m ! * n ^ n := by
        rw [mul_assoc, ← pow_add]; congr 2; omega
  · have h1 : n ! * (n + 1) ^ (m - n) ≤ (n + (m - n))! := Nat.factorial_mul_pow_le_factorial
    have h3 : n + (m - n) = m := by omega
    rw [h3] at h1
    have h2 : n ^ (m - n) ≤ (n + 1) ^ (m - n) := Nat.pow_le_pow_left (by omega) _
    calc n ! * n ^ m = n ! * n ^ (m - n) * n ^ n := by
          rw [mul_assoc, ← pow_add]; congr 2; omega
      _ ≤ n ! * (n + 1) ^ (m - n) * n ^ n := by gcongr
      _ ≤ m ! * n ^ n := by gcongr

/-- The number of ordered splits of `p` into three parts of sizes `i, j, p - i - j`. -/
def tri (p i j : ℕ) : ℕ := p.choose i * (p - i).choose j

lemma tri_mul (p i j : ℕ) (hi : i ≤ p) (hj : j ≤ p - i) :
    tri p i j * (i ! * j ! * (p - i - j)!) = p ! := by
  have h1 := Nat.choose_mul_factorial_mul_factorial hi
  have h2 := Nat.choose_mul_factorial_mul_factorial hj
  unfold tri
  calc p.choose i * (p - i).choose j * (i ! * j ! * (p - i - j)!)
      = p.choose i * i ! * ((p - i).choose j * j ! * (p - i - j)!) := by ring
    _ = p ! := by rw [h2, h1]

lemma tri_pos (p i j : ℕ) (hi : i ≤ p) (hj : j ≤ p - i) : 0 < tri p i j :=
  Nat.mul_pos (Nat.choose_pos hi) (Nat.choose_pos hj)

/-- Termwise comparison: the split `(n0,n1,n2)` carries the largest weight under the
distribution `n / p`. -/
lemma term_le (p n0 n1 n2 i j : ℕ) (hn : n0 + n1 + n2 = p) (hi : i ≤ p) (hj : j ≤ p - i)
    (hp : 0 < p) :
    (tri p i j : ℝ) * ((n0 : ℝ) / p) ^ i * ((n1 : ℝ) / p) ^ j * ((n2 : ℝ) / p) ^ (p - i - j)
      ≤ (tri p n0 n1 : ℝ) * ((n0 : ℝ) / p) ^ n0 * ((n1 : ℝ) / p) ^ n1 * ((n2 : ℝ) / p) ^ n2 := by
  have hn0 : n0 ≤ p := by omega
  have hn1 : n1 ≤ p - n0 := by omega
  have hn2 : p - n0 - n1 = n2 := by omega
  have hA := tri_mul p i j hi hj
  have hB := tri_mul p n0 n1 hn0 hn1
  rw [hn2] at hB
  have c0 := fact_pow_le n0 i
  have c1 := fact_pow_le n1 j
  have c2 := fact_pow_le n2 (p - i - j)
  set m2 := p - i - j with hm2
  have hY : 0 < n0 ! * n1 ! * n2 ! := by positivity
  have hnat : tri p i j * (n0 ^ i * n1 ^ j * n2 ^ m2) ≤ tri p n0 n1 * (n0 ^ n0 * n1 ^ n1 * n2 ^ n2) := by
    have step : (n0 ! * n1 ! * n2 !) * (n0 ^ i * n1 ^ j * n2 ^ m2)
        ≤ (i ! * j ! * m2 !) * (n0 ^ n0 * n1 ^ n1 * n2 ^ n2) := by
      calc (n0 ! * n1 ! * n2 !) * (n0 ^ i * n1 ^ j * n2 ^ m2)
          = (n0 ! * n0 ^ i) * (n1 ! * n1 ^ j) * (n2 ! * n2 ^ m2) := by ring
        _ ≤ (i ! * n0 ^ n0) * (j ! * n1 ^ n1) * (m2 ! * n2 ^ n2) := by gcongr
        _ = _ := by ring
    apply Nat.le_of_mul_le_mul_left _ hY
    calc (n0 ! * n1 ! * n2 !) * (tri p i j * (n0 ^ i * n1 ^ j * n2 ^ m2))
        = tri p i j * ((n0 ! * n1 ! * n2 !) * (n0 ^ i * n1 ^ j * n2 ^ m2)) := by ring
      _ ≤ tri p i j * ((i ! * j ! * m2 !) * (n0 ^ n0 * n1 ^ n1 * n2 ^ n2)) := by gcongr
      _ = (tri p i j * (i ! * j ! * m2 !)) * (n0 ^ n0 * n1 ^ n1 * n2 ^ n2) := by ring
      _ = (tri p n0 n1 * (n0 ! * n1 ! * n2 !)) * (n0 ^ n0 * n1 ^ n1 * n2 ^ n2) := by
          rw [hA, hB]
      _ = _ := by ring
  have hreal : (tri p i j : ℝ) * ((n0 : ℝ) ^ i * (n1 : ℝ) ^ j * (n2 : ℝ) ^ m2)
      ≤ (tri p n0 n1 : ℝ) * ((n0 : ℝ) ^ n0 * (n1 : ℝ) ^ n1 * (n2 : ℝ) ^ n2) := by
    exact_mod_cast hnat
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have e1 : (p : ℝ) ^ i * (p : ℝ) ^ j * (p : ℝ) ^ m2 = (p : ℝ) ^ p := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have e2 : (p : ℝ) ^ n0 * (p : ℝ) ^ n1 * (p : ℝ) ^ n2 = (p : ℝ) ^ p := by
    rw [← pow_add, ← pow_add]; congr 1
  have lhs : (tri p i j : ℝ) * ((n0 : ℝ) / p) ^ i * ((n1 : ℝ) / p) ^ j * ((n2 : ℝ) / p) ^ m2
      = (tri p i j : ℝ) * ((n0 : ℝ) ^ i * (n1 : ℝ) ^ j * (n2 : ℝ) ^ m2) / (p : ℝ) ^ p := by
    rw [← e1]; simp only [div_pow]; field_simp
  have rhs : (tri p n0 n1 : ℝ) * ((n0 : ℝ) / p) ^ n0 * ((n1 : ℝ) / p) ^ n1 * ((n2 : ℝ) / p) ^ n2
      = (tri p n0 n1 : ℝ) * ((n0 : ℝ) ^ n0 * (n1 : ℝ) ^ n1 * (n2 : ℝ) ^ n2) / (p : ℝ) ^ p := by
    rw [← e2]; simp only [div_pow]; field_simp
  rw [lhs, rhs]
  gcongr

/-- The trinomial theorem in terms of `tri`. -/
lemma sum_one (p : ℕ) (b0 b1 b2 : ℝ) (h : b0 + b1 + b2 = 1) :
    ∑ i ∈ range (p + 1), ∑ j ∈ range (p - i + 1),
      (tri p i j : ℝ) * b0 ^ i * b1 ^ j * b2 ^ (p - i - j) = 1 := by
  have h1 : (b0 + (b1 + b2)) ^ p = 1 := by
    rw [← add_assoc, h, one_pow]
  rw [add_pow] at h1
  rw [← h1]
  refine sum_congr rfl fun i hi => ?_
  rw [add_pow, mul_sum, sum_mul]
  refine sum_congr rfl fun j hj => ?_
  simp only [tri, Nat.cast_mul]
  have : p - i - j = p - i - j := rfl
  ring

lemma types_lower (p n0 n1 n2 : ℕ) (hn : n0 + n1 + n2 = p) (hp : 0 < p) :
    1 / ((p : ℝ) + 1) ^ 2 ≤
      (tri p n0 n1 : ℝ) * ((n0 : ℝ) / p) ^ n0 * ((n1 : ℝ) / p) ^ n1 * ((n2 : ℝ) / p) ^ n2 := by
  set T := (tri p n0 n1 : ℝ) * ((n0 : ℝ) / p) ^ n0 * ((n1 : ℝ) / p) ^ n1 * ((n2 : ℝ) / p) ^ n2
    with hT
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hs := sum_one p ((n0 : ℝ) / p) ((n1 : ℝ) / p) ((n2 : ℝ) / p) (by
    field_simp; exact_mod_cast hn)
  have hT0 : 0 ≤ T := by positivity
  have hle : ∑ i ∈ range (p + 1), ∑ j ∈ range (p - i + 1),
      (tri p i j : ℝ) * ((n0 : ℝ) / p) ^ i * ((n1 : ℝ) / p) ^ j * ((n2 : ℝ) / p) ^ (p - i - j)
      ≤ ∑ _i ∈ range (p + 1), ((p : ℝ) + 1) * T := by
    refine sum_le_sum fun i hi => ?_
    have hi' : i ≤ p := by simpa [Nat.lt_succ_iff] using hi
    calc _ ≤ ∑ _j ∈ range (p - i + 1), T := by
          refine sum_le_sum fun j hj => ?_
          have hj' : j ≤ p - i := by simpa [Nat.lt_succ_iff] using hj
          exact term_le p n0 n1 n2 i j hn hi' hj' hp
      _ = ((p - i + 1 : ℕ) : ℝ) * T := by simp
      _ ≤ ((p : ℝ) + 1) * T := by
          gcongr
          have : p - i + 1 ≤ p + 1 := by omega
          exact_mod_cast this
  rw [hs] at hle
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hle
  rw [div_le_iff₀ (by positivity)]
  nlinarith [hle]

lemma types_upper (p n0 n1 n2 : ℕ) (hn : n0 + n1 + n2 = p) (hp : 0 < p) :
    (tri p n0 n1 : ℝ) * ((n0 : ℝ) / p) ^ n0 * ((n1 : ℝ) / p) ^ n1 * ((n2 : ℝ) / p) ^ n2 ≤ 1 := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hs := sum_one p ((n0 : ℝ) / p) ((n1 : ℝ) / p) ((n2 : ℝ) / p) (by
    field_simp; exact_mod_cast hn)
  have hn0 : n0 ∈ range (p + 1) := by simp; omega
  have hn1 : n1 ∈ range (p - n0 + 1) := by simp; omega
  have hn2 : p - n0 - n1 = n2 := by omega
  rw [← hs]
  calc _ = (tri p n0 n1 : ℝ) * ((n0 : ℝ) / p) ^ n0 * ((n1 : ℝ) / p) ^ n1
        * ((n2 : ℝ) / p) ^ (p - n0 - n1) := by rw [hn2]
    _ ≤ ∑ j ∈ range (p - n0 + 1),
        (tri p n0 j : ℝ) * ((n0 : ℝ) / p) ^ n0 * ((n1 : ℝ) / p) ^ j
          * ((n2 : ℝ) / p) ^ (p - n0 - j) :=
        single_le_sum (f := fun j => (tri p n0 j : ℝ) * ((n0 : ℝ) / p) ^ n0 * ((n1 : ℝ) / p) ^ j
          * ((n2 : ℝ) / p) ^ (p - n0 - j)) (fun j _ => by positivity) hn1
    _ ≤ _ := single_le_sum (f := fun i => ∑ j ∈ range (p - i + 1),
        (tri p i j : ℝ) * ((n0 : ℝ) / p) ^ i * ((n1 : ℝ) / p) ^ j * ((n2 : ℝ) / p) ^ (p - i - j))
        (fun i _ => sum_nonneg fun j _ => by positivity) hn0

end T17q3
