import Mathlib

/-!
Central binomial term bounds. For integers `0 ≤ b ≤ a`, the term
`C(a,b) b^b (a-b)^(a-b)` lies between `a^a / (a+1)` and `a^a`.
-/

namespace U01C5

/-- The scaled binomial term `C(a,k) b^k (a-b)^(a-k)`. -/
def wt (a b k : ℕ) : ℕ := a.choose k * b ^ k * (a - b) ^ (a - k)

lemma wt_step (a b k : ℕ) (hk : k < a) :
    wt a b (k + 1) * ((k + 1) * (a - b)) = wt a b k * ((a - k) * b) := by
  unfold wt
  have h1 := Nat.choose_succ_right_eq a k
  have h2 : (a - b) ^ (a - k) = (a - b) ^ (a - (k + 1)) * (a - b) := by
    rw [← pow_succ]; congr 1; omega
  rw [h2, pow_succ b k]
  calc a.choose (k + 1) * (b ^ k * b) * (a - b) ^ (a - (k + 1)) * ((k + 1) * (a - b))
      = (a.choose (k + 1) * (k + 1)) * (b ^ k * b) * ((a - b) ^ (a - (k + 1)) * (a - b)) := by ring
    _ = _ := by rw [h1]; ring

lemma wt_sum (a b : ℕ) (hb : b ≤ a) : ∑ k ∈ Finset.range (a + 1), wt a b k = a ^ a := by
  have := (add_pow b (a - b) a)
  rw [Nat.add_sub_cancel' hb] at this
  rw [this]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold wt; simp only [Nat.cast_id]; ring

lemma wt_le_pow (a b : ℕ) (hb : b ≤ a) : wt a b b ≤ a ^ a := by
  rw [← wt_sum a b hb]
  exact Finset.single_le_sum (f := wt a b) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (by omega))

lemma wt_le_mode (a b : ℕ) (hb : b < a) (k : ℕ) (hk : k ≤ a) : wt a b k ≤ wt a b b := by
  have hab : 0 < a - b := by omega
  -- upward: k ≤ b
  have up : ∀ k, k < b → wt a b k ≤ wt a b (k + 1) := by
    intro k hk
    have := wt_step a b k (by omega)
    have hle : (k + 1) * (a - b) ≤ (a - k) * b := by
      have : (k + 1) * (a - b) + (k+1) * b = (k + 1) * a := by
        rw [← mul_add]; congr 1; omega
      have h3 : (a - k) * b + k * b = a * b := by rw [← add_mul]; congr 1; omega
      nlinarith
    have hpos : 0 < (k + 1) * (a - b) := by positivity
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc wt a b k * ((k + 1) * (a - b)) ≤ wt a b k * ((a - k) * b) := Nat.mul_le_mul_left _ hle
      _ = _ := this.symm
  have down : ∀ k, b ≤ k → k < a → wt a b (k + 1) ≤ wt a b k := by
    intro k hk hka
    have := wt_step a b k hka
    have hle : (a - k) * b ≤ (k + 1) * (a - b) := by
      have h3 : (a - k) * b + k * b = a * b := by rw [← add_mul]; congr 1; omega
      have : (k + 1) * (a - b) + (k+1) * b = (k + 1) * a := by
        rw [← mul_add]; congr 1; omega
      have h4 : b * a ≤ k * a := Nat.mul_le_mul_right _ hk
      nlinarith
    have hpos : 0 < (k + 1) * (a - b) := by positivity
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc wt a b (k + 1) * ((k + 1) * (a - b)) = wt a b k * ((a - k) * b) := this
      _ ≤ wt a b k * ((k + 1) * (a - b)) := Nat.mul_le_mul_left _ hle
  by_cases hkb : k ≤ b
  · have : ∀ d, d ≤ b → wt a b (b - d) ≤ wt a b b := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have := up (b - (d + 1)) (by omega)
        have e : b - (d + 1) + 1 = b - d := by omega
        rw [e] at this
        exact this.trans (ih (by omega))
    have := this (b - k) (by omega)
    rwa [show b - (b - k) = k by omega] at this
  · have : ∀ d, b + d ≤ a → wt a b (b + d) ≤ wt a b b := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have := down (b + d) (by omega) (by omega)
        rw [show b + d + 1 = b + (d + 1) by ring] at this
        exact this.trans (ih (by omega))
    have := this (k - b) (by omega)
    rwa [show b + (k - b) = k by omega] at this

lemma pow_le_succ_mul_wt (a b : ℕ) (hb : b ≤ a) : a ^ a ≤ (a + 1) * wt a b b := by
  rcases Nat.lt_or_ge b a with h | h
  · rw [← wt_sum a b hb]
    calc ∑ k ∈ Finset.range (a + 1), wt a b k ≤ ∑ k ∈ Finset.range (a + 1), wt a b b :=
          Finset.sum_le_sum fun k hk => wt_le_mode a b h k (by simp at hk; omega)
      _ = _ := by simp
  · have : b = a := le_antisymm hb h
    subst this
    have : 0 < b ^ b := by
      rcases Nat.eq_zero_or_pos b with h0 | h0
      · subst h0; simp
      · positivity
    simp [wt]
    nlinarith

/-- Upper bound `C(a,b) b^b (a-b)^(a-b) ≤ a^a`. -/
theorem choose_mul_le (a b : ℕ) (hb : b ≤ a) :
    a.choose b * b ^ b * (a - b) ^ (a - b) ≤ a ^ a := by
  simpa [wt] using wt_le_pow a b hb

/-- Lower bound `a^a ≤ (a+1) C(a,b) b^b (a-b)^(a-b)`. -/
theorem le_succ_mul_choose (a b : ℕ) (hb : b ≤ a) :
    a ^ a ≤ (a + 1) * (a.choose b * b ^ b * (a - b) ^ (a - b)) := by
  simpa [wt] using pow_le_succ_mul_wt a b hb

end U01C5
