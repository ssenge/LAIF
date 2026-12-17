import Targets.Common

/-!
# T19: set packing of 5-sets, exponent of the amplified search

For every `p ≥ 1` there are `p0 + p1 + p2 = p` with `L = 5 p0 + 4 p1 + 3 p2` labels and
`packP 5 p p0 p1 p2 > 0` such that `4 ^ L / packP ≤ (p + 1)^4 (12.316^2)^p`.

The proof bounds the binomial `C(5p, k)` from above by `λ^(-k) (1-λ)^(-(5p-k))` (one term of the
binomial expansion of `(λ + (1-λ))^(5p)`), and picks the largest term of the trinomial expansion
of `(a0 + a1 + a2)^p` for weights `a_j` built from `λ = 5/14`; at most `(p+1)^2` terms occur.
-/

namespace Targets

open Finset

/-- The largest term of a trinomial expansion is at least the sum divided by `(p+1)^2`. -/
lemma exists_max_term (a0 a1 a2 : ℝ) (h0 : 0 ≤ a0) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (p : ℕ) :
    ∃ p0 p1 p2 : ℕ, p0 + p1 + p2 = p ∧
      (a0 + a1 + a2) ^ p ≤ ((p : ℝ) + 1) ^ 2 *
        (((p.choose p0 * (p - p0).choose p1 : ℕ) : ℝ) * a0 ^ p0 * a1 ^ p1 * a2 ^ p2) := by
  by_contra hcon
  push Not at hcon
  have key : (a0 + a1 + a2) ^ p = ∑ p0 ∈ range (p + 1), ∑ p1 ∈ range (p - p0 + 1),
      ((p.choose p0 * (p - p0).choose p1 : ℕ) : ℝ) * a0 ^ p0 * a1 ^ p1 * a2 ^ (p - p0 - p1) := by
    rw [add_assoc, add_pow]
    refine sum_congr rfl fun p0 _ => ?_
    rw [add_pow a1 a2 (p - p0), mul_sum, sum_mul]
    refine sum_congr rfl fun p1 _ => ?_
    push_cast
    ring
  have hpos : (0 : ℝ) < ((p : ℝ) + 1) ^ 2 := by positivity
  have hterm : ∀ p0 ∈ range (p + 1), ∀ p1 ∈ range (p - p0 + 1),
      ((p.choose p0 * (p - p0).choose p1 : ℕ) : ℝ) * a0 ^ p0 * a1 ^ p1 * a2 ^ (p - p0 - p1)
        < (a0 + a1 + a2) ^ p / ((p : ℝ) + 1) ^ 2 := by
    intro p0 hp0 p1 hp1
    rw [mem_range] at hp0 hp1
    rw [lt_div_iff₀ hpos, mul_comm]
    exact hcon p0 p1 (p - p0 - p1) (by omega)
  have hinner : ∀ p0 ∈ range (p + 1), ∑ p1 ∈ range (p - p0 + 1),
      ((p.choose p0 * (p - p0).choose p1 : ℕ) : ℝ) * a0 ^ p0 * a1 ^ p1 * a2 ^ (p - p0 - p1)
        < ((p : ℝ) + 1) * ((a0 + a1 + a2) ^ p / ((p : ℝ) + 1) ^ 2) := by
    intro p0 hp0
    calc _ < ∑ p1 ∈ range (p - p0 + 1), (a0 + a1 + a2) ^ p / ((p : ℝ) + 1) ^ 2 :=
          sum_lt_sum_of_nonempty ⟨0, by simp⟩ (hterm p0 hp0)
      _ = ((p - p0 + 1 : ℕ) : ℝ) * ((a0 + a1 + a2) ^ p / ((p : ℝ) + 1) ^ 2) := by
          simp
      _ ≤ _ := by
          have : ((p - p0 + 1 : ℕ) : ℝ) ≤ (p : ℝ) + 1 := by
            have : p - p0 + 1 ≤ p + 1 := by omega
            exact_mod_cast this
          have h3 : (0 : ℝ) ≤ (a0 + a1 + a2) ^ p / ((p : ℝ) + 1) ^ 2 := by positivity
          exact mul_le_mul_of_nonneg_right this h3
  have hall : (a0 + a1 + a2) ^ p < (a0 + a1 + a2) ^ p := by
    calc (a0 + a1 + a2) ^ p
        = ∑ p0 ∈ range (p + 1), ∑ p1 ∈ range (p - p0 + 1),
          ((p.choose p0 * (p - p0).choose p1 : ℕ) : ℝ) * a0 ^ p0 * a1 ^ p1 *
            a2 ^ (p - p0 - p1) := key
      _ < ∑ p0 ∈ range (p + 1), ((p : ℝ) + 1) * ((a0 + a1 + a2) ^ p / ((p : ℝ) + 1) ^ 2) :=
          sum_lt_sum_of_nonempty ⟨0, by simp⟩ hinner
      _ = (a0 + a1 + a2) ^ p := by
          simp
          field_simp
  exact lt_irrefl _ hall

/-- One term of the binomial expansion of `(l + (1 - l))^n`. -/
lemma choose_mul_le_one (n k : ℕ) (hk : k ≤ n) (l : ℝ) (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    (n.choose k : ℝ) * (l ^ k * (1 - l) ^ (n - k)) ≤ 1 := by
  have h := add_pow l (1 - l) n
  rw [add_sub_cancel, one_pow] at h
  have hnn : ∀ m ∈ range (n + 1), 0 ≤ l ^ m * (1 - l) ^ (n - m) * (n.choose m : ℝ) := by
    intro m _
    have : 0 ≤ 1 - l := by linarith
    positivity
  have := single_le_sum hnn (mem_range.2 (Nat.lt_succ_of_le hk))
  rw [← h] at this
  calc _ = l ^ k * (1 - l) ^ (n - k) * (n.choose k : ℝ) := by ring
    _ ≤ 1 := this

/-- Chain of inequalities used at the end of the main proof. -/
lemma final_chain (X C N w Sp Rp P : ℝ) (hX : 0 ≤ X) (hC : 0 ≤ C) (hN : 0 ≤ N)
    (hP : 1 ≤ P) (hRp : 0 ≤ Rp)
    (H1 : X * Sp ≤ P * N * w) (H2 : C * w ≤ 1) (H3 : 1 ≤ Rp * Sp) :
    X * C ≤ P * P * Rp * N := by
  calc X * C ≤ X * C * (Rp * Sp) := by
        have : 0 ≤ X * C := by positivity
        nlinarith
    _ = Rp * C * (X * Sp) := by ring
    _ ≤ Rp * C * (P * N * w) := by gcongr
    _ = Rp * P * N * (C * w) := by ring
    _ ≤ Rp * P * N * 1 := by gcongr
    _ = (Rp * N) * P := by ring
    _ ≤ (Rp * N) * (P * P) := by
        have : 0 ≤ Rp * N := by positivity
        gcongr
        nlinarith
    _ = P * P * Rp * N := by ring

theorem pack_exponent_q5 (p : ℕ) (hp : 1 ≤ p) :
    ∃ p0 p1 p2 : ℕ, p0 + p1 + p2 = p ∧ 0 < packP 5 p p0 p1 p2 ∧
      (4 : ℝ) ^ (5 * p0 + 4 * p1 + 3 * p2) / packP 5 p p0 p1 p2
        ≤ ((p : ℝ) + 1) ^ 4 * ((12.316 : ℝ) ^ 2) ^ p := by
  obtain ⟨p0, p1, p2, hsum, hmax⟩ := exists_max_term ((9 / 56 : ℝ) ^ 5)
    (5 * (5 / 14) * (9 / 56 : ℝ) ^ 4) (10 * (5 / 14) ^ 2 * (9 / 56 : ℝ) ^ 3)
    (by positivity) (by positivity) (by positivity) p
  refine ⟨p0, p1, p2, hsum, ?_⟩
  have hc2 : (5 : ℕ).choose 2 = 10 := by decide
  have hk : p1 + 2 * p2 ≤ 5 * p := by omega
  have hCb : 0 < (((5 * p).choose (p1 + 2 * p2) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos hk
  have hM : 0 < ((p.choose p0 * (p - p0).choose p1 : ℕ) : ℝ) := by
    have h1 := Nat.choose_pos (show p0 ≤ p by omega)
    have h2 := Nat.choose_pos (show p1 ≤ p - p0 by omega)
    exact_mod_cast Nat.mul_pos h1 h2
  set M : ℝ := ((p.choose p0 * (p - p0).choose p1 : ℕ) : ℝ) with hMdef
  set Cb : ℝ := (((5 * p).choose (p1 + 2 * p2) : ℕ) : ℝ) with hCbdef
  have hpack : packP 5 p p0 p1 p2 = (M * 5 ^ p1 * 10 ^ p2) / Cb := by
    unfold packP
    rw [hc2]
    rw [hMdef, hCbdef]
    push_cast
    ring
  have hN : 0 < M * 5 ^ p1 * 10 ^ p2 := by positivity
  have hpos : 0 < packP 5 p p0 p1 p2 := by rw [hpack]; positivity
  refine ⟨hpos, ?_⟩
  rw [hpack, div_div_eq_mul_div, div_le_iff₀ hN]
  have hL : 5 * p - (p1 + 2 * p2) = 5 * p0 + 4 * p1 + 3 * p2 := by omega
  have hbin := choose_mul_le_one (5 * p) (p1 + 2 * p2) hk (5 / 14) (by norm_num) (by norm_num)
  rw [hL] at hbin
  set L := 5 * p0 + 4 * p1 + 3 * p2 with hLdef
  -- the weights
  have hS : (1 : ℝ) ≤ ((12.316 : ℝ) ^ 2) ^ p *
      ((9 / 56 : ℝ) ^ 5 + 5 * (5 / 14) * (9 / 56 : ℝ) ^ 4 + 10 * (5 / 14) ^ 2 * (9 / 56 : ℝ) ^ 3) ^ p := by
    rw [← mul_pow]
    apply one_le_pow₀
    norm_num
  have H1 : (4 : ℝ) ^ L * ((9 / 56 : ℝ) ^ 5 + 5 * (5 / 14) * (9 / 56 : ℝ) ^ 4 +
      10 * (5 / 14) ^ 2 * (9 / 56 : ℝ) ^ 3) ^ p ≤
      (((p : ℝ) + 1) ^ 2) * (M * 5 ^ p1 * 10 ^ p2) * ((5 / 14 : ℝ) ^ (p1 + 2 * p2) * (1 - 5 / 14) ^ L) := by
    have e : M * ((9 / 56 : ℝ) ^ 5) ^ p0 * (5 * (5 / 14) * (9 / 56 : ℝ) ^ 4) ^ p1 *
        (10 * (5 / 14) ^ 2 * (9 / 56 : ℝ) ^ 3) ^ p2 * (4 : ℝ) ^ L =
        (M * 5 ^ p1 * 10 ^ p2) * ((5 / 14 : ℝ) ^ (p1 + 2 * p2) * (1 - 5 / 14) ^ L) := by
      have : (9 / 56 : ℝ) = (1 - 5 / 14) / 4 := by norm_num
      rw [hLdef, this]
      simp only [div_pow, mul_pow, ← pow_mul]
      field_simp
      ring
    have := mul_le_mul_of_nonneg_right hmax (show (0:ℝ) ≤ (4 : ℝ) ^ L by positivity)
    calc _ = ((4:ℝ) ^ L * _) := rfl
      _ ≤ _ := by nlinarith [this, e]
  have hw : (0 : ℝ) ≤ (5 / 14 : ℝ) ^ (p1 + 2 * p2) * (1 - 5 / 14) ^ L := by positivity
  have := final_chain ((4 : ℝ) ^ L) Cb (M * 5 ^ p1 * 10 ^ p2) _ _ _ (((p : ℝ) + 1) ^ 2)
    (by positivity) hCb.le hN.le (by nlinarith [sq_nonneg (p : ℝ), (Nat.cast_nonneg p : (0:ℝ) ≤ p)])
    (by positivity) H1 hbin hS
  calc _ ≤ _ := this
    _ = _ := by ring

/-- Binomial coefficient through the falling factorial (fast to evaluate). -/
def fastChoose (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

lemma fastChoose_eq (n k : ℕ) : fastChoose n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

/-- Finite check over all splits of `p = 200` with base `11`. -/
def checkSplits : Bool := (List.range 201).all fun a => (List.range (201 - a)).all fun b =>
  decide (201 ^ 4 * 121 ^ 200 *
      (fastChoose 200 a * fastChoose (200 - a) b * 5 ^ b * 10 ^ (200 - a - b)) <
    4 ^ (5 * a + 4 * b + 3 * (200 - a - b)) * fastChoose 1000 (b + 2 * (200 - a - b)))

set_option maxRecDepth 100000 in
lemma checkSplits_true : checkSplits = true := by decide +kernel

/-- Non-vacuity: `p = 200` is covered by the statement, and with the base `11` instead of `12.316`
no split of `p = 200` works (the base `12.316` cannot be lowered by more than a few percent). -/
theorem pack_exponent_q5_content :
    ¬ ∃ p0 p1 p2 : ℕ, p0 + p1 + p2 = 200 ∧
      (4 : ℝ) ^ (5 * p0 + 4 * p1 + 3 * p2) / packP 5 200 p0 p1 p2
        ≤ (((200 : ℕ) : ℝ) + 1) ^ 4 * ((11 : ℝ) ^ 2) ^ 200 := by
  rintro ⟨p0, p1, p2, hs, h⟩
  have hp2 : p2 = 200 - p0 - p1 := by omega
  subst hp2
  have hall := checkSplits_true
  unfold checkSplits at hall
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hall
  have hn := hall p0 (by omega) p1 (by omega)
  simp only [fastChoose_eq] at hn
  set p2 := 200 - p0 - p1 with hp2
  have hc2 : (5 : ℕ).choose 2 = 10 := by decide
  have hk : p1 + 2 * p2 ≤ 5 * 200 := by omega
  have hCb : 0 < ((((5 * 200).choose (p1 + 2 * p2) : ℕ)) : ℝ) := by
    exact_mod_cast Nat.choose_pos hk
  have hM : 0 < (((Nat.choose 200 p0 * (200 - p0).choose p1 : ℕ)) : ℝ) := by
    have h1 := Nat.choose_pos (show p0 ≤ 200 by omega)
    have h2 := Nat.choose_pos (show p1 ≤ 200 - p0 by omega)
    exact_mod_cast Nat.mul_pos h1 h2
  have hpack : packP 5 200 p0 p1 p2 =
      ((Nat.choose 200 p0 * (200 - p0).choose p1 : ℕ) * 5 ^ p1 * 10 ^ p2 : ℝ) /
        (((5 * 200).choose (p1 + 2 * p2) : ℕ) : ℝ) := by
    unfold packP
    rw [hc2]
    push_cast
    ring
  have hN : 0 < ((Nat.choose 200 p0 * (200 - p0).choose p1 : ℕ) * 5 ^ p1 * 10 ^ p2 : ℝ) := by
    positivity
  rw [hpack, div_div_eq_mul_div, div_le_iff₀ hN] at h
  have hn' : ((201 ^ 4 * 121 ^ 200 *
      (Nat.choose 200 p0 * Nat.choose (200 - p0) p1 * 5 ^ p1 * 10 ^ p2) : ℕ) : ℝ) <
      ((4 ^ (5 * p0 + 4 * p1 + 3 * p2) * Nat.choose 1000 (p1 + 2 * p2) : ℕ) : ℝ) := by
    exact_mod_cast hn
  push_cast at hn' h
  norm_num at h hn'
  nlinarith [h, hn']

end Targets
