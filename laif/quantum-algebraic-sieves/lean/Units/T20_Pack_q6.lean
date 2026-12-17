import Targets.Common

/-!
# T20: set packing of 6-sets, exponent of the amplified search

For every `p ≥ 1` there are `p0 + p1 + p2 = p` with `L = 6 p0 + 5 p1 + 4 p2` labels and
`packP 6 p p0 p1 p2 > 0` such that `4 ^ L / packP ≤ (p + 1)^4 (25.08^2)^p`, that is
`2 ^ L / √P ≤ (p+1)^2 25.08^p`.  The optimal shares are `(p1/p, p2/p) ≈ (0.1888, 0.7924)`.

The proof is a duality argument.  For the probability vector `β = (β0, β1, β2)` the trinomial
terms `C(p,p0) C(p-p0,p1) β0^p0 β1^p1 β2^p2` sum to `1`, so the largest one is at least
`1/(p+1)^2`.  For the binomial, `C(N,k) δ^k (1-δ)^(N-k) ≤ 1`.  With `k = p1 + 2 p2` and
`N - k = L` the cost then factors into one base per class, and each base is below `25.08^2`
at the rational values `β`, `δ = 3/10` fixed below.
-/

namespace Targets

open Finset

/-- The trinomial terms with weights `b0 + b1 + b2 = 1` sum to `1`. -/
theorem pq6_trinomial_sum (b0 b1 b2 : ℝ) (h : b0 + b1 + b2 = 1) (p : ℕ) :
    ∑ p0 ∈ range (p + 1), ∑ p1 ∈ range (p - p0 + 1),
      ((p.choose p0 : ℝ) * ((p - p0).choose p1 : ℝ) * b0 ^ p0 * b1 ^ p1 * b2 ^ (p - p0 - p1)) = 1 := by
  have h1 : (b0 + (b1 + b2)) ^ p = 1 := by rw [← add_assoc, h, one_pow]
  rw [add_pow] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun p0 _ => ?_
  rw [add_pow, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p1 _ => ?_
  ring

/-- A single binomial term with weights `δ`, `1 - δ` is at most `1`. -/
theorem pq6_binom_le (N k : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    (N.choose k : ℝ) * δ ^ k * (1 - δ) ^ (N - k) ≤ 1 := by
  by_cases hk : k ≤ N
  · have h := add_pow δ (1 - δ) N
    rw [add_sub_cancel, one_pow] at h
    have hnn : ∀ i ∈ range (N + 1), 0 ≤ δ ^ i * (1 - δ) ^ (N - i) * (N.choose i : ℝ) :=
      fun i _ => by
        have : 0 ≤ 1 - δ := by linarith
        positivity
    have := Finset.single_le_sum hnn (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
    have e : (N.choose k : ℝ) * δ ^ k * (1 - δ) ^ (N - k)
        = δ ^ k * (1 - δ) ^ (N - k) * (N.choose k : ℝ) := by ring
    rw [e]; linarith
  · rw [Nat.choose_eq_zero_of_lt (not_le.1 hk)]; simp

/-- Some trinomial term with weights summing to `1` is at least `1/(p+1)^2`. -/
theorem pq6_exists_big (b0 b1 b2 : ℝ) (h0 : 0 ≤ b0) (h1 : 0 ≤ b1) (h2 : 0 ≤ b2)
    (h : b0 + b1 + b2 = 1) (p : ℕ) :
    ∃ p0 p1 : ℕ, p0 + p1 ≤ p ∧
      1 ≤ ((p : ℝ) + 1) ^ 2 *
        ((p.choose p0 : ℝ) * ((p - p0).choose p1 : ℝ) * b0 ^ p0 * b1 ^ p1 * b2 ^ (p - p0 - p1)) := by
  set S := (range (p + 1)).sigma (fun p0 => range (p - p0 + 1)) with hS
  set w : (Σ _ : ℕ, ℕ) → ℝ := fun x =>
    (p.choose x.1 : ℝ) * ((p - x.1).choose x.2 : ℝ) * b0 ^ x.1 * b1 ^ x.2 * b2 ^ (p - x.1 - x.2)
    with hw
  have hne : S.Nonempty := ⟨⟨0, 0⟩, by simp [hS]⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image S w hne
  have hsum : ∑ x ∈ S, w x = 1 := by
    rw [hS, Finset.sum_sigma]; exact pq6_trinomial_sum b0 b1 b2 h p
  have hcard : (S.card : ℝ) ≤ ((p : ℝ) + 1) ^ 2 := by
    have : S.card ≤ (p + 1) ^ 2 := by
      rw [hS, Finset.card_sigma]
      calc ∑ a ∈ range (p + 1), (range (p - a + 1)).card
          ≤ ∑ a ∈ range (p + 1), (p + 1) := by
            refine Finset.sum_le_sum fun a _ => ?_
            simp only [Finset.card_range]; omega
        _ = (p + 1) ^ 2 := by simp [sq]
    exact_mod_cast this
  have hle : ∑ x ∈ S, w x ≤ S.card * w m := by
    calc ∑ x ∈ S, w x ≤ ∑ x ∈ S, w m := Finset.sum_le_sum hmax
      _ = S.card * w m := by simp
  have hwm : 0 ≤ w m := by
    simp only [hw]; positivity
  refine ⟨m.1, m.2, ?_, ?_⟩
  · have := hm; rw [hS, Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at this
    omega
  · calc (1 : ℝ) = ∑ x ∈ S, w x := hsum.symm
      _ ≤ S.card * w m := hle
      _ ≤ ((p : ℝ) + 1) ^ 2 * w m := mul_le_mul_of_nonneg_right hcard hwm

/-- Rational shares used in the bound. -/
noncomputable def pq6b0 : ℝ := 903 / 50000
/-- Rational shares used in the bound. -/
noncomputable def pq6b1 : ℝ := 18577 / 100000
/-- Rational shares used in the bound. -/
noncomputable def pq6b2 : ℝ := 79617 / 100000

theorem pq6_shares_sum : pq6b0 + pq6b1 + pq6b2 = 1 := by
  unfold pq6b0 pq6b1 pq6b2; norm_num

theorem pack_exponent_q6 (p : ℕ) (hp : 1 ≤ p) :
    ∃ p0 p1 p2 : ℕ, p0 + p1 + p2 = p ∧ 0 < packP 6 p p0 p1 p2 ∧
      (4 : ℝ) ^ (6 * p0 + 5 * p1 + 4 * p2) / packP 6 p p0 p1 p2
        ≤ ((p : ℝ) + 1) ^ 4 * ((25.08 : ℝ) ^ 2) ^ p := by
  obtain ⟨p0, p1, hle, hbig⟩ := pq6_exists_big pq6b0 pq6b1 pq6b2
    (by unfold pq6b0; norm_num) (by unfold pq6b1; norm_num) (by unfold pq6b2; norm_num)
    pq6_shares_sum p
  obtain ⟨p2, hp2⟩ : ∃ p2, p2 = p - p0 - p1 := ⟨_, rfl⟩
  have hsum : p0 + p1 + p2 = p := by omega
  refine ⟨p0, p1, p2, hsum, ?_⟩
  rw [← hp2] at hbig
  set B : ℝ := (25.08 : ℝ) ^ 2 with hB
  set W : ℝ := (p.choose p0 : ℝ) * ((p - p0).choose p1 : ℝ) with hW
  set Cn : ℝ := ((6 * p).choose (p1 + 2 * p2) : ℝ) with hCn
  have hpack : packP 6 p p0 p1 p2 = W * 6 ^ p1 * 15 ^ p2 / Cn := by
    unfold packP
    have : (Nat.choose 6 2 : ℝ) = 15 := by norm_num [Nat.choose]
    push_cast [this]
    rfl
  have hCnpos : 0 < Cn := by
    rw [hCn]; exact_mod_cast Nat.choose_pos (by omega)
  have hWpos : 0 < W := by
    rw [hW]
    have h1 : 0 < p.choose p0 := Nat.choose_pos (by omega)
    have h2 : 0 < (p - p0).choose p1 := Nat.choose_pos (by omega)
    positivity
  have hpos : 0 < packP 6 p p0 p1 p2 := by rw [hpack]; positivity
  refine ⟨hpos, ?_⟩
  -- the three class bounds
  have hbin := pq6_binom_le (6 * p) (p1 + 2 * p2) (3 / 10) (by norm_num) (by norm_num)
  have hL : 6 * p - (p1 + 2 * p2) = 6 * p0 + 5 * p1 + 4 * p2 := by omega
  rw [hL] at hbin
  have hc0 : (4 : ℝ) ^ 6 * pq6b0 ≤ B * (1 - 3 / 10) ^ 6 := by
    rw [hB]; unfold pq6b0; norm_num
  have hc1 : (4 : ℝ) ^ 5 * pq6b1 ≤ B * (6 * (3 / 10) * (1 - 3 / 10) ^ 5) := by
    rw [hB]; unfold pq6b1; norm_num
  have hc2 : (4 : ℝ) ^ 4 * pq6b2 ≤ B * (15 * (3 / 10) ^ 2 * (1 - 3 / 10) ^ 4) := by
    rw [hB]; unfold pq6b2; norm_num
  have hprod : (4 : ℝ) ^ (6 * p0 + 5 * p1 + 4 * p2) * (pq6b0 ^ p0 * pq6b1 ^ p1 * pq6b2 ^ p2)
      ≤ B ^ p * (6 ^ p1 * 15 ^ p2) * ((3 / 10) ^ (p1 + 2 * p2) * (1 - 3 / 10) ^ (6 * p0 + 5 * p1 + 4 * p2)) := by
    have e1 : (4 : ℝ) ^ (6 * p0 + 5 * p1 + 4 * p2) * (pq6b0 ^ p0 * pq6b1 ^ p1 * pq6b2 ^ p2)
        = ((4 : ℝ) ^ 6 * pq6b0) ^ p0 * (((4 : ℝ) ^ 5 * pq6b1) ^ p1 * ((4 : ℝ) ^ 4 * pq6b2) ^ p2) := by
      simp only [pow_add, pow_mul, mul_pow]; ring
    have e2 : B ^ p * (6 ^ p1 * 15 ^ p2) * ((3 / 10 : ℝ) ^ (p1 + 2 * p2) * (1 - 3 / 10) ^ (6 * p0 + 5 * p1 + 4 * p2))
        = (B * (1 - 3 / 10) ^ 6) ^ p0 * ((B * (6 * (3 / 10) * (1 - 3 / 10) ^ 5)) ^ p1
          * (B * (15 * (3 / 10) ^ 2 * (1 - 3 / 10) ^ 4)) ^ p2) := by
      rw [← hsum]
      simp only [mul_pow, ← pow_mul, pow_add]
      ring
    rw [e1, e2]
    have a0 : 0 ≤ (4 : ℝ) ^ 6 * pq6b0 := by unfold pq6b0; norm_num
    have a1 : 0 ≤ (4 : ℝ) ^ 5 * pq6b1 := by unfold pq6b1; norm_num
    have a2 : 0 ≤ (4 : ℝ) ^ 4 * pq6b2 := by unfold pq6b2; norm_num
    gcongr
  -- combine
  have hx : 0 ≤ pq6b0 ^ p0 * pq6b1 ^ p1 * pq6b2 ^ p2 := by
    unfold pq6b0 pq6b1 pq6b2; positivity
  set x := pq6b0 ^ p0 * pq6b1 ^ p1 * pq6b2 ^ p2 with hxdef
  have hbig' : 1 ≤ ((p : ℝ) + 1) ^ 2 * (W * x) := by
    have : W * x = (p.choose p0 : ℝ) * ((p - p0).choose p1 : ℝ) * pq6b0 ^ p0 * pq6b1 ^ p1 * pq6b2 ^ p2 := by
      rw [hW, hxdef]; ring
    rw [this]; exact hbig
  have hT : 0 < (6 : ℝ) ^ p1 * 15 ^ p2 := by positivity
  have hL4 : 0 < (4 : ℝ) ^ (6 * p0 + 5 * p1 + 4 * p2) := by positivity
  have hmain : (4 : ℝ) ^ (6 * p0 + 5 * p1 + 4 * p2) * Cn
      ≤ ((p : ℝ) + 1) ^ 2 * B ^ p * (W * (6 ^ p1 * 15 ^ p2)) := by
    set Q : ℝ := (4 : ℝ) ^ (6 * p0 + 5 * p1 + 4 * p2) with hQ
    set D : ℝ := (3 / 10 : ℝ) ^ (p1 + 2 * p2) * (1 - 3 / 10) ^ (6 * p0 + 5 * p1 + 4 * p2) with hD
    have hbin' : Cn * D ≤ 1 := by rw [hCn, hD]; linarith [hbin, show (↑((6 * p).choose (p1 + 2 * p2)) : ℝ) * (3 / 10) ^ (p1 + 2 * p2) * (1 - 3 / 10) ^ (6 * p0 + 5 * p1 + 4 * p2) = ((6 * p).choose (p1 + 2 * p2) : ℝ) * ((3 / 10) ^ (p1 + 2 * p2) * (1 - 3 / 10) ^ (6 * p0 + 5 * p1 + 4 * p2)) by ring]
    have hBp : 0 ≤ B ^ p := by rw [hB]; positivity
    have hDn : 0 ≤ D := by rw [hD]; positivity
    calc Q * Cn ≤ Q * Cn * (((p : ℝ) + 1) ^ 2 * (W * x)) := by
          have : 0 ≤ Q * Cn := by positivity
          nlinarith
      _ = ((p : ℝ) + 1) ^ 2 * W * Cn * (Q * x) := by ring
      _ ≤ ((p : ℝ) + 1) ^ 2 * W * Cn * (B ^ p * (6 ^ p1 * 15 ^ p2) * D) := by
          apply mul_le_mul_of_nonneg_left hprod; positivity
      _ = ((p : ℝ) + 1) ^ 2 * W * (B ^ p * (6 ^ p1 * 15 ^ p2)) * (Cn * D) := by ring
      _ ≤ ((p : ℝ) + 1) ^ 2 * W * (B ^ p * (6 ^ p1 * 15 ^ p2)) * 1 := by
          apply mul_le_mul_of_nonneg_left hbin'; positivity
      _ = ((p : ℝ) + 1) ^ 2 * B ^ p * (W * (6 ^ p1 * 15 ^ p2)) := by ring
  rw [hpack, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
  have hp1 : (1 : ℝ) ≤ ((p : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    nlinarith
  have hBp : 0 ≤ B ^ p := by rw [hB]; positivity
  calc (4 : ℝ) ^ (6 * p0 + 5 * p1 + 4 * p2) * Cn
      ≤ ((p : ℝ) + 1) ^ 2 * B ^ p * (W * (6 ^ p1 * 15 ^ p2)) := hmain
    _ ≤ ((p : ℝ) + 1) ^ 2 * ((p : ℝ) + 1) ^ 2 * B ^ p * (W * (6 ^ p1 * 15 ^ p2)) := by
        have h0 : 0 ≤ B ^ p * (W * (6 ^ p1 * 15 ^ p2)) := by positivity
        have h2 := mul_le_mul_of_nonneg_right hp1 h0
        have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ((p : ℝ) + 1))
        nlinarith [h3]
    _ = ((p : ℝ) + 1) ^ 4 * B ^ p * (W * 6 ^ p1 * 15 ^ p2) := by ring

/-- Binomial coefficient through falling factorials, cheap to evaluate. -/
def pq6C (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

theorem pq6C_eq (n k : ℕ) : pq6C n k = n.choose k := by
  unfold pq6C; rw [Nat.choose_eq_descFactorial_div_factorial]

/-- Check of the count inequality for one split of `p = 200`. -/
def pq6chk (p0 p1 : ℕ) : Bool :=
  decide (201 ^ 4 * 484 ^ 200 * (pq6C 200 p0 * pq6C (200 - p0) p1 * 6 ^ p1 * 15 ^ (200 - p0 - p1))
    < 4 ^ (6 * p0 + 5 * p1 + 4 * (200 - p0 - p1)) * pq6C 1200 (p1 + 2 * (200 - p0 - p1)))

set_option maxRecDepth 100000 in
/-- For every split of `200`, the count inequality with base `22` fails. -/
theorem pq6_all_splits : ∀ p0 < 201, ∀ p1 < 201 - p0, pq6chk p0 p1 = true := by
  decide +kernel

/-- Non-vacuity: `p = 200` is covered by the statement, and with the base `22` instead of `25.08`
no split of `p = 200` works (the base `25.08` cannot be lowered by more than a few percent). -/
theorem pack_exponent_q6_content :
    ¬ ∃ p0 p1 p2 : ℕ, p0 + p1 + p2 = 200 ∧
      (4 : ℝ) ^ (6 * p0 + 5 * p1 + 4 * p2) / packP 6 200 p0 p1 p2
        ≤ (((200 : ℕ) : ℝ) + 1) ^ 4 * ((22 : ℝ) ^ 2) ^ 200 := by
  rintro ⟨p0, p1, p2, hs, h⟩
  have hp2 : p2 = 200 - p0 - p1 := by omega
  have hnat := pq6_all_splits p0 (by omega) p1 (by omega)
  unfold pq6chk at hnat
  rw [decide_eq_true_eq, ← hp2] at hnat
  simp only [pq6C_eq] at hnat
  have hreal : (201 : ℝ) ^ 4 * 484 ^ 200 *
      ((((200).choose p0 : ℕ) : ℝ) * (((200 - p0).choose p1 : ℕ) : ℝ) * 6 ^ p1 * 15 ^ p2)
      < (4 : ℝ) ^ (6 * p0 + 5 * p1 + 4 * p2) * (((1200).choose (p1 + 2 * p2) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hCn : (0 : ℝ) < (((6 * 200).choose (p1 + 2 * p2) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hW : (0 : ℝ) < (((200).choose p0 : ℕ) : ℝ) * (((200 - p0).choose p1 : ℕ) : ℝ) := by
    have h1 : 0 < (200).choose p0 := Nat.choose_pos (by omega)
    have h2 : 0 < (200 - p0).choose p1 := Nat.choose_pos (by omega)
    positivity
  have hpack : packP 6 200 p0 p1 p2 =
      ((((200).choose p0 : ℕ) : ℝ) * (((200 - p0).choose p1 : ℕ) : ℝ) * 6 ^ p1 * 15 ^ p2)
        / (((6 * 200).choose (p1 + 2 * p2) : ℕ) : ℝ) := by
    unfold packP
    have : (Nat.choose 6 2 : ℝ) = 15 := by norm_num [Nat.choose]
    push_cast [this]
    rfl
  rw [hpack, div_div_eq_mul_div, div_le_iff₀ (by positivity)] at h
  have e1 : (((200 : ℕ) : ℝ) + 1) ^ 4 = 201 ^ 4 := by norm_num
  have e2 : ((22 : ℝ) ^ 2) ^ 200 = 484 ^ 200 := by norm_num
  rw [e1, e2] at h
  have e3 : (6 * 200 : ℕ) = 1200 := by norm_num
  rw [e3] at h
  linarith

end Targets
