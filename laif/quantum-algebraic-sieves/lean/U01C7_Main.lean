import Mathlib
import U01C7_Binom
import U01C7_Hyper
import U01C7_Numeric
import U01C7_Exponent
import U01C7_Count

/-!
Cost of the quantum search for a packing of `p` six-element sets. With `a = 6p`, `s = p1 + 2 p2`
and `L = 6p - s`, one evaluation of the sieve test costs `2^L` times a polynomial, the success
probability of a random pair is at least `P/2` where `P` is the probability that a fixed packing
has the prescribed type, and the search needs `O(sqrt(1/P))` evaluations. The total is
`poly * 25.08^p`.
-/

namespace U01C7

open Finset

lemma exp4_le : Real.exp 4 ≤ 55 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  calc (Real.exp 1) ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 := by gcongr
    _ ≤ 55 := by norm_num

/-- Probability, over a uniformly random `n1`-subset, that a fixed packing of `p` sets of size `6`
has the type given by `P1 p`, `P2 p`. -/
noncomputable def Pexact (p n n1 : ℕ) : ℝ :=
  Pref p * ((n - 6 * p).choose (n1 - Ss p) : ℝ) / (n.choose n1 : ℝ)

/-- The best `n1` gives `P ≥ Pref / ((6p+1) C(6p,s))`. -/
theorem exists_good_n1 (p n : ℕ) (hp : 100 ≤ p) (hn : 6 * p ≤ n) :
    ∃ n1, Ss p ≤ n1 ∧ n1 ≤ n ∧
      Pref p / (((6 * p : ℕ) : ℝ) + 1) / ((6 * p).choose (Ss p) : ℝ) ≤ Pexact p n n1 := by
  have hs : Ss p ≤ 6 * p := by unfold Ss P1 P2; omega
  obtain ⟨n1, hn1, hge⟩ := exists_hyp_ge n (6 * p) (Ss p) (by omega) hs hn
  have hsn : Ss p ≤ n1 := by
    by_contra h
    unfold hyp at hge
    rw [if_neg h] at hge
    have : (0 : ℝ) < 1 / (((6 * p : ℕ) : ℝ) + 1) := by positivity
    linarith
  refine ⟨n1, hsn, hn1, ?_⟩
  unfold hyp at hge
  rw [if_pos hsn] at hge
  have hC : (0 : ℝ) < ((6 * p).choose (Ss p) : ℝ) := by exact_mod_cast Nat.choose_pos hs
  have hPf : 0 ≤ Pref p := by unfold Pref; positivity
  unfold Pexact
  have hn1c : (0 : ℝ) < (n.choose n1 : ℝ) := by exact_mod_cast Nat.choose_pos hn1
  rw [div_div, div_le_div_iff₀ (by positivity) hn1c]
  rw [div_le_div_iff₀ (by positivity) hn1c] at hge
  push_cast at hge ⊢
  nlinarith [mul_le_mul_of_nonneg_left hge hPf]

/-- Square of the normalized search cost. -/
lemma cost_sq (p : ℕ) (hp : 100 ≤ p) (P : ℝ) (hPpos : 0 < P)
    (hP : Pref p / (((6 * p : ℕ) : ℝ) + 1) / ((6 * p).choose (Ss p) : ℝ) ≤ P) :
    ((2 : ℝ) ^ (6 * p - Ss p) * Real.sqrt (2 / P)) ^ 2 ≤
      (7000 * Real.sqrt (((6 * p : ℕ) : ℝ) + 1) * ((p : ℝ) + 1) * (2508 / 100 : ℝ) ^ p) ^ 2 := by
  have hs : Ss p ≤ 6 * p := by unfold Ss P1 P2; omega
  have hC : (0 : ℝ) < ((6 * p).choose (Ss p) : ℝ) := by exact_mod_cast Nat.choose_pos hs
  have hPf : 0 < Pref p := by
    unfold Pref
    have h1 : P1 p + P2 p ≤ p := by unfold P1 P2; omega
    have h2 : P2 p ≤ P1 p + P2 p := by omega
    have := Nat.choose_pos h1
    have := Nat.choose_pos h2
    positivity
  have hb := exponent_bound p hp
  have ha : (0 : ℝ) < ((6 * p : ℕ) : ℝ) + 1 := by positivity
  have h4 : ((2 : ℝ) ^ (6 * p - Ss p)) ^ 2 = (4 : ℝ) ^ (6 * p - Ss p) := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hinv : 2 / P ≤ 2 * (((6 * p : ℕ) : ℝ) + 1) * ((6 * p).choose (Ss p) : ℝ) / Pref p := by
    rw [div_div, div_le_iff₀ (by positivity)] at hP
    rw [div_le_iff₀ hPpos, div_mul_eq_mul_div, le_div_iff₀ hPf]
    nlinarith [hP]
  have hA0 := A0_sq_le
  have he := exp4_le
  have hM : (((p : ℝ) + 1) ^ 2 * Real.exp 4 * A0 ^ 2) ≤ ((p : ℝ) + 1) ^ 2 * (55 * 445155) := by
    have : Real.exp 4 * A0 ^ 2 ≤ 55 * 445155 := by
      have := Real.exp_pos 4
      nlinarith [sq_nonneg A0]
    nlinarith [sq_nonneg ((p : ℝ) + 1)]
  have K2 : (0 : ℝ) ≤ ((2508 / 100 : ℝ) ^ 2) ^ p := by positivity
  have key : (4 : ℝ) ^ (6 * p - Ss p) * (2 / P) ≤
      7000 ^ 2 * (((6 * p : ℕ) : ℝ) + 1) * ((p : ℝ) + 1) ^ 2 * ((2508 / 100 : ℝ) ^ 2) ^ p := by
    have h4n : (0 : ℝ) ≤ (4 : ℝ) ^ (6 * p - Ss p) := by positivity
    calc (4 : ℝ) ^ (6 * p - Ss p) * (2 / P)
        ≤ (4 : ℝ) ^ (6 * p - Ss p) * (2 * (((6 * p : ℕ) : ℝ) + 1) * ((6 * p).choose (Ss p) : ℝ) / Pref p) :=
          mul_le_mul_of_nonneg_left hinv h4n
      _ = 2 * (((6 * p : ℕ) : ℝ) + 1) * ((4 : ℝ) ^ (6 * p - Ss p) * ((6 * p).choose (Ss p) : ℝ)) / Pref p := by
          ring
      _ ≤ 2 * (((6 * p : ℕ) : ℝ) + 1) * ((((p : ℝ) + 1) ^ 2 * Real.exp 4 * A0 ^ 2) *
            ((2508 / 100 : ℝ) ^ 2) ^ p * Pref p) / Pref p := by
          gcongr
      _ = 2 * (((6 * p : ℕ) : ℝ) + 1) * ((((p : ℝ) + 1) ^ 2 * Real.exp 4 * A0 ^ 2) *
            ((2508 / 100 : ℝ) ^ 2) ^ p) := by field_simp
      _ ≤ 2 * (((6 * p : ℕ) : ℝ) + 1) * ((((p : ℝ) + 1) ^ 2 * (55 * 445155)) *
            ((2508 / 100 : ℝ) ^ 2) ^ p) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg ha.le (sq_nonneg ((p : ℝ) + 1))) K2]
  calc ((2 : ℝ) ^ (6 * p - Ss p) * Real.sqrt (2 / P)) ^ 2
      = (4 : ℝ) ^ (6 * p - Ss p) * (2 / P) := by
        rw [mul_pow, h4, Real.sq_sqrt (by positivity)]
    _ ≤ _ := key
    _ = _ := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt ha.le, ← pow_mul, ← pow_mul, mul_comm p 2]

/-- Cited fact, [3] Section 4 and Theorem 3 (search with an unknown number `t` of marked items among
`N`, with `ratio = N/t ≥ 1`): the expected number of oracle calls is at most `cB * sqrt (N/t)`. -/
def SearchCallBound (cB calls ratio : ℝ) : Prop := 1 ≤ ratio ∧ calls ≤ cB * Real.sqrt ratio

/-- Cited fact, [2] Section 4.7 and the reversible evaluation of [7]: one oracle call costs at most
`2^L` times a polynomial factor `W`. -/
def EvalCostBound (L : ℕ) (W cost : ℝ) : Prop := cost ≤ 2 ^ L * W

/-- Cited fact, [2] Lemma 9 together with the nonvanishing criterion of [2] Section 4: if the fixed
packing has the prescribed type with probability `P`, the fraction `t/N` of marked pairs is at least
`P/2`, that is `N/t ≤ 2/P`. -/
def MarkedFraction (P ratio : ℝ) : Prop := ratio ≤ 2 / P

/-- Main cost bound for packings of `p ≥ 100` six-element sets in an `n`-element ground set with
`n ≥ 6p`: there is a subset size `n1` such that, for every search that satisfies the cited facts,
the total cost is at most `cB W 7000 sqrt(6p+1) (p+1) 25.08^p`. -/
theorem c7_time (p n : ℕ) (hp : 100 ≤ p) (hn : 6 * p ≤ n) (cB W : ℝ) (hcB : 0 ≤ cB) (hW : 0 ≤ W) :
    ∃ n1, Ss p ≤ n1 ∧ n1 ≤ n ∧ ∀ calls cost ratio : ℝ, 0 ≤ calls → 0 ≤ cost →
      MarkedFraction (Pexact p n n1) ratio → SearchCallBound cB calls ratio →
      EvalCostBound (6 * p - Ss p) W cost →
      calls * cost ≤ cB * W * (7000 * Real.sqrt (((6 * p : ℕ) : ℝ) + 1) * ((p : ℝ) + 1)) *
        (2508 / 100 : ℝ) ^ p := by
  obtain ⟨n1, h1, h2, hP⟩ := exists_good_n1 p n hp hn
  refine ⟨n1, h1, h2, ?_⟩
  intro calls cost ratio hc0 hco0 hm hs he
  have hs6 : Ss p ≤ 6 * p := by unfold Ss P1 P2; omega
  have hCpos : (0 : ℝ) < ((6 * p).choose (Ss p) : ℝ) := by exact_mod_cast Nat.choose_pos hs6
  have hPf : 0 < Pref p := by
    unfold Pref
    have h1 : P1 p + P2 p ≤ p := by unfold P1 P2; omega
    have h2 : P2 p ≤ P1 p + P2 p := by omega
    have := Nat.choose_pos h1
    have := Nat.choose_pos h2
    positivity
  have hPpos : 0 < Pexact p n n1 :=
    lt_of_lt_of_le (by positivity) hP
  have hsq := cost_sq p hp _ hPpos hP
  set P := Pexact p n n1
  set Z := 7000 * Real.sqrt (((6 * p : ℕ) : ℝ) + 1) * ((p : ℝ) + 1) * (2508 / 100 : ℝ) ^ p with hZ
  have hY : (2 : ℝ) ^ (6 * p - Ss p) * Real.sqrt (2 / P) ≤ Z :=
    le_of_sq_le_sq (by simpa using hsq) (by positivity)
  obtain ⟨hr1, hcalls⟩ := hs
  have hsqrt : Real.sqrt ratio ≤ Real.sqrt (2 / P) := Real.sqrt_le_sqrt hm
  have hcalls' : calls ≤ cB * Real.sqrt (2 / P) :=
    hcalls.trans (mul_le_mul_of_nonneg_left hsqrt hcB)
  have hcost : cost ≤ 2 ^ (6 * p - Ss p) * W := he
  calc calls * cost ≤ (cB * Real.sqrt (2 / P)) * (2 ^ (6 * p - Ss p) * W) :=
        mul_le_mul hcalls' hcost hco0 (by positivity)
    _ = cB * W * ((2 : ℝ) ^ (6 * p - Ss p) * Real.sqrt (2 / P)) := by ring
    _ ≤ cB * W * Z := by gcongr
    _ = _ := by rw [hZ]; ring

/-- The polynomial factor in terms of `n`: `7000 sqrt(6p+1)(p+1) ≤ 7000 (n+1)^2`. -/
lemma poly_factor (p n : ℕ) (hn : 6 * p ≤ n) :
    7000 * Real.sqrt (((6 * p : ℕ) : ℝ) + 1) * ((p : ℝ) + 1) ≤ 7000 * ((n : ℝ) + 1) ^ 2 := by
  have h1 : ((6 * p : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 1 := by
    have : ((6 * p : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h2 : (p : ℝ) + 1 ≤ (n : ℝ) + 1 := by
    have : (p : ℝ) ≤ n := by exact_mod_cast (by omega : p ≤ n)
    linarith
  have h3 : Real.sqrt (((6 * p : ℕ) : ℝ) + 1) ≤ (n : ℝ) + 1 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    calc Real.sqrt (((6 * p : ℕ) : ℝ) + 1) ≤ Real.sqrt (((n : ℝ) + 1) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = (n : ℝ) + 1 := Real.sqrt_sq (by linarith)
  have hp0 : (0 : ℝ) ≤ (p : ℝ) + 1 := by positivity
  nlinarith [mul_le_mul h3 h2 hp0 (by positivity)]

/-- Error amplification: three independent runs, each failing with probability at most `1/2`, fail
together with probability at most `1/8`, so a packing is found with probability at least `7/8`. -/
theorem amplify : 1 - (1 / 2 : ℝ) ^ 3 = 7 / 8 := by norm_num

/-- The packing of `p` consecutive blocks of six elements of `ℕ`. -/
def blocks (p : ℕ) : Finset (Finset ℕ) :=
  (range p).image (fun i => (range 6).image (fun k => 6 * i + k))

lemma blocks_mem {p : ℕ} {S : Finset ℕ} (h : S ∈ blocks p) :
    ∃ i < p, S = (range 6).image (fun k => 6 * i + k) := by
  simp only [blocks, mem_image, mem_range] at h
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨i, hi, rfl⟩

lemma block_card (i : ℕ) : ((range 6).image (fun k => 6 * i + k)).card = 6 := by
  rw [card_image_of_injective _ (fun a b h => by simpa using h)]; simp

lemma blocks_card (p : ℕ) : (blocks p).card = p := by
  unfold blocks
  rw [card_image_of_injOn, card_range]
  intro i _ j _ h
  have hi : 6 * i ∈ (range 6).image (fun k => 6 * i + k) := by simp
  simp only at h
  rw [h] at hi
  simp only [mem_image, mem_range] at hi
  obtain ⟨k, hk, hk2⟩ := hi
  omega

lemma blocks_disj (p : ℕ) : ∀ S ∈ blocks p, ∀ T ∈ blocks p, S ≠ T → Disjoint S T := by
  intro S hS T hT hne
  obtain ⟨i, _, rfl⟩ := blocks_mem hS
  obtain ⟨j, _, rfl⟩ := blocks_mem hT
  rw [disjoint_left]
  intro x hx hx2
  simp only [mem_image, mem_range] at hx hx2
  obtain ⟨k, hk, rfl⟩ := hx
  obtain ⟨k', hk', hk''⟩ := hx2
  exact hne (by have : i = j := by omega
                rw [this])

lemma blocks_sub (p n : ℕ) (hn : 6 * p ≤ n) : ∀ S ∈ blocks p, S ⊆ range n := by
  intro S hS
  obtain ⟨i, hi, rfl⟩ := blocks_mem hS
  intro x hx
  simp only [mem_image, mem_range] at hx ⊢
  obtain ⟨k, hk, rfl⟩ := hx
  omega

open Classical in
/-- Lemma 1: the number of `n1`-subsets of an `n`-set for which a fixed packing of `p` six-sets has
the rounded type is `Pref p * C(n - 6p, n1 - s)`, so the probability is `Pexact p n n1`. -/
theorem lemma1_count (p n n1 : ℕ) (hn : 6 * p ≤ n) (hs : Ss p ≤ n1) :
    (((range n).powersetCard n1).filter (fun U => GoodType (blocks p) U (P1 p) (P2 p))).card =
      Pref p * ((n - 6 * p).choose (n1 - Ss p) : ℝ) := by
  have := count_type 6 (blocks p) (fun S hS => by
      obtain ⟨i, _, rfl⟩ := blocks_mem hS; exact block_card i) (blocks_disj p) (range n)
    (blocks_sub p n hn) n1 (P1 p) (P2 p)
  rw [blocks_card, card_range] at this
  have hs' : P1 p + 2 * P2 p ≤ n1 := hs
  rw [if_pos hs'] at this
  have hc : Pref p = (Fco 6 p (P1 p) (P2 p) : ℝ) := by
    unfold Pref Fco
    have : (6 : ℕ).choose 2 = 15 := by decide
    rw [this]; push_cast; ring
  rw [hc]
  have e : Ss p = P1 p + 2 * P2 p := rfl
  rw [e, mul_comm 6 p]
  exact_mod_cast this

/-- The probability `Pexact` is at most one. -/
theorem Pexact_le_one (p n n1 : ℕ) (hn : 6 * p ≤ n) (hs : Ss p ≤ n1) : Pexact p n n1 ≤ 1 := by
  classical
  have h := lemma1_count p n n1 hn hs
  have hle : (((range n).powersetCard n1).filter (fun U => GoodType (blocks p) U (P1 p) (P2 p))).card
      ≤ n.choose n1 := by
    calc _ ≤ ((range n).powersetCard n1).card := card_filter_le _ _
      _ = n.choose n1 := by rw [card_powersetCard, card_range]
  unfold Pexact
  by_cases hn1 : n1 ≤ n
  · have hpos : (0 : ℝ) < (n.choose n1 : ℝ) := by exact_mod_cast Nat.choose_pos hn1
    rw [div_le_one hpos, ← h]
    exact_mod_cast hle
  · have h0 : n.choose n1 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h0]; simp

lemma Pref_pos (p : ℕ) (hp : 100 ≤ p) : 0 < Pref p := by
  unfold Pref
  have h1 : P1 p + P2 p ≤ p := by unfold P1 P2; omega
  have h2 : P2 p ≤ P1 p + P2 p := by omega
  have := Nat.choose_pos h1
  have := Nat.choose_pos h2
  positivity

lemma good_n1_pos (p n : ℕ) (hp : 100 ≤ p) (hn : 6 * p ≤ n) :
    ∃ n1, Ss p ≤ n1 ∧ n1 ≤ n ∧ 0 < Pexact p n n1 := by
  obtain ⟨n1, h1, h2, hP⟩ := exists_good_n1 p n hp hn
  have hs6 : Ss p ≤ 6 * p := by unfold Ss P1 P2; omega
  have hC : (0 : ℝ) < ((6 * p).choose (Ss p) : ℝ) := by exact_mod_cast Nat.choose_pos hs6
  have := Pref_pos p hp
  exact ⟨n1, h1, h2, lt_of_lt_of_le (by positivity) hP⟩

/-- Non-vacuity: all hypotheses of `c7_time` hold together (with a nonzero cost). -/
theorem c7_time_nonvacuous (p n : ℕ) (hp : 100 ≤ p) (hn : 6 * p ≤ n) :
    ∃ n1, Ss p ≤ n1 ∧ n1 ≤ n ∧ ∃ calls cost ratio : ℝ, 0 ≤ calls ∧ 0 ≤ cost ∧
      MarkedFraction (Pexact p n n1) ratio ∧ SearchCallBound 1 calls ratio ∧
      EvalCostBound (6 * p - Ss p) 1 cost ∧ 0 < calls * cost := by
  obtain ⟨n1, h1, h2, hP⟩ := good_n1_pos p n hp hn
  refine ⟨n1, h1, h2, Real.sqrt (2 / Pexact p n n1), 2 ^ (6 * p - Ss p), 2 / Pexact p n n1,
    Real.sqrt_nonneg _, by positivity, le_refl _, ⟨?_, ?_⟩, by simp [EvalCostBound], ?_⟩
  · have hP1 := Pexact_le_one p n n1 hn h1
    rw [le_div_iff₀ hP]; linarith
  · simp
  · positivity

/-- The conclusion of `c7_time` fails when the bound on the number of calls is dropped. -/
theorem c7_time_needs_search_bound (p n : ℕ) (hp : 100 ≤ p) (hn : 6 * p ≤ n) :
    ∃ n1, Ss p ≤ n1 ∧ n1 ≤ n ∧ ∃ calls cost ratio : ℝ, 0 ≤ calls ∧ 0 ≤ cost ∧
      MarkedFraction (Pexact p n n1) ratio ∧ 1 ≤ ratio ∧ EvalCostBound (6 * p - Ss p) 1 cost ∧
      ¬ calls * cost ≤ 1 * 1 * (7000 * Real.sqrt (((6 * p : ℕ) : ℝ) + 1) * ((p : ℝ) + 1)) *
        (2508 / 100 : ℝ) ^ p := by
  obtain ⟨n1, h1, h2, hP⟩ := good_n1_pos p n hp hn
  have hP1 := Pexact_le_one p n n1 hn h1
  set R : ℝ := 1 * 1 * (7000 * Real.sqrt (((6 * p : ℕ) : ℝ) + 1) * ((p : ℝ) + 1)) *
        (2508 / 100 : ℝ) ^ p with hR
  have hR0 : 0 ≤ R := by positivity
  refine ⟨n1, h1, h2, R + 1, 2 ^ (6 * p - Ss p), 2 / Pexact p n n1, by positivity, by positivity,
    le_refl _, ?_, by simp [EvalCostBound], ?_⟩
  · rw [le_div_iff₀ hP]; linarith
  · intro h
    have h1c : (1 : ℝ) ≤ 2 ^ (6 * p - Ss p) := one_le_pow₀ (by norm_num)
    nlinarith

/-- A concrete instance: `p = 100` six-sets, `n = 600`. -/
example : ∃ n1, Ss 100 ≤ n1 ∧ n1 ≤ 600 ∧ 0 < Pexact 100 600 n1 ∧ Pexact 100 600 n1 ≤ 1 := by
  obtain ⟨n1, h1, h2, hP⟩ := good_n1_pos 100 600 le_rfl (by norm_num)
  exact ⟨n1, h1, h2, hP, Pexact_le_one 100 600 n1 (by norm_num) h1⟩

end U01C7
