import U05W_Main

/-!
# Non-vacuity

Concrete numbers: `n = 2^20`, `t = 2^10`, `α = β = 1/3`, two progressions in each of `S` and `T`
(`c = c' = 2`), the exponents `ea = eb = 1/6` and `ec = 1/10`, so that `t^(α+ea) = 32` and `t^ec = 2`.
All named hypotheses hold, the total cost is at least `128 n` and at most `43648 n`, and the bound is
strictly smaller than the cost `128 n²` of `n` levels, which is what the depth bound `⌈log₂ k⌉ + 1 = 9`
excludes.
-/

namespace U05W

theorem levelCost_nonneg {c2 c3 : ℕ → ℝ} (h2 : ∀ d, 0 ≤ c2 d) (h3 : ∀ d, 0 ≤ c3 d) (l : List Node) :
    0 ≤ levelCost c2 c3 l := by
  induction l with
  | nil => simp [levelCost]
  | cons x l ih =>
    have : levelCost c2 c3 (x :: l) = nodeCost c2 c3 x + levelCost c2 c3 l := by simp [levelCost]
    rw [this]
    have : 0 ≤ nodeCost c2 c3 x := by unfold nodeCost; split_ifs <;> simp [h2, h3]
    linarith

/-- The progressions of the example: `{1, 2, 3, 4} + {2, 3, 4, 5}`. -/
def exS : List (ℕ × ℕ × ℕ) := [(1, 1, 3), (2, 1, 3)]

theorem exS_size : setSize exS = 16 := by simp [exS, setSize]

theorem rpow_half : ((2 ^ 10 : ℕ) : ℝ) ^ ((1 : ℝ) / 3 + 1 / 6) = 32 := by
  have : ((2 ^ 10 : ℕ) : ℝ) = 32 ^ 2 := by norm_num
  rw [this, show ((1 : ℝ) / 3 + 1 / 6) = (2 : ℝ)⁻¹ by norm_num]
  have := Real.pow_rpow_inv_natCast (x := (32 : ℝ)) (n := 2) (by norm_num) (by norm_num)
  simpa using this

theorem rpow_tenth : ((2 ^ 10 : ℕ) : ℝ) ^ ((1 : ℝ) / 10) = 2 := by
  have : ((2 ^ 10 : ℕ) : ℝ) = 2 ^ 10 := by norm_num
  rw [this, show ((1 : ℝ) / 10) = ((10 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)

theorem rpow_total : ((2 ^ 10 : ℕ) : ℝ) ^ ((1 : ℝ) / 3 + (1 / 6 + 1 / 10)) = 64 := by
  have h1 : ((2 ^ 10 : ℕ) : ℝ) = 4 ^ 5 := by norm_num
  rw [h1, show ((1 : ℝ) / 3 + (1 / 6 + 1 / 10)) = ((5 : ℕ) : ℝ)⁻¹ * (3 : ℕ) by norm_num,
    Real.rpow_mul (by norm_num), Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]
  norm_num

/-- All hypotheses of `smallExtraction_cost` hold for these numbers, and the conclusion is a strict
two-sided statement: the total lies between `128 n` and `43648 n`. -/
theorem smallExtraction_content :
    ∃ (c2 c3 : ℕ → ℝ) (prep : ℝ), (∀ d, 0 ≤ c2 d) ∧ (∀ d, 0 ≤ c3 d) ∧
      128 * ((2 ^ 20 : ℕ) : ℝ) ≤ totalCost c2 c3 (fun _ x => x.d / 2) (2 ^ 20) 256 ∧
      prep + totalCost c2 c3 (fun _ x => x.d / 2) (2 ^ 20) 256 ≤ 43648 * ((2 ^ 20 : ℕ) : ℝ) := by
  set n : ℕ := 2 ^ 20 with hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  let c2 : ℕ → ℝ := fun d => 128 * d
  let c3 : ℕ → ℝ := fun d => 6 * d
  let ring : ℕ → ℝ := fun d => d
  let cnt : ℝ := ((compCount exS + compCount exS : ℕ) : ℝ)
  let prep : ℝ := cnt * n + n
  have hexp : ∀ p ∈ exS, ((p.1 : ℕ) : ℝ) ≤ Real.exp 5 ∧ ((p.2.1 : ℕ) : ℝ) ≤ Real.exp 5 := by
    intro p hp
    have h5 := Real.add_one_le_exp (5 : ℝ)
    simp only [exS, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> constructor <;> norm_num <;> linarith
  have hPL : PL n = 22 := by
    unfold PL; rw [hn, Nat.log_pow (by norm_num)]; norm_num
  have ht : ((2 ^ 10 : ℕ) : ℝ) ^ (max (1 / 3 : ℝ) (1 / 3) + (max (1 / 6 : ℝ) (1 / 6) + 1 / 10)) = 64 := by
    simpa [max_self] using rpow_total
  have hmain := smallExtraction_cost (n := n) (t := 2 ^ 10) (k := 256) (d0 := n) (e := 0)
    (s := fun _ x => x.d / 2) (c2 := c2) (c3 := c3) (ring := ring) (ops := 128) (Co := 1) (Cr := 1)
    (C3 := 1) (Cm := 1) (Cf := 1) (cm := n) (cf := n) (prep := prep) (L := 2) (M := 5)
    (α := 1 / 3) (β := 1 / 3) (ea := 1 / 6) (eb := 1 / 6) (ec := 1 / 10) (S := exS) (T := exS)
    (by norm_num) (by rw [hn]; exact Nat.pow_le_pow_right (by norm_num) (by norm_num)) le_rfl le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [rpow_half]; norm_num) hexp hexp
    (by rw [exS_size, rpow_half]; norm_num) (by rw [exS_size, rpow_half]; norm_num)
    (by rw [rpow_tenth]; simp [exS]) (by rw [rpow_tenth]; simp [exS])
    (by rw [exS_size]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro d; refine ⟨Nat.cast_nonneg _, ?_⟩; simp [ring])
    (by
      refine ⟨by norm_num, ?_⟩
      have hl : exS.length = 2 := rfl
      rw [hl, exS_size]; norm_num)
    (by intro d; simp [c2, ring])
    (by intro d; simp [c3]; norm_num)
    (by refine ⟨hn0, ?_⟩; simp)
    (by refine ⟨hn0, ?_⟩; simp)
    (by exact le_rfl)
  refine ⟨c2, c3, prep, fun d => by simp [c2], fun d => by simp [c3], ?_, ?_⟩
  · unfold totalCost
    have hcl : Nat.clog 2 256 = 8 := by
      have := Nat.clog_pow 2 8 (by norm_num); simpa using this
    rw [hcl]
    have hnn : ∀ i ∈ Finset.range (8 + 1), 0 ≤ levelCost c2 c3 (level (fun _ x => x.d / 2) n 256 i) :=
      fun i _ => levelCost_nonneg (fun d => by simp [c2]) (fun d => by simp [c3]) _
    have := Finset.single_le_sum hnn (Finset.mem_range.2 (show 0 < 8 + 1 by norm_num))
    refine le_trans ?_ this
    simp [level, levelCost, nodeCost, c2]
  · have hc : ⌈(2 : ℝ) * (1 / 3 + 1 / 6)⌉₊ = 1 := by
      rw [show (2 : ℝ) * (1 / 3 + 1 / 6) = 1 by norm_num]; simp
    have hb := hmain
    rw [hPL, ht, hc] at hb
    have : prep + totalCost c2 c3 (fun _ x => x.d / 2) n 256 ≤ 43648 * (n : ℝ) := by
      refine hb.trans (le_of_eq ?_)
      norm_num
    exact this


/-- Failing case: without the depth bound the total exceeds the bound. A level `[⟨n, 0, 2⟩]` is valid (degrees
sum to at most `n`, intervals disjoint) and costs `128 n`. Repeating it for `n` levels costs `128 n²`, more than
`(⌈log₂ 256⌉ + 1) · n · 128 = 9 · 128 n`, the total allowed for `k = 256` by `totalCost_le`. -/
theorem depth_needed (n : ℕ) (hn : 10 ≤ n) :
    let c2 : ℕ → ℝ := fun d => 128 * d
    let c3 : ℕ → ℝ := fun d => 6 * d
    let l : List Node := [⟨n, 0, 2⟩]
    degSum l ≤ n ∧ l.Pairwise Disj ∧ levelCost c2 c3 l = 128 * n ∧
      ∑ _i ∈ Finset.range n, levelCost c2 c3 l = n * (128 * n) ∧
      ((Nat.clog 2 256 + 1 : ℕ) : ℝ) * (n * 128) < ∑ _i ∈ Finset.range n, levelCost c2 c3 l := by
  intro c2 c3 l
  have hcl : Nat.clog 2 256 = 8 := by
    have := Nat.clog_pow 2 8 (by norm_num); simpa using this
  have hlc : levelCost c2 c3 l = 128 * n := by
    simp [l, levelCost, nodeCost, c2]
  have hn' : (10 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨by simp [l, degSum], by simp [l], hlc, by simp [hlc], ?_⟩
  rw [hcl]; simp only [Finset.sum_const, Finset.card_range, hlc, nsmul_eq_mul]
  push_cast
  nlinarith

end U05W
