import Mathlib
import TupB
import TupC2
import TupMain
import TupE
/-! # Minimality of the memory exponent for 4-tuples

Statement. In the cost model of `TupE`, every valid strategy with three levels (4-tuples), including the
chain-closing condition `chainOK 1 (ts)`, has memory exponent
`memOf L = -(1/3) sum_i (1/2) log2 (1 - t_i^2)` at least `TupB.memExp4 ct1 ct2 ct3`, the value at the
configuration `cos t = (1/4, 1/sqrt 6, sqrt (3/8))`, which lies in `(0.172368, 0.172370)`. The value is attained
by a valid strategy, so it is the minimum.

Reduction to a finite optimisation. The chain `s_1 = 1`, `s_{i+1} = s_i + 1 - 2 sqrt(s_i) t_i` closes when
`s_4 <= 1`, which gives `t_3^2 >= s_3/4`. Writing `a = s_2 = 2 - 2 t_1` and `b = s_3`, the product
`(1 - t_1^2)(1 - t_2^2)(1 - t_3^2)` is at most `(4 - a)(4 - b)(4a - (a + 1 - b)^2)/64`, and the polynomial
inequality `(4 - a)(4 - b)(4a - (a + 1 - b)^2) <= 125/4` holds (maximum at `a = b = 3/2`). Hence the product is at
most `125/256`, with equality at the configuration above. No hypothesis on the cost model, the Grover rule or the
volumes is used: the bound concerns the validity conditions of the strategies only.

Covered: the minimality of the memory exponent for `k = 4` (`min_memory_valid`, `min_memory_interval`,
`ach_memory_lower`), with the explicit interval `(0.172368, 0.172370)` for the minimum, and the necessity of the
chain-closing condition (`open_chain_below`). The `o(d)` terms are not modelled. -/
namespace TupMin

open TupC2 TupE

/-- Polynomial inequality of the reduction (maximum `125/4` at `a = b = 3/2`). -/
lemma poly_bound (a b : ℝ) (hX : 0 < 4 * a - (a + 1 - b) ^ 2) (ha : a < 2) (hb : b < 4) :
    (4 - a) * (4 - b) * (4 * a - (a + 1 - b) ^ 2) ≤ 125 / 4 := by
  have hq0 : 0 ≤ (a - b) ^ 2 := sq_nonneg _
  have hB : (a - b) ^ 2 ≤ 2 * (a + b) - 1 := by nlinarith
  have hA : 0 ≤ (8 - (a + b)) ^ 2 / 4 := by positivity
  have key : (4 - a) * (4 - b) * (4 * a - (a + 1 - b) ^ 2) =
      ((8 - (a + b)) ^ 2 / 4 - (a - b) ^ 2 / 4) * (2 * (a + b) - 1 - (a - b) ^ 2) := by ring
  rw [key]
  have h1 : ((8 - (a + b)) ^ 2 / 4 - (a - b) ^ 2 / 4) * (2 * (a + b) - 1 - (a - b) ^ 2) ≤
      (8 - (a + b)) ^ 2 / 4 * (2 * (a + b) - 1) := by
    nlinarith [mul_nonneg hq0 (sub_nonneg.2 hB), mul_nonneg hq0 hA]
  have h2 : (8 - (a + b)) ^ 2 / 4 * (2 * (a + b) - 1) ≤ 125 / 4 := by
    have hs : 0 ≤ (a + b - 3) ^ 2 * (21 - 2 * (a + b)) := by
      apply mul_nonneg (sq_nonneg _)
      have : a + b < 6 := by linarith
      linarith
    nlinarith [hs]
  linarith

/-- The product of the three squared sines of a closing chain is at most `125/256`. -/
lemma prod_le {t1 t2 t3 : ℝ} (h1 : 0 < t1) (h1' : t1 < 1) (h2 : 0 < t2) (h2' : t2 < 1) (h3 : 0 < t3)
    (h3' : t3 < 1) (hc : chainOK 1 [t1, t2, t3]) :
    (1 - t1 ^ 2) * (1 - t2 ^ 2) * (1 - t3 ^ 2) ≤ 125 / 256 := by
  simp only [chainOK] at hc
  obtain ⟨c1, c2, c3, c4⟩ := hc
  simp only [stepS, Real.sqrt_one] at c1 c2 c3 c4
  set a : ℝ := 1 + 1 - 2 * 1 * t1 with ha
  set b : ℝ := a + 1 - 2 * Real.sqrt a * t2 with hb
  have ha0 : 0 < a := c1
  have hb0 : 0 < b := c2
  have hua : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha0.le
  have hub : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb0.le
  have hsa := Real.sqrt_nonneg a
  have hsb := Real.sqrt_nonneg b
  have hsbp : 0 < Real.sqrt b := Real.sqrt_pos.2 hb0
  -- relation of the middle step
  have hm : 2 * Real.sqrt a * t2 = a + 1 - b := by rw [hb]; ring
  have hX : 4 * a * (1 - t2 ^ 2) = 4 * a - (a + 1 - b) ^ 2 := by
    have : (2 * Real.sqrt a * t2) ^ 2 = 4 * a * t2 ^ 2 := by
      calc (2 * Real.sqrt a * t2) ^ 2 = 4 * (Real.sqrt a ^ 2) * t2 ^ 2 := by ring
        _ = _ := by rw [hua]
    rw [hm] at this
    linarith
  have hXpos : 0 < 4 * a - (a + 1 - b) ^ 2 := by
    rw [← hX]
    have : 0 < 1 - t2 ^ 2 := by nlinarith
    positivity
  -- the last step
  have ht3 : Real.sqrt b ≤ 2 * t3 := by
    have : b ≤ 2 * Real.sqrt b * t3 := by linarith
    have h' : Real.sqrt b * Real.sqrt b ≤ Real.sqrt b * (2 * t3) := by nlinarith
    exact le_of_mul_le_mul_left h' hsbp
  have ht3b : b ≤ 4 * t3 ^ 2 := by nlinarith
  have hb4 : b < 4 := by nlinarith
  have ha2 : a < 2 := by rw [ha]; linarith
  have hpoly := poly_bound a b hXpos ha2 hb4
  have hrel : (1 - t1 ^ 2) * (1 - t2 ^ 2) * 16 = (4 - a) * (4 * a - (a + 1 - b) ^ 2) := by
    rw [← hX, ha]; ring
  have hpos12 : 0 ≤ (1 - t1 ^ 2) * (1 - t2 ^ 2) := by
    apply mul_nonneg <;> nlinarith
  have hstep : (1 - t1 ^ 2) * (1 - t2 ^ 2) * (1 - t3 ^ 2) ≤
      (1 - t1 ^ 2) * (1 - t2 ^ 2) * (1 - b / 4) :=
    mul_le_mul_of_nonneg_left (by linarith) hpos12
  have e : (1 - t1 ^ 2) * (1 - t2 ^ 2) * (1 - b / 4) =
      (4 - a) * (4 * a - (a + 1 - b) ^ 2) * (4 - b) / 64 := by
    calc (1 - t1 ^ 2) * (1 - t2 ^ 2) * (1 - b / 4)
        = ((1 - t1 ^ 2) * (1 - t2 ^ 2) * 16) * (1 - b / 4) / 16 := by ring
      _ = (4 - a) * (4 * a - (a + 1 - b) ^ 2) * (4 - b) / 64 := by rw [hrel]; ring
  rw [e] at hstep
  nlinarith [hpoly]

/-- The value of the memory exponent at the configuration of the written proof, as a logarithm. -/
lemma memExp4_ct_eq :
    TupB.memExp4 TupB.ct1 TupB.ct2 TupB.ct3 = -(1 / 6) * Real.logb 2 (125 / 256) := by
  have e1 : (1 - TupB.ct1 ^ 2) = 15 / 16 := by unfold TupB.ct1; norm_num
  have e2 : (1 - TupB.ct2 ^ 2) = 5 / 6 := by
    unfold TupB.ct2
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have e3 : (1 - TupB.ct3 ^ 2) = 5 / 8 := by
    unfold TupB.ct3
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have : Real.logb 2 (125 / 256) =
      Real.logb 2 (15 / 16) + Real.logb 2 (5 / 6) + Real.logb 2 (5 / 8) := by
    rw [← Real.logb_mul (by norm_num) (by norm_num), ← Real.logb_mul (by norm_num) (by norm_num)]
    norm_num
  unfold TupB.memExp4 TupB.capExp
  rw [e1, e2, e3, this]
  ring

/-- Memory exponent of a three-level strategy as a logarithm of the product of squared sines. -/
lemma memOf_three {x y z : ℝ × ℝ} (hx : x.1 < 1) (hy : y.1 < 1) (hz : z.1 < 1) (hx0 : 0 < x.1)
    (hy0 : 0 < y.1) (hz0 : 0 < z.1) :
    memOf [x, y, z] = -(1 / 6) * Real.logb 2 ((1 - x.1 ^ 2) * (1 - y.1 ^ 2) * (1 - z.1 ^ 2)) := by
  have px : 0 < 1 - x.1 ^ 2 := by nlinarith
  have py : 0 < 1 - y.1 ^ 2 := by nlinarith
  have pz : 0 < 1 - z.1 ^ 2 := by nlinarith
  rw [Real.logb_mul (by positivity) pz.ne', Real.logb_mul px.ne' py.ne']
  simp only [memOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil, p]
  push_cast
  ring

/-- **Minimality, valid strategies.** Every valid three-level strategy (4-tuples, including the chain-closing
condition) has memory exponent at least the value at the configuration `cos t = (1/4, 1/sqrt 6, sqrt (3/8))`. -/
theorem min_memory_valid {L : List (ℝ × ℝ)} (hv : Valid L) (hl : L.length = 3) :
    TupB.memExp4 TupB.ct1 TupB.ct2 TupB.ct3 ≤ memOf L := by
  obtain ⟨x, y, z, rfl⟩ : ∃ x y z, L = [x, y, z] := by
    match L, hl with
    | [x, y, z], _ => exact ⟨x, y, z, rfl⟩
  have hr := hv.2.1
  have hx := hr x (by simp)
  have hy := hr y (by simp)
  have hz := hr z (by simp)
  have hc := hv.2.2.2.2
  simp only [List.map_cons, List.map_nil] at hc
  have hP := prod_le hx.1 hx.2.1 hy.1 hy.2.1 hz.1 hz.2.1 hc
  have px : 0 < 1 - x.1 ^ 2 := by nlinarith [hx.1, hx.2.1]
  have py : 0 < 1 - y.1 ^ 2 := by nlinarith [hy.1, hy.2.1]
  have pz : 0 < 1 - z.1 ^ 2 := by nlinarith [hz.1, hz.2.1]
  rw [memOf_three hx.2.1 hy.2.1 hz.2.1 hx.1 hy.1 hz.1, memExp4_ct_eq]
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hP
  linarith

/-- **Minimality with the explicit interval.** Every valid 4-tuple strategy has memory exponent above
`0.172368`; the minimum `memExp4 ct1 ct2 ct3` lies in `(0.172368, 0.172370)` and is attained by a valid
strategy. -/
theorem min_memory_interval :
    (∀ L : List (ℝ × ℝ), Valid L → L.length = 3 → (0.172368 : ℝ) < memOf L) ∧
    ((0.172368 : ℝ) < TupB.memExp4 TupB.ct1 TupB.ct2 TupB.ct3 ∧
      TupB.memExp4 TupB.ct1 TupB.ct2 TupB.ct3 < 0.172370) ∧
    ∃ L : List (ℝ × ℝ), Valid L ∧ L.length = 3 ∧ memOf L = TupB.memExp4 TupB.ct1 TupB.ct2 TupB.ct3 := by
  refine ⟨fun L hv hl => lt_of_lt_of_le TupB.memExp4_enclosure.1 (min_memory_valid hv hl),
    TupB.memExp4_enclosure, lvl4 TupB.cfg4, valid_cfg4, rfl, ?_⟩
  rw [memOf_lvl4]; rfl

/-- **Minimality for the sieve predicate.** In every cost model, no 4-tuple sieve of the model has memory
exponent at most `0.172368`. -/
theorem ach_memory_lower (M : Model) {m t : ℝ} (h : Ach M 4 m t) : (0.172368 : ℝ) < m := by
  obtain ⟨L, hk, hv, hm, _⟩ := h
  have hl : L.length = 3 := by omega
  exact lt_of_lt_of_le (min_memory_interval.1 L hv hl) hm

/-- Combined statement of Theorem 1, part 1, with minimality: in the model of `TupE` under its four primitives,
the memory exponent `0.172369 +- 1e-6` is attained with time `0.3045`, and no 4-tuple sieve of the model has
memory exponent below it. -/
theorem theorem1_part1_minimal (M : Model) (hH : ModelHyp M) :
    (((0.172368 : ℝ) < TupB.memExp4 TupB.ct1 TupB.ct2 TupB.ct3 ∧
      TupB.memExp4 TupB.ct1 TupB.ct2 TupB.ct3 < 0.172370) ∧
      Ach M 4 (TupB.memExp4 TupB.ct1 TupB.ct2 TupB.ct3) 0.3045) ∧
    ∀ m t : ℝ, Ach M 4 m t → (0.172368 : ℝ) < m :=
  ⟨theorem1_part1_derived M hH, fun _ _ h => ach_memory_lower M h⟩

/-! ## Non-vacuity -/

/-- The hypotheses are satisfiable and the minimum is attained: in the standard model the memory exponent of
the configuration is a sieve with time `0.3045`, and every smaller memory exponent has no sieve. -/
theorem minimal_instance :
    Ach stdModel 4 (TupB.memExp4 TupB.ct1 TupB.ct2 TupB.ct3) 0.3045 ∧
      ∀ t : ℝ, ¬ Ach stdModel 4 0.17 t :=
  ⟨part1_std.2, fun _ h => by have := ach_memory_lower stdModel h; norm_num at this⟩

/-- One step of the chain with cosine `1/10` from a squared length at least one stays at least `1.8`. -/
lemma step_ge {s : ℝ} (hs : 1 ≤ s) : 0.8 * s + 1 ≤ stepS s (1 / 10) := by
  unfold stepS
  have h0 := Real.sqrt_nonneg s
  have h2 := Real.sq_sqrt (show 0 ≤ s by linarith)
  have : Real.sqrt s ≤ s := by nlinarith
  linarith

/-- The chain-closing condition cannot be dropped: three levels with cosines `1/10` have memory exponent
below `0.172368`, their chain does not close. -/
theorem open_chain_below :
    ∃ L : List (ℝ × ℝ), L.length = 3 ∧ (∀ x ∈ L, 0 < x.1 ∧ x.1 < 1) ∧ memOf L < 0.172368 ∧
      ¬ chainOK 1 (L.map Prod.fst) := by
  refine ⟨[(1 / 10, 1 / 2), (1 / 10, 1 / 2), (1 / 10, 1 / 2)], rfl, ?_, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num
  · rw [memOf_three (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    have hlog : -1 < Real.logb 2 ((1 - ((1 : ℝ) / 10) ^ 2) * (1 - ((1 : ℝ) / 10) ^ 2) * (1 - ((1 : ℝ) / 10) ^ 2)) := by
      have h1 : 1 - (((1 : ℝ) - (1 / 10) ^ 2) * (1 - (1 / 10) ^ 2) * (1 - (1 / 10) ^ 2))⁻¹ ≤
          Real.log (((1 : ℝ) - (1 / 10) ^ 2) * (1 - (1 / 10) ^ 2) * (1 - (1 / 10) ^ 2)) :=
        Real.one_sub_inv_le_log_of_pos (by norm_num)
      unfold Real.logb
      have hl2 := Real.log_two_gt_d9
      rw [lt_div_iff₀ (by linarith)]
      norm_num at h1 ⊢
      linarith
    simp only
    linarith
  · intro h
    simp only [List.map_cons, List.map_nil, chainOK] at h
    obtain ⟨_, _, _, h4⟩ := h
    have e1 : stepS 1 (1 / 10) = 1.8 := by unfold stepS; simp; norm_num
    have s2 := step_ge (s := 1.8) (by norm_num)
    have s3 := step_ge (s := stepS 1.8 (1 / 10)) (by norm_num at s2 ⊢; linarith)
    have s4 := step_ge (s := stepS (stepS 1.8 (1 / 10)) (1 / 10)) (by norm_num at s3 s2 ⊢; linarith)
    rw [e1] at h4
    norm_num at s2 s3 s4 h4
    linarith

/-! ## Part 2: exact rows and the named tolerance

The rows of the table for memories below `0.18` are certified by configurations whose memory is at most the listed
memory, with time the listed entry plus `10^-6` (rounding of the six-decimal entry up to the next
representable value): no slack in the memory. The rows `0.18`, `0.1825`, `0.1846` are certified by configurations
of memory `0.18000043`, `0.18250026`, `0.18460015`, so they carry a slack of `5 * 10^-6` in memory and time, stated
in `part2_tolerance`. -/

/-- Part 2 below memory `0.18`, exact rational values: for `m` in `[0.1625, 0.18)` there is `k` in `{4,5,6}`
with a `k`-tuple sieve of memory exponent exactly `m` and time exponent `table m + 10^-6`. -/
theorem part2_exact_below (Ach : TupMain.AchT) (h : TupMain.NestedSearchCost Ach) (hm : TupMain.AchMono Ach)
    {m : ℝ} (h0 : 0.1625 ≤ m) (h1 : m < 0.18) :
    ∃ k : ℕ, (k = 4 ∨ k = 5 ∨ k = 6) ∧ Ach k m (TupMain.table m + 1 / 10 ^ 6) := by
  unfold TupMain.table
  by_cases c1 : m < 0.165
  · exact ⟨6, by simp, by rw [if_pos c1]; convert TupMain.r1 h hm h0 using 2; norm_num⟩
  by_cases c2 : m < 0.1675
  · exact ⟨6, by simp, by rw [if_neg c1, if_pos c2]; convert TupMain.r2 h hm (not_lt.1 c1) using 2; norm_num⟩
  by_cases c3 : m < 0.17
  · exact ⟨6, by simp, by rw [if_neg c1, if_neg c2, if_pos c3]; convert TupMain.r3 h hm (not_lt.1 c2) using 2; norm_num⟩
  by_cases c4 : m < 0.1725
  · exact ⟨5, by simp, by rw [if_neg c1, if_neg c2, if_neg c3, if_pos c4]; convert TupMain.r4 h hm (not_lt.1 c3) using 2; norm_num⟩
  by_cases c5 : m < 0.175
  · exact ⟨5, by simp, by rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_pos c5]; convert TupMain.r5 h hm (not_lt.1 c4) using 2; norm_num⟩
  by_cases c6 : m < 0.1775
  · exact ⟨5, by simp, by rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5, if_pos c6]; convert TupMain.r6 h hm (not_lt.1 c5) using 2; norm_num⟩
  · exact ⟨4, by simp, by rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5, if_neg c6, if_pos (by linarith)]; convert TupMain.r7 h hm (not_lt.1 c6) using 2; norm_num⟩

/-- Part 2 with the named tolerance: for every `m` in `[0.1625, 0.1887)` there is `k` in `{4,5,6}` with a `k`-tuple
sieve of memory exponent `m + 5/10^6` and time exponent `table m + 5/10^6` (the tolerance of the six-decimal
table, needed for the rows `0.18`, `0.1825`, `0.1846`). -/
theorem part2_tolerance (Ach : TupMain.AchT) (h : TupMain.NestedSearchCost Ach) (hm : TupMain.AchMono Ach)
    {m : ℝ} (h0 : 0.1625 ≤ m) (h1 : m < 0.1887) :
    ∃ k : ℕ, (k = 4 ∨ k = 5 ∨ k = 6) ∧
      Ach k (m + 5 / 10 ^ 6) (TupMain.table m + 5 / 10 ^ 6) :=
  TupMain.theorem1_part2_table Ach h hm h0 h1

/-- Part 2 from the model of `TupE` (no hypothesis on the cost formula other than the four primitives). -/
theorem part2_tolerance_model (M : Model) (hH : ModelHyp M) {m : ℝ} (h0 : 0.1625 ≤ m) (h1 : m < 0.1887) :
    ∃ k : ℕ, (k = 4 ∨ k = 5 ∨ k = 6) ∧
      Ach M k (m + 5 / 10 ^ 6) (TupMain.table m + 5 / 10 ^ 6) :=
  part2_tolerance (Ach M) (nestedSearchCost_derived hH) (achMono M) h0 h1

/-- Non-vacuity of part 2 below `0.18`: the conclusion holds in the standard model. -/
theorem part2_exact_instance {m : ℝ} (h0 : 0.1625 ≤ m) (h1 : m < 0.18) :
    ∃ k : ℕ, (k = 4 ∨ k = 5 ∨ k = 6) ∧ Ach stdModel k m (TupMain.table m + 1 / 10 ^ 6) :=
  part2_exact_below (Ach stdModel) (nestedSearchCost_derived stdModel_hyp) (achMono stdModel) h0 h1

/-- Without the cost-formula hypothesis the conclusion of part 2 fails (empty sieve predicate). -/
theorem part2_exact_needs_hypothesis :
    ∃ Ach : TupMain.AchT, TupMain.AchMono Ach ∧
      ¬ ∃ k : ℕ, (k = 4 ∨ k = 5 ∨ k = 6) ∧ Ach k 0.17 (TupMain.table 0.17 + 1 / 10 ^ 6) :=
  ⟨fun _ _ _ => False, fun _ _ _ _ _ h _ _ => h, fun ⟨_, _, h⟩ => h⟩

end TupMin
