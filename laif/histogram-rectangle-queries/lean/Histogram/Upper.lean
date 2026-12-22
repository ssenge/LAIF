import Mathlib
import QueryModel
import Histogram.Model
import Histogram.Approx

/-!
# Upper bounds: Corollary 2 and Theorem 4

The input is a histogram `h : ℤ → ℝ` on the positions `0, …, n - 1`. A program is a `QueryModel.Prog` over the
queries `QA`; it sees `h` only through the answers. The cited subroutines are the queries:

* `findMax`: the largest height `m`, with `⌈c₃ √n⌉` cost units (cited: minimum finding, `O(√n)`).
* `maxLES T`: for a finite set `T` of thresholds, a threshold `t ∈ T` maximizing `t · L(t)` together with
  `L(t)`, where `L(t)` is the longest run of heights at least `t` (cited: longest empty segment in `c₁ √n`
  queries, and maximum finding over `|T|` items with a bounded-error evaluation of cost `c₁ √n`, in
  `c₄ √|T|` evaluations).

The specifications are the predicate `goodA` on single answers. They enter the theorems only as the
hypothesis `GoodAnswers ans (goodA h n) δ`: every query answer is good except with probability `δ`.
The constants `c₁, c₃, c₄ ≥ 0` are those of the cited bounds.
-/

namespace Histogram

open QueryModel QueryModel.Prog Finset
open scoped ENNReal Classical

/-- Queries of Corollary 2 and Theorem 4. -/
inductive QA
  | findMax : QA
  | maxLES : Finset ℝ → QA

/-- Answer types: a height, resp. a threshold with the length of the longest run at that threshold. -/
def RA : QA → Type
  | .findMax => ℝ
  | .maxLES _ => ℝ × ℕ

/-- Specification of the answers: `findMax` returns the largest height among positions `0, …, n - 1`;
`maxLES T` returns `t ∈ T` with the longest-run length `L(t)` and `t · L(t)` largest over `T`. -/
def goodA (h : ℤ → ℝ) (n : ℕ) : (q : QA) → RA q → Prop
  | .findMax, m => (∃ i : ℤ, 0 ≤ i ∧ i < n ∧ h i = m) ∧ ∀ i : ℤ, 0 ≤ i → i < n → h i ≤ m
  | .maxLES T, r => T.Nonempty →
      ((r : ℝ × ℕ).1 ∈ T ∧ (r : ℝ × ℕ).2 = Lrun h n (r : ℝ × ℕ).1 ∧
        ∀ t ∈ T, t * Lrun h n t ≤ (r : ℝ × ℕ).1 * Lrun h n (r : ℝ × ℕ).1)

/-- Costs of the queries from the cited bounds. -/
noncomputable def costA (n : ℕ) (c₁ c₃ c₄ : ℝ) : QA → ℕ
  | .findMax => ⌈c₃ * Real.sqrt n⌉₊
  | .maxLES T => ⌈(c₄ * Real.sqrt T.card + 1) * (c₁ * Real.sqrt n)⌉₊

/-- A longest-run value times its threshold is at most `OPT`. -/
theorem mul_Lrun_le_OPT {h : ℤ → ℝ} {n : ℕ} (hn : 1 ≤ n) (hnn : ∀ i : ℤ, 0 ≤ i → i < n → 0 ≤ h i) (t : ℝ) :
    t * Lrun h n t ≤ OPT h n := by
  rcases Nat.eq_zero_or_pos (Lrun h n t) with e | e
  · rw [e]; simpa using OPT_nonneg hn hnn
  · obtain ⟨l, r, hv, hall, hlen⟩ := Lrun_attained e
    have hlen' : ((r - l + 1 : ℤ) : ℝ) = Lrun h n t := by
      have : (((r - l + 1).toNat : ℕ) : ℤ) = r - l + 1 := Int.toNat_of_nonneg (by have := hv.2.1; omega)
      rw [hlen] at this; exact_mod_cast this.symm
    have hm : t ≤ minH h l r := (le_minH hv.2.1).2 hall
    have hpos : (0 : ℝ) ≤ ((r - l + 1 : ℤ) : ℝ) := by rw [hlen']; positivity
    calc t * Lrun h n t = ((r - l + 1 : ℤ) : ℝ) * t := by rw [hlen']; ring
      _ ≤ area h l r := mul_le_mul_of_nonneg_left hm hpos
      _ ≤ OPT h n := area_le_OPT hv

/-- Corollary 2: the optimum is `t · L(t)` at some height `t` of the histogram. -/
theorem OPT_le_of_values {h : ℤ → ℝ} {n : ℕ} (hn : 1 ≤ n) (hnn : ∀ i : ℤ, 0 ≤ i → i < n → 0 ≤ h i) :
    ∃ i : ℤ, 0 ≤ i ∧ i < n ∧ OPT h n ≤ h i * Lrun h n (h i) := by
  obtain ⟨l, r, hv, e⟩ := OPT_attained h hn
  obtain ⟨i, hi1, hi2, hmin⟩ := exists_minH (h := h) hv.2.1
  refine ⟨i, by have := hv.1; omega, by have := hv.2.2; omega, ?_⟩
  have hall : ∀ j, l ≤ j → j ≤ r → h i ≤ h j := fun j hj1 hj2 => hmin ▸ minH_le hj1 hj2
  have := le_Lrun hv hall
  have h0 : 0 ≤ h i := hnn i (by have := hv.1; omega) (by have := hv.2.2; omega)
  rw [e]; unfold area; rw [hmin]
  nlinarith

/-- Corollary 2: program with one query. -/
def cor2Prog (T : Finset ℝ) : Prog QA RA ℝ :=
  query (QA.maxLES T) fun r => pure ((r : ℝ × ℕ).1 * (r : ℝ × ℕ).2)

/-- **Corollary 2.** If the heights of the positions `0, …, n - 1` lie in the known set `T` of `H = |T|` values
and the single query is answered well (probability `≥ 1 - δ`), the program outputs `OPT` on every good run;
it costs at most `⌈(c₄ + 1) c₁ √(n H)⌉` units on every run. -/
theorem cor2 {c₁ c₃ c₄ : ℝ} (hc₁ : 0 ≤ c₁) (hc₄ : 0 ≤ c₄) {δ : ℝ≥0∞} (T : Finset ℝ) (h : ℤ → ℝ) (n : ℕ)
    (hn : 1 ≤ n) (hnn : ∀ i : ℤ, 0 ≤ i → i < n → 0 ≤ h i)
    (hT : ∀ i : ℤ, 0 ≤ i → i < n → h i ∈ T)
    (ans : (q : QA) → PMF (RA q)) (hans : GoodAnswers ans (goodA h n) δ) :
    (Prog.eval ans (costA n c₁ c₃ c₄) (cor2Prog T)).toOuterMeasure {x | x.1 ≠ OPT h n} ≤ δ ∧
    CostLE (costA n c₁ c₃ c₄) (cor2Prog T) ⌈(c₄ + 1) * c₁ * Real.sqrt (n * T.card)⌉₊ := by
  have hTne : T.Nonempty := ⟨h 0, hT 0 le_rfl (by exact_mod_cast hn)⟩
  have hsafe : SafeWithin (goodA h n) (fun x => x = OPT h n) (cor2Prog T) 1 := by
    refine SafeWithin.query (QA.maxLES T) _ 0 fun r hr => SafeWithin.pure _ ?_ 0
    obtain ⟨h1, h2, h3⟩ := hr hTne
    show (r : ℝ × ℕ).1 * (r : ℝ × ℕ).2 = OPT h n
    apply le_antisymm
    · rw [h2]; exact mul_Lrun_le_OPT hn hnn _
    · obtain ⟨i, hi0, hi1, hi⟩ := OPT_le_of_values hn hnn
      rw [h2]
      exact hi.trans (h3 _ (hT i hi0 hi1))
  refine ⟨?_, ?_⟩
  · have := fail_le (cost := costA n c₁ c₃ c₄) ans hans hsafe
    simpa using this
  · have hcard : (1 : ℝ) ≤ T.card := by exact_mod_cast hTne.card_pos
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    refine CostLE.query _ _ _ ?_ fun r => CostLE.pure _ _
    simp only [costA]
    apply Nat.ceil_mono
    have h1 : 1 ≤ Real.sqrt T.card := Real.one_le_sqrt.2 hcard
    have e : Real.sqrt (n * T.card) = Real.sqrt n * Real.sqrt T.card := Real.sqrt_mul (by positivity) _
    rw [e]
    have : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
    have : 0 ≤ Real.sqrt T.card := Real.sqrt_nonneg _
    nlinarith [mul_nonneg hc₁ this, mul_nonneg hc₄ hc₁, mul_nonneg (mul_nonneg hc₄ hc₁) (Real.sqrt_nonneg (n:ℝ)),
      mul_nonneg (mul_nonneg hc₁ (Real.sqrt_nonneg (n:ℝ))) (sub_nonneg.2 h1)]

/-! ## Theorem 4 -/

/-- The number `B = ⌈log_{1+ε} n⌉` of the threshold grid. -/
noncomputable def gridB (n : ℕ) (ε : ℝ) : ℕ := ⌈Real.logb (1 + ε) n⌉₊

/-- The thresholds `t_b = m / (1 + ε)^b`, `b = 0, …, B`. -/
noncomputable def gridSet (m ε : ℝ) (B : ℕ) : Finset ℝ := (Finset.range (B + 1)).image fun b => m / (1 + ε) ^ b

/-- **Theorem 4** (program): find the largest height `m`; if `m = 0` output `0`, otherwise output the largest
`t_b · L(t_b)` over the grid. -/
noncomputable def thm4Prog (n : ℕ) (ε : ℝ) : Prog QA RA ℝ :=
  query QA.findMax fun (m : ℝ) =>
    if m = 0 then pure 0
    else query (QA.maxLES (gridSet m ε (gridB n ε))) fun r => pure ((r : ℝ × ℕ).1 * (r : ℝ × ℕ).2)

theorem OPT_ge_max {h : ℤ → ℝ} {n : ℕ} {i : ℤ} (hi0 : 0 ≤ i) (hi1 : i < n) : h i ≤ OPT h n := by
  have := area_le_OPT (h := h) (n := n) (l := i) (r := i) ⟨hi0, le_rfl, hi1⟩
  have e : minH h i i = h i := by
    apply le_antisymm (minH_le le_rfl le_rfl)
    exact (le_minH le_rfl).2 fun j hj1 hj2 => by
      have : j = i := le_antisymm hj2 hj1
      rw [this]
  unfold area at this; rw [e] at this; simpa using this

theorem OPT_eq_zero {h : ℤ → ℝ} {n : ℕ} (hn : 1 ≤ n) (hnn : ∀ i : ℤ, 0 ≤ i → i < n → 0 ≤ h i)
    (hm : ∀ i : ℤ, 0 ≤ i → i < n → h i ≤ 0) : OPT h n = 0 := by
  obtain ⟨l, r, hv, e⟩ := OPT_attained h hn
  obtain ⟨i, hi1, hi2, hmin⟩ := exists_minH (h := h) hv.2.1
  have : h i = 0 := le_antisymm (hm i (by have := hv.1; omega) (by have := hv.2.2; omega))
    (hnn i (by have := hv.1; omega) (by have := hv.2.2; omega))
  rw [e]; unfold area; rw [hmin, this]; simp

theorem thm4_correct {h : ℤ → ℝ} {n : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hε : 0 < ε)
    (hnn : ∀ i : ℤ, 0 ≤ i → i < n → 0 ≤ h i) {m : ℝ} (hm0 : m ≠ 0)
    (hm : (∃ i : ℤ, 0 ≤ i ∧ i < n ∧ h i = m) ∧ ∀ i : ℤ, 0 ≤ i → i < n → h i ≤ m) {r : ℝ × ℕ}
    (hr : (gridSet m ε (gridB n ε)).Nonempty → (r.1 ∈ gridSet m ε (gridB n ε) ∧ r.2 = Lrun h n r.1 ∧
      ∀ t ∈ gridSet m ε (gridB n ε), t * Lrun h n t ≤ r.1 * Lrun h n r.1)) :
    OPT h n / (1 + ε) ≤ r.1 * r.2 ∧ r.1 * r.2 ≤ OPT h n := by
  obtain ⟨⟨i0, hi00, hi01, hi0⟩, hmax⟩ := hm
  have hmpos : 0 < m := lt_of_le_of_ne (hi0 ▸ hnn i0 hi00 hi01) (Ne.symm hm0)
  have hne : (gridSet m ε (gridB n ε)).Nonempty := ⟨m / (1 + ε) ^ 0, Finset.mem_image.2 ⟨0, by simp, rfl⟩⟩
  obtain ⟨hr1, hr2, hr3⟩ := hr hne
  have hup : r.1 * r.2 ≤ OPT h n := by rw [hr2]; exact mul_Lrun_le_OPT hn hnn _
  refine ⟨?_, hup⟩
  have hε1 : (0 : ℝ) < 1 + ε := by linarith
  obtain ⟨l, r0, hv, e⟩ := OPT_attained h hn
  obtain ⟨i, hi1, hi2, hmin⟩ := exists_minH (h := h) hv.2.1
  set v := minH h l r0 with hvdef
  set W : ℕ := (r0 - l + 1).toNat with hW
  have hWcast : (W : ℝ) = ((r0 - l + 1 : ℤ) : ℝ) := by
    have : (W : ℤ) = r0 - l + 1 := Int.toNat_of_nonneg (by have := hv.2.1; omega)
    exact_mod_cast this
  have hWpos : 0 < (W : ℝ) := by rw [hWcast]; have := hv.2.1; exact_mod_cast (by omega : (0 : ℤ) < r0 - l + 1)
  have hWn : (W : ℝ) ≤ n := by
    rw [hWcast]; have := hv.1; have := hv.2.2; exact_mod_cast (by omega : r0 - l + 1 ≤ (n : ℤ))
  have hOPTe : OPT h n = v * W := by rw [e]; unfold area; rw [hWcast]; ring
  have hOPTm : m ≤ OPT h n := hi0 ▸ OPT_ge_max hi00 hi01
  have hv_le : v ≤ m := hmin ▸ hmax i (by have := hv.1; omega) (by have := hv.2.2; omega)
  have hvm : m / n ≤ v := by
    have : m ≤ v * W := hOPTe ▸ hOPTm
    rw [div_le_iff₀ (by exact_mod_cast hn)]
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hv0 : 0 ≤ v := (le_minH hv.2.1).2 fun j hj1 hj2 => hnn j (by have := hv.1; omega) (by have := hv.2.2; omega)
    nlinarith
  have hnB : (n : ℝ) ≤ (1 + ε) ^ gridB n ε := by
    have h1 : Real.logb (1 + ε) n ≤ gridB n ε := Nat.le_ceil _
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hb : 1 < 1 + ε := by linarith
    calc (n : ℝ) = (1 + ε) ^ Real.logb (1 + ε) n := (Real.rpow_logb hε1 hb.ne' hnpos).symm
      _ ≤ (1 + ε) ^ ((gridB n ε : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hb.le h1
      _ = (1 + ε) ^ gridB n ε := Real.rpow_natCast _ _
  have h1 : m / (1 + ε) ^ gridB n ε ≤ v := by
    refine le_trans ?_ hvm
    apply div_le_div_of_nonneg_left hmpos.le (by exact_mod_cast hn) hnB
  obtain ⟨b, hbB, hb1, hb2⟩ := grid hmpos hε h1 hv_le
  have hLW : W ≤ Lrun h n (m / (1 + ε) ^ b) := by
    have : (W : ℝ) ≤ Lrun h n (m / (1 + ε) ^ b) := by
      rw [hWcast]
      apply le_Lrun hv
      intro j hj1 hj2
      exact hb1.trans (minH_le hj1 hj2)
    exact_mod_cast this
  have key := approx (t := m / (1 + ε) ^ b) (v := v) (ε := ε) (W := W) (L := Lrun h n (m / (1 + ε) ^ b))
    (by positivity) hε.le hb2 hLW
  have hmem : m / (1 + ε) ^ b ∈ gridSet m ε (gridB n ε) :=
    Finset.mem_image.2 ⟨b, Finset.mem_range.2 (Nat.lt_succ_of_le hbB), rfl⟩
  have := hr3 _ hmem
  rw [div_le_iff₀ hε1, hOPTe, hr2]
  have := mul_le_mul_of_nonneg_left this hε1.le
  nlinarith

theorem gridB_succ_le {n : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ((gridB n ε + 1 : ℕ) : ℝ) ≤ 5 * (Real.log n / ε) := by
  have hL : (0.69 : ℝ) < Real.log n := by
    have h2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have := Real.log_two_gt_d9; linarith
  have hlog : ε / 2 ≤ Real.log (1 + ε) := by
    have := Real.one_sub_inv_le_log_of_pos (x := 1 + ε) (by linarith)
    have e : 1 - (1 + ε)⁻¹ = ε / (1 + ε) := by field_simp; ring
    rw [e] at this
    have : ε / 2 ≤ ε / (1 + ε) := div_le_div_of_nonneg_left hε.le (by linarith) (by linarith)
    linarith
  have hlb : Real.logb (1 + ε) n ≤ 2 * (Real.log n / ε) := by
    unfold Real.logb
    rw [div_le_iff₀ (by linarith)]
    have : Real.log n / ε * ε = Real.log n := by field_simp
    have h3 : 2 * (Real.log n / ε) * Real.log (1 + ε) ≥ 2 * (Real.log n / ε) * (ε / 2) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    nlinarith
  have hB : (gridB n ε : ℝ) < Real.logb (1 + ε) n + 1 := Nat.ceil_lt_add_one (by
    unfold Real.logb; apply div_nonneg
    · exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    · exact Real.log_nonneg (by linarith))
  have h2 : (2 : ℝ) ≤ 3 * (Real.log n / ε) := by
    rw [mul_div_assoc', le_div_iff₀ hε]; nlinarith
  push_cast
  linarith

theorem thm4_cost_num {c₁ c₃ c₄ : ℝ} (hc₁ : 0 ≤ c₁) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄) {n : ℕ} {ε : ℝ}
    (hn : 2 ≤ n) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ⌈c₃ * Real.sqrt n⌉₊ + ⌈(c₄ * Real.sqrt ((gridB n ε + 1 : ℕ) : ℝ) + 1) * (c₁ * Real.sqrt n)⌉₊ ≤
      ⌈(2 * c₃ + 3 * c₁ * c₄ + 2 * c₁ + 2) * Real.sqrt (n * Real.log n / ε)⌉₊ := by
  have hL : (0.69 : ℝ) < Real.log n := by
    have h2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have := Real.log_two_gt_d9; linarith
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hLe : Real.log n ≤ Real.log n / ε := by
    rw [le_div_iff₀ hε]; nlinarith
  set a := Real.sqrt n with ha_def
  set b := Real.sqrt (Real.log n / ε) with hb_def
  have hS : Real.sqrt (n * Real.log n / ε) = a * b := by
    rw [mul_div_assoc]; exact Real.sqrt_mul (by positivity) _
  have ha : 1 ≤ a := Real.one_le_sqrt.2 (by linarith)
  have hb : 1 / 2 ≤ b := by rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
  have hs : Real.sqrt ((gridB n ε + 1 : ℕ) : ℝ) ≤ 3 * b := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have := gridB_succ_le hn hε hε1
    have hb2 : b ^ 2 = Real.log n / ε := Real.sq_sqrt (by positivity)
    nlinarith
  have hab : 1 ≤ a * b := by
    rw [← hS]; apply Real.one_le_sqrt.2
    rw [mul_div_assoc]; nlinarith
  rw [hS]
  have hK1 : (⌈c₃ * a⌉₊ : ℝ) < c₃ * a + 1 := Nat.ceil_lt_add_one (by positivity)
  have hK2 : (⌈(c₄ * Real.sqrt ((gridB n ε + 1 : ℕ) : ℝ) + 1) * (c₁ * a)⌉₊ : ℝ) <
      (c₄ * Real.sqrt ((gridB n ε + 1 : ℕ) : ℝ) + 1) * (c₁ * a) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hX : (c₄ * Real.sqrt ((gridB n ε + 1 : ℕ) : ℝ) + 1) * (c₁ * a) ≤ 3 * c₁ * c₄ * (a * b) + c₁ * a := by
    have : c₄ * Real.sqrt ((gridB n ε + 1 : ℕ) : ℝ) ≤ c₄ * (3 * b) := mul_le_mul_of_nonneg_left hs hc₄
    nlinarith [mul_nonneg hc₁ (by positivity : 0 ≤ a)]
  have h3 : c₃ * a ≤ 2 * c₃ * (a * b) := by nlinarith [mul_nonneg hc₃ (by positivity : 0 ≤ a)]
  have h4 : c₁ * a ≤ 2 * c₁ * (a * b) := by nlinarith [mul_nonneg hc₁ (by positivity : 0 ≤ a)]
  have h5 : (2 : ℝ) ≤ 2 * (a * b) := by linarith
  have hfin : ((⌈c₃ * a⌉₊ + ⌈(c₄ * Real.sqrt ((gridB n ε + 1 : ℕ) : ℝ) + 1) * (c₁ * a)⌉₊ : ℕ) : ℝ) ≤
      (2 * c₃ + 3 * c₁ * c₄ + 2 * c₁ + 2) * (a * b) := by
    rw [Nat.cast_add (⌈c₃ * a⌉₊)]; linarith
  exact Nat.cast_le.1 (hfin.trans (Nat.le_ceil _))

/-- **Theorem 4.** For `0 < ε ≤ 1` and `n ≥ 2`, if every query answer is good except with probability `δ`, the
program outputs a value in `[OPT / (1 + ε), OPT]` except with probability `2 δ` (it makes two queries), and every
run costs at most `⌈(2 c₃ + 3 c₁ c₄ + 2 c₁ + 2) √(n ln n / ε)⌉` units. -/
theorem thm4 {c₁ c₃ c₄ : ℝ} (hc₁ : 0 ≤ c₁) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄) {δ : ℝ≥0∞} {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (h : ℤ → ℝ) (n : ℕ) (hn : 2 ≤ n)
    (hnn : ∀ i : ℤ, 0 ≤ i → i < n → 0 ≤ h i)
    (ans : (q : QA) → PMF (RA q)) (hans : GoodAnswers ans (goodA h n) δ) :
    (Prog.eval ans (costA n c₁ c₃ c₄) (thm4Prog n ε)).toOuterMeasure
        {x | ¬ (OPT h n / (1 + ε) ≤ x.1 ∧ x.1 ≤ OPT h n)} ≤ 2 * δ ∧
    CostLE (costA n c₁ c₃ c₄) (thm4Prog n ε)
      ⌈(2 * c₃ + 3 * c₁ * c₄ + 2 * c₁ + 2) * Real.sqrt (n * Real.log n / ε)⌉₊ := by
  have hn1 : 1 ≤ n := by omega
  have hε1' : (0 : ℝ) < 1 + ε := by linarith
  have hsafe : SafeWithin (goodA h n) (fun x => OPT h n / (1 + ε) ≤ x ∧ x ≤ OPT h n) (thm4Prog n ε) 2 := by
    refine SafeWithin.query QA.findMax _ 1 fun (m : ℝ) hm => ?_
    try dsimp only
    by_cases h0 : (m : ℝ) = 0
    · rw [if_pos h0]
      refine SafeWithin.pure _ ?_ 1
      have : OPT h n = 0 := OPT_eq_zero hn1 hnn fun i hi1 hi2 => by rw [h0] at hm; exact hm.2 i hi1 hi2
      rw [this]; simp
    · rw [if_neg h0]
      exact SafeWithin.query _ _ 0 fun r hr => SafeWithin.pure ((r : ℝ × ℕ).1 * (r : ℝ × ℕ).2) (thm4_correct hn1 hε hnn h0 hm hr) 0
  refine ⟨?_, ?_⟩
  · have := fail_le (cost := costA n c₁ c₃ c₄) ans hans hsafe
    simpa using this
  · refine CostLE.mono (costA n c₁ c₃ c₄) (m := ⌈c₃ * Real.sqrt n⌉₊ + ⌈(c₄ * Real.sqrt ((gridB n ε + 1 : ℕ) : ℝ) + 1) *
      (c₁ * Real.sqrt n)⌉₊) ?_ (thm4_cost_num hc₁ hc₃ hc₄ hn hε hε1)
    refine CostLE.query QA.findMax _ _ (by simp [costA]) fun (m : ℝ) => ?_
    try dsimp only
    split_ifs with h0
    · exact CostLE.pure _ _
    · refine CostLE.query _ _ _ ?_ fun r => CostLE.pure _ _
      have : (costA n c₁ c₃ c₄ QA.findMax) = ⌈c₃ * Real.sqrt n⌉₊ := rfl
      rw [this, Nat.add_sub_cancel_left]
      simp only [costA]
      apply Nat.ceil_mono
      have hcard : ((gridSet m ε (gridB n ε)).card : ℝ) ≤ ((gridB n ε + 1 : ℕ) : ℝ) := by
        have := Finset.card_image_le (s := Finset.range (gridB n ε + 1)) (f := fun b => m / (1 + ε) ^ b)
        simp only [Finset.card_range] at this
        exact_mod_cast this
      have := Real.sqrt_le_sqrt hcard
      have h1 : 0 ≤ c₁ * Real.sqrt n := by positivity
      exact mul_le_mul_of_nonneg_right (by nlinarith) h1

end Histogram
