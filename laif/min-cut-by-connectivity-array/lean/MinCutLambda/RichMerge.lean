import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Card

/-!
# Counting steps of the contraction of rich parts

The class of a part with `x` vertices is `Nat.log 2 x`. Parts are ranked by class, then by an identifier.

* `log_lt_log_add`: if a part with `x` vertices merges into a part with `y ≥ 1` vertices of at least the same
  class, the merged part has a strictly larger class than the first one.
* `length_le_of_strictMono`: a vertex whose part has strictly increasing classes, all at most `Nat.log 2 n`,
  lies in at most `Nat.log 2 n + 1` such parts.
* `sum_inv_sqrt_le`, `sub_sqrt_le`, `find_cost_le`: finding `j` of `s` solutions one at a time among
  `W + s` entries costs `Σ_{l < j} √((W + s)/(s − l)) ≤ 2 (j + √(j W))` when `j ≤ s`.
* `merge_prob_lt`: the union bound of the merges, `8 c L < (8 L + 8) k` when `c < k`.
-/

namespace MinCutLambda

open Real Finset

theorem log_lt_log_add {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (h : Nat.log 2 x ≤ Nat.log 2 y) :
    Nat.log 2 x < Nat.log 2 (x + y) := by
  have h1 : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 hx.ne'
  have h2 : 2 ^ Nat.log 2 x ≤ y :=
    le_trans (Nat.pow_le_pow_right (by norm_num) h) (Nat.pow_log_le_self 2 hy.ne')
  have h3 : 2 ^ (Nat.log 2 x + 1) ≤ x + y := by rw [pow_succ]; omega
  exact Nat.lt_of_succ_le (Nat.le_log_of_pow_le (by norm_num) h3)

/-- Without a nonempty second part the class need not rise. -/
theorem log_merge_needs_pos : ¬ (Nat.log 2 1 < Nat.log 2 (1 + 0)) := by simp

theorem length_le_of_strictMono {r L : ℕ} (f : Fin r → ℕ) (hf : StrictMono f) (hb : ∀ i, f i ≤ L) :
    r ≤ L + 1 := by
  have hinj : Function.Injective (fun i => (⟨f i, Nat.lt_succ_of_le (hb i)⟩ : Fin (L + 1))) :=
    fun a b hab => hf.injective (by simpa using congrArg Fin.val hab)
  simpa using Fintype.card_le_of_injective _ hinj

/-- A vertex lies in at most `Nat.log 2 n + 1` processed parts. -/
theorem processed_parts_le {n r : ℕ} (sz : Fin r → ℕ) (hn : ∀ i, sz i ≤ n)
    (hmono : StrictMono fun i => Nat.log 2 (sz i)) : r ≤ Nat.log 2 n + 1 :=
  length_le_of_strictMono _ hmono fun i => Nat.log_mono_right (hn i)

/-- The bound is attained: sizes `1, 2, 4` with `n = 4` give three parts and `Nat.log 2 4 + 1 = 3`. -/
theorem processed_parts_content : Nat.log 2 4 + 1 = 3 ∧
    StrictMono (fun i : Fin 3 => Nat.log 2 (2 ^ (i : ℕ))) := by
  refine ⟨by decide, fun a b hab => ?_⟩
  simp only [Nat.log_pow (by norm_num : 1 < 2)]
  exact hab

theorem inv_sqrt_le {a : ℝ} (ha : 1 ≤ a) : 1 / √a ≤ 2 * (√a - √(a - 1)) := by
  have hu : 0 < √a := Real.sqrt_pos.2 (by linarith)
  have hv : 0 ≤ √(a - 1) := Real.sqrt_nonneg _
  have hu2 : √a ^ 2 = a := Real.sq_sqrt (by linarith)
  have hv2 : √(a - 1) ^ 2 = a - 1 := Real.sq_sqrt (by linarith)
  have hvu : √(a - 1) ≤ √a := Real.sqrt_le_sqrt (by linarith)
  rw [div_le_iff₀ hu]
  nlinarith [mul_nonneg (sub_nonneg.2 hvu) hv]

theorem sum_inv_sqrt_le (s : ℕ) : ∀ j : ℕ, j ≤ s →
    ∑ l ∈ range j, 1 / √((s : ℝ) - l) ≤ 2 * (√(s : ℝ) - √((s : ℝ) - j))
  | 0, _ => by simp
  | j + 1, hj => by
    rw [sum_range_succ]
    have ih := sum_inv_sqrt_le s j (by omega)
    have ha : (1 : ℝ) ≤ (s : ℝ) - j := by
      have : ((j + 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast hj
      push_cast at this; linarith
    have := inv_sqrt_le ha
    push_cast
    have e : (s : ℝ) - j - 1 = (s : ℝ) - (j + 1) := by ring
    rw [e] at this
    linarith

theorem sub_sqrt_le {s j : ℝ} (hs : 0 < s) (hj : 0 ≤ j) (hjs : j ≤ s) :
    √s * (√s - √(s - j)) ≤ j := by
  have h1 : √(s - j) ^ 2 = s - j := Real.sq_sqrt (by linarith)
  have h2 : √s ^ 2 = s := Real.sq_sqrt hs.le
  have h3 : √(s - j) ≤ √s := Real.sqrt_le_sqrt (by linarith)
  have h4 : 0 ≤ √(s - j) := Real.sqrt_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h3 h4]

/-- `j √((W + s)/s) ≤ j + √(j W)` for `0 ≤ j ≤ s`, `0 < s`, `0 ≤ W`. -/
theorem find_cost_le {s j W : ℝ} (hs : 0 < s) (hj : 0 ≤ j) (hjs : j ≤ s) (hW : 0 ≤ W) :
    j * √((W + s) / s) ≤ j + √(j * W) := by
  have e : (W + s) / s = W / s + 1 := by field_simp
  have h1 : √((W + s) / s) ≤ √(W / s) + 1 := by
    rw [e]
    have ha : 0 ≤ W / s := div_nonneg hW hs.le
    have hq : (√(W / s) + 1) ^ 2 = W / s + 2 * √(W / s) + 1 := by
      rw [add_sq, Real.sq_sqrt ha]; ring
    calc √(W / s + 1) ≤ √((√(W / s) + 1) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [hq]; linarith [Real.sqrt_nonneg (W / s)])
      _ = √(W / s) + 1 := Real.sqrt_sq (by positivity)
  have h2 : j * √(W / s) ≤ √(j * W) := by
    rw [show j * √(W / s) = √(j ^ 2 * (W / s)) by
      rw [Real.sqrt_mul (sq_nonneg j), Real.sqrt_sq hj]]
    apply Real.sqrt_le_sqrt
    have : j ^ 2 * (W / s) = (j / s) * (j * W) := by field_simp
    rw [this]
    have hq : j / s ≤ 1 := (div_le_one hs).2 hjs
    nlinarith [mul_nonneg hj hW]
  nlinarith [Real.sqrt_nonneg (W / s)]

/-- The merges keep a cut with fewer than `k` edges with probability more than `3/4`:
`2 c L / ((8 L + 8) k) < 1/4`, in the form `8 c L < (8 L + 8) k`. -/
theorem merge_prob_lt {c k L : ℕ} (hck : c < k) : 8 * c * L < (8 * L + 8) * k := by
  have : c * L ≤ k * L := Nat.mul_le_mul_right L hck.le
  nlinarith

end MinCutLambda
