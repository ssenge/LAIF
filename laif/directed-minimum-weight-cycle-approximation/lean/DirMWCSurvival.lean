import Mathlib

/-!
# Survival of a directed cycle in the carving steps of a decomposition

A carving step picks centres in a fixed order, each with a radius drawn from the geometric
distribution with ratio `r = 1 - p` truncated at `t`, and returns a union `A` of balls. An edge is
cut when it enters `A`.

* `closed_not_cut`: a closed walk none of whose arcs enters `A` lies inside `A` or outside `A`.
* `tail_ratio_ge`: if the first ball that meets the cycle has its centre at distance `a ≤ t`, then,
  conditioned on this, the radius is at least `a + l` with probability at least
  `r ^ l - r ^ (t + 1 - a)`. The probability is the ratio of the two upper tails; the normalizing
  constant of the truncated distribution cancels, so `tail` omits it.
* `survival_lower`: if each of `m` steps keeps the cycle with probability at least
  `(1 - p) ^ l - ε`, the product is at least `exp (-2 p l m) - m ε`, for `p ≤ 1/2`.
-/

namespace DirMWCSurvival

open Finset

variable {V : Type*}

/-- A closed walk whose arcs never enter `A` (no arc `(x, y)` with `x ∉ A`, `y ∈ A`) has its
first vertex in `A` as soon as any of its vertices is in `A`. -/
theorem head_mem (A : Set V) :
    ∀ (x : V) (l : List V), List.IsChain (fun a b => b ∈ A → a ∈ A) (x :: l) →
      ∀ u ∈ x :: l, u ∈ A → x ∈ A
  | x, [], _, u, hu, hA => by
      simp only [List.mem_singleton] at hu
      exact hu ▸ hA
  | x, y :: t, h, u, hu, hA => by
      rw [List.isChain_cons_cons] at h
      rcases List.mem_cons.1 hu with rfl | hu
      · exact hA
      · exact h.1 (head_mem A y t h.2 u hu hA)

/-- If the last vertex of such a walk is in `A`, every vertex is. -/
theorem all_mem_of_last (A : Set V) :
    ∀ (x : V) (l : List V), List.IsChain (fun a b => b ∈ A → a ∈ A) (x :: l) →
      (x :: l).getLast (List.cons_ne_nil x l) ∈ A → ∀ u ∈ x :: l, u ∈ A
  | x, [], _, hz, u, hu => by
      simp only [List.mem_singleton] at hu
      simpa [hu] using hz
  | x, y :: t, h, hz, u, hu => by
      rw [List.isChain_cons_cons] at h
      have hz' : (y :: t).getLast (List.cons_ne_nil y t) ∈ A := by
        simpa [List.getLast_cons] using hz
      have ih := all_mem_of_last A y t h.2 hz'
      rcases List.mem_cons.1 hu with rfl | hu
      · exact h.1 (ih y List.mem_cons_self)
      · exact ih u hu

/-- A closed walk with no arc entering `A` lies entirely inside `A` or entirely outside `A`. -/
theorem closed_not_cut (A : Set V) (l : List V)
    (hc : List.IsChain (fun a b => b ∈ A → a ∈ A) l) (hcl : l.head? = l.getLast?) :
    (∀ u ∈ l, u ∈ A) ∨ (∀ u ∈ l, u ∉ A) := by
  rcases l with _ | ⟨x, t⟩
  · left; intro u hu; simp at hu
  · by_cases hx : x ∈ A
    · left
      have hlast : (x :: t).getLast (List.cons_ne_nil x t) = x := by
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil x t)] at hcl
        simp only [List.head?_cons, Option.some.injEq] at hcl
        exact hcl.symm
      have hz : (x :: t).getLast (List.cons_ne_nil x t) ∈ A := by rw [hlast]; exact hx
      exact all_mem_of_last A x t hc hz
    · right
      intro u hu huA
      exact hx (head_mem A x t hc u hu huA)

/-- Upper tail, without normalization, of the geometric distribution with ratio `r` truncated
at `t`: the sum of `r ^ k (1 - r)` over `x ≤ k ≤ t`. -/
noncomputable def tail (r : ℝ) (t x : ℕ) : ℝ := ∑ k ∈ Ico x (t + 1), r ^ k * (1 - r)

theorem tail_eq (r : ℝ) (t x : ℕ) (hx : x ≤ t + 1) : tail r t x = r ^ x - r ^ (t + 1) := by
  unfold tail
  have ht : t + 1 = x + (t + 1 - x) := by omega
  rw [ht]
  generalize t + 1 - x = n
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have h : ∀ i, r ^ (x + i) * (1 - r) = r ^ (x + i) - r ^ (x + (i + 1)) := fun i => by ring
  simp_rw [h]
  rw [Finset.sum_range_sub']
  simp

theorem tail_nonneg {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (t x : ℕ) : 0 ≤ tail r t x :=
  Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg h0 k) (sub_nonneg.2 h1)

/-- The conditional probability that the radius reaches `a + l`, given that it reaches `a ≤ t`,
is at least `r ^ l - r ^ (t + 1 - a)`. -/
theorem tail_ratio_ge {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {t a l : ℕ} (ha : a ≤ t) :
    r ^ l - r ^ (t + 1 - a) ≤ tail r t (a + l) / tail r t a := by
  have hA : tail r t a = r ^ a - r ^ (t + 1) := tail_eq r t a (by omega)
  have hlt : r ^ (t + 1) < r ^ a := pow_lt_pow_right_of_lt_one₀ h0 h1 (by omega)
  have hpos : 0 < tail r t a := by rw [hA]; linarith
  have hra : 0 < r ^ a := pow_pos h0 a
  have hBnn : 0 ≤ tail r t (a + l) := tail_nonneg h0.le h1.le t (a + l)
  by_cases hal : a + l ≤ t + 1
  · have hB : tail r t (a + l) = r ^ (a + l) - r ^ (t + 1) := tail_eq r t _ hal
    have h2 : tail r t (a + l) / r ^ a ≤ tail r t (a + l) / tail r t a :=
      div_le_div_of_nonneg_left hBnn hpos (by rw [hA]; linarith [pow_pos h0 (t + 1)])
    have h4 : r ^ (t + 1) / r ^ a = r ^ (t + 1 - a) := by
      rw [div_eq_iff hra.ne', ← pow_add]
      congr 1
      omega
    have h3 : tail r t (a + l) / r ^ a = r ^ l - r ^ (t + 1 - a) := by
      rw [hB, sub_div, pow_add, mul_div_cancel_left₀ _ hra.ne', h4]
    linarith
  · have h5 : r ^ l ≤ r ^ (t + 1 - a) := pow_le_pow_of_le_one h0.le h1.le (by omega)
    have h6 : 0 ≤ tail r t (a + l) / tail r t a := div_nonneg hBnn hpos.le
    linarith

theorem pow_sub_pow_le {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ 1) :
    ∀ m : ℕ, a ^ m - b ^ m ≤ m * (a - b)
  | 0 => by simp
  | m + 1 => by
      have ih := pow_sub_pow_le hb hba ha m
      have h1 : b ^ m ≤ a ^ m := pow_le_pow_left₀ hb hba m
      have h2 : b ^ m ≤ 1 := pow_le_one₀ hb (hba.trans ha)
      have h3 : 0 ≤ a - b := sub_nonneg.2 hba
      have e : a ^ (m + 1) - b ^ (m + 1) = a * (a ^ m - b ^ m) + b ^ m * (a - b) := by ring
      rw [e]
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 h2) h3]

theorem exp_neg_two_mul_le {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) :
    Real.exp (-(2 * p)) ≤ 1 - p := by
  have h1 := Real.add_one_le_exp (2 * p)
  have h2 : Real.exp (-(2 * p)) * Real.exp (2 * p) = 1 := by rw [← Real.exp_add]; simp
  have h3 : 0 < Real.exp (-(2 * p)) := Real.exp_pos _
  have h4 : Real.exp (-(2 * p)) * (2 * p + 1) ≤ 1 := by
    calc Real.exp (-(2 * p)) * (2 * p + 1) ≤ Real.exp (-(2 * p)) * Real.exp (2 * p) :=
          mul_le_mul_of_nonneg_left h1 h3.le
      _ = 1 := h2
  nlinarith [mul_nonneg h3.le (mul_nonneg hp0 (by linarith : (0 : ℝ) ≤ 1 - 2 * p))]

/-- If each of `m` carving steps keeps the cycle with probability at least `(1 - p) ^ l - ε`,
all of them together keep it with probability at least `exp (-2 p l m) - m ε`. -/
theorem survival_lower {p ε : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (hε : 0 ≤ ε) (l m : ℕ)
    (hεs : ε ≤ (1 - p) ^ l) :
    Real.exp (-(2 * p * l * m)) - m * ε ≤ ((1 - p) ^ l - ε) ^ m := by
  have hs1 : (1 - p) ^ l ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hb := pow_sub_pow_le (a := (1 - p) ^ l) (b := (1 - p) ^ l - ε) (by linarith)
    (by linarith) hs1 m
  have he : Real.exp (-(2 * p * l * m)) ≤ ((1 - p) ^ l) ^ m := by
    have e : Real.exp (-(2 * p)) ^ (l * m) = Real.exp (-(2 * p * l * m)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [← e, ← pow_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_two_mul_le hp0 hp) _
  have hsub : (1 - p) ^ l - ((1 - p) ^ l - ε) = ε := by ring
  rw [hsub] at hb
  linarith

/-- Content: the bound of `tail_ratio_ge` is positive for `r = 1/2`, `t = 3`, `a = l = 1`, the bound
of `survival_lower` is positive for `p = 1/4`, `l = 1`, `m = 2`, `ε = 0`, and the closed walk
`0, 1, 0` with `A = {0}` lies neither inside nor outside `A` (its arc `(1, 0)` enters `A`). -/
theorem survival_nonvacuous :
    0 < (1 / 2 : ℝ) ^ 1 - (1 / 2 : ℝ) ^ (3 + 1 - 1) ∧
    0 < Real.exp (-(2 * (1 / 4 : ℝ) * (1 : ℕ) * (2 : ℕ))) - ((2 : ℕ) : ℝ) * 0 ∧
    ¬ ((∀ u ∈ [0, 1, 0], u ∈ ({0} : Set ℕ)) ∨ (∀ u ∈ [0, 1, 0], u ∉ ({0} : Set ℕ))) := by
  refine ⟨by norm_num, by simpa using Real.exp_pos _, ?_⟩
  simp
