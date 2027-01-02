import Mathlib

/-!
# A controller with a share `ε` of the steps raises the stationary probability `p` to order `p ^ (1 - ε)`

A finite network has symmetric non-negative edge weights `w`. The random walk moves from `x` to `y` with
probability `w x y / deg x`. In the `ε`-biased walk a controller chooses, with probability `ε` per step, the
next vertex among the neighbours by a (randomized) rule `K` that depends on the current vertex only.
-/

open Finset

namespace BiasedWalk

variable {V : Type*} [Fintype V]

/-- Symmetric non-negative edge weights, loops allowed. -/
structure Network (V : Type*) [Fintype V] where
  w : V → V → ℝ
  symm : ∀ x y, w x y = w y x
  nonneg : ∀ x y, 0 ≤ w x y

namespace Network

variable (N : Network V)

/-- Total weight at a vertex. -/
def deg (x : V) : ℝ := ∑ y, N.w x y

/-- Transition probability of the random walk. -/
noncomputable def step (x y : V) : ℝ := N.w x y / N.deg x

/-- Stationary probability of the random walk at `v`. -/
noncomputable def prob (v : V) : ℝ := N.deg v / ∑ x, N.deg x

/-- Every vertex can be reached from every vertex along edges of positive weight. -/
def Connected : Prop := ∀ x y, Relation.ReflTransGen (fun a b => 0 < N.w a b) x y

/-- A rule of the controller: a probability kernel supported on the edges. -/
structure IsControl (K : V → V → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ K x y
  sum_one : ∀ x, ∑ y, K x y = 1
  support : ∀ x y, N.w x y = 0 → K x y = 0

/-- Transition probabilities of the biased walk. -/
noncomputable def mix (ε : ℝ) (K : V → V → ℝ) (x y : V) : ℝ := (1 - ε) * N.step x y + ε * K x y

end Network

/-- `μ` is a stationary probability distribution of the kernel `Q`. -/
structure IsStat (Q : V → V → ℝ) (μ : V → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ μ x
  sum_one : ∑ x, μ x = 1
  inv : ∀ y, ∑ x, μ x * Q x y = μ y

/-! ### Two forms of the weighted inequality of the means -/

lemma rpow_le_of_rpow_eq {r q ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hqe : q ^ ε = 1 - ε) : r ^ ε ≤ 1 + ε / (1 - ε) * (q * r) := by
  have h := Real.geom_mean_le_arith_mean2_weighted h0.le (sub_nonneg.2 h1.le) (mul_nonneg hq hr)
    zero_le_one (by ring : ε + (1 - ε) = 1)
  rw [Real.one_rpow, mul_one, mul_one, Real.mul_rpow hq hr, hqe] at h
  have hs : 0 < 1 - ε := sub_pos.2 h1
  have e : 1 + ε / (1 - ε) * (q * r) = (ε * (q * r) + (1 - ε)) / (1 - ε) := by
    field_simp
    ring
  rw [e, le_div_iff₀ hs]
  linarith

lemma rpow_le_tangent {t A ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (ht : 0 ≤ t) (hA : 0 < A) :
    t ^ ε ≤ A ^ ε * (ε * (t / A) + (1 - ε)) := by
  have h := Real.geom_mean_le_arith_mean2_weighted h0.le (sub_nonneg.2 h1.le)
    (div_nonneg ht hA.le) zero_le_one (by ring : ε + (1 - ε) = 1)
  rw [Real.one_rpow, mul_one, mul_one] at h
  calc t ^ ε = (A * (t / A)) ^ ε := by rw [mul_div_cancel₀ _ hA.ne']
    _ = A ^ ε * (t / A) ^ ε := Real.mul_rpow hA.le (div_nonneg ht hA.le)
    _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hA.le _)

/-! ### Discounted visits to `v` -/

section Green

variable [DecidableEq V] (N : Network V) (v : V)

/-- Probability to be at `v` after `t` steps. -/
noncomputable def hit : ℕ → V → ℝ
  | 0, x => if x = v then 1 else 0
  | t + 1, x => ∑ y, N.step x y * hit t y

/-- Discounted expected number of visits to `v`. -/
noncomputable def green (q : ℝ) (x : V) : ℝ := ∑' t, q ^ t * hit N v t x

variable {N} {v}

lemma step_nonneg (x y : V) : 0 ≤ N.step x y :=
  div_nonneg (N.nonneg x y) (sum_nonneg fun z _ => N.nonneg x z)

lemma sum_step (hd : ∀ x, 0 < N.deg x) (x : V) : ∑ y, N.step x y = 1 := by
  simp only [Network.step, ← Finset.sum_div]
  exact div_self (hd x).ne'

lemma hit_nonneg (t : ℕ) (x : V) : 0 ≤ hit N v t x := by
  induction t generalizing x with
  | zero => simp only [hit]; split_ifs <;> norm_num
  | succ t ih => exact sum_nonneg fun y _ => mul_nonneg (step_nonneg x y) (ih y)

lemma hit_le_one (hd : ∀ x, 0 < N.deg x) (t : ℕ) (x : V) : hit N v t x ≤ 1 := by
  induction t generalizing x with
  | zero => simp only [hit]; split_ifs <;> norm_num
  | succ t ih =>
    calc hit N v (t + 1) x ≤ ∑ y, N.step x y * 1 :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (step_nonneg x y)
      _ = 1 := by simp only [mul_one, sum_step hd]

lemma sum_deg_hit (hd : ∀ x, 0 < N.deg x) (t : ℕ) : ∑ x, N.deg x * hit N v t x = N.deg v := by
  induction t with
  | zero => simp [hit]
  | succ t ih =>
    have h1 : ∀ x, N.deg x * hit N v (t + 1) x = ∑ y, N.w x y * hit N v t y := by
      intro x
      simp only [hit, mul_sum, Network.step]
      refine sum_congr rfl fun y _ => ?_
      have := (hd x).ne'
      field_simp
    simp only [h1]
    rw [sum_comm]
    rw [← ih]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_mul, Network.deg]
    congr 1
    exact sum_congr rfl fun x _ => N.symm x y

variable {q : ℝ}

lemma summable_green (hd : ∀ x, 0 < N.deg x) (h0 : 0 ≤ q) (h1 : q < 1) (x : V) :
    Summable fun t => q ^ t * hit N v t x :=
  Summable.of_nonneg_of_le (fun t => mul_nonneg (pow_nonneg h0 t) (hit_nonneg t x))
    (fun t => mul_le_of_le_one_right (pow_nonneg h0 t) (hit_le_one hd t x))
    (summable_geometric_of_lt_one h0 h1)

lemma green_nonneg (h0 : 0 ≤ q) (x : V) : 0 ≤ green N v q x :=
  tsum_nonneg fun t => mul_nonneg (pow_nonneg h0 t) (hit_nonneg t x)

lemma green_eq (hd : ∀ x, 0 < N.deg x) (h0 : 0 ≤ q) (h1 : q < 1) (x : V) :
    green N v q x = (if x = v then 1 else 0) + q * ∑ y, N.step x y * green N v q y := by
  have hs := summable_green (N := N) (v := v) hd h0 h1
  have e : q * ∑ y, N.step x y * green N v q y = ∑' t, q ^ (t + 1) * hit N v (t + 1) x := by
    simp only [green, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun y _ => (hs y).mul_left _), ← tsum_mul_left]
    refine tsum_congr fun t => ?_
    simp only [hit, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    ring
  rw [e, green, (hs x).tsum_eq_zero_add]
  simp [hit]

lemma sum_deg_green (hd : ∀ x, 0 < N.deg x) (h0 : 0 ≤ q) (h1 : q < 1) :
    ∑ x, N.deg x * green N v q x = N.deg v / (1 - q) := by
  have hs := summable_green (N := N) (v := v) hd h0 h1
  simp only [green, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun y _ => (hs y).mul_left _)]
  have h : ∀ t, ∑ x, N.deg x * (q ^ t * hit N v t x) = N.deg v * q ^ t := by
    intro t
    rw [← sum_deg_hit (v := v) hd t, sum_mul]
    exact sum_congr rfl fun x _ => by ring
  simp only [h]
  rw [tsum_mul_left, tsum_geometric_of_lt_one h0 h1, div_eq_mul_inv]

lemma one_le_green (hd : ∀ x, 0 < N.deg x) (h0 : 0 ≤ q) (h1 : q < 1) : 1 ≤ green N v q v := by
  rw [green_eq hd h0 h1, if_pos rfl]
  have : 0 ≤ q * ∑ y, N.step v y * green N v q y :=
    mul_nonneg h0 (sum_nonneg fun y _ => mul_nonneg (step_nonneg v y) (green_nonneg h0 y))
  linarith

lemma green_pos (hc : N.Connected) (hd : ∀ x, 0 < N.deg x) (h0 : 0 < q) (h1 : q < 1) (x : V) :
    0 < green N v q x := by
  refine Relation.ReflTransGen.head_induction_on (hc x v) ?_ ?_
  · exact lt_of_lt_of_le one_pos (one_le_green hd h0.le h1)
  · intro a c hac _ ih
    rw [green_eq hd h0.le h1]
    have h2 : 0 < N.step a c * green N v q c := mul_pos (div_pos hac (hd a)) ih
    have h3 : N.step a c * green N v q c ≤ ∑ y, N.step a y * green N v q y :=
      single_le_sum (f := fun y => N.step a y * green N v q y)
        (fun y _ => mul_nonneg (step_nonneg a y) (green_nonneg h0.le y)) (mem_univ c)
    have h4 : 0 < q * ∑ y, N.step a y * green N v q y := mul_pos h0 (lt_of_lt_of_le h2 h3)
    have h5 : (0 : ℝ) ≤ if a = v then 1 else 0 := by split_ifs <;> norm_num
    linarith

/-- A function that is `1` at `v`, has small total mass, and grows in the mean by at most `1 / q` per step. -/
lemma exists_potential (hc : N.Connected) (hd : ∀ x, 0 < N.deg x) (h0 : 0 < q) (h1 : q < 1) (v : V) :
    ∃ u : V → ℝ, (∀ x, 0 < u x) ∧ (∀ x, u x ≤ 1) ∧ u v = 1 ∧
      (∀ x, q * ∑ y, N.w x y * u y ≤ N.deg x * u x) ∧
      ∑ x, N.deg x * u x ≤ N.deg v / (1 - q) := by
  refine ⟨fun x => min (green N v q x) 1, fun x => lt_min (green_pos hc hd h0 h1 x) one_pos,
    fun x => min_le_right _ _, min_eq_right (one_le_green hd h0.le h1), fun x => ?_, ?_⟩
  · have e : ∀ f : V → ℝ, ∑ y, N.w x y * f y = N.deg x * ∑ y, N.step x y * f y := by
      intro f
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      have := (hd x).ne'
      simp only [Network.step]
      field_simp
    rw [e, mul_left_comm]
    refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) (hd x).le
    · have h2 : ∑ y, N.step x y * min (green N v q y) 1 ≤ ∑ y, N.step x y * green N v q y :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (step_nonneg x y)
      have h3 := mul_le_mul_of_nonneg_left h2 h0.le
      have h5 : (0 : ℝ) ≤ if x = v then 1 else 0 := by split_ifs <;> norm_num
      rw [green_eq hd h0.le h1 x]
      linarith
    · have h2 : ∑ y, N.step x y * min (green N v q y) 1 ≤ ∑ y, N.step x y * 1 :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (step_nonneg x y)
      simp only [mul_one, sum_step hd] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 h0.le
      linarith
  · rw [← sum_deg_green hd h0.le h1]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hd x).le

end Green

/-! ### Uniqueness of the stationary distribution of a connected network -/

lemma stat_eq (N : Network V) (hc : N.Connected) (hd : ∀ x, 0 < N.deg x) {μ : V → ℝ}
    (h : IsStat N.step μ) (v : V) : μ v = N.prob v := by
  set f : V → ℝ := fun x => μ x / N.deg x with hf
  have hμ : ∀ x, μ x = N.deg x * f x := fun x => by
    have := (hd x).ne'
    simp only [hf]
    field_simp
  have harm : ∀ y, ∑ x, N.w y x * f x = N.deg y * f y := by
    intro y
    rw [← hμ y, ← h.inv y]
    refine sum_congr rfl fun x _ => ?_
    rw [N.symm y x]
    simp only [hf, Network.step]
    ring
  haveI : Nonempty V := ⟨v⟩
  obtain ⟨a, ha⟩ := Finite.exists_max f
  have hconst : ∀ y, f y = f a := by
    intro y
    induction hc a y with
    | refl => rfl
    | tail _ hbd ih =>
      rename_i b d _
      have hz : ∑ x, N.w b x * (f a - f x) = 0 := by
        simp only [mul_sub, sum_sub_distrib]
        rw [harm b, ih, ← sum_mul]
        simp [Network.deg]
      have h1 := (sum_eq_zero_iff_of_nonneg
        (fun x _ => mul_nonneg (N.nonneg b x) (sub_nonneg.2 (ha x)))).1 hz d (mem_univ d)
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact absurd h2 hbd.ne'
      · linarith
  have hsum : f a * ∑ x, N.deg x = 1 := by
    rw [← h.sum_one, mul_sum]
    exact sum_congr rfl fun x _ => by rw [hμ x, hconst x, mul_comm]
  have hD : ∑ x, N.deg x ≠ 0 := fun h0 => by rw [h0, mul_zero] at hsum; exact zero_ne_one hsum
  rw [hμ v, hconst v, Network.prob, eq_div_iff hD, mul_assoc, hsum, mul_one]

lemma isStat_prob (N : Network V) (hd : ∀ x, 0 < N.deg x) [Nonempty V] : IsStat N.step N.prob := by
  have hD : 0 < ∑ x, N.deg x := sum_pos (fun x _ => hd x) univ_nonempty
  refine ⟨fun x => div_nonneg (hd x).le hD.le, ?_, fun y => ?_⟩
  · simp only [Network.prob, ← Finset.sum_div]
    exact div_self hD.ne'
  · have : ∀ x, N.prob x * N.step x y = N.w y x / ∑ x, N.deg x := by
      intro x
      have := (hd x).ne'
      rw [N.symm y x]
      simp only [Network.prob, Network.step]
      field_simp
    simp only [this, ← Finset.sum_div]
    rfl

end BiasedWalk
