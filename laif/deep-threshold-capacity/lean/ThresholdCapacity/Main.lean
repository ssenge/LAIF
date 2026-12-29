import Mathlib

/-!
# The capacity of threshold networks with a very wide hidden layer

A network with layer sizes `(n, m, p)` maps `{0,1}^n` to `{0,1}^p` through `m` hidden linear threshold gates and
`p` output gates, with arbitrary real weights and thresholds. Its capacity is the binary logarithm of the number of
functions that it computes. The formula `n * n * m + min n m * m * p` is compared with the capacity for `m = 2 ^ k`.

* `vcDim_traces_le`: the traces of closed half-spaces of `ℝ^d` on finitely many points have VC dimension at most `d + 1`.
* `ncard_gateFunctions_le`: hence `N` points have at most `∑ i ≤ d + 1, N.choose i` threshold functions.
* `ncard_netFunctions_le`: the resulting bound on the number of network functions.
* `capacity_le`: an explicit bound on the capacity for `m = 2 ^ k`, `k < n`.
* `capacity_gap`: for `n = 40 k`, `m = 2 ^ k`, `p = n ^ 2` and all `k ≥ 10`, the sizes satisfy
  `n > 18 log2 (3 m)`, `n > 18 log2 (3 p)`, `m > 18 log2 (3 p)`, and the capacity is at most `59 / 60` of the formula.
* `not_tendsto_one`: along this family the ratio of capacity and formula does not tend to `1`.
* `one_lt_ncard_netFunctions`, `capacity_pos`: the class of network functions has more than one element.
-/

noncomputable section

namespace ThresholdCapacity

open Finset

/-- The linear threshold gate with weights `w` and constant `b`: it is `true` iff `0 ≤ ∑ i, w i * x i + b`. -/
def gate {d : ℕ} (w : Fin d → ℝ) (b : ℝ) (x : Fin d → ℝ) : Bool := decide (0 ≤ ∑ i, w i * x i + b)

/-- A Boolean vector as a real vector with entries `0` and `1`. -/
def bits {d : ℕ} (x : Fin d → Bool) : Fin d → ℝ := fun i => if x i then 1 else 0

/-- A layer of `e` threshold gates with `d` Boolean inputs. -/
def layer {d e : ℕ} (W : Fin e → Fin d → ℝ) (b : Fin e → ℝ) (x : Fin d → Bool) : Fin e → Bool :=
  fun j => gate (W j) (b j) (bits x)

/-- The functions computed by networks with `n` inputs, one hidden layer of `m` threshold gates and `p` output
gates, for all real weights and thresholds. -/
def netFunctions (n m p : ℕ) : Set ((Fin n → Bool) → (Fin p → Bool)) :=
  {F | ∃ (W : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (V : Fin p → Fin m → ℝ) (c : Fin p → ℝ),
    F = fun x => layer V c (layer W b x)}

/-- The capacity: the binary logarithm of the number of network functions. -/
def capacity (n m p : ℕ) : ℝ := Real.logb 2 (netFunctions n m p).ncard

/-- The capacity formula for layer sizes `(n, m, p)`. -/
def formula (n m p : ℕ) : ℕ := n * n * m + min n m * m * p

/-! ### Threshold functions on finitely many points -/

section Points

variable {α : Type*} [Fintype α] {d : ℕ}

/-- The threshold functions on the points `f a`, as Boolean functions of the index `a`. -/
def gateFunctions (f : α → Fin d → ℝ) : Set (α → Bool) := {g | ∃ w b, g = fun a => gate w b (f a)}

open Classical in
/-- The traces of the closed half-spaces of `ℝ^d` on the points `f a`, as sets of indices. -/
def traces (f : α → Fin d → ℝ) : Finset (Finset α) :=
  univ.filter fun s => ∃ (w : Fin d → ℝ) (b : ℝ), ∀ a, a ∈ s ↔ 0 ≤ ∑ i, w i * f a i + b

lemma isLinearMap_dot (w : Fin d → ℝ) : IsLinearMap ℝ fun x : Fin d → ℝ => ∑ i, w i * x i where
  map_add x y := by simp [mul_add, sum_add_distrib]
  map_smul c x := by simp [mul_sum, mul_left_comm]

open Classical in
/-- Closed half-spaces of `ℝ^d` shatter at most `d + 1` points. -/
theorem vcDim_traces_le (f : α → Fin d → ℝ) : (traces f).vcDim ≤ d + 1 := by
  refine Finset.sup_le fun s hs => ?_
  rw [mem_shatterer] at hs
  by_contra hcard
  have hind : ¬ AffineIndependent ℝ (fun a : s => f a) := fun h => by
    have h1 := h.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range fun a : s => f a))
    rw [Module.finrank_fin_fun] at h2
    rw [Fintype.card_coe] at h1
    omega
  obtain ⟨I, x, hx, hx'⟩ := Convex.radon_partition hind
  obtain ⟨u, hu, hsu⟩ := hs (t := s.filter fun a => ∃ h : a ∈ s, (⟨a, h⟩ : s) ∈ I) (filter_subset _ _)
  obtain ⟨w, b, hw⟩ := (mem_filter.1 hu).2
  have key : ∀ a : s, (a : α) ∈ u ↔ a ∈ I := fun a => by
    have := congrArg (fun t => (a : α) ∈ t) hsu
    simpa using this
  have h1 : x ∈ {y : Fin d → ℝ | -b ≤ ∑ i, w i * y i} := by
    refine convexHull_min ?_ (convex_halfSpace_ge (isLinearMap_dot w) (-b)) hx
    rintro _ ⟨a, ha, rfl⟩
    have := (hw a).1 ((key a).2 ha)
    show -b ≤ ∑ i, w i * f a i
    linarith
  have h2 : x ∈ {y : Fin d → ℝ | ∑ i, w i * y i < -b} := by
    refine convexHull_min ?_ (convex_halfSpace_lt (isLinearMap_dot w) (-b)) hx'
    rintro _ ⟨a, ha, rfl⟩
    have := mt (hw a).2 (mt (key a).1 ha)
    show ∑ i, w i * f a i < -b
    linarith
  exact absurd (show -b ≤ ∑ i, w i * x i from h1) (not_le.2 (show ∑ i, w i * x i < -b from h2))

/-- Points indexed by `α` in `ℝ^d` have at most `∑ i ≤ d + 1, (card α).choose i` threshold functions. -/
theorem ncard_gateFunctions_le (f : α → Fin d → ℝ) :
    (gateFunctions f).ncard ≤ ∑ i ∈ range (d + 2), (Fintype.card α).choose i := by
  classical
  have h1 : (gateFunctions f).ncard ≤ #(traces f) := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (fun g => univ.filter fun a => g a = true) ?_ ?_ (Set.toFinite _)
    · rintro _ ⟨w, b, rfl⟩
      simp only [traces, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_filter]
      exact ⟨w, b, fun a => by simp [gate]⟩
    · intro g _ g' _ h
      funext a
      have := congrArg (fun t => a ∈ t) h
      simp only [mem_filter, mem_univ, true_and, eq_iff_iff] at this
      exact Bool.eq_iff_iff.2 this
  refine h1.trans <| (card_le_card_shatterer _).trans <| card_shatterer_le_sum_vcDim.trans ?_
  rw [Nat.range_succ_eq_Iic]
  exact sum_le_sum_of_subset (Iic_subset_Iic.2 (vcDim_traces_le f))

/-- A finite set `S` in `ℝ^d` has at most `∑ i ≤ d + 1, (card S).choose i` threshold functions. -/
theorem ncard_gateFunctions_finset_le (S : Finset (Fin d → ℝ)) :
    (gateFunctions fun a : S => (a : Fin d → ℝ)).ncard ≤ ∑ i ∈ range (d + 2), (#S).choose i := by
  simpa using ncard_gateFunctions_le fun a : S => (a : Fin d → ℝ)

/-- The functions computed by `e` threshold gates on the points `f a`. -/
def layerFunctions (f : α → Fin d → ℝ) (e : ℕ) : Set (α → Fin e → Bool) :=
  {F | ∀ j, (fun a => F a j) ∈ gateFunctions f}

lemma ncard_layerFunctions_le (f : α → Fin d → ℝ) (e : ℕ) :
    (layerFunctions f e).ncard ≤ (∑ i ∈ range (d + 2), (Fintype.card α).choose i) ^ e := by
  refine le_trans ?_ (Nat.pow_le_pow_left (ncard_gateFunctions_le f) e)
  have h : Nat.card (Fin e → gateFunctions f) = (gateFunctions f).ncard ^ e := by
    rw [Nat.card_fun, Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [← h, ← Nat.card_coe_set_eq]
  refine Nat.card_le_card_of_injective
    (fun F : layerFunctions f e => fun j => (⟨fun a => F.1 a j, F.2 j⟩ : gateFunctions f)) ?_
  intro F G hFG
  refine Subtype.ext (funext fun a => funext fun j => ?_)
  exact congrFun (congrArg Subtype.val (congrFun hFG j)) a

end Points

/-! ### The number of network functions -/

/-- The number of functions computed by networks with layer sizes `(n, m, p)`. -/
theorem ncard_netFunctions_le (n m p : ℕ) :
    (netFunctions n m p).ncard ≤
      (∑ i ∈ range (n + 2), (2 ^ n).choose i) ^ m * (∑ i ∈ range (m + 2), (2 ^ n).choose i) ^ p := by
  classical
  have hc : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  let H : Finset ((Fin n → Bool) → Fin m → Bool) := (Set.toFinite (layerFunctions bits m)).toFinset
  let G : ((Fin n → Bool) → Fin m → Bool) → Finset ((Fin n → Bool) → Fin p → Bool) :=
    fun h => (Set.toFinite (layerFunctions (fun x => bits (h x)) p)).toFinset
  have hsub : netFunctions n m p ⊆ (H.biUnion G : Finset _) := by
    rintro _ ⟨W, b, V, c, rfl⟩
    simp only [coe_biUnion, Set.mem_iUnion, mem_coe]
    refine ⟨layer W b, ?_, ?_⟩
    · exact (Set.Finite.mem_toFinset _).2 fun j => ⟨W j, b j, rfl⟩
    · exact (Set.Finite.mem_toFinset _).2 fun j => ⟨V j, c j, rfl⟩
  have hH : #H ≤ (∑ i ∈ range (n + 2), (2 ^ n).choose i) ^ m := by
    rw [← Set.ncard_eq_toFinset_card, ← hc]
    exact ncard_layerFunctions_le _ _
  have hG : ∀ h ∈ H, #(G h) ≤ (∑ i ∈ range (m + 2), (2 ^ n).choose i) ^ p := fun h _ => by
    rw [← Set.ncard_eq_toFinset_card, ← hc]
    exact ncard_layerFunctions_le _ _
  calc (netFunctions n m p).ncard ≤ ((H.biUnion G : Finset _) : Set _).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = #(H.biUnion G) := Set.ncard_coe_finset _
    _ ≤ #H * _ := card_biUnion_le_card_mul _ _ _ hG
    _ ≤ _ := Nat.mul_le_mul_right _ hH

/-- For at least one output the class of network functions has more than one element: it contains the two
constant functions with values `true` and `false`. -/
theorem one_lt_ncard_netFunctions (n m : ℕ) {p : ℕ} (hp : 0 < p) : 1 < (netFunctions n m p).ncard := by
  rw [Set.one_lt_ncard (Set.toFinite _)]
  refine ⟨fun _ _ => true, ⟨0, 0, 0, fun _ => 1, ?_⟩, fun _ _ => false, ⟨0, 0, 0, fun _ => -1, ?_⟩, ?_⟩
  · funext x j; simp [layer, gate]
  · funext x j; simp [layer, gate]
  · intro h
    simpa using congrFun (congrFun h fun _ => false) ⟨0, hp⟩

/-- The capacity is positive if there is at least one output. -/
theorem capacity_pos (n m : ℕ) {p : ℕ} (hp : 0 < p) : 0 < capacity n m p :=
  Real.logb_pos (by norm_num) (by exact_mod_cast one_lt_ncard_netFunctions n m hp)

/-! ### Partial binomial sums -/

lemma sum_choose_le_pow (N d : ℕ) : ∑ i ∈ range (d + 1), N.choose i ≤ (N + 1) ^ d := by
  rw [add_pow]
  refine sum_le_sum fun i hi => ?_
  have h : 0 < d.choose i := Nat.choose_pos (by simpa [Nat.lt_succ_iff] using hi)
  simpa using (Nat.choose_le_pow N i).trans (Nat.le_mul_of_pos_right _ h)

/-- Partial binomial sums up to `m + 1` for `N = m * Q` points. -/
lemma sum_choose_le_mul (m Q : ℕ) (hm : 1 ≤ m) (hQ : 2 ≤ Q) :
    ∑ i ∈ range (m + 2), (m * Q).choose i ≤ Q ^ (m + 1) * 4 ^ m := by
  have hQ0 : (0 : ℝ) < Q := by positivity
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast (by omega : 1 ≤ Q)
  have hle : m + 2 ≤ m * Q + 1 := by nlinarith
  have h1 : ((1 : ℝ) / Q + 1) ^ (m * Q) ≤ 4 ^ m := by
    rw [mul_comm m Q, pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    calc ((1 : ℝ) / Q + 1) ^ Q ≤ (Real.exp (1 / Q)) ^ Q :=
          pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) Q
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp
      _ ≤ 4 := by linarith [Real.exp_one_lt_three]
  have h2 : (∑ i ∈ range (m + 2), ((m * Q).choose i : ℝ)) ≤ (Q : ℝ) ^ (m + 1) * 4 ^ m := by
    calc (∑ i ∈ range (m + 2), ((m * Q).choose i : ℝ))
        ≤ ∑ i ∈ range (m + 2), (Q : ℝ) ^ (m + 1) * ((1 / Q : ℝ) ^ i * (m * Q).choose i) := by
          refine sum_le_sum fun i hi => ?_
          have hi' : i ≤ m + 1 := by have := mem_range.1 hi; omega
          have : (1 : ℝ) ≤ (Q : ℝ) ^ (m + 1) * (1 / Q : ℝ) ^ i := by
            rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
            exact pow_le_pow_right₀ hQ1 hi'
          rw [← mul_assoc]
          exact le_mul_of_one_le_left (Nat.cast_nonneg _) this
      _ = (Q : ℝ) ^ (m + 1) * ∑ i ∈ range (m + 2), (1 / Q : ℝ) ^ i * (m * Q).choose i := by rw [mul_sum]
      _ ≤ (Q : ℝ) ^ (m + 1) * ∑ i ∈ range (m * Q + 1), (1 / Q : ℝ) ^ i * (m * Q).choose i := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hle) fun _ _ _ => by positivity
      _ = (Q : ℝ) ^ (m + 1) * ((1 : ℝ) / Q + 1) ^ (m * Q) := by rw [add_pow]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  exact_mod_cast h2

/-! ### The capacity for `m = 2 ^ k` -/

/-- The capacity for a hidden layer of `2 ^ k` gates, `k < n`. -/
theorem capacity_le {n k : ℕ} (p : ℕ) (hk : k < n) :
    capacity n (2 ^ k) p ≤
      (2 : ℝ) ^ k * (n + 1) ^ 2 + p * (((n : ℝ) - k) * (2 ^ k + 1) + 2 * 2 ^ k) := by
  have hA : ∑ i ∈ range (n + 2), (2 ^ n).choose i ≤ 2 ^ ((n + 1) * (n + 1)) := by
    refine (sum_choose_le_pow _ _).trans ?_
    rw [pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    have := Nat.one_le_two_pow (n := n)
    rw [pow_succ]; omega
  have hB : ∑ i ∈ range (2 ^ k + 2), (2 ^ n).choose i ≤ 2 ^ ((n - k) * (2 ^ k + 1) + 2 * 2 ^ k) := by
    have h := sum_choose_le_mul (2 ^ k) (2 ^ (n - k)) Nat.one_le_two_pow
      (Nat.le_self_pow (by omega) 2)
    rw [← pow_add, Nat.add_sub_cancel' hk.le] at h
    refine h.trans (le_of_eq ?_)
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, pow_add 2 ((n - k) * _), pow_mul 2 (n - k), pow_mul 2 2]
  have hN : (netFunctions n (2 ^ k) p).ncard ≤
      2 ^ ((n + 1) * (n + 1) * 2 ^ k + ((n - k) * (2 ^ k + 1) + 2 * 2 ^ k) * p) := by
    refine (ncard_netFunctions_le _ _ _).trans ?_
    rw [pow_add, pow_mul _ _ (2 ^ k), pow_mul _ _ p]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hA _) (Nat.pow_le_pow_left hB _)
  have hpos : 0 < (netFunctions n (2 ^ k) p).ncard :=
    (Set.ncard_pos (Set.toFinite _)).2 ⟨_, 0, 0, 0, 0, rfl⟩
  have hlog : capacity n (2 ^ k) p ≤
      (((n + 1) * (n + 1) * 2 ^ k + ((n - k) * (2 ^ k + 1) + 2 * 2 ^ k) * p : ℕ) : ℝ) := by
    rw [capacity, Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast hpos), Real.rpow_natCast]
    exact_mod_cast hN
  refine hlog.trans (le_of_eq ?_)
  push_cast [Nat.cast_sub hk.le]
  ring

lemma hundred_mul_le {k : ℕ} (hk : 10 ≤ k) : 100 * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

/-- The size conditions `n > 18 log2 (3 m)`, `n > 18 log2 (3 p)`, `m > 18 log2 (3 p)` hold for
`n = 40 k`, `m = 2 ^ k`, `p = n ^ 2` and all `k ≥ 10`. -/
theorem sizes_ok {k : ℕ} (hk : 10 ≤ k) :
    18 * Real.logb 2 (3 * (2 ^ k : ℕ)) < (40 * k : ℕ) ∧
    18 * Real.logb 2 (3 * ((40 * k) ^ 2 : ℕ)) < (40 * k : ℕ) ∧
    18 * Real.logb 2 (3 * ((40 * k) ^ 2 : ℕ)) < (2 ^ k : ℕ) := by
  have hK : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have hM : (100 : ℝ) * k ≤ 2 ^ k := by exact_mod_cast hundred_mul_le hk
  have h1 : Real.logb 2 (3 * (2 ^ k : ℕ)) ≤ (k + 2 : ℕ) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast, pow_add]
    push_cast
    linarith
  have h2 : Real.logb 2 (3 * ((40 * k) ^ 2 : ℕ)) ≤ (2 * k + 2 : ℕ) := by
    have hk0 : 0 < k := by omega
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast, pow_add, mul_comm 2 k, pow_mul]
    push_cast
    nlinarith
  push_cast at h1 h2 ⊢
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- **The formula is not exact to leading order.** For `n = 40 k`, `m = 2 ^ k`, `p = n ^ 2` and all `k ≥ 10`, the
sizes satisfy `n > 18 log2 (3 m)`, `n > 18 log2 (3 p)`, `m > 18 log2 (3 p)`, and the capacity is at most
`(1 - 1 / 60)` times the formula. -/
theorem capacity_gap {k : ℕ} (hk : 10 ≤ k) :
    (18 * Real.logb 2 (3 * (2 ^ k : ℕ)) < (40 * k : ℕ) ∧
      18 * Real.logb 2 (3 * ((40 * k) ^ 2 : ℕ)) < (40 * k : ℕ) ∧
      18 * Real.logb 2 (3 * ((40 * k) ^ 2 : ℕ)) < (2 ^ k : ℕ)) ∧
    capacity (40 * k) (2 ^ k) ((40 * k) ^ 2) ≤
      (1 - 1 / 60) * (formula (40 * k) (2 ^ k) ((40 * k) ^ 2) : ℝ) := by
  refine ⟨sizes_ok hk, (capacity_le _ (by omega)).trans ?_⟩
  have hM' := hundred_mul_le hk
  have hK : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have hM : (100 : ℝ) * k ≤ 2 ^ k := by exact_mod_cast hM'
  rw [formula, min_eq_left (by omega)]
  push_cast
  generalize (2 : ℝ) ^ k = M at hM ⊢
  generalize (k : ℝ) = K at hK hM ⊢
  have hM0 : 0 ≤ M := by linarith
  have e1 : 0 ≤ (K - 10) * (K ^ 2 * M) := mul_nonneg (by linarith) (by positivity)
  have e2 : 0 ≤ (M - 100 * K) * K ^ 2 := mul_nonneg (by linarith) (by positivity)
  have e3 : 0 ≤ (K - 10) * (K * M) := mul_nonneg (by linarith) (by positivity)
  have e4 : 0 ≤ (K - 10) * M := mul_nonneg (by linarith) hM0
  nlinarith

/-- Along the family of `capacity_gap` the ratio of capacity and formula does not tend to `1`. -/
theorem not_tendsto_one :
    ¬ Filter.Tendsto (fun k : ℕ => capacity (40 * k) (2 ^ k) ((40 * k) ^ 2) /
      (formula (40 * k) (2 ^ k) ((40 * k) ^ 2) : ℝ)) Filter.atTop (nhds 1) := by
  intro h
  have : (1 : ℝ) ≤ 1 - 1 / 60 := by
    refine le_of_tendsto h (Filter.eventually_atTop.2 ⟨10, fun k hk => ?_⟩)
    have hpos : 0 < formula (40 * k) (2 ^ k) ((40 * k) ^ 2) := by
      have : 0 < k := by omega
      unfold formula
      positivity
    rw [div_le_iff₀ (by exact_mod_cast hpos)]
    exact (capacity_gap hk).2
  norm_num at this

end ThresholdCapacity
