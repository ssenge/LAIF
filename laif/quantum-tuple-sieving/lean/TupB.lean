import Mathlib
import TupA

/-! # Quantum 4-tuple sieving at the minimal memory: memory 0.172369 and time 0.304495

Statements:
* `memExp4_enclosure`    : 0.172368 < memExp4 (1/4) (1/sqrt 6) (sqrt (3/8)) < 0.172370   (README Theorem 1.1, memory).
* `memExp4_eq_sin`       : memExp4 equals -(sum log2 sin t_i)/3 for angles t_i = arccos (cos t_i).
* `chain_count`          : 4 m + sum p(t_i) = m for this m (the expected number of chains is 2^{md}).
* `ell4_enclosure`, `sols4_enclosure`, `T0_enclosure`, `T1_enclosure`, `c2_enclosure` : the quantities l, S, T0, T1, c2
   of README Section 2 at cos a = (0.232941, 0.421080, 0.421080).
* `valid4_main`          : the configuration lies in the regime of the cost formula (at most one completion per prefix).
* `time4_enclosure`      : 0.3044949 <= time4 <= 0.3044954, in particular `time4_upper` : time4 <= 0.3045 and `time4_lt_previous` : time4 < 0.3178.
* `theorem1_part1`       : assuming `NestedSearchCost4 Runs` (the cost formula of the nested search, [1, Sec. 2.3.3, 3.3, 4]),
   4-tuple sieving with memory exponent memExp4 runs in time exponent 0.3045.
* Non-vacuity: `time4_bad_gt` (a worse configuration violates the bound), `NestedSearchCost4_content` (the hypothesis
   is satisfiable and not trivial), `theorem1_part1_needs_hypothesis`, `time3_reproduces` (the same formula gives 0.284551 for k = 3).

-/

namespace TupB

open Real


noncomputable section



noncomputable def expSum (r : ℝ) : ℝ := ∑ i ∈ Finset.range 12, r ^ i / (i.factorial : ℝ)
noncomputable def expErr (r : ℝ) : ℝ := r ^ 12 * (13 / ((Nat.factorial 12 : ℝ) * 12))

lemma exp_bounds (r : ℝ) (hr : |r| ≤ 1) :
    expSum r - expErr r ≤ Real.exp r ∧ Real.exp r ≤ expSum r + expErr r := by
  have h := Real.exp_bound hr (n := 12) (by norm_num)
  have h2 : |r| ^ 12 = r ^ 12 := (Even.pow_abs (by decide) r)
  rw [h2] at h
  have h3 := abs_le.mp h
  unfold expSum expErr
  simp only [Nat.succ_eq_add_one] at h3
  constructor <;> push_cast at h3 ⊢ <;> linarith [h3.1, h3.2]

noncomputable def Llo : ℝ := 0.6931471803
noncomputable def Lhi : ℝ := 0.6931471808

lemma log2_bounds : Llo < Real.log 2 ∧ Real.log 2 < Lhi :=
  ⟨Real.log_two_gt_d9, Real.log_two_lt_d9⟩

lemma logb2_enc {x xl xu : ℝ} (q1 q2 r1 r2 : ℝ) (hxl : xl ≤ x) (hxu : x ≤ xu)
    (hr1 : |r1| ≤ 1) (hr2 : |r2| ≤ 1)
    (h1 : expSum r1 + expErr r1 ≤ xl) (h2 : xu ≤ expSum r2 - expErr r2)
    (hq1 : max (q1 * Llo) (q1 * Lhi) ≤ r1) (hq2 : r2 ≤ min (q2 * Llo) (q2 * Lhi)) :
    q1 ≤ Real.logb 2 x ∧ Real.logb 2 x ≤ q2 := by
  have hl := log2_bounds
  have hpos : 0 < xl := by
    have := (exp_bounds r1 hr1).2
    have := Real.exp_pos r1
    linarith [(exp_bounds r1 hr1).1, (exp_bounds r1 hr1).2]
  have hx : 0 < x := lt_of_lt_of_le hpos hxl
  have e1 : Real.exp r1 ≤ x := by linarith [(exp_bounds r1 hr1).2]
  have e2 : x ≤ Real.exp r2 := by linarith [(exp_bounds r2 hr2).1]
  have l1 : r1 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx]; exact e1
  have l2 : Real.log x ≤ r2 := by rw [Real.log_le_iff_le_exp hx]; exact e2
  have l2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold Real.logb
  constructor
  · rw [le_div_iff₀ l2pos]
    have : q1 * Real.log 2 ≤ max (q1 * Llo) (q1 * Lhi) := by
      rcases le_total 0 q1 with h | h
      · exact le_trans (mul_le_mul_of_nonneg_left hl.2.le h) (le_max_right _ _)
      · exact le_trans (mul_le_mul_of_nonpos_left hl.1.le h) (le_max_left _ _)
    linarith
  · rw [div_le_iff₀ l2pos]
    have : min (q2 * Llo) (q2 * Lhi) ≤ q2 * Real.log 2 := by
      rcases le_total 0 q2 with h | h
      · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hl.1.le h)
      · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hl.2.le h)
    linarith


/-! ## Cap and wedge exponents -/

/-- Cap exponent `p(a) = log2 sin a`, written with `c = cos a`: `p(a) = (1/2) log2 (1 - c^2)`
(volume exponent of a spherical cap of angle `a`, [1, Lemma 2.7]). -/
def capExp (c : ℝ) : ℝ := (1 / 2) * Real.logb 2 (1 - c ^ 2)

/-- The relative squared radius `g^2` in the wedge exponent: caps of cosines `ca`, `cb` whose centres
have cosine `ct` (angle between the centres). -/
def wedgeArg (ca cb ct : ℝ) : ℝ := (ca ^ 2 + cb ^ 2 - 2 * ca * cb * ct) / (1 - ct ^ 2)

/-- Wedge exponent `W(a, b | t)` with `ca = cos a`, `cb = cos b`, `ct = cos t` ([1, Lemma 2.8]):
`(1/2) log2 (1 - (ca^2 + cb^2 - 2 ca cb ct) / (1 - ct^2))`. -/
def wedgeExp (ca cb ct : ℝ) : ℝ := (1 / 2) * Real.logb 2 (1 - wedgeArg ca cb ct)

lemma capExp_eq_logb_sin {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    capExp c = Real.logb 2 (Real.sin (Real.arccos c)) := by
  rw [Real.sin_arccos]
  unfold capExp Real.logb
  have : 0 ≤ 1 - c ^ 2 := by nlinarith
  rw [Real.log_sqrt this]; ring

/-- Memory exponent of the chain with cosines `t1, t2, t3`: `m = -(sum_i p(t_i)) / (k - 1)`, `k = 4`. -/
def memExp4 (t1 t2 t3 : ℝ) : ℝ := -(capExp t1 + capExp t2 + capExp t3) / 3

lemma memExp4_eq_sin {t1 t2 t3 : ℝ} (h1 : 0 ≤ t1) (h1' : t1 ≤ 1) (h2 : 0 ≤ t2) (h2' : t2 ≤ 1)
    (h3 : 0 ≤ t3) (h3' : t3 ≤ 1) :
    memExp4 t1 t2 t3 = -(Real.logb 2 (Real.sin (Real.arccos t1)) + Real.logb 2 (Real.sin (Real.arccos t2))
      + Real.logb 2 (Real.sin (Real.arccos t3))) / 3 := by
  unfold memExp4
  rw [capExp_eq_logb_sin h1 h1', capExp_eq_logb_sin h2 h2', capExp_eq_logb_sin h3 h3']

/-- The expected number of chains `2^{(4m + sum p(t_i)) d}` equals the list size `2^{md}` at this memory. -/
lemma chain_count (t1 t2 t3 : ℝ) :
    4 * memExp4 t1 t2 t3 + (capExp t1 + capExp t2 + capExp t3) = memExp4 t1 t2 t3 := by
  unfold memExp4; ring

/-! ## The cost formula for k = 4 (README Section 2) -/

/-- A configuration of the 4-tuple chain: cosines of the chain angles `t_i` and of the bucket angles `a_i`. -/
structure Cfg4 where
  t1 : ℝ
  t2 : ℝ
  t3 : ℝ
  a1 : ℝ
  a2 : ℝ
  a3 : ℝ

/-- Repetitions: `l = sum_i (p(a_i) - W(a_i, a_i | t_i))`. -/
def ell4 (C : Cfg4) : ℝ :=
  (capExp C.a1 - wedgeExp C.a1 C.a1 C.t1) + (capExp C.a2 - wedgeExp C.a2 C.a2 C.t2)
    + (capExp C.a3 - wedgeExp C.a3 C.a3 C.t3)

/-- Solutions per repetition `S = m - l`. -/
def sols4 (m : ℝ) (C : Cfg4) : ℝ := m - ell4 C

/-- Pairs in shared buckets `T0 = 2m + p(a1)`. -/
def T0f (m : ℝ) (C : Cfg4) : ℝ := 2 * m + capExp C.a1

/-- Pairs in shared buckets at the right angle `T1 = 2m + W(t1, a1 | a1)`. -/
def T1f (m : ℝ) (C : Cfg4) : ℝ := 2 * m + wedgeExp C.t1 C.a1 C.a1

/-- Completion cost of the last level, `c3 = (m + p(a3)) / 2`. -/
def c3f (m : ℝ) (C : Cfg4) : ℝ := (m + capExp C.a3) / 2

/-- Completion cost of level 2: `c2 = max(0, m + W(t2, a2 | a2))/2 + max(m + p(a2), 2 c3)/2`. -/
def c2f (m : ℝ) (C : Cfg4) : ℝ :=
  max 0 (m + wedgeExp C.t2 C.a2 C.a2) / 2 + max (m + capExp C.a2) (2 * c3f m C) / 2

/-- Time of the nested search with repetitions `ell`, memory `m`, `T0`, `T1`, completion cost `c2`:
`max(l + m, l + S + max(T0 - S, T1 - S + 2 c2)/2)` with `S = m - l`. -/
def timeF (ell m T0 T1 c2 : ℝ) : ℝ :=
  max (ell + m) (ell + (m - ell) + max (T0 - (m - ell)) (T1 - (m - ell) + 2 * c2) / 2)

/-- Time exponent of the 4-tuple nested search (README Section 2). -/
def time4 (m : ℝ) (C : Cfg4) : ℝ := timeF (ell4 C) m (T0f m C) (T1f m C) (c2f m C)

lemma timeF_le {ell m T0 T1 c2 B : ℝ} (h1 : ell + m ≤ B) (h2 : T0 - (m - ell) ≤ 2 * (B - m))
    (h3 : T1 - (m - ell) + 2 * c2 ≤ 2 * (B - m)) : timeF ell m T0 T1 c2 ≤ B := by
  unfold timeF
  refine max_le h1 ?_
  have : max (T0 - (m - ell)) (T1 - (m - ell) + 2 * c2) ≤ 2 * (B - m) := max_le h2 h3
  linarith

lemma timeF_ge {ell m T0 T1 c2 B : ℝ} (h : B ≤ ell + (m - ell) + (T1 - (m - ell) + 2 * c2) / 2) :
    B ≤ timeF ell m T0 T1 c2 := by
  unfold timeF
  refine le_trans ?_ (le_max_right _ _)
  have := le_max_right (T0 - (m - ell)) (T1 - (m - ell) + 2 * c2)
  linarith

lemma timeF_ge0 {ell m T0 T1 c2 B : ℝ} (h : B ≤ ell + (m - ell) + (T0 - (m - ell)) / 2) :
    B ≤ timeF ell m T0 T1 c2 := by
  unfold timeF
  refine le_trans ?_ (le_max_right _ _)
  have := le_max_left (T0 - (m - ell)) (T1 - (m - ell) + 2 * c2)
  linarith

lemma c2f_le {C : Cfg4} {m X Y : ℝ} (hX : m + wedgeExp C.t2 C.a2 C.a2 ≤ X) (hX0 : 0 ≤ X)
    (hY1 : m + capExp C.a2 ≤ Y) (hY2 : m + capExp C.a3 ≤ Y) : c2f m C ≤ X / 2 + Y / 2 := by
  unfold c2f c3f
  have h1 : max 0 (m + wedgeExp C.t2 C.a2 C.a2) ≤ X := max_le hX0 hX
  have h2 : max (m + capExp C.a2) (2 * ((m + capExp C.a3) / 2)) ≤ Y := max_le hY1 (by linarith)
  linarith

lemma c2f_ge {C : Cfg4} {m : ℝ} : (m + capExp C.a2) / 2 ≤ c2f m C := by
  unfold c2f
  have h1 : 0 ≤ max 0 (m + wedgeExp C.t2 C.a2 C.a2) := le_max_left _ _
  have h2 := le_max_left (m + capExp C.a2) (2 * c3f m C)
  linarith

/-- One step `s ↦ s + 1 - 2 √s t` of the squared norms of the chain `s_{i+1} = s_i - x_{i+1}`. -/
noncomputable def stepB (s t : ℝ) : ℝ := s + 1 - 2 * Real.sqrt s * t

/-- The chain of three levels closes: all squared norms are positive (start `‖s_1‖² = 1`) and the last one is at
most one. -/
def chain4 (t1 t2 t3 : ℝ) : Prop :=
  0 < stepB 1 t1 ∧ 0 < stepB (stepB 1 t1) t2 ∧ 0 < stepB (stepB (stepB 1 t1) t2) t3 ∧
    stepB (stepB (stepB 1 t1) t2) t3 ≤ 1

/-- The regime in which the formula applies (the scripts reject all other configurations): all wedge
arguments are below one, the quantities `m + p(a_i)` and `m + W(t1, a1 | a1)` are non-negative, and a
prefix has at most one completion in expectation per repetition. -/
def Valid4 (m : ℝ) (C : Cfg4) : Prop :=
  (0 < C.a1 ∧ C.a1 < 1) ∧ (0 < C.a2 ∧ C.a2 < 1) ∧ (0 < C.a3 ∧ C.a3 < 1) ∧
  (0 < C.t1 ∧ C.t1 < 1) ∧ (0 < C.t2 ∧ C.t2 < 1) ∧ (0 < C.t3 ∧ C.t3 < 1) ∧
  wedgeArg C.a1 C.a1 C.t1 < 1 ∧ wedgeArg C.a2 C.a2 C.t2 < 1 ∧ wedgeArg C.a3 C.a3 C.t3 < 1 ∧
  wedgeArg C.t1 C.a1 C.a1 < 1 ∧ wedgeArg C.t2 C.a2 C.a2 < 1 ∧ wedgeArg C.t3 C.a3 C.a3 < 1 ∧
  0 ≤ m + capExp C.a1 ∧ 0 ≤ m + capExp C.a2 ∧ 0 ≤ m + capExp C.a3 ∧
  0 ≤ m + wedgeExp C.t1 C.a1 C.a1 ∧ 0 ≤ sols4 m C ∧ sols4 m C ≤ T1f m C ∧
  sols4 m C ≤ T1f m C + m + wedgeExp C.t2 C.a2 C.a2 ∧ chain4 C.t1 C.t2 C.t3

/-- Hypothesis (cost formula of the nested search). [1, Sec. 2.3.3, 3.3, 4], carried to `k - 1 = 3` levels
in README Section 1: in the model of [1], for every valid configuration, 4-tuple sieving with memory exponent
`m = memExp4 t1 t2 t3` runs in time exponent `time4 m C`. `Runs m t` states that sieving with memory
`2^{md}` runs in time `2^{td + o(d)}`. -/
def NestedSearchCost4 (Runs : ℝ → ℝ → Prop) : Prop :=
  ∀ C : Cfg4, Valid4 (memExp4 C.t1 C.t2 C.t3) C → Runs (memExp4 C.t1 C.t2 C.t3) (time4 (memExp4 C.t1 C.t2 C.t3) C)

/-- A larger time bound is also an upper bound: `Runs m t` is monotone in `t`. -/
def RunsMono (Runs : ℝ → ℝ → Prop) : Prop := ∀ m t t', Runs m t → t ≤ t' → Runs m t'

/-! ## The configuration of the written proof -/

def ct1 : ℝ := 1 / 4
def ct2 : ℝ := 1 / Real.sqrt 6
def ct3 : ℝ := Real.sqrt (3 / 8)
def a1 : ℝ := 232941 / 1000000
def a2 : ℝ := 42108 / 100000
def a3 : ℝ := 42108 / 100000
def ab : ℝ := 3 / 10
def cfg4 : Cfg4 := ⟨ct1, ct2, ct3, a1, a2, a3⟩
def cfgBad : Cfg4 := ⟨ct1, ct2, ct3, ab, ab, ab⟩
def ct31 : ℝ := 1 / 3
def ct32 : ℝ := 1 / Real.sqrt 3
def a31 : ℝ := 347606 / 1000000
def a32 : ℝ := 427124 / 1000000

lemma ct1_sq : ct1 ^ 2 = 1 / 16 := by unfold ct1; norm_num
lemma ct31_sq : ct31 ^ 2 = 1 / 9 := by unfold ct31; norm_num
lemma ct2_sq : ct2 ^ 2 = 1 / 6 := by
  unfold ct2; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
lemma ct32_sq : ct32 ^ 2 = 1 / 3 := by
  unfold ct32; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
lemma ct3_sq : ct3 ^ 2 = 3 / 8 := by
  unfold ct3; rw [Real.sq_sqrt (by norm_num)]
lemma ct1_pos : 0 < ct1 := by unfold ct1; norm_num
lemma ct31_pos : 0 < ct31 := by unfold ct31; norm_num
lemma ct2_pos : 0 < ct2 := by unfold ct2; positivity
lemma ct32_pos : 0 < ct32 := by unfold ct32; positivity
lemma ct3_pos : 0 < ct3 := by unfold ct3; positivity

lemma ct1_lb : (1/4 : ℝ) ≤ ct1 := by unfold ct1; norm_num
lemma ct1_ub : ct1 ≤ (1/4 : ℝ) := by unfold ct1; norm_num
lemma ct31_lb : (1/3 : ℝ) ≤ ct31 := by unfold ct31; norm_num
lemma ct31_ub : ct31 ≤ (1/3 : ℝ) := by unfold ct31; norm_num

lemma ct2_lb : (2041241452319/5000000000000 : ℝ) ≤ ct2 := by
  have h := ct2_sq; have p := ct2_pos
  by_contra hc; push_neg at hc
  nlinarith
lemma ct2_ub : ct2 ≤ (4082482904639/10000000000000 : ℝ) := by
  have h := ct2_sq; have p := ct2_pos
  by_contra hc; push_neg at hc
  nlinarith

lemma ct3_lb : (6123724356957/10000000000000 : ℝ) ≤ ct3 := by
  have h := ct3_sq; have p := ct3_pos
  by_contra hc; push_neg at hc
  nlinarith
lemma ct3_ub : ct3 ≤ (3061862178479/5000000000000 : ℝ) := by
  have h := ct3_sq; have p := ct3_pos
  by_contra hc; push_neg at hc
  nlinarith

lemma ct32_lb : (721687836487/1250000000000 : ℝ) ≤ ct32 := by
  have h := ct32_sq; have p := ct32_pos
  by_contra hc; push_neg at hc
  nlinarith
lemma ct32_ub : ct32 ≤ (5773502691897/10000000000000 : ℝ) := by
  have h := ct32_sq; have p := ct32_pos
  by_contra hc; push_neg at hc
  nlinarith


lemma cfg4_t1 : cfg4.t1 = ct1 := rfl
lemma cfg4_t2 : cfg4.t2 = ct2 := rfl
lemma cfg4_t3 : cfg4.t3 = ct3 := rfl
lemma cfg4_a1 : cfg4.a1 = a1 := rfl
lemma cfg4_a2 : cfg4.a2 = a2 := rfl
lemma cfg4_a3 : cfg4.a3 = a3 := rfl
lemma cfgBad_t1 : cfgBad.t1 = ct1 := rfl
lemma cfgBad_t2 : cfgBad.t2 = ct2 := rfl
lemma cfgBad_t3 : cfgBad.t3 = ct3 := rfl
lemma cfgBad_a1 : cfgBad.a1 = ab := rfl
lemma cfgBad_a2 : cfgBad.a2 = ab := rfl
lemma cfgBad_a3 : cfgBad.a3 = ab := rfl

/-! ## Enclosures of the logarithms (generated from exact rationals) -/

lemma main_capT1_l_x : (15/16 : ℝ) ≤ (1 - ((1/16 : ℝ))) ∧ (1 - ((1/16 : ℝ))) ≤ (15/16 : ℝ) := by
    constructor <;> norm_num

lemma main_capT1_l : (-1862188089/20000000000 : ℝ) ≤ Real.logb 2 ((1 - ((1/16 : ℝ)))) ∧ Real.logb 2 ((1 - ((1/16 : ℝ)))) ≤ (-9310940433/100000000000 : ℝ) := by
  have hx := main_capT1_l_x
  exact logb2_enc (x := (1 - ((1/16 : ℝ)))) (xl := (15/16 : ℝ)) (xu := (15/16 : ℝ)) (-1862188089/20000000000 : ℝ) (-9310940433/100000000000 : ℝ) (-1290770423/20000000000 : ℝ) (-403365757/6250000000 : ℝ) hx.1 hx.2
    (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Llo, Lhi]) (by norm_num [Llo, Lhi])

lemma main_capT1 : (-1862188089/40000000000 : ℝ) ≤ capExp ct1 ∧ capExp ct1 ≤ (-9310940433/200000000000 : ℝ) := by
  have h := main_capT1_l
  have e : capExp ct1 = (1/2) * Real.logb 2 (1 - ((1/16 : ℝ))) := by
    unfold capExp; rw [ct1_sq]
  rw [e]; constructor <;> linarith [h.1, h.2]

lemma main_capT2_l_x : (5/6 : ℝ) ≤ (1 - ((1/6 : ℝ))) ∧ (1 - ((1/6 : ℝ))) ≤ (5/6 : ℝ) := by
    constructor <;> norm_num

lemma main_capT2_l : (-6575860149/25000000000 : ℝ) ≤ Real.logb 2 ((1 - ((1/6 : ℝ)))) ∧ Real.logb 2 ((1 - ((1/6 : ℝ)))) ≤ (-6575860143/25000000000 : ℝ) := by
  have hx := main_capT2_l_x
  exact logb2_enc (x := (1 - ((1/6 : ℝ)))) (xl := (5/6 : ℝ)) (xu := (5/6 : ℝ)) (-6575860149/25000000000 : ℝ) (-6575860143/25000000000 : ℝ) (-18232155681/100000000000 : ℝ) (-9116077839/50000000000 : ℝ) hx.1 hx.2
    (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Llo, Lhi]) (by norm_num [Llo, Lhi])

lemma main_capT2 : (-6575860149/50000000000 : ℝ) ≤ capExp ct2 ∧ capExp ct2 ≤ (-6575860143/50000000000 : ℝ) := by
  have h := main_capT2_l
  have e : capExp ct2 = (1/2) * Real.logb 2 (1 - ((1/6 : ℝ))) := by
    unfold capExp; rw [ct2_sq]
  rw [e]; constructor <;> linarith [h.1, h.2]

lemma main_capT3_l_x : (5/8 : ℝ) ≤ (1 - ((3/8 : ℝ))) ∧ (1 - ((3/8 : ℝ))) ≤ (5/8 : ℝ) := by
    constructor <;> norm_num

lemma main_capT3_l : (-67807190539/100000000000 : ℝ) ≤ Real.logb 2 ((1 - ((3/8 : ℝ)))) ∧ Real.logb 2 ((1 - ((3/8 : ℝ)))) ≤ (-13561438097/20000000000 : ℝ) := by
  have hx := main_capT3_l_x
  exact logb2_enc (x := (1 - ((3/8 : ℝ)))) (xl := (5/8 : ℝ)) (xu := (5/8 : ℝ)) (-67807190539/100000000000 : ℝ) (-13561438097/20000000000 : ℝ) (-23500181463/50000000000 : ℝ) (-47000362923/100000000000 : ℝ) hx.1 hx.2
    (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Llo, Lhi]) (by norm_num [Llo, Lhi])

lemma main_capT3 : (-67807190539/200000000000 : ℝ) ≤ capExp ct3 ∧ capExp ct3 ≤ (-13561438097/40000000000 : ℝ) := by
  have h := main_capT3_l
  have e : capExp ct3 = (1/2) * Real.logb 2 (1 - ((3/8 : ℝ))) := by
    unfold capExp; rw [ct3_sq]
  rw [e]; constructor <;> linarith [h.1, h.2]

lemma main_capA_a1_l_x : (945738490519/1000000000000 : ℝ) ≤ (1 - ((232941/1000000 : ℝ))^2) ∧ (1 - ((232941/1000000 : ℝ))^2) ≤ (945738490519/1000000000000 : ℝ) := by
    constructor <;> norm_num

lemma main_capA_a1_l : (-2012169523/25000000000 : ℝ) ≤ Real.logb 2 ((1 - ((232941/1000000 : ℝ))^2)) ∧ Real.logb 2 ((1 - ((232941/1000000 : ℝ))^2)) ≤ (-25152119/312500000 : ℝ) := by
  have hx := main_capA_a1_l_x
  exact logb2_enc (x := (1 - ((232941/1000000 : ℝ))^2)) (xl := (945738490519/1000000000000 : ℝ)) (xu := (945738490519/1000000000000 : ℝ)) (-2012169523/25000000000 : ℝ) (-25152119/312500000 : ℝ) (-1394729631/25000000000 : ℝ) (-5578918521/100000000000 : ℝ) hx.1 hx.2
    (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Llo, Lhi]) (by norm_num [Llo, Lhi])

lemma main_capA_a1 : (-2012169523/50000000000 : ℝ) ≤ capExp a1 ∧ capExp a1 ≤ (-25152119/625000000 : ℝ) := by
  have h := main_capA_a1_l
  have e : capExp a1 = (1/2) * Real.logb 2 (1 - ((232941/1000000 : ℝ))^2) := by
    unfold capExp a1; norm_num
  rw [e]; constructor <;> linarith [h.1, h.2]

lemma main_capA_a2_l_x : (514182271/625000000 : ℝ) ≤ (1 - ((10527/25000 : ℝ))^2) ∧ (1 - ((10527/25000 : ℝ))^2) ≤ (514182271/625000000 : ℝ) := by
    constructor <;> norm_num

lemma main_capA_a2_l : (-281576323/1000000000 : ℝ) ≤ Real.logb 2 ((1 - ((10527/25000 : ℝ))^2)) ∧ Real.logb 2 ((1 - ((10527/25000 : ℝ))^2)) ≤ (-14078816137/50000000000 : ℝ) := by
  have hx := main_capA_a2_l_x
  exact logb2_enc (x := (1 - ((10527/25000 : ℝ))^2)) (xl := (514182271/625000000 : ℝ)) (xu := (514182271/625000000 : ℝ)) (-281576323/1000000000 : ℝ) (-14078816137/50000000000 : ℝ) (-2439672929/12500000000 : ℝ) (-19517383429/100000000000 : ℝ) hx.1 hx.2
    (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Llo, Lhi]) (by norm_num [Llo, Lhi])

lemma main_capA_a2 : (-281576323/2000000000 : ℝ) ≤ capExp a2 ∧ capExp a2 ≤ (-14078816137/100000000000 : ℝ) := by
  have h := main_capA_a2_l
  have e : capExp a2 = (1/2) * Real.logb 2 (1 - ((10527/25000 : ℝ))^2) := by
    unfold capExp a2; norm_num
  rw [e]; constructor <;> linarith [h.1, h.2]

lemma main_capA_a3_l_x : (514182271/625000000 : ℝ) ≤ (1 - ((10527/25000 : ℝ))^2) ∧ (1 - ((10527/25000 : ℝ))^2) ≤ (514182271/625000000 : ℝ) := by
    constructor <;> norm_num

lemma main_capA_a3_l : (-281576323/1000000000 : ℝ) ≤ Real.logb 2 ((1 - ((10527/25000 : ℝ))^2)) ∧ Real.logb 2 ((1 - ((10527/25000 : ℝ))^2)) ≤ (-14078816137/50000000000 : ℝ) := by
  have hx := main_capA_a3_l_x
  exact logb2_enc (x := (1 - ((10527/25000 : ℝ))^2)) (xl := (514182271/625000000 : ℝ)) (xu := (514182271/625000000 : ℝ)) (-281576323/1000000000 : ℝ) (-14078816137/50000000000 : ℝ) (-2439672929/12500000000 : ℝ) (-19517383429/100000000000 : ℝ) hx.1 hx.2
    (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Llo, Lhi]) (by norm_num [Llo, Lhi])

lemma main_capA_a3 : (-281576323/2000000000 : ℝ) ≤ capExp a3 ∧ capExp a3 ≤ (-14078816137/100000000000 : ℝ) := by
  have h := main_capA_a3_l
  have e : capExp a3 = (1/2) * Real.logb 2 (1 - ((10527/25000 : ℝ))^2) := by
    unfold capExp a3; norm_num
  rw [e]; constructor <;> linarith [h.1, h.2]

lemma main_cover_1_l_x : (570738490519/625000000000 : ℝ) ≤ (1 - wedgeArg a1 a1 ct1) ∧ (1 - wedgeArg a1 a1 ct1) ≤ (570738490519/625000000000 : ℝ) := by
    have hs := ct1_sq
    have hl := ct1_lb
    have hu := ct1_ub
    unfold wedgeArg
    rw [hs]
    unfold a1
    constructor
    · have : (((232941/1000000 : ℝ))^2 + ((232941/1000000 : ℝ))^2 - 2*((232941/1000000 : ℝ))*((232941/1000000 : ℝ))*ct1) / (1 - ((1/16 : ℝ))) ≤ 1 - (570738490519/625000000000 : ℝ) := by
        rw [div_le_iff₀ (by norm_num)]; nlinarith
      linarith
    · have : 1 - (570738490519/625000000000 : ℝ) ≤ (((232941/1000000 : ℝ))^2 + ((232941/1000000 : ℝ))^2 - 2*((232941/1000000 : ℝ))*((232941/1000000 : ℝ))*ct1) / (1 - ((1/16 : ℝ))) := by
        rw [le_div_iff₀ (by norm_num)]; nlinarith
      linarith

lemma main_cover_1_l : (-13102632841/100000000000 : ℝ) ≤ Real.logb 2 ((1 - wedgeArg a1 a1 ct1)) ∧ Real.logb 2 ((1 - wedgeArg a1 a1 ct1)) ≤ (-6551316413/50000000000 : ℝ) := by
  have hx := main_cover_1_l_x
  exact logb2_enc (x := (1 - wedgeArg a1 a1 ct1)) (xl := (570738490519/625000000000 : ℝ)) (xu := (570738490519/625000000000 : ℝ)) (-13102632841/100000000000 : ℝ) (-6551316413/50000000000 : ℝ) (-567628313/6250000000 : ℝ) (-1816410601/20000000000 : ℝ) hx.1 hx.2
    (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Llo, Lhi]) (by norm_num [Llo, Lhi])

lemma main_cover_1 : (-13102632841/200000000000 : ℝ) ≤ wedgeExp a1 a1 ct1 ∧ wedgeExp a1 a1 ct1 ≤ (-6551316413/100000000000 : ℝ) := by
  have h := main_cover_1_l
  unfold wedgeExp
  constructor <;> linarith [h.1, h.2]

lemma main_cover_1_arg : wedgeArg a1 a1 ct1 < 1 := by
  have h := main_cover_1_l_x
  linarith [h.1]

lemma main_wl_1_l_x : (18104534062237/20000000000000 : ℝ) ≤ (1 - wedgeArg ct1 a1 a1) ∧ (1 - wedgeArg ct1 a1 a1) ≤ (45261335155593/50000000000000 : ℝ) := by
    have hs := ct1_sq
    have hl := ct1_lb
    have hu := ct1_ub
    unfold wedgeArg
    unfold a1
    constructor
    · have : (ct1^2 + ((232941/1000000 : ℝ))^2 - 2*ct1*((232941/1000000 : ℝ))*((232941/1000000 : ℝ))) / (1 - ((232941/1000000 : ℝ))^2) ≤ 1 - (18104534062237/20000000000000 : ℝ) := by
        rw [div_le_iff₀ (by norm_num)]; nlinarith
      linarith
    · have : 1 - (45261335155593/50000000000000 : ℝ) ≤ (ct1^2 + ((232941/1000000 : ℝ))^2 - 2*ct1*((232941/1000000 : ℝ))*((232941/1000000 : ℝ))) / (1 - ((232941/1000000 : ℝ))^2) := by
        rw [le_div_iff₀ (by norm_num)]; nlinarith
      linarith

lemma main_wl_1_l : (-7182447597/50000000000 : ℝ) ≤ Real.logb 2 ((1 - wedgeArg ct1 a1 a1)) ∧ Real.logb 2 ((1 - wedgeArg ct1 a1 a1)) ≤ (-14364895179/100000000000 : ℝ) := by
  have hx := main_wl_1_l_x
  exact logb2_enc (x := (1 - wedgeArg ct1 a1 a1)) (xl := (18104534062237/20000000000000 : ℝ)) (xu := (45261335155593/50000000000000 : ℝ)) (-7182447597/50000000000 : ℝ) (-14364895179/100000000000 : ℝ) (-9956986599/100000000000 : ℝ) (-2489246649/25000000000 : ℝ) hx.1 hx.2
    (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Llo, Lhi]) (by norm_num [Llo, Lhi])

lemma main_wl_1 : (-7182447597/100000000000 : ℝ) ≤ wedgeExp ct1 a1 a1 ∧ wedgeExp ct1 a1 a1 ≤ (-14364895179/200000000000 : ℝ) := by
  have h := main_wl_1_l
  unfold wedgeExp
  constructor <;> linarith [h.1, h.2]

lemma main_wl_1_arg : wedgeArg ct1 a1 a1 < 1 := by
  have h := main_wl_1_l_x
  linarith [h.1]

lemma main_cover_2_l_x : (37409296528127/50000000000000 : ℝ) ≤ (1 - wedgeArg a2 a2 ct2) ∧ (1 - wedgeArg a2 a2 ct2) ≤ (3740929652813/5000000000000 : ℝ) := by
    have hs := ct2_sq
    have hl := ct2_lb
    have hu := ct2_ub
    unfold wedgeArg
    rw [hs]
    unfold a2
    constructor
    · have : (((10527/25000 : ℝ))^2 + ((10527/25000 : ℝ))^2 - 2*((10527/25000 : ℝ))*((10527/25000 : ℝ))*ct2) / (1 - ((1/6 : ℝ))) ≤ 1 - (37409296528127/50000000000000 : ℝ) := by
        rw [div_le_iff₀ (by norm_num)]; nlinarith
      linarith
    · have : 1 - (3740929652813/5000000000000 : ℝ) ≤ (((10527/25000 : ℝ))^2 + ((10527/25000 : ℝ))^2 - 2*((10527/25000 : ℝ))*((10527/25000 : ℝ))*ct2) / (1 - ((1/6 : ℝ))) := by
        rw [le_div_iff₀ (by norm_num)]; nlinarith
      linarith

lemma main_cover_2_l : (-20926562921/50000000000 : ℝ) ≤ Real.logb 2 ((1 - wedgeArg a2 a2 ct2)) ∧ Real.logb 2 ((1 - wedgeArg a2 a2 ct2)) ≤ (-41853125807/100000000000 : ℝ) := by
  have hx := main_cover_2_l_x
  exact logb2_enc (x := (1 - wedgeArg a2 a2 ct2)) (xl := (37409296528127/50000000000000 : ℝ)) (xu := (3740929652813/5000000000000 : ℝ)) (-20926562921/50000000000 : ℝ) (-41853125807/100000000000 : ℝ) (-7252594041/25000000000 : ℝ) (-29010376161/100000000000 : ℝ) hx.1 hx.2
    (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Llo, Lhi]) (by norm_num [Llo, Lhi])

lemma main_cover_2 : (-20926562921/100000000000 : ℝ) ≤ wedgeExp a2 a2 ct2 ∧ wedgeExp a2 a2 ct2 ≤ (-41853125807/200000000000 : ℝ) := by
  have h := main_cover_2_l
  unfold wedgeExp
  constructor <;> linarith [h.1, h.2]

lemma main_cover_2_arg : wedgeArg a2 a2 ct2 < 1 := by
  have h := main_cover_2_l_x
  linarith [h.1]

lemma main_wl_2_l_x : (757863882413/1000000000000 : ℝ) ≤ (1 - wedgeArg ct2 a2 a2) ∧ (1 - wedgeArg ct2 a2 a2) ≤ (15157277648261/20000000000000 : ℝ) := by
    have hs := ct2_sq
    have hl := ct2_lb
    have hu := ct2_ub
    unfold wedgeArg
    unfold a2
    constructor
    · have : (ct2^2 + ((10527/25000 : ℝ))^2 - 2*ct2*((10527/25000 : ℝ))*((10527/25000 : ℝ))) / (1 - ((10527/25000 : ℝ))^2) ≤ 1 - (757863882413/1000000000000 : ℝ) := by
        rw [div_le_iff₀ (by norm_num)]; nlinarith
      linarith
    · have : 1 - (15157277648261/20000000000000 : ℝ) ≤ (ct2^2 + ((10527/25000 : ℝ))^2 - 2*ct2*((10527/25000 : ℝ))*((10527/25000 : ℝ))) / (1 - ((10527/25000 : ℝ))^2) := by
        rw [le_div_iff₀ (by norm_num)]; nlinarith
      linarith

lemma main_wl_2_l : (-39998934139/100000000000 : ℝ) ≤ Real.logb 2 ((1 - wedgeArg ct2 a2 a2)) ∧ Real.logb 2 ((1 - wedgeArg ct2 a2 a2)) ≤ (-7999786821/20000000000 : ℝ) := by
  have hx := main_wl_2_l_x
  exact logb2_enc (x := (1 - wedgeArg ct2 a2 a2)) (xl := (757863882413/1000000000000 : ℝ)) (xu := (15157277648261/20000000000000 : ℝ)) (-39998934139/100000000000 : ℝ) (-7999786821/20000000000 : ℝ) (-27725148413/100000000000 : ℝ) (-2772514841/10000000000 : ℝ) hx.1 hx.2
    (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Llo, Lhi]) (by norm_num [Llo, Lhi])

lemma main_wl_2 : (-39998934139/200000000000 : ℝ) ≤ wedgeExp ct2 a2 a2 ∧ wedgeExp ct2 a2 a2 ≤ (-7999786821/40000000000 : ℝ) := by
  have h := main_wl_2_l
  unfold wedgeExp
  constructor <;> linarith [h.1, h.2]

lemma main_wl_2_arg : wedgeArg ct2 a2 a2 < 1 := by
  have h := main_wl_2_l_x
  linarith [h.1]

lemma main_cover_3_l_x : (78006524736509/100000000000000 : ℝ) ≤ (1 - wedgeArg a3 a3 ct3) ∧ (1 - wedgeArg a3 a3 ct3) ≤ (19501631184129/25000000000000 : ℝ) := by
    have hs := ct3_sq
    have hl := ct3_lb
    have hu := ct3_ub
    unfold wedgeArg
    rw [hs]
    unfold a3
    constructor
    · have : (((10527/25000 : ℝ))^2 + ((10527/25000 : ℝ))^2 - 2*((10527/25000 : ℝ))*((10527/25000 : ℝ))*ct3) / (1 - ((3/8 : ℝ))) ≤ 1 - (78006524736509/100000000000000 : ℝ) := by
        rw [div_le_iff₀ (by norm_num)]; nlinarith
      linarith
    · have : 1 - (19501631184129/25000000000000 : ℝ) ≤ (((10527/25000 : ℝ))^2 + ((10527/25000 : ℝ))^2 - 2*((10527/25000 : ℝ))*((10527/25000 : ℝ))*ct3) / (1 - ((3/8 : ℝ))) := by
        rw [le_div_iff₀ (by norm_num)]; nlinarith
      linarith

lemma main_cover_3_l : (-179166647/500000000 : ℝ) ≤ Real.logb 2 ((1 - wedgeArg a3 a3 ct3)) ∧ Real.logb 2 ((1 - wedgeArg a3 a3 ct3)) ≤ (-35833329369/100000000000 : ℝ) := by
  have hx := main_cover_3_l_x
  exact logb2_enc (x := (1 - wedgeArg a3 a3 ct3)) (xl := (78006524736509/100000000000000 : ℝ)) (xu := (19501631184129/25000000000000 : ℝ)) (-179166647/500000000 : ℝ) (-35833329369/100000000000 : ℝ) (-12418885617/50000000000 : ℝ) (-24837771231/100000000000 : ℝ) hx.1 hx.2
    (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Llo, Lhi]) (by norm_num [Llo, Lhi])

lemma main_cover_3 : (-179166647/1000000000 : ℝ) ≤ wedgeExp a3 a3 ct3 ∧ wedgeExp a3 a3 ct3 ≤ (-35833329369/200000000000 : ℝ) := by
  have h := main_cover_3_l
  unfold wedgeExp
  constructor <;> linarith [h.1, h.2]

lemma main_cover_3_arg : wedgeArg a3 a3 ct3 < 1 := by
  have h := main_cover_3_l_x
  linarith [h.1]

lemma main_wl_3_l_x : (59261667396539/100000000000000 : ℝ) ≤ (1 - wedgeArg ct3 a3 a3) ∧ (1 - wedgeArg ct3 a3 a3) ≤ (925963553071/1562500000000 : ℝ) := by
    have hs := ct3_sq
    have hl := ct3_lb
    have hu := ct3_ub
    unfold wedgeArg
    unfold a3
    constructor
    · have : (ct3^2 + ((10527/25000 : ℝ))^2 - 2*ct3*((10527/25000 : ℝ))*((10527/25000 : ℝ))) / (1 - ((10527/25000 : ℝ))^2) ≤ 1 - (59261667396539/100000000000000 : ℝ) := by
        rw [div_le_iff₀ (by norm_num)]; nlinarith
      linarith
    · have : 1 - (925963553071/1562500000000 : ℝ) ≤ (ct3^2 + ((10527/25000 : ℝ))^2 - 2*ct3*((10527/25000 : ℝ))*((10527/25000 : ℝ))) / (1 - ((10527/25000 : ℝ))^2) := by
        rw [le_div_iff₀ (by norm_num)]; nlinarith
      linarith

lemma main_wl_3_l : (-75482887641/100000000000 : ℝ) ≤ Real.logb 2 ((1 - wedgeArg ct3 a3 a3)) ∧ Real.logb 2 ((1 - wedgeArg ct3 a3 a3)) ≤ (-75482887581/100000000000 : ℝ) := by
  have hx := main_wl_3_l_x
  exact logb2_enc (x := (1 - wedgeArg ct3 a3 a3)) (xl := (59261667396539/100000000000000 : ℝ)) (xu := (925963553071/1562500000000 : ℝ)) (-75482887641/100000000000 : ℝ) (-75482887581/100000000000 : ℝ) (-52320750729/100000000000 : ℝ) (-26160375363/50000000000 : ℝ) hx.1 hx.2
    (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Llo, Lhi]) (by norm_num [Llo, Lhi])

lemma main_wl_3 : (-75482887641/200000000000 : ℝ) ≤ wedgeExp ct3 a3 a3 ∧ wedgeExp ct3 a3 a3 ≤ (-75482887581/200000000000 : ℝ) := by
  have h := main_wl_3_l
  unfold wedgeExp
  constructor <;> linarith [h.1, h.2]

lemma main_wl_3_arg : wedgeArg ct3 a3 a3 < 1 := by
  have h := main_wl_3_l_x
  linarith [h.1]

lemma bad_capA_ab_l_x : (91/100 : ℝ) ≤ (1 - ((3/10 : ℝ))^2) ∧ (1 - ((3/10 : ℝ))^2) ≤ (91/100 : ℝ) := by
    constructor <;> norm_num

lemma bad_capA_ab_l : (-6803077483/50000000000 : ℝ) ≤ Real.logb 2 ((1 - ((3/10 : ℝ))^2)) ∧ Real.logb 2 ((1 - ((3/10 : ℝ))^2)) ≤ (-13606154951/100000000000 : ℝ) := by
  have hx := bad_capA_ab_l_x
  exact logb2_enc (x := (1 - ((3/10 : ℝ))^2)) (xl := (91/100 : ℝ)) (xu := (91/100 : ℝ)) (-6803077483/50000000000 : ℝ) (-13606154951/100000000000 : ℝ) (-9431067949/100000000000 : ℝ) (-4715533973/50000000000 : ℝ) hx.1 hx.2
    (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Llo, Lhi]) (by norm_num [Llo, Lhi])

lemma bad_capA_ab : (-6803077483/100000000000 : ℝ) ≤ capExp ab ∧ capExp ab ≤ (-13606154951/200000000000 : ℝ) := by
  have h := bad_capA_ab_l
  have e : capExp ab = (1/2) * Real.logb 2 (1 - ((3/10 : ℝ))^2) := by
    unfold capExp ab; norm_num
  rw [e]; constructor <;> linarith [h.1, h.2]

lemma bad_cover_1_l_x : (107/125 : ℝ) ≤ (1 - wedgeArg ab ab ct1) ∧ (1 - wedgeArg ab ab ct1) ≤ (107/125 : ℝ) := by
    have hs := ct1_sq
    have hl := ct1_lb
    have hu := ct1_ub
    unfold wedgeArg
    rw [hs]
    unfold ab
    constructor
    · have : (((3/10 : ℝ))^2 + ((3/10 : ℝ))^2 - 2*((3/10 : ℝ))*((3/10 : ℝ))*ct1) / (1 - ((1/16 : ℝ))) ≤ 1 - (107/125 : ℝ) := by
        rw [div_le_iff₀ (by norm_num)]; nlinarith
      linarith
    · have : 1 - (107/125 : ℝ) ≤ (((3/10 : ℝ))^2 + ((3/10 : ℝ))^2 - 2*((3/10 : ℝ))*((3/10 : ℝ))*ct1) / (1 - ((1/16 : ℝ))) := by
        rw [le_div_iff₀ (by norm_num)]; nlinarith
      linarith

lemma bad_cover_1_l : (-11215864919/50000000000 : ℝ) ≤ Real.logb 2 ((1 - wedgeArg ab ab ct1)) ∧ Real.logb 2 ((1 - wedgeArg ab ab ct1)) ≤ (-2803966227/12500000000 : ℝ) := by
  have hx := bad_cover_1_l_x
  exact logb2_enc (x := (1 - wedgeArg ab ab ct1)) (xl := (107/125 : ℝ)) (xu := (107/125 : ℝ)) (-11215864919/50000000000 : ℝ) (-2803966227/12500000000 : ℝ) (-7774245143/50000000000 : ℝ) (-15548490283/100000000000 : ℝ) hx.1 hx.2
    (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Llo, Lhi]) (by norm_num [Llo, Lhi])

lemma bad_cover_1 : (-11215864919/100000000000 : ℝ) ≤ wedgeExp ab ab ct1 ∧ wedgeExp ab ab ct1 ≤ (-2803966227/25000000000 : ℝ) := by
  have h := bad_cover_1_l
  unfold wedgeExp
  constructor <;> linarith [h.1, h.2]

lemma bad_cover_1_arg : wedgeArg ab ab ct1 < 1 := by
  have h := bad_cover_1_l_x
  linarith [h.1]

lemma bad_wl_1_l_x : (88186813186813/100000000000000 : ℝ) ≤ (1 - wedgeArg ct1 ab ab) ∧ (1 - wedgeArg ct1 ab ab) ≤ (44093406593407/50000000000000 : ℝ) := by
    have hs := ct1_sq
    have hl := ct1_lb
    have hu := ct1_ub
    unfold wedgeArg
    unfold ab
    constructor
    · have : (ct1^2 + ((3/10 : ℝ))^2 - 2*ct1*((3/10 : ℝ))*((3/10 : ℝ))) / (1 - ((3/10 : ℝ))^2) ≤ 1 - (88186813186813/100000000000000 : ℝ) := by
        rw [div_le_iff₀ (by norm_num)]; nlinarith
      linarith
    · have : 1 - (44093406593407/50000000000000 : ℝ) ≤ (ct1^2 + ((3/10 : ℝ))^2 - 2*ct1*((3/10 : ℝ))*((3/10 : ℝ))) / (1 - ((3/10 : ℝ))^2) := by
        rw [le_div_iff₀ (by norm_num)]; nlinarith
      linarith

lemma bad_wl_1_l : (-18136515317/100000000000 : ℝ) ≤ Real.logb 2 ((1 - wedgeArg ct1 ab ab)) ∧ Real.logb 2 ((1 - wedgeArg ct1 ab ab)) ≤ (-9068257649/50000000000 : ℝ) := by
  have hx := bad_wl_1_l_x
  exact logb2_enc (x := (1 - wedgeArg ct1 ab ab)) (xl := (88186813186813/100000000000000 : ℝ)) (xu := (44093406593407/50000000000000 : ℝ)) (-18136515317/100000000000 : ℝ) (-9068257649/50000000000 : ℝ) (-3142818613/25000000000 : ℝ) (-12571274449/100000000000 : ℝ) hx.1 hx.2
    (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Llo, Lhi]) (by norm_num [Llo, Lhi])

lemma bad_wl_1 : (-18136515317/200000000000 : ℝ) ≤ wedgeExp ct1 ab ab ∧ wedgeExp ct1 ab ab ≤ (-9068257649/100000000000 : ℝ) := by
  have h := bad_wl_1_l
  unfold wedgeExp
  constructor <;> linarith [h.1, h.2]

lemma bad_wl_1_arg : wedgeArg ct1 ab ab < 1 := by
  have h := bad_wl_1_l_x
  linarith [h.1]

lemma bad_cover_2_l_x : (43609081537009/50000000000000 : ℝ) ≤ (1 - wedgeArg ab ab ct2) ∧ (1 - wedgeArg ab ab ct2) ≤ (87218163074021/100000000000000 : ℝ) := by
    have hs := ct2_sq
    have hl := ct2_lb
    have hu := ct2_ub
    unfold wedgeArg
    rw [hs]
    unfold ab
    constructor
    · have : (((3/10 : ℝ))^2 + ((3/10 : ℝ))^2 - 2*((3/10 : ℝ))*((3/10 : ℝ))*ct2) / (1 - ((1/6 : ℝ))) ≤ 1 - (43609081537009/50000000000000 : ℝ) := by
        rw [div_le_iff₀ (by norm_num)]; nlinarith
      linarith
    · have : 1 - (87218163074021/100000000000000 : ℝ) ≤ (((3/10 : ℝ))^2 + ((3/10 : ℝ))^2 - 2*((3/10 : ℝ))*((3/10 : ℝ))*ct2) / (1 - ((1/6 : ℝ))) := by
        rw [le_div_iff₀ (by norm_num)]; nlinarith
      linarith

lemma bad_cover_2_l : (-4932487231/25000000000 : ℝ) ≤ Real.logb 2 ((1 - wedgeArg ab ab ct2)) ∧ Real.logb 2 ((1 - wedgeArg ab ab ct2)) ≤ (-3945989781/20000000000 : ℝ) := by
  have hx := bad_cover_2_l_x
  exact logb2_enc (x := (1 - wedgeArg ab ab ct2)) (xl := (43609081537009/50000000000000 : ℝ)) (xu := (87218163074021/100000000000000 : ℝ)) (-4932487231/25000000000 : ℝ) (-3945989781/20000000000 : ℝ) (-106841863/781250000 : ℝ) (-13675758461/100000000000 : ℝ) hx.1 hx.2
    (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Llo, Lhi]) (by norm_num [Llo, Lhi])

lemma bad_cover_2 : (-4932487231/50000000000 : ℝ) ≤ wedgeExp ab ab ct2 ∧ wedgeExp ab ab ct2 ≤ (-3945989781/40000000000 : ℝ) := by
  have h := bad_cover_2_l
  unfold wedgeExp
  constructor <;> linarith [h.1, h.2]

lemma bad_cover_2_arg : wedgeArg ab ab ct2 < 1 := by
  have h := bad_cover_2_l_x
  linarith [h.1]

lemma bad_wl_2_l_x : (9983764088143/12500000000000 : ℝ) ≤ (1 - wedgeArg ct2 ab ab) ∧ (1 - wedgeArg ct2 ab ab) ≤ (79870112705147/100000000000000 : ℝ) := by
    have hs := ct2_sq
    have hl := ct2_lb
    have hu := ct2_ub
    unfold wedgeArg
    unfold ab
    constructor
    · have : (ct2^2 + ((3/10 : ℝ))^2 - 2*ct2*((3/10 : ℝ))*((3/10 : ℝ))) / (1 - ((3/10 : ℝ))^2) ≤ 1 - (9983764088143/12500000000000 : ℝ) := by
        rw [div_le_iff₀ (by norm_num)]; nlinarith
      linarith
    · have : 1 - (79870112705147/100000000000000 : ℝ) ≤ (ct2^2 + ((3/10 : ℝ))^2 - 2*ct2*((3/10 : ℝ))*((3/10 : ℝ))) / (1 - ((3/10 : ℝ))^2) := by
        rw [le_div_iff₀ (by norm_num)]; nlinarith
      linarith

lemma bad_wl_2_l : (-8106808639/25000000000 : ℝ) ≤ Real.logb 2 ((1 - wedgeArg ct2 ab ab)) ∧ Real.logb 2 ((1 - wedgeArg ct2 ab ab)) ≤ (-32427234527/100000000000 : ℝ) := by
  have hx := bad_wl_2_l_x
  exact logb2_enc (x := (1 - wedgeArg ct2 ab ab)) (xl := (9983764088143/12500000000000 : ℝ)) (xu := (79870112705147/100000000000000 : ℝ)) (-8106808639/25000000000 : ℝ) (-32427234527/100000000000 : ℝ) (-22476846197/100000000000 : ℝ) (-11238423097/50000000000 : ℝ) hx.1 hx.2
    (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Llo, Lhi]) (by norm_num [Llo, Lhi])

lemma bad_wl_2 : (-8106808639/50000000000 : ℝ) ≤ wedgeExp ct2 ab ab ∧ wedgeExp ct2 ab ab ≤ (-32427234527/200000000000 : ℝ) := by
  have h := bad_wl_2_l
  unfold wedgeExp
  constructor <;> linarith [h.1, h.2]

lemma bad_wl_2_arg : wedgeArg ct2 ab ab < 1 := by
  have h := bad_wl_2_l_x
  linarith [h.1]

lemma bad_cover_3_l_x : (22209081537009/25000000000000 : ℝ) ≤ (1 - wedgeArg ab ab ct3) ∧ (1 - wedgeArg ab ab ct3) ≤ (2220908153701/2500000000000 : ℝ) := by
    have hs := ct3_sq
    have hl := ct3_lb
    have hu := ct3_ub
    unfold wedgeArg
    rw [hs]
    unfold ab
    constructor
    · have : (((3/10 : ℝ))^2 + ((3/10 : ℝ))^2 - 2*((3/10 : ℝ))*((3/10 : ℝ))*ct3) / (1 - ((3/8 : ℝ))) ≤ 1 - (22209081537009/25000000000000 : ℝ) := by
        rw [div_le_iff₀ (by norm_num)]; nlinarith
      linarith
    · have : 1 - (2220908153701/2500000000000 : ℝ) ≤ (((3/10 : ℝ))^2 + ((3/10 : ℝ))^2 - 2*((3/10 : ℝ))*((3/10 : ℝ))*ct3) / (1 - ((3/8 : ℝ))) := by
        rw [le_div_iff₀ (by norm_num)]; nlinarith
      linarith

lemma bad_cover_3_l : (-17077836393/100000000000 : ℝ) ≤ Real.logb 2 ((1 - wedgeArg ab ab ct3)) ∧ Real.logb 2 ((1 - wedgeArg ab ab ct3)) ≤ (-136622691/800000000 : ℝ) := by
  have hx := bad_cover_3_l_x
  exact logb2_enc (x := (1 - wedgeArg ab ab ct3)) (xl := (22209081537009/25000000000000 : ℝ)) (xu := (2220908153701/2500000000000 : ℝ)) (-17077836393/100000000000 : ℝ) (-136622691/800000000 : ℝ) (-11837454141/100000000000 : ℝ) (-5918727069/50000000000 : ℝ) hx.1 hx.2
    (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Llo, Lhi]) (by norm_num [Llo, Lhi])

lemma bad_cover_3 : (-17077836393/200000000000 : ℝ) ≤ wedgeExp ab ab ct3 ∧ wedgeExp ab ab ct3 ≤ (-136622691/1600000000 : ℝ) := by
  have h := bad_cover_3_l
  unfold wedgeExp
  constructor <;> linarith [h.1, h.2]

lemma bad_cover_3_arg : wedgeArg ab ab ct3 < 1 := by
  have h := bad_cover_3_l_x
  linarith [h.1]

lemma bad_wl_3_l_x : (15253490066627/25000000000000 : ℝ) ≤ (1 - wedgeArg ct3 ab ab) ∧ (1 - wedgeArg ct3 ab ab) ≤ (61013960266511/100000000000000 : ℝ) := by
    have hs := ct3_sq
    have hl := ct3_lb
    have hu := ct3_ub
    unfold wedgeArg
    unfold ab
    constructor
    · have : (ct3^2 + ((3/10 : ℝ))^2 - 2*ct3*((3/10 : ℝ))*((3/10 : ℝ))) / (1 - ((3/10 : ℝ))^2) ≤ 1 - (15253490066627/25000000000000 : ℝ) := by
        rw [div_le_iff₀ (by norm_num)]; nlinarith
      linarith
    · have : 1 - (61013960266511/100000000000000 : ℝ) ≤ (ct3^2 + ((3/10 : ℝ))^2 - 2*ct3*((3/10 : ℝ))*((3/10 : ℝ))) / (1 - ((3/10 : ℝ))^2) := by
        rw [le_div_iff₀ (by norm_num)]; nlinarith
      linarith

lemma bad_wl_3_l : (-2227464749/3125000000 : ℝ) ≤ Real.logb 2 ((1 - wedgeArg ct3 ab ab)) ∧ Real.logb 2 ((1 - wedgeArg ct3 ab ab)) ≤ (-71278871911/100000000000 : ℝ) := by
  have hx := bad_wl_3_l_x
  exact logb2_enc (x := (1 - wedgeArg ct3 ab ab)) (xl := (15253490066627/25000000000000 : ℝ)) (xu := (61013960266511/100000000000000 : ℝ)) (-2227464749/3125000000 : ℝ) (-71278871911/100000000000 : ℝ) (-49406749119/100000000000 : ℝ) (-12351687279/25000000000 : ℝ) hx.1 hx.2
    (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Llo, Lhi]) (by norm_num [Llo, Lhi])

lemma bad_wl_3 : (-2227464749/6250000000 : ℝ) ≤ wedgeExp ct3 ab ab ∧ wedgeExp ct3 ab ab ≤ (-71278871911/200000000000 : ℝ) := by
  have h := bad_wl_3_l
  unfold wedgeExp
  constructor <;> linarith [h.1, h.2]

lemma bad_wl_3_arg : wedgeArg ct3 ab ab < 1 := by
  have h := bad_wl_3_l_x
  linarith [h.1]

lemma k3_capT1_l_x : (8/9 : ℝ) ≤ (1 - ((1/9 : ℝ))) ∧ (1 - ((1/9 : ℝ))) ≤ (8/9 : ℝ) := by
    constructor <;> norm_num

lemma k3_capT1_l : (-16992500153/100000000000 : ℝ) ≤ Real.logb 2 ((1 - ((1/9 : ℝ)))) ∧ Real.logb 2 ((1 - ((1/9 : ℝ)))) ≤ (-3398500027/20000000000 : ℝ) := by
  have hx := k3_capT1_l_x
  exact logb2_enc (x := (1 - ((1/9 : ℝ)))) (xl := (8/9 : ℝ)) (xu := (8/9 : ℝ)) (-16992500153/100000000000 : ℝ) (-3398500027/20000000000 : ℝ) (-11778303567/100000000000 : ℝ) (-2944575891/25000000000 : ℝ) hx.1 hx.2
    (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Llo, Lhi]) (by norm_num [Llo, Lhi])

lemma k3_capT1 : (-16992500153/200000000000 : ℝ) ≤ capExp ct31 ∧ capExp ct31 ≤ (-3398500027/40000000000 : ℝ) := by
  have h := k3_capT1_l
  have e : capExp ct31 = (1/2) * Real.logb 2 (1 - ((1/9 : ℝ))) := by
    unfold capExp; rw [ct31_sq]
  rw [e]; constructor <;> linarith [h.1, h.2]

lemma k3_capT2_l_x : (2/3 : ℝ) ≤ (1 - ((1/3 : ℝ))) ∧ (1 - ((1/3 : ℝ))) ≤ (2/3 : ℝ) := by
    constructor <;> norm_num

lemma k3_capT2_l : (-3656015631/6250000000 : ℝ) ≤ Real.logb 2 ((1 - ((1/3 : ℝ)))) ∧ Real.logb 2 ((1 - ((1/3 : ℝ)))) ≤ (-58496250049/100000000000 : ℝ) := by
  have hx := k3_capT2_l_x
  exact logb2_enc (x := (1 - ((1/3 : ℝ)))) (xl := (2/3 : ℝ)) (xu := (2/3 : ℝ)) (-3656015631/6250000000 : ℝ) (-58496250049/100000000000 : ℝ) (-10136627703/25000000000 : ℝ) (-40546510809/100000000000 : ℝ) hx.1 hx.2
    (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Llo, Lhi]) (by norm_num [Llo, Lhi])

lemma k3_capT2 : (-3656015631/12500000000 : ℝ) ≤ capExp ct32 ∧ capExp ct32 ≤ (-58496250049/200000000000 : ℝ) := by
  have h := k3_capT2_l
  have e : capExp ct32 = (1/2) * Real.logb 2 (1 - ((1/3 : ℝ))) := by
    unfold capExp; rw [ct32_sq]
  rw [e]; constructor <;> linarith [h.1, h.2]

lemma k3_capA_a31_l_x : (219792517191/250000000000 : ℝ) ≤ (1 - ((173803/500000 : ℝ))^2) ∧ (1 - ((173803/500000 : ℝ))^2) ≤ (219792517191/250000000000 : ℝ) := by
    constructor <;> norm_num

lemma k3_capA_a31_l : (-18578582423/100000000000 : ℝ) ≤ Real.logb 2 ((1 - ((173803/500000 : ℝ))^2)) ∧ Real.logb 2 ((1 - ((173803/500000 : ℝ))^2)) ≤ (-4644645601/25000000000 : ℝ) := by
  have hx := k3_capA_a31_l_x
  exact logb2_enc (x := (1 - ((173803/500000 : ℝ))^2)) (xl := (219792517191/250000000000 : ℝ)) (xu := (219792517191/250000000000 : ℝ)) (-18578582423/100000000000 : ℝ) (-4644645601/25000000000 : ℝ) (-643884601/5000000000 : ℝ) (-12877692017/100000000000 : ℝ) hx.1 hx.2
    (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Llo, Lhi]) (by norm_num [Llo, Lhi])

lemma k3_capA_a31 : (-18578582423/200000000000 : ℝ) ≤ capExp a31 ∧ capExp a31 ≤ (-4644645601/50000000000 : ℝ) := by
  have h := k3_capA_a31_l
  have e : capExp a31 = (1/2) * Real.logb 2 (1 - ((173803/500000 : ℝ))^2) := by
    unfold capExp a31; norm_num
  rw [e]; constructor <;> linarith [h.1, h.2]

lemma k3_cover_1_l_x : (409377551573/500000000000 : ℝ) ≤ (1 - wedgeArg a31 a31 ct31) ∧ (1 - wedgeArg a31 a31 ct31) ≤ (409377551573/500000000000 : ℝ) := by
    have hs := ct31_sq
    have hl := ct31_lb
    have hu := ct31_ub
    unfold wedgeArg
    rw [hs]
    unfold a31
    constructor
    · have : (((173803/500000 : ℝ))^2 + ((173803/500000 : ℝ))^2 - 2*((173803/500000 : ℝ))*((173803/500000 : ℝ))*ct31) / (1 - ((1/9 : ℝ))) ≤ 1 - (409377551573/500000000000 : ℝ) := by
        rw [div_le_iff₀ (by norm_num)]; nlinarith
      linarith
    · have : 1 - (409377551573/500000000000 : ℝ) ≤ (((173803/500000 : ℝ))^2 + ((173803/500000 : ℝ))^2 - 2*((173803/500000 : ℝ))*((173803/500000 : ℝ))*ct31) / (1 - ((1/9 : ℝ))) := by
        rw [le_div_iff₀ (by norm_num)]; nlinarith
      linarith

lemma k3_cover_1_l : (-14424805071/50000000000 : ℝ) ≤ Real.logb 2 ((1 - wedgeArg a31 a31 ct31)) ∧ Real.logb 2 ((1 - wedgeArg a31 a31 ct31)) ≤ (-5769922023/20000000000 : ℝ) := by
  have hx := k3_cover_1_l_x
  exact logb2_enc (x := (1 - wedgeArg a31 a31 ct31)) (xl := (409377551573/500000000000 : ℝ)) (xu := (409377551573/500000000000 : ℝ)) (-14424805071/50000000000 : ℝ) (-5769922023/20000000000 : ℝ) (-9998512961/50000000000 : ℝ) (-19997025919/100000000000 : ℝ) hx.1 hx.2
    (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Llo, Lhi]) (by norm_num [Llo, Lhi])

lemma k3_cover_1 : (-14424805071/100000000000 : ℝ) ≤ wedgeExp a31 a31 ct31 ∧ wedgeExp a31 a31 ct31 ≤ (-5769922023/40000000000 : ℝ) := by
  have h := k3_cover_1_l
  unfold wedgeExp
  constructor <;> linarith [h.1, h.2]

lemma k3_cover_1_arg : wedgeArg a31 a31 ct31 < 1 := by
  have h := k3_cover_1_l_x
  linarith [h.1]

lemma k3_wl_1_l_x : (82780606365583/100000000000000 : ℝ) ≤ (1 - wedgeArg ct31 a31 a31) ∧ (1 - wedgeArg ct31 a31 a31) ≤ (5173787897849/6250000000000 : ℝ) := by
    have hs := ct31_sq
    have hl := ct31_lb
    have hu := ct31_ub
    unfold wedgeArg
    unfold a31
    constructor
    · have : (ct31^2 + ((173803/500000 : ℝ))^2 - 2*ct31*((173803/500000 : ℝ))*((173803/500000 : ℝ))) / (1 - ((173803/500000 : ℝ))^2) ≤ 1 - (82780606365583/100000000000000 : ℝ) := by
        rw [div_le_iff₀ (by norm_num)]; nlinarith
      linarith
    · have : 1 - (5173787897849/6250000000000 : ℝ) ≤ (ct31^2 + ((173803/500000 : ℝ))^2 - 2*ct31*((173803/500000 : ℝ))*((173803/500000 : ℝ))) / (1 - ((173803/500000 : ℝ))^2) := by
        rw [le_div_iff₀ (by norm_num)]; nlinarith
      linarith

lemma k3_wl_1_l : (-2726352787/10000000000 : ℝ) ≤ Real.logb 2 ((1 - wedgeArg ct31 a31 a31)) ∧ Real.logb 2 ((1 - wedgeArg ct31 a31 a31)) ≤ (-5452705569/20000000000 : ℝ) := by
  have hx := k3_wl_1_l_x
  exact logb2_enc (x := (1 - wedgeArg ct31 a31 a31)) (xl := (82780606365583/100000000000000 : ℝ)) (xu := (5173787897849/6250000000000 : ℝ)) (-2726352787/10000000000 : ℝ) (-5452705569/20000000000 : ℝ) (-4724409367/25000000000 : ℝ) (-3779527493/20000000000 : ℝ) hx.1 hx.2
    (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Llo, Lhi]) (by norm_num [Llo, Lhi])

lemma k3_wl_1 : (-2726352787/20000000000 : ℝ) ≤ wedgeExp ct31 a31 a31 ∧ wedgeExp ct31 a31 a31 ≤ (-5452705569/40000000000 : ℝ) := by
  have h := k3_wl_1_l
  unfold wedgeExp
  constructor <;> linarith [h.1, h.2]

lemma k3_wl_1_arg : wedgeArg ct31 a31 a31 < 1 := by
  have h := k3_wl_1_l_x
  linarith [h.1]

lemma k3_capA_a32_l_x : (51097818039/62500000000 : ℝ) ≤ (1 - ((106781/250000 : ℝ))^2) ∧ (1 - ((106781/250000 : ℝ))^2) ≤ (51097818039/62500000000 : ℝ) := by
    constructor <;> norm_num

lemma k3_capA_a32_l : (-1816215643/6250000000 : ℝ) ≤ Real.logb 2 ((1 - ((106781/250000 : ℝ))^2)) ∧ Real.logb 2 ((1 - ((106781/250000 : ℝ))^2)) ≤ (-14529725131/50000000000 : ℝ) := by
  have hx := k3_capA_a32_l_x
  exact logb2_enc (x := (1 - ((106781/250000 : ℝ))^2)) (xl := (51097818039/62500000000 : ℝ)) (xu := (51097818039/62500000000 : ℝ)) (-1816215643/6250000000 : ℝ) (-14529725131/50000000000 : ℝ) (-5035619007/25000000000 : ℝ) (-805699041/4000000000 : ℝ) hx.1 hx.2
    (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Llo, Lhi]) (by norm_num [Llo, Lhi])

lemma k3_capA_a32 : (-1816215643/12500000000 : ℝ) ≤ capExp a32 ∧ capExp a32 ≤ (-14529725131/100000000000 : ℝ) := by
  have h := k3_capA_a32_l
  have e : capExp a32 = (1/2) * Real.logb 2 (1 - ((106781/250000 : ℝ))^2) := by
    unfold capExp a32; norm_num
  rw [e]; constructor <;> linarith [h.1, h.2]

lemma k3_cover_2_l_x : (38434090072477/50000000000000 : ℝ) ≤ (1 - wedgeArg a32 a32 ct32) ∧ (1 - wedgeArg a32 a32 ct32) ≤ (240213062953/312500000000 : ℝ) := by
    have hs := ct32_sq
    have hl := ct32_lb
    have hu := ct32_ub
    unfold wedgeArg
    rw [hs]
    unfold a32
    constructor
    · have : (((106781/250000 : ℝ))^2 + ((106781/250000 : ℝ))^2 - 2*((106781/250000 : ℝ))*((106781/250000 : ℝ))*ct32) / (1 - ((1/3 : ℝ))) ≤ 1 - (38434090072477/50000000000000 : ℝ) := by
        rw [div_le_iff₀ (by norm_num)]; nlinarith
      linarith
    · have : 1 - (240213062953/312500000000 : ℝ) ≤ (((106781/250000 : ℝ))^2 + ((106781/250000 : ℝ))^2 - 2*((106781/250000 : ℝ))*((106781/250000 : ℝ))*ct32) / (1 - ((1/3 : ℝ))) := by
        rw [le_div_iff₀ (by norm_num)]; nlinarith
      linarith

lemma k3_cover_2_l : (-37954158201/100000000000 : ℝ) ≤ Real.logb 2 ((1 - wedgeArg a32 a32 ct32)) ∧ Real.logb 2 ((1 - wedgeArg a32 a32 ct32)) ≤ (-4744269771/12500000000 : ℝ) := by
  have hx := k3_cover_2_l_x
  exact logb2_enc (x := (1 - wedgeArg a32 a32 ct32)) (xl := (38434090072477/50000000000000 : ℝ)) (xu := (240213062953/312500000000 : ℝ)) (-37954158201/100000000000 : ℝ) (-4744269771/12500000000 : ℝ) (-26307817737/100000000000 : ℝ) (-13153908867/50000000000 : ℝ) hx.1 hx.2
    (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Llo, Lhi]) (by norm_num [Llo, Lhi])

lemma k3_cover_2 : (-37954158201/200000000000 : ℝ) ≤ wedgeExp a32 a32 ct32 ∧ wedgeExp a32 a32 ct32 ≤ (-4744269771/25000000000 : ℝ) := by
  have h := k3_cover_2_l
  unfold wedgeExp
  constructor <;> linarith [h.1, h.2]

lemma k3_cover_2_arg : wedgeArg a32 a32 ct32 < 1 := by
  have h := k3_cover_2_l_x
  linarith [h.1]

lemma k3_wl_2_l_x : (15670144843213/25000000000000 : ℝ) ≤ (1 - wedgeArg ct32 a32 a32) ∧ (1 - wedgeArg ct32 a32 a32) ≤ (62680579372857/100000000000000 : ℝ) := by
    have hs := ct32_sq
    have hl := ct32_lb
    have hu := ct32_ub
    unfold wedgeArg
    unfold a32
    constructor
    · have : (ct32^2 + ((106781/250000 : ℝ))^2 - 2*ct32*((106781/250000 : ℝ))*((106781/250000 : ℝ))) / (1 - ((106781/250000 : ℝ))^2) ≤ 1 - (15670144843213/25000000000000 : ℝ) := by
        rw [div_le_iff₀ (by norm_num)]; nlinarith
      linarith
    · have : 1 - (62680579372857/100000000000000 : ℝ) ≤ (ct32^2 + ((106781/250000 : ℝ))^2 - 2*ct32*((106781/250000 : ℝ))*((106781/250000 : ℝ))) / (1 - ((106781/250000 : ℝ))^2) := by
        rw [le_div_iff₀ (by norm_num)]; nlinarith
      linarith

lemma k3_wl_2_l : (-67390958009/100000000000 : ℝ) ≤ Real.logb 2 ((1 - wedgeArg ct32 a32 a32)) ∧ Real.logb 2 ((1 - wedgeArg ct32 a32 a32)) ≤ (-13478191591/20000000000 : ℝ) := by
  have hx := k3_wl_2_l_x
  exact logb2_enc (x := (1 - wedgeArg ct32 a32 a32)) (xl := (15670144843213/25000000000000 : ℝ)) (xu := (62680579372857/100000000000000 : ℝ)) (-67390958009/100000000000 : ℝ) (-13478191591/20000000000 : ℝ) (-46711852521/100000000000 : ℝ) (-23355926259/50000000000 : ℝ) hx.1 hx.2
    (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [expSum, expErr, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Llo, Lhi]) (by norm_num [Llo, Lhi])

lemma k3_wl_2 : (-67390958009/200000000000 : ℝ) ≤ wedgeExp ct32 a32 a32 ∧ wedgeExp ct32 a32 a32 ≤ (-13478191591/40000000000 : ℝ) := by
  have h := k3_wl_2_l
  unfold wedgeExp
  constructor <;> linarith [h.1, h.2]

lemma k3_wl_2_arg : wedgeArg ct32 a32 a32 < 1 := by
  have h := k3_wl_2_l_x
  linarith [h.1]


/-! ## Memory -/

lemma ct_mem_facts : True := trivial


lemma memExp4_main_enc : (10342157149/60000000000 : ℝ) ≤ memExp4 ct1 ct2 ct3 ∧ memExp4 ct1 ct2 ct3 ≤ (5171078579/30000000000 : ℝ) := by
  have h1 := main_capT1; have h2 := main_capT2; have h3 := main_capT3
  unfold memExp4
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- Memory exponent of the written proof: `0.172368 < m < 0.172370` (README Theorem 1.1, part 1). -/
theorem memExp4_enclosure : (0.172368 : ℝ) < memExp4 ct1 ct2 ct3 ∧ memExp4 ct1 ct2 ct3 < 0.172370 := by
  have h := memExp4_main_enc
  constructor <;> linarith [h.1, h.2]

lemma memExp4_k3_enc : True := trivial

/-! ## The quantities of README Section 2 at the configuration -/

lemma ell4_enclosure : (2642514531/20000000000 : ℝ) ≤ ell4 cfg4 ∧ ell4 cfg4 ≤ (5285029091/40000000000 : ℝ) := by
  have hm := memExp4_main_enc
  have h0 := main_capA_a1; have h1 := main_capA_a2; have h2 := main_capA_a3; have h3 := main_cover_1; have h4 := main_cover_2; have h5 := main_cover_3
  unfold ell4 cfg4; dsimp only
  constructor <;> linarith [hm.1, hm.2, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]

lemma sols4_enclosure : (193169081/4800000000 : ℝ) ≤ sols4 (memExp4 ct1 ct2 ct3) cfg4 ∧ sols4 (memExp4 ct1 ct2 ct3) cfg4 ≤ (482922713/12000000000 : ℝ) := by
  have hm := memExp4_main_enc
  have h0 := main_capA_a1; have h1 := main_capA_a2; have h2 := main_capA_a3; have h3 := main_cover_1; have h4 := main_cover_2; have h5 := main_cover_3
  unfold sols4 ell4 cfg4; dsimp only
  constructor <;> linarith [hm.1, hm.2, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]

lemma T0_enclosure : (5709284647/18750000000 : ℝ) ≤ T0f (memExp4 ct1 ct2 ct3) cfg4 ∧ T0f (memExp4 ct1 ct2 ct3) cfg4 ≤ (4567427723/15000000000 : ℝ) := by
  have hm := memExp4_main_enc
  have h0 := main_capA_a1; have h1 := main_capA_a2; have h2 := main_capA_a3; have h3 := main_cover_1; have h4 := main_cover_2; have h5 := main_cover_3
  unfold T0f cfg4; dsimp only
  constructor <;> linarith [hm.1, hm.2, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]

lemma T1_enclosure : (81874228699/300000000000 : ℝ) ≤ T1f (memExp4 ct1 ct2 ct3) cfg4 ∧ T1f (memExp4 ct1 ct2 ct3) cfg4 ≤ (163748457623/600000000000 : ℝ) := by
  have hm := memExp4_main_enc
  have h0 := main_capA_a1; have h1 := main_capA_a2; have h2 := main_capA_a3; have h3 := main_cover_1; have h4 := main_cover_2; have h5 := main_cover_3; have h6 := main_wl_1; have h7 := main_wl_2; have h8 := main_wl_3
  unfold T1f cfg4; dsimp only
  constructor <;> linarith [hm.1, hm.2, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2, h7.1, h7.2, h8.1, h8.2]

lemma c2_enclosure : (1894867459/120000000000 : ℝ) ≤ c2f (memExp4 ct1 ct2 ct3) cfg4 ∧ c2f (memExp4 ct1 ct2 ct3) cfg4 ≤ (9474337379/600000000000 : ℝ) := by
  have hm := memExp4_main_enc
  have h1 := main_capA_a2; have h2 := main_capA_a3; have h3 := main_wl_2
  constructor
  · have := c2f_ge (C := cfg4) (m := memExp4 ct1 ct2 ct3)
    have e : ((memExp4 ct1 ct2 ct3) + capExp cfg4.a2) / 2 ≥ (1894867459/120000000000 : ℝ) := by
      unfold cfg4; dsimp only; linarith [hm.1, hm.2, h1.1, h1.2]
    linarith
  · have := c2f_le (C := cfg4) (m := memExp4 ct1 ct2 ct3) (X := 0) (Y := (9474337379/300000000000 : ℝ)) (by unfold cfg4; dsimp only; linarith [hm.1, hm.2, h3.1, h3.2]) (le_refl _)
      (by unfold cfg4; dsimp only; linarith [hm.1, hm.2, h1.1, h1.2]) (by unfold cfg4; dsimp only; linarith [hm.1, hm.2, h2.1, h2.2])
    linarith


lemma chain4_main : chain4 ct1 ct2 ct3 := by
  have hr : Real.sqrt (3 / 2) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  have hrp : 0 < Real.sqrt (3 / 2) := Real.sqrt_pos.2 (by norm_num)
  have h6 : Real.sqrt 6 = 2 * Real.sqrt (3 / 2) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]; nlinarith
  have h38 : Real.sqrt (3 / 8) = 3 / (4 * Real.sqrt (3 / 2)) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
    field_simp; nlinarith
  have s1 : stepB 1 ct1 = 3 / 2 := by simp [stepB, ct1]; norm_num
  have s2 : stepB (3 / 2) ct2 = 3 / 2 := by
    unfold stepB ct2; rw [h6]; field_simp; nlinarith
  have s3 : stepB (3 / 2) ct3 = 1 := by
    unfold stepB ct3; rw [h38]; field_simp; nlinarith
  unfold chain4
  rw [s1, s2, s3]
  exact ⟨by norm_num, by norm_num, by norm_num, le_refl _⟩

lemma valid4_main : Valid4 (memExp4 ct1 ct2 ct3) cfg4 := by
  have hm := memExp4_main_enc
  have hS := sols4_enclosure; have hT1 := T1_enclosure
  have w2 := main_wl_2
  have ca1 := main_capA_a1; have ca2 := main_capA_a2; have ca3 := main_capA_a3
  have w1 := main_wl_1
  have g1 := main_cover_1_l_x; have g2 := main_cover_2_l_x; have g3 := main_cover_3_l_x
  have v1 := main_wl_1_l_x; have v2 := main_wl_2_l_x; have v3 := main_wl_3_l_x
  have c1 := ct1_pos; have c2 := ct2_pos; have c3 := ct3_pos
  have d1 := ct2_ub; have d2 := ct3_ub
  have e1 : ct1 < 1 := by unfold ct1; norm_num
  have e2 : ct2 < 1 := by linarith
  have e3 : ct3 < 1 := by linarith
  unfold Valid4
  simp only [cfg4_t1, cfg4_t2, cfg4_t3, cfg4_a1, cfg4_a2, cfg4_a3]
  refine ⟨by unfold a1; norm_num, by unfold a2; norm_num, by unfold a3; norm_num, ⟨c1, e1⟩, ⟨c2, e2⟩, ⟨c3, e3⟩,
    main_cover_1_arg, main_cover_2_arg, main_cover_3_arg, main_wl_1_arg, main_wl_2_arg, main_wl_3_arg,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, chain4_main⟩
  all_goals linarith [hm.1, hm.2, ca1.1, ca1.2, ca2.1, ca2.2, ca3.1, ca3.2, w1.1, w1.2, w2.1, w2.2, hS.1, hS.2, hT1.1, hT1.2]


/-- `time4` at the configuration of the written proof lies in `[0.3044949, 0.3044954]`. -/
theorem time4_enclosure : (0.3044949 : ℝ) ≤ time4 (memExp4 ct1 ct2 ct3) cfg4 ∧ time4 (memExp4 ct1 ct2 ct3) cfg4 ≤ 0.3044954 := by
  have hm := memExp4_main_enc
  have he := ell4_enclosure; have h0 := T0_enclosure; have h1 := T1_enclosure; have hc := c2_enclosure
  have hs := sols4_enclosure
  unfold time4
  constructor
  · apply timeF_ge
    linarith [hm.1, hm.2, he.1, he.2, h1.1, h1.2, hc.1, hc.2]
  · apply timeF_le
    · linarith [hm.1, hm.2, he.1, he.2]
    · linarith [hm.1, hm.2, he.1, he.2, h0.1, h0.2]
    · linarith [hm.1, hm.2, he.1, he.2, h1.1, h1.2, hc.1, hc.2]

/-- Time exponent `t <= 0.3045` at memory `0.172369` (README Theorem 1.1, part 1). -/
theorem time4_upper : time4 (memExp4 ct1 ct2 ct3) cfg4 ≤ 0.3045 := by
  have h := time4_enclosure
  linarith [h.2]

/-- The new time is below the previous best `0.3178` ([2, Table 3]) at the same memory. -/
theorem time4_lt_previous : time4 (memExp4 ct1 ct2 ct3) cfg4 < 0.3178 := by
  have h := time4_upper
  linarith

/-- The ingredients of the optimum: `l = 0.132126`, `S = 0.040244` (README Section 2). -/
theorem ingredients_enclosure :
    (0.132125 : ℝ) < ell4 cfg4 ∧ ell4 cfg4 < 0.132127 ∧
    (0.040243 : ℝ) < sols4 (memExp4 ct1 ct2 ct3) cfg4 ∧ sols4 (memExp4 ct1 ct2 ct3) cfg4 < 0.040245 := by
  have h := ell4_enclosure; have h2 := sols4_enclosure
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h.1, h.2, h2.1, h2.2]


/-! ## A worse configuration (non-vacuity: the bound is not automatic) -/

lemma bad_facts_ell : (9210525099/100000000000 : ℝ) ≤ ell4 cfgBad ∧ ell4 cfgBad ≤ (9210525151/100000000000 : ℝ) := by
  have h1 := bad_capA_ab; have h2 := bad_cover_1; have h3 := bad_cover_2; have h4 := bad_cover_3; have h5 := bad_wl_1; have h6 := bad_wl_2; have hm := memExp4_main_enc
  unfold ell4; simp only [cfgBad_t1, cfgBad_t2, cfgBad_t3, cfgBad_a1, cfgBad_a2, cfgBad_a3]
  constructor <;> linarith [hm.1, hm.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]

lemma bad_facts_T1 : (152433597029/600000000000 : ℝ) ≤ T1f (memExp4 ct1 ct2 ct3) cfgBad ∧ T1f (memExp4 ct1 ct2 ct3) cfgBad ≤ (76216798633/300000000000 : ℝ) := by
  have h1 := bad_capA_ab; have h2 := bad_cover_1; have h3 := bad_cover_2; have h4 := bad_cover_3; have h5 := bad_wl_1; have h6 := bad_wl_2; have hm := memExp4_main_enc
  unfold T1f; simp only [cfgBad_t1, cfgBad_t2, cfgBad_t3, cfgBad_a1, cfgBad_a2, cfgBad_a3]
  constructor <;> linarith [hm.1, hm.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]

/-- A bucket configuration with all `cos a_i = 3/10` is valid for the formula but its time exceeds `0.31`,
so the bound `0.3045` is a property of the optimized configuration. -/
theorem time4_bad_ge : (0.31 : ℝ) ≤ time4 (memExp4 ct1 ct2 ct3) cfgBad := by
  have hl := bad_facts_ell; have h1 := bad_facts_T1
  have h1 := bad_capA_ab; have h2 := bad_cover_1; have h3 := bad_cover_2; have h4 := bad_cover_3; have h5 := bad_wl_1; have h6 := bad_wl_2; have hm := memExp4_main_enc
  unfold time4
  apply timeF_ge
  have hc := c2f_ge (C := cfgBad) (m := memExp4 ct1 ct2 ct3)
  simp only [cfgBad_a2] at hc
  linarith [hm.1, hm.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2, hl.1, hl.2, h1.1, h1.2]

theorem valid4_bad : Valid4 (memExp4 ct1 ct2 ct3) cfgBad := by
  have hl := bad_facts_ell; have h1 := bad_facts_T1
  have h1 := bad_capA_ab; have h2 := bad_cover_1; have h3 := bad_cover_2; have h4 := bad_cover_3; have h5 := bad_wl_1; have h6 := bad_wl_2; have hm := memExp4_main_enc
  have c1 := ct1_pos; have c2 := ct2_pos; have c3 := ct3_pos
  have d1 := ct2_ub; have d2 := ct3_ub
  have e1 : ct1 < 1 := by unfold ct1; norm_num
  have e2 : ct2 < 1 := by linarith
  have e3 : ct3 < 1 := by linarith
  unfold Valid4 sols4 T1f
  simp only [cfgBad_t1, cfgBad_t2, cfgBad_t3, cfgBad_a1, cfgBad_a2, cfgBad_a3]
  unfold sols4 T1f at *
  refine ⟨by unfold ab; norm_num, by unfold ab; norm_num, by unfold ab; norm_num, ⟨c1, e1⟩, ⟨c2, e2⟩, ⟨c3, e3⟩,
    bad_cover_1_arg, bad_cover_2_arg, bad_cover_3_arg, bad_wl_1_arg, bad_wl_2_arg, bad_wl_3_arg,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, chain4_main⟩
  all_goals linarith [hm.1, hm.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2, hl.1, hl.2, h1.1, h1.2]

theorem time4_bad_not_le : ¬ time4 (memExp4 ct1 ct2 ct3) cfgBad ≤ 0.3045 := by
  have := time4_bad_ge
  intro h; linarith


/-! ## The same formula for k = 3 (equation (4) of [1]) -/

/-- A configuration of the 3-tuple chain. -/
structure Cfg3 where
  t1 : ℝ
  t2 : ℝ
  a1 : ℝ
  a2 : ℝ

/-- Memory exponent for `k = 3`: `m = -(p(t1) + p(t2)) / 2`. -/
def memExp3 (t1 t2 : ℝ) : ℝ := -(capExp t1 + capExp t2) / 2

def ell3 (C : Cfg3) : ℝ :=
  (capExp C.a1 - wedgeExp C.a1 C.a1 C.t1) + (capExp C.a2 - wedgeExp C.a2 C.a2 C.t2)

/-- Time exponent of the 3-tuple nested search: the last level has completion cost `(m + p(a2)) / 2`. -/
def time3 (m : ℝ) (C : Cfg3) : ℝ :=
  timeF (ell3 C) m (2 * m + capExp C.a1) (2 * m + wedgeExp C.t1 C.a1 C.a1) ((m + capExp C.a2) / 2)

def cfg3 : Cfg3 := ⟨ct31, ct32, a31, a32⟩
lemma cfg3_t1 : cfg3.t1 = ct31 := rfl
lemma cfg3_t2 : cfg3.t2 = ct32 := rfl
lemma cfg3_a1 : cfg3.a1 = a31 := rfl
lemma cfg3_a2 : cfg3.a2 = a32 := rfl


lemma memExp3_enc : (9436093773/50000000000 : ℝ) ≤ memExp3 ct31 ct32 ∧ memExp3 ct31 ct32 ≤ (75488750249/400000000000 : ℝ) := by
  have h1 := k3_capT1; have h2 := k3_capT2
  unfold memExp3
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma ell3_enc : (4791433893/50000000000 : ℝ) ≤ ell3 cfg3 ∧ ell3 cfg3 ≤ (19165735677/200000000000 : ℝ) := by
  have h1 := k3_capT1; have h2 := k3_capT2; have g1 := k3_capA_a31; have g2 := k3_capA_a32; have c1 := k3_cover_1; have c2 := k3_cover_2; have w1 := k3_wl_1
  unfold ell3; simp only [cfg3_t1, cfg3_t2, cfg3_a1, cfg3_a2]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, g1.1, g1.2, g2.1, g2.2, c1.1, c1.2, c2.1, c2.2, w1.1, w1.2]

/-- The formula reproduces the exponent `0.284551` of [1] for `k = 3`, up to the sixth decimal. -/
theorem time3_reproduces :
    (0.2845506 : ℝ) ≤ time3 (memExp3 ct31 ct32) cfg3 ∧ time3 (memExp3 ct31 ct32) cfg3 ≤ 0.2845510 := by
  have hm := memExp3_enc; have he := ell3_enc
  have h1 := k3_capT1; have h2 := k3_capT2; have g1 := k3_capA_a31; have g2 := k3_capA_a32; have c1 := k3_cover_1; have c2 := k3_cover_2; have w1 := k3_wl_1
  unfold time3
  simp only [cfg3_t1, cfg3_t2, cfg3_a1, cfg3_a2]
  constructor
  · apply timeF_ge0
    linarith [hm.1, hm.2, he.1, he.2, h1.1, h1.2, h2.1, h2.2, g1.1, g1.2, g2.1, g2.2, c1.1, c1.2, c2.1, c2.2, w1.1, w1.2]
  · apply timeF_le
    · linarith [hm.1, hm.2, he.1, he.2]
    · linarith [hm.1, hm.2, he.1, he.2, h1.1, h1.2, h2.1, h2.2, g1.1, g1.2, g2.1, g2.2, c1.1, c1.2, c2.1, c2.2, w1.1, w1.2]
    · linarith [hm.1, hm.2, he.1, he.2, h1.1, h1.2, h2.1, h2.2, g1.1, g1.2, g2.1, g2.2, c1.1, c1.2, c2.1, c2.2, w1.1, w1.2]


/-! ## Theorem 1, part 1 -/

/-- **Theorem 1.1 (heuristic), memory and time of 4-tuple sieving.** Assuming the cost formula of the nested
search (`NestedSearchCost4`, [1, Sec. 2.3.3, 3.3, 4]): the minimal 4-tuple memory has exponent
`m = 0.172369 +- 1e-6` (`0.172368 < m < 0.172370`) and the sieve runs in time exponent `0.3045`. -/
theorem theorem1_part1 (Runs : ℝ → ℝ → Prop) (h : NestedSearchCost4 Runs) (hmono : RunsMono Runs) :
    ((0.172368 : ℝ) < memExp4 ct1 ct2 ct3 ∧ memExp4 ct1 ct2 ct3 < 0.172370) ∧
      Runs (memExp4 ct1 ct2 ct3) 0.3045 := by
  refine ⟨memExp4_enclosure, ?_⟩
  have h1 : Runs (memExp4 ct1 ct2 ct3) (time4 (memExp4 ct1 ct2 ct3) cfg4) := h cfg4 valid4_main
  exact hmono _ _ _ h1 time4_upper

/-! ## Non-vacuity -/

/-- The canonical model: `Runs m t` holds when a valid configuration with memory `m` has time at most `t`. -/
def canonRuns (m t : ℝ) : Prop :=
  ∃ C : Cfg4, Valid4 (memExp4 C.t1 C.t2 C.t3) C ∧ memExp4 C.t1 C.t2 C.t3 = m ∧
    time4 (memExp4 C.t1 C.t2 C.t3) C ≤ t

/-- The hypothesis `NestedSearchCost4` is satisfiable (by the canonical model, which is monotone), and it is not
trivially true: it fails for the model with `Runs = False`, because a valid configuration exists. -/
theorem NestedSearchCost4_content :
    (NestedSearchCost4 canonRuns ∧ RunsMono canonRuns) ∧ ¬ NestedSearchCost4 (fun _ _ => False) := by
  refine ⟨⟨fun C hC => ⟨C, hC, rfl, le_refl _⟩, ?_⟩, ?_⟩
  · rintro m t t' ⟨C, hC, hm, ht⟩ htt
    exact ⟨C, hC, hm, le_trans ht htt⟩
  · intro h
    exact h cfg4 valid4_main

/-- Without the hypothesis the conclusion can fail: a monotone model that does not run the sieve at all. -/
theorem theorem1_part1_needs_hypothesis :
    ∃ Runs : ℝ → ℝ → Prop, RunsMono Runs ∧ ¬ Runs (memExp4 ct1 ct2 ct3) 0.3045 :=
  ⟨fun _ _ => False, fun _ _ _ h _ => h, fun h => h⟩

/-- The conclusion of the theorem for the canonical model, as an instance of the hypotheses. -/
theorem theorem1_part1_instance :
    ((0.172368 : ℝ) < memExp4 ct1 ct2 ct3 ∧ memExp4 ct1 ct2 ct3 < 0.172370) ∧
      canonRuns (memExp4 ct1 ct2 ct3) 0.3045 :=
  theorem1_part1 canonRuns NestedSearchCost4_content.1.1 NestedSearchCost4_content.1.2

end

#print axioms memExp4_enclosure
#print axioms time4_enclosure
#print axioms time4_upper
#print axioms time4_lt_previous
#print axioms ingredients_enclosure
#print axioms valid4_main
#print axioms time4_bad_ge
#print axioms valid4_bad
#print axioms time3_reproduces
#print axioms theorem1_part1
#print axioms NestedSearchCost4_content
#print axioms theorem1_part1_needs_hypothesis
#print axioms theorem1_part1_instance
#print axioms memExp4_eq_sin
#print axioms chain_count

end TupB
