import Mathlib
/-! # cap and wedge exponents of [1] and the cost formula

Sources. [1] = Engelberts, Chen, Gilani, van Hoof, Jeffery, de Wolf, arXiv:2510.08473 (Lemmas 2.7, 2.8, Section 2.3.3,
Section 3.3, Section 4, eq. (4), Theorem 3.1). README of the README, sections 1 and 2.

STATEMENTS:
* `capExp`, `wedgeExp` : exponents (log2 / d) of the cap p(a) and the wedge W(a,b|t) of [1, Lemmas 2.7, 2.8].
* `timeExp k m ts as` : the cost formula of README Section 2 for general k, with the recursion `ccR` for c_i.
* `NestedSearchCost alg` : hypothesis (def : Prop), cost of the nested two-oracle search of [1, Sec 2.3.3, 3.3, 4]
  is the formula on valid configurations.
* `theorem time_k4_le` : k = 4, cos t = (1/4, 1/sqrt 6, sqrt(3/8)), cos a = (0.232941, 0.421080, 0.421080): time <= 0.3045.
* `theorem mem_k4` : m = -sum log2 sin t_i / 3 is within 1e-6 of 0.172369.
* `theorem time_k3_content` : same formula at k = 3 gives 0.284551 (+-1e-6) of [1].
* `theorem time_k4_content_fail` : another configuration of the same k = 4 formula exceeds 0.3045.
* monotonicity: `capExp_antitoneOn`, `wedgeExp_mono_g`, `ccR_mono`, `cLevel_mono`.

The relation between volumes of caps and wedges on the sphere and these exponents is the content of [1, Lemmas 2.7,
2.8] and enters through `NestedSearchCost`, never as an axiom. -/
namespace TupA
open Real Finset

/-- Cap exponent p(a) with cos a = c ([1, Lemma 2.7]): (1/2) log2 (1 - c^2). -/
noncomputable def capExp (c : ℝ) : ℝ := (1 / 2) * logb 2 (1 - c ^ 2)

/-- Squared cosine of the angle of the ball containing the wedge ([1, Lemma 2.8]). -/
noncomputable def wedgeG (ca cb ct : ℝ) : ℝ := (ca ^ 2 + cb ^ 2 - 2 * ca * cb * ct) / (1 - ct ^ 2)

/-- Wedge exponent W(a,b|t) ([1, Lemma 2.8]); cos a, cos b, cos t given. Empty wedge: sentinel -50 (as in the scripts). -/
noncomputable def wedgeExp (ca cb ct : ℝ) : ℝ :=
  if wedgeG ca cb ct < 1 then (1 / 2) * logb 2 (1 - wedgeG ca cb ct) else -50

/-- Level data. Level i (i = 1, ..., k-1) has chain cosine `ts i` and bucket cosine `as i`. -/
noncomputable def Pl (as : ℕ → ℝ) (i : ℕ) : ℝ := capExp (as i)
/-- `W(t_i, a_i | a_i)`: good vectors in the bucket. -/
noncomputable def Wl (ts as : ℕ → ℝ) (i : ℕ) : ℝ := wedgeExp (ts i) (as i) (as i)
/-- `W(a_i, a_i | t_i)`: probability exponent that two chain elements share a centre. -/
noncomputable def Wc (ts as : ℕ → ℝ) (i : ℕ) : ℝ := wedgeExp (as i) (as i) (ts i)

/-- Completion cost recursion: `ccR m P W K r` is c_{K-r} (levels 1..K, K = k-1), c_K = (m+P_K)/2 and
c_i = max(0, m+W_i)/2 + max(m+P_i, 2 c_{i+1})/2. -/
noncomputable def ccR (m : ℝ) (P W : ℕ → ℝ) (K : ℕ) : ℕ → ℝ
  | 0 => (m + P K) / 2
  | r + 1 => max 0 (m + W (K - (r + 1))) / 2 + max (m + P (K - (r + 1))) (2 * ccR m P W K r) / 2

/-- `c_j` for levels 1..K. -/
noncomputable def cLevel (m : ℝ) (P W : ℕ → ℝ) (K j : ℕ) : ℝ := ccR m P W K (K - j)

/-- Repetitions exponent ell = sum_i (p(a_i) - W(a_i,a_i|t_i)). -/
noncomputable def ellOf (ts as : ℕ → ℝ) (K : ℕ) : ℝ := ∑ i ∈ range K, (Pl as (i + 1) - Wc ts as (i + 1))

/-- Time exponent of README Section 2 for k = K + 1:
max(ell + m, ell + S + max(T0 - S, T1 - S + 2 c_2)/2), S = m - ell, T0 = 2m + p(a_1), T1 = 2m + W(t_1,a_1|a_1). -/
noncomputable def timeExp (k : ℕ) (m : ℝ) (ts as : ℕ → ℝ) : ℝ :=
  max (ellOf ts as (k - 1) + m)
    (ellOf ts as (k - 1) + (m - ellOf ts as (k - 1)) +
      max (2 * m + Pl as 1 - (m - ellOf ts as (k - 1)))
        (2 * m + Wl ts as 1 - (m - ellOf ts as (k - 1)) + 2 * cLevel m (Pl as) (Wl ts as) (k - 1) 2) / 2)

/-- Prefix counts (log) of the chain: pairs at the right angle, then each further level. -/
noncomputable def prefL (m : ℝ) (ts as : ℕ → ℝ) : ℕ → ℝ
  | 0 => 2 * m + Wl ts as 1
  | j + 1 => prefL m ts as j + m + Wl ts as (j + 2)

/-- Validity of a configuration (the scripts reject all others): cosines in (0,1), wedges nonempty and
theta <= 2 alpha (written as t >= 2a^2 - 1), S >= 0, buckets of size >= 1, at most one completion per prefix. -/
def Valid (k : ℕ) (m : ℝ) (ts as : ℕ → ℝ) : Prop :=
  3 ≤ k ∧
  (∀ i, 1 ≤ i → i ≤ k - 1 →
    0 < as i ∧ as i < 1 ∧ 0 < ts i ∧ ts i < 1 ∧ 2 * as i ^ 2 - 1 ≤ ts i ∧
      wedgeG (as i) (as i) (ts i) < 1 ∧ wedgeG (ts i) (as i) (as i) < 1 ∧ 0 ≤ m + Pl as i) ∧
  0 ≤ m + Wl ts as 1 ∧ ellOf ts as (k - 1) ≤ m ∧
  (∀ j, j + 1 < k - 1 → m - ellOf ts as (k - 1) ≤ prefL m ts as j)

/-- [1, Sec 2.3.3, 3.3, 4] and the heuristics of [1, Sec 4]: the cost exponent of the (k-1)-level nested two-oracle
search with random product codes equals the cost formula on valid configurations (the derivation of the formula from
the algorithm is the written argument; for k = 3 it is eq. (4) of [1]). `alg k m ts as` is that cost exponent. -/
def NestedSearchCost (alg : ℕ → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ) : Prop :=
  ∀ k m ts as, Valid k m ts as → alg k m ts as = timeExp k m ts as

/-! ## Monotonicity -/

lemma capExp_nonpos {c : ℝ} (h0 : 0 ≤ c) (h1 : c < 1) : capExp c ≤ 0 := by
  unfold capExp
  have : 1 - c ^ 2 ≤ 1 := by nlinarith
  have hp : 0 < 1 - c ^ 2 := by nlinarith
  have := Real.logb_nonpos (b := 2) (by norm_num) hp.le this
  linarith

lemma capExp_antitoneOn : AntitoneOn capExp (Set.Ico (0 : ℝ) 1) := by
  intro x hx y hy hxy
  unfold capExp
  have hy' : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have : 1 - y ^ 2 ≤ 1 - x ^ 2 := by nlinarith [hx.1]
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hy' this
  linarith

/-- The wedge exponent is decreasing in the squared cosine g of the enclosing ball. -/
lemma wedgeExp_mono_g {g g' : ℝ} (hg : g ≤ g') (h' : g' < 1) :
    (1 / 2) * logb 2 (1 - g') ≤ (1 / 2) * logb 2 (1 - g) := by
  have hp : 0 < 1 - g' := by linarith
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hp (by linarith : 1 - g' ≤ 1 - g)
  linarith

lemma ccR_mono {m m' : ℝ} {P P' W W' : ℕ → ℝ} (hm : m ≤ m') (hP : ∀ i, P i ≤ P' i) (hW : ∀ i, W i ≤ W' i)
    (K r : ℕ) : ccR m P W K r ≤ ccR m' P' W' K r := by
  induction r with
  | zero => simp only [ccR]; linarith [hP K]
  | succ r ih =>
    simp only [ccR]
    have h1 : max 0 (m + W (K - (r + 1))) ≤ max 0 (m' + W' (K - (r + 1))) :=
      max_le_max le_rfl (by linarith [hW (K - (r + 1))])
    have h2 : max (m + P (K - (r + 1))) (2 * ccR m P W K r) ≤
        max (m' + P' (K - (r + 1))) (2 * ccR m' P' W' K r) :=
      max_le_max (by linarith [hP (K - (r + 1))]) (by linarith)
    linarith

lemma cLevel_mono {m m' : ℝ} {P P' W W' : ℕ → ℝ} (hm : m ≤ m') (hP : ∀ i, P i ≤ P' i) (hW : ∀ i, W i ≤ W' i)
    (K j : ℕ) : cLevel m P W K j ≤ cLevel m' P' W' K j := ccR_mono hm hP hW K _

/-! ## Certified enclosures of log2 -/

/-- Partial sum of -log(1-y). -/
noncomputable def ser (y : ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, y ^ (i + 1) / (i + 1)

lemma log_one_sub_enc {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) (n : ℕ) :
    -ser y n - y ^ (n + 1) / (1 - y) ≤ Real.log (1 - y) ∧ Real.log (1 - y) ≤ -ser y n + y ^ (n + 1) / (1 - y) := by
  have hy : |y| < 1 := by rw [abs_of_nonneg h0]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hy n
  rw [abs_of_nonneg h0] at h
  have h' := abs_le.mp h
  unfold ser
  constructor <;> linarith [h'.1, h'.2]

/-- A rational enclosure of `logb 2 x` from `1 - yh <= x <= 1 - yl`, series of 20 terms and the bounds of log 2. -/
lemma logb_enc {x yl yh qL qU : ℝ} (hyl : 0 ≤ yl) (hyh : yh ≤ 1 / 2) (hll : yl ≤ yh)
    (hx1 : 1 - yh ≤ x) (hx2 : x ≤ 1 - yl) (hqL : qL ≤ 0) (hqU : qU ≤ 0)
    (hL : qL * 0.6931471803 ≤ -ser yh 20 - yh ^ 21 / (1 - yh))
    (hU : -ser yl 20 + yl ^ 21 / (1 - yl) ≤ qU * 0.6931471808) :
    qL ≤ logb 2 x ∧ logb 2 x ≤ qU := by
  have hx0 : 0 < x := by linarith
  have l2a := Real.log_two_gt_d9
  have l2b := Real.log_two_lt_d9
  have a1 := (log_one_sub_enc (y := yh) (by linarith) hyh 20).1
  have a2 := (log_one_sub_enc (y := yl) hyl (by linarith) 20).2
  have b1 : Real.log (1 - yh) ≤ Real.log x := Real.log_le_log (by linarith) hx1
  have b2 : Real.log x ≤ Real.log (1 - yl) := Real.log_le_log hx0 hx2
  have hlg : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold logb
  constructor
  · rw [le_div_iff₀ hlg]; nlinarith
  · rw [div_le_iff₀ hlg]; nlinarith


lemma capExp_enc {c yl yh eL eU : ℝ} (hyl : 0 ≤ yl) (hyh : yh ≤ 1 / 2) (hll : yl ≤ yh)
    (h1 : c ^ 2 ≤ yh) (h2 : yl ≤ c ^ 2) (hqL : eL ≤ 0) (hqU : eU ≤ 0)
    (hL : (2 * eL) * 0.6931471803 ≤ -ser yh 20 - yh ^ 21 / (1 - yh))
    (hU : -ser yl 20 + yl ^ 21 / (1 - yl) ≤ (2 * eU) * 0.6931471808) :
    eL ≤ capExp c ∧ capExp c ≤ eU := by
  have := logb_enc (x := 1 - c ^ 2) (qL := 2 * eL) (qU := 2 * eU) hyl hyh hll (by linarith) (by linarith)
    (by linarith) (by linarith) hL hU
  unfold capExp
  constructor <;> linarith [this.1, this.2]

lemma wedgeExp_enc {ca cb ct D yl yh eL eU : ℝ} (hD : 1 - ct ^ 2 = D) (hDp : 0 < D)
    (hyl : 0 ≤ yl) (hyh : yh ≤ 1 / 2) (hll : yl ≤ yh)
    (h1 : ca ^ 2 + cb ^ 2 - 2 * ca * cb * ct ≤ yh * D) (h2 : yl * D ≤ ca ^ 2 + cb ^ 2 - 2 * ca * cb * ct)
    (hqL : eL ≤ 0) (hqU : eU ≤ 0)
    (hL : (2 * eL) * 0.6931471803 ≤ -ser yh 20 - yh ^ 21 / (1 - yh))
    (hU : -ser yl 20 + yl ^ 21 / (1 - yl) ≤ (2 * eU) * 0.6931471808) :
    eL ≤ wedgeExp ca cb ct ∧ wedgeExp ca cb ct ≤ eU := by
  have g1 : wedgeG ca cb ct ≤ yh := by unfold wedgeG; rw [hD, div_le_iff₀ hDp]; exact h1
  have g2 : yl ≤ wedgeG ca cb ct := by unfold wedgeG; rw [hD, le_div_iff₀ hDp]; exact h2
  have := logb_enc (x := 1 - wedgeG ca cb ct) (qL := 2 * eL) (qU := 2 * eU) hyl hyh hll (by linarith)
    (by linarith) (by linarith) (by linarith) hL hU
  unfold wedgeExp
  rw [if_pos (by linarith)]
  constructor <;> linarith [this.1, this.2]

lemma wedgeG_lt_one {ca cb ct D yh : ℝ} (hD : 1 - ct ^ 2 = D) (hDp : 0 < D) (hy : yh < 1)
    (h1 : ca ^ 2 + cb ^ 2 - 2 * ca * cb * ct ≤ yh * D) : wedgeG ca cb ct < 1 := by
  have g1 : wedgeG ca cb ct ≤ yh := by unfold wedgeG; rw [hD, div_le_iff₀ hDp]; exact h1
  linarith


/-! ## The configurations -/

/-- Chain cosines of the minimal 4-tuple memory: (1/4, 1/sqrt 6, sqrt (3/8)). -/
noncomputable def ts4 : ℕ → ℝ | 1 => 1 / 4 | 2 => Real.sqrt (1 / 6) | 3 => Real.sqrt (3 / 8) | _ => 0
/-- Bucket cosines (rounded to 1e-6) of the 4-tuple configuration. -/
noncomputable def as4 : ℕ → ℝ | 1 => 0.232941 | 2 => 0.42108 | 3 => 0.42108 | _ => 0
/-- Chain cosines of the 3-tuple configuration of [1, proof of Theorem 3.1]: (1/3, 1/sqrt 3). -/
noncomputable def ts3 : ℕ → ℝ | 1 => 1 / 3 | 2 => Real.sqrt (1 / 3) | _ => 0
/-- Bucket cosines of [1, Theorem 3.1]. -/
noncomputable def as3 : ℕ → ℝ | 1 => 0.347606 | 2 => 0.427124 | _ => 0

/-! ## Numerical enclosures -/

lemma k4_P1 : (-0.04024341:ℝ) ≤ Pl as4 1 ∧ Pl as4 1 ≤ (-0.04024338:ℝ) := by
  have h := capExp_enc (c := as4 1) (yl := (0.054261509481:ℝ)) (yh := (0.054261509481:ℝ)) (eL := (-0.04024341:ℝ)) (eU := (-0.04024338:ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by simp [as4]; norm_num) (by simp [as4]; norm_num)
    (by norm_num) (by norm_num) (by simp only [ser, sum_range_succ]; norm_num) (by simp only [ser, sum_range_succ]; norm_num)
  simpa [Pl] using h

lemma k4_Wl1 : (-0.07182449:ℝ) ≤ Wl ts4 as4 1 ∧ Wl ts4 as4 1 ≤ (-0.07182446:ℝ) := by
  have e : ts4 1 = (0.25:ℝ) := by norm_num [ts4]
  have t2 : ts4 1 ^ 2 = (0.0625:ℝ) := by rw [e]; norm_num
  have tl := e.ge
  have th := e.le
  have ha : as4 1 = (0.232941:ℝ) := by simp [as4]
  have h := wedgeExp_enc (ca := ts4 1) (cb := as4 1) (ct := as4 1) (D := (0.945738490519:ℝ)) (yl := (0.094773296888:ℝ)) (yh := (0.094773296889:ℝ)) (eL := (-0.07182449:ℝ)) (eU := (-0.07182446:ℝ))
    (by rw [ha]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [ha] <;> nlinarith [tl, th, t2]) (by simp only [ha] <;> nlinarith [tl, th, t2])
    (by norm_num) (by norm_num) (by simp only [ser, sum_range_succ]; norm_num) (by simp only [ser, sum_range_succ]; norm_num)
  simpa [Wl] using h

lemma k4_Wc1 : (-0.06551318:ℝ) ≤ Wc ts4 as4 1 ∧ Wc ts4 as4 1 ≤ (-0.06551315:ℝ) := by
  have e : ts4 1 = (0.25:ℝ) := by norm_num [ts4]
  have t2 : ts4 1 ^ 2 = (0.0625:ℝ) := by rw [e]; norm_num
  have tl := e.ge
  have th := e.le
  have ha : as4 1 = (0.232941:ℝ) := by simp [as4]
  have h := wedgeExp_enc (ca := as4 1) (cb := as4 1) (ct := ts4 1) (D := (0.9375:ℝ)) (yl := (0.086818415169:ℝ)) (yh := (0.08681841517:ℝ)) (eL := (-0.06551318:ℝ)) (eU := (-0.06551315:ℝ))
    (by rw [t2]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [ha] <;> nlinarith [tl, th, t2]) (by simp only [ha] <;> nlinarith [tl, th, t2])
    (by norm_num) (by norm_num) (by simp only [ser, sum_range_succ]; norm_num) (by simp only [ser, sum_range_succ]; norm_num)
  simpa [Wc] using h

lemma k4_P2 : (-0.14078818:ℝ) ≤ Pl as4 2 ∧ Pl as4 2 ≤ (-0.14078815:ℝ) := by
  have h := capExp_enc (c := as4 2) (yl := (0.1773083664:ℝ)) (yh := (0.1773083664:ℝ)) (eL := (-0.14078818:ℝ)) (eU := (-0.14078815:ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by simp [as4]; norm_num) (by simp [as4]; norm_num)
    (by norm_num) (by norm_num) (by simp only [ser, sum_range_succ]; norm_num) (by simp only [ser, sum_range_succ]; norm_num)
  simpa [Pl] using h

lemma k4_Wl2 : (-0.19999469:ℝ) ≤ Wl ts4 as4 2 ∧ Wl ts4 as4 2 ≤ (-0.19999465:ℝ) := by
  have e : ts4 2 = Real.sqrt (1/6:ℝ) := rfl
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ (1/6:ℝ) by norm_num)
  have hn := Real.sqrt_nonneg (1/6:ℝ)
  have t2 : ts4 2 ^ 2 = (1/6:ℝ) := by rw [e]; exact hs
  have tl : (0.40824829:ℝ) ≤ ts4 2 := by rw [e]; nlinarith
  have th : ts4 2 ≤ (0.4082483:ℝ) := by rw [e]; nlinarith
  have ha : as4 2 = (0.42108:ℝ) := by simp [as4]
  have h := wedgeExp_enc (ca := ts4 2) (cb := as4 2) (ct := as4 2) (D := (0.8226916336:ℝ)) (yl := (0.242136113476:ℝ)) (yh := (0.242136117787:ℝ)) (eL := (-0.19999469:ℝ)) (eU := (-0.19999465:ℝ))
    (by rw [ha]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [ha] <;> nlinarith [tl, th, t2]) (by simp only [ha] <;> nlinarith [tl, th, t2])
    (by norm_num) (by norm_num) (by simp only [ser, sum_range_succ]; norm_num) (by simp only [ser, sum_range_succ]; norm_num)
  simpa [Wl] using h

lemma k4_Wc2 : (-0.20926564:ℝ) ≤ Wc ts4 as4 2 ∧ Wc ts4 as4 2 ≤ (-0.20926561:ℝ) := by
  have e : ts4 2 = Real.sqrt (1/6:ℝ) := rfl
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ (1/6:ℝ) by norm_num)
  have hn := Real.sqrt_nonneg (1/6:ℝ)
  have t2 : ts4 2 ^ 2 = (1/6:ℝ) := by rw [e]; exact hs
  have tl : (0.40824829:ℝ) ≤ ts4 2 := by rw [e]; nlinarith
  have th : ts4 2 ≤ (0.4082483:ℝ) := by rw [e]; nlinarith
  have ha : as4 2 = (0.42108:ℝ) := by simp [as4]
  have h := wedgeExp_enc (ca := as4 2) (cb := as4 2) (ct := ts4 2) (D := (5/6:ℝ)) (yl := (0.251814065379:ℝ)) (yh := (0.251814069635:ℝ)) (eL := (-0.20926564:ℝ)) (eU := (-0.20926561:ℝ))
    (by rw [t2]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [ha] <;> nlinarith [tl, th, t2]) (by simp only [ha] <;> nlinarith [tl, th, t2])
    (by norm_num) (by norm_num) (by simp only [ser, sum_range_succ]; norm_num) (by simp only [ser, sum_range_succ]; norm_num)
  simpa [Wc] using h

lemma k4_P3 : (-0.14078818:ℝ) ≤ Pl as4 3 ∧ Pl as4 3 ≤ (-0.14078815:ℝ) := by
  have h := capExp_enc (c := as4 3) (yl := (0.1773083664:ℝ)) (yh := (0.1773083664:ℝ)) (eL := (-0.14078818:ℝ)) (eU := (-0.14078815:ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by simp [as4]; norm_num) (by simp [as4]; norm_num)
    (by norm_num) (by norm_num) (by simp only [ser, sum_range_succ]; norm_num) (by simp only [ser, sum_range_succ]; norm_num)
  simpa [Pl] using h

lemma k4_Wl3 : (-0.37741446:ℝ) ≤ Wl ts4 as4 3 ∧ Wl ts4 as4 3 ≤ (-0.37741442:ℝ) := by
  have e : ts4 3 = Real.sqrt (3/8:ℝ) := rfl
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ (3/8:ℝ) by norm_num)
  have hn := Real.sqrt_nonneg (3/8:ℝ)
  have t2 : ts4 3 ^ 2 = (3/8:ℝ) := by rw [e]; exact hs
  have tl : (0.61237243:ℝ) ≤ ts4 3 := by rw [e]; nlinarith
  have th : ts4 3 ≤ (0.61237244:ℝ) := by rw [e]; nlinarith
  have ha : as4 3 = (0.42108:ℝ) := by simp [as4]
  have h := wedgeExp_enc (ca := ts4 3) (cb := as4 3) (ct := as4 3) (D := (0.8226916336:ℝ)) (yl := (0.407383324179:ℝ)) (yh := (0.40738332849:ℝ)) (eL := (-0.37741446:ℝ)) (eU := (-0.37741442:ℝ))
    (by rw [ha]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [ha] <;> nlinarith [tl, th, t2]) (by simp only [ha] <;> nlinarith [tl, th, t2])
    (by norm_num) (by norm_num) (by simp only [ser, sum_range_succ]; norm_num) (by simp only [ser, sum_range_succ]; norm_num)
  simpa [Wl] using h

lemma k4_Wc3 : (-0.17916666:ℝ) ≤ Wc ts4 as4 3 ∧ Wc ts4 as4 3 ≤ (-0.17916663:ℝ) := by
  have e : ts4 3 = Real.sqrt (3/8:ℝ) := rfl
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ (3/8:ℝ) by norm_num)
  have hn := Real.sqrt_nonneg (3/8:ℝ)
  have t2 : ts4 3 ^ 2 = (3/8:ℝ) := by rw [e]; exact hs
  have tl : (0.61237243:ℝ) ≤ ts4 3 := by rw [e]; nlinarith
  have th : ts4 3 ≤ (0.61237244:ℝ) := by rw [e]; nlinarith
  have ha : as4 3 = (0.42108:ℝ) := by simp [as4]
  have h := wedgeExp_enc (ca := as4 3) (cb := as4 3) (ct := ts4 3) (D := (0.625:ℝ)) (yl := (0.219934750192:ℝ)) (yh := (0.219934755867:ℝ)) (eL := (-0.17916666:ℝ)) (eU := (-0.17916663:ℝ))
    (by rw [t2]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [ha] <;> nlinarith [tl, th, t2]) (by simp only [ha] <;> nlinarith [tl, th, t2])
    (by norm_num) (by norm_num) (by simp only [ser, sum_range_succ]; norm_num) (by simp only [ser, sum_range_succ]; norm_num)
  simpa [Wc] using h

lemma k3_P1 : (-0.09289293:ℝ) ≤ Pl as3 1 ∧ Pl as3 1 ≤ (-0.0928929:ℝ) := by
  have h := capExp_enc (c := as3 1) (yl := (0.120829931236:ℝ)) (yh := (0.120829931236:ℝ)) (eL := (-0.09289293:ℝ)) (eU := (-0.0928929:ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by simp [as3]; norm_num) (by simp [as3]; norm_num)
    (by norm_num) (by norm_num) (by simp only [ser, sum_range_succ]; norm_num) (by simp only [ser, sum_range_succ]; norm_num)
  simpa [Pl] using h

lemma k3_Wl1 : (-0.13631765:ℝ) ≤ Wl ts3 as3 1 ∧ Wl ts3 as3 1 ≤ (-0.13631762:ℝ) := by
  have e : ts3 1 = (1/3:ℝ) := by norm_num [ts3]
  have t2 : ts3 1 ^ 2 = (1/9:ℝ) := by rw [e]; norm_num
  have tl := e.ge
  have th := e.le
  have ha : as3 1 = (0.347606:ℝ) := by simp [as3]
  have h := wedgeExp_enc (ca := ts3 1) (cb := as3 1) (ct := as3 1) (D := (0.879170068764:ℝ)) (yl := (0.172193936344:ℝ)) (yh := (0.172193936345:ℝ)) (eL := (-0.13631765:ℝ)) (eU := (-0.13631762:ℝ))
    (by rw [ha]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [ha] <;> nlinarith [tl, th, t2]) (by simp only [ha] <;> nlinarith [tl, th, t2])
    (by norm_num) (by norm_num) (by simp only [ser, sum_range_succ]; norm_num) (by simp only [ser, sum_range_succ]; norm_num)
  simpa [Wl] using h

lemma k3_Wc1 : (-0.14424807:ℝ) ≤ Wc ts3 as3 1 ∧ Wc ts3 as3 1 ≤ (-0.14424804:ℝ) := by
  have e : ts3 1 = (1/3:ℝ) := by norm_num [ts3]
  have t2 : ts3 1 ^ 2 = (1/9:ℝ) := by rw [e]; norm_num
  have tl := e.ge
  have th := e.le
  have ha : as3 1 = (0.347606:ℝ) := by simp [as3]
  have h := wedgeExp_enc (ca := as3 1) (cb := as3 1) (ct := ts3 1) (D := (8/9:ℝ)) (yl := (0.181244896854:ℝ)) (yh := (0.181244896854:ℝ)) (eL := (-0.14424807:ℝ)) (eU := (-0.14424804:ℝ))
    (by rw [t2]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [ha] <;> nlinarith [tl, th, t2]) (by simp only [ha] <;> nlinarith [tl, th, t2])
    (by norm_num) (by norm_num) (by simp only [ser, sum_range_succ]; norm_num) (by simp only [ser, sum_range_succ]; norm_num)
  simpa [Wc] using h

lemma k3_P2 : (-0.14529727:ℝ) ≤ Pl as3 2 ∧ Pl as3 2 ≤ (-0.14529724:ℝ) := by
  have h := capExp_enc (c := as3 2) (yl := (0.182434911376:ℝ)) (yh := (0.182434911376:ℝ)) (eL := (-0.14529727:ℝ)) (eU := (-0.14529724:ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by simp [as3]; norm_num) (by simp [as3]; norm_num)
    (by norm_num) (by norm_num) (by simp only [ser, sum_range_succ]; norm_num) (by simp only [ser, sum_range_succ]; norm_num)
  simpa [Pl] using h

lemma k3_Wl2 : (-0.33695481:ℝ) ≤ Wl ts3 as3 2 ∧ Wl ts3 as3 2 ≤ (-0.33695477:ℝ) := by
  have e : ts3 2 = Real.sqrt (1/3:ℝ) := rfl
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ (1/3:ℝ) by norm_num)
  have hn := Real.sqrt_nonneg (1/3:ℝ)
  have t2 : ts3 2 ^ 2 = (1/3:ℝ) := by rw [e]; exact hs
  have tl : (0.57735026:ℝ) ≤ ts3 2 := by rw [e]; nlinarith
  have th : ts3 2 ≤ (0.57735027:ℝ) := by rw [e]; nlinarith
  have ha : as3 2 = (0.427124:ℝ) := by simp [as3]
  have h := wedgeExp_enc (ca := ts3 2) (cb := as3 2) (ct := as3 2) (D := (0.817565088624:ℝ)) (yl := (0.373194205909:ℝ)) (yh := (0.373194210373:ℝ)) (eL := (-0.33695481:ℝ)) (eU := (-0.33695477:ℝ))
    (by rw [ha]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [ha] <;> nlinarith [tl, th, t2]) (by simp only [ha] <;> nlinarith [tl, th, t2])
    (by norm_num) (by norm_num) (by simp only [ser, sum_range_succ]; norm_num) (by simp only [ser, sum_range_succ]; norm_num)
  simpa [Wl] using h

lemma k3_Wc2 : (-0.18977081:ℝ) ≤ Wc ts3 as3 2 ∧ Wc ts3 as3 2 ≤ (-0.18977078:ℝ) := by
  have e : ts3 2 = Real.sqrt (1/3:ℝ) := rfl
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ (1/3:ℝ) by norm_num)
  have hn := Real.sqrt_nonneg (1/3:ℝ)
  have t2 : ts3 2 ^ 2 = (1/3:ℝ) := by rw [e]; exact hs
  have tl : (0.57735026:ℝ) ≤ ts3 2 := by rw [e]; nlinarith
  have th : ts3 2 ≤ (0.57735027:ℝ) := by rw [e]; nlinarith
  have ha : as3 2 = (0.427124:ℝ) := by simp [as3]
  have h := wedgeExp_enc (ca := as3 2) (cb := as3 2) (ct := ts3 2) (D := (2/3:ℝ)) (yl := (0.231318198106:ℝ)) (yh := (0.23131820358:ℝ)) (eL := (-0.18977081:ℝ)) (eU := (-0.18977078:ℝ))
    (by rw [t2]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [ha] <;> nlinarith [tl, th, t2]) (by simp only [ha] <;> nlinarith [tl, th, t2])
    (by norm_num) (by norm_num) (by simp only [ser, sum_range_succ]; norm_num) (by simp only [ser, sum_range_succ]; norm_num)
  simpa [Wc] using h


/-! ## Squares of the chain cosines and bounds -/

lemma ts4_sq1 : ts4 1 ^ 2 = 1 / 16 := by norm_num [ts4]
lemma ts4_sq2 : ts4 2 ^ 2 = 1 / 6 := by
  show Real.sqrt (1 / 6) ^ 2 = 1 / 6
  exact Real.sq_sqrt (by norm_num)
lemma ts4_sq3 : ts4 3 ^ 2 = 3 / 8 := by
  show Real.sqrt (3 / 8) ^ 2 = 3 / 8
  exact Real.sq_sqrt (by norm_num)
lemma ts3_sq1 : ts3 1 ^ 2 = 1 / 9 := by norm_num [ts3]
lemma ts3_sq2 : ts3 2 ^ 2 = 1 / 3 := by
  show Real.sqrt (1 / 3) ^ 2 = 1 / 3
  exact Real.sq_sqrt (by norm_num)

lemma ts4_2_bd : 0.408 < ts4 2 ∧ ts4 2 < 0.409 := by
  have hs := ts4_sq2
  have hn : 0 ≤ ts4 2 := Real.sqrt_nonneg _
  constructor <;> nlinarith
lemma ts4_3_bd : 0.612 < ts4 3 ∧ ts4 3 < 0.613 := by
  have hs := ts4_sq3
  have hn : 0 ≤ ts4 3 := Real.sqrt_nonneg _
  constructor <;> nlinarith
lemma ts3_2_bd : 0.577 < ts3 2 ∧ ts3 2 < 0.578 := by
  have hs := ts3_sq2
  have hn : 0 ≤ ts3 2 := Real.sqrt_nonneg _
  constructor <;> nlinarith

lemma wedgeG_lt_of_exp {ca cb ct : ℝ} (h : -50 < wedgeExp ca cb ct) : wedgeG ca cb ct < 1 := by
  by_contra hc
  unfold wedgeExp at h
  rw [if_neg hc] at h
  linarith

/-- Memory exponent m = -sum_i log2 sin t_i / (k-1) (README Section 1), with sin^2 = 1 - cos^2. -/
noncomputable def memExp (ts : ℕ → ℝ) (K : ℕ) : ℝ := -(∑ i ∈ range K, capExp (ts (i + 1))) / K

lemma k4_T1 : (-0.04655472:ℝ) ≤ capExp (ts4 1) ∧ capExp (ts4 1) ≤ (-0.04655469:ℝ) := by
  have h := capExp_enc (c := ts4 1) (yl := (0.0625:ℝ)) (yh := (0.0625:ℝ)) (eL := (-0.04655472:ℝ)) (eU := (-0.04655469:ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by rw [ts4_sq1]; norm_num) (by rw [ts4_sq1]; norm_num)
    (by norm_num) (by norm_num) (by simp only [ser, sum_range_succ]; norm_num) (by simp only [ser, sum_range_succ]; norm_num)
  exact h

lemma k4_T2 : (-0.13151722:ℝ) ≤ capExp (ts4 2) ∧ capExp (ts4 2) ≤ (-0.13151719:ℝ) := by
  have h := capExp_enc (c := ts4 2) (yl := (0.166666666666:ℝ)) (yh := (0.166666666667:ℝ)) (eL := (-0.13151722:ℝ)) (eU := (-0.13151719:ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by rw [ts4_sq2]; norm_num) (by rw [ts4_sq2]; norm_num)
    (by norm_num) (by norm_num) (by simp only [ser, sum_range_succ]; norm_num) (by simp only [ser, sum_range_succ]; norm_num)
  exact h

lemma k4_T3 : (-0.33903597:ℝ) ≤ capExp (ts4 3) ∧ capExp (ts4 3) ≤ (-0.33903594:ℝ) := by
  have h := capExp_enc (c := ts4 3) (yl := (0.375:ℝ)) (yh := (0.375:ℝ)) (eL := (-0.33903597:ℝ)) (eU := (-0.33903594:ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by rw [ts4_sq3]; norm_num) (by rw [ts4_sq3]; norm_num)
    (by norm_num) (by norm_num) (by simp only [ser, sum_range_succ]; norm_num) (by simp only [ser, sum_range_succ]; norm_num)
  exact h

lemma k3_T1 : (-0.08496252:ℝ) ≤ capExp (ts3 1) ∧ capExp (ts3 1) ≤ (-0.08496249:ℝ) := by
  have h := capExp_enc (c := ts3 1) (yl := (0.111111111111:ℝ)) (yh := (0.111111111112:ℝ)) (eL := (-0.08496252:ℝ)) (eU := (-0.08496249:ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by rw [ts3_sq1]; norm_num) (by rw [ts3_sq1]; norm_num)
    (by norm_num) (by norm_num) (by simp only [ser, sum_range_succ]; norm_num) (by simp only [ser, sum_range_succ]; norm_num)
  exact h

lemma k3_T2 : (-0.29248127:ℝ) ≤ capExp (ts3 2) ∧ capExp (ts3 2) ≤ (-0.29248124:ℝ) := by
  have h := capExp_enc (c := ts3 2) (yl := (0.333333333333:ℝ)) (yh := (0.333333333334:ℝ)) (eL := (-0.29248127:ℝ)) (eU := (-0.29248124:ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by rw [ts3_sq2]; norm_num) (by rw [ts3_sq2]; norm_num)
    (by norm_num) (by norm_num) (by simp only [ser, sum_range_succ]; norm_num) (by simp only [ser, sum_range_succ]; norm_num)
  exact h

/-! ## k = 4 -/

lemma mem4_enc : 0.17236927 ≤ memExp ts4 3 ∧ memExp ts4 3 ≤ 0.17236931 := by
  have a := k4_T1; have b := k4_T2; have c := k4_T3
  simp only [memExp, sum_range_succ, sum_range_zero, Nat.cast_ofNat]
  constructor <;> norm_num <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

/-- m = 0.172369 to six decimals. -/
theorem mem_k4 : |memExp ts4 3 - 0.172369| ≤ 1e-6 := by
  have := mem4_enc
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

/-- Per-level validity of the 4-tuple configuration. -/
theorem valid_k4 : Valid 4 (memExp ts4 3) ts4 as4 := by
  have hm := mem4_enc
  have P1 := k4_P1; have P2 := k4_P2; have P3 := k4_P3
  have W1 := k4_Wl1; have W2 := k4_Wl2; have W3 := k4_Wl3
  have C1 := k4_Wc1; have C2 := k4_Wc2; have C3 := k4_Wc3
  have t2 := ts4_2_bd; have t3 := ts4_3_bd
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · intro i hi1 hi2
    have hi3 : i ≤ 3 := hi2
    interval_cases i
    · refine ⟨by norm_num [as4], by norm_num [as4], by norm_num [ts4], by norm_num [ts4], by norm_num [as4, ts4],
        wedgeG_lt_of_exp (by show (-50:ℝ) < Wc ts4 as4 1; linarith [C1.1]), wedgeG_lt_of_exp (by show (-50:ℝ) < Wl ts4 as4 1; linarith [W1.1]), by linarith [P1.1]⟩
    · refine ⟨by norm_num [as4], by norm_num [as4], by linarith [t2.1], by linarith [t2.2], by norm_num [as4]; linarith [t2.1],
        wedgeG_lt_of_exp (by show (-50:ℝ) < Wc ts4 as4 2; linarith [C2.1]), wedgeG_lt_of_exp (by show (-50:ℝ) < Wl ts4 as4 2; linarith [W2.1]), by linarith [P2.1]⟩
    · refine ⟨by norm_num [as4], by norm_num [as4], by linarith [t3.1], by linarith [t3.2], by norm_num [as4]; linarith [t3.1],
        wedgeG_lt_of_exp (by show (-50:ℝ) < Wc ts4 as4 3; linarith [C3.1]), wedgeG_lt_of_exp (by show (-50:ℝ) < Wl ts4 as4 3; linarith [W3.1]), by linarith [P3.1]⟩
  · linarith [hm.1, W1.1]
  · simp only [ellOf, sum_range_succ, sum_range_zero]; norm_num; linarith [hm.1, P1.1, P2.1, P3.1, C1.2, C2.2, C3.2, P1.2, P2.2, P3.2, C1.1, C2.1, C3.1]
  · intro j hj
    have hj2 : j + 1 < 3 := hj
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl
    · simp only [ellOf, sum_range_succ, sum_range_zero, prefL]; norm_num
      linarith [hm.1, hm.2, P1.1, P2.1, P3.1, C1.2, C2.2, C3.2, P1.2, P2.2, P3.2, C1.1, C2.1, C3.1, W1.1, W1.2]
    · simp only [ellOf, sum_range_succ, sum_range_zero, prefL]; norm_num
      linarith [hm.1, hm.2, P1.1, P2.1, P3.1, C1.2, C2.2, C3.2, P1.2, P2.2, P3.2, C1.1, C2.1, C3.1, W1.1, W1.2, W2.1, W2.2]

/-- Headline: the time exponent of the formula at the minimal 4-tuple memory is at most 0.3045. -/
theorem time_k4_le : timeExp 4 (memExp ts4 3) ts4 as4 ≤ 0.3045 := by
  have hm := mem4_enc
  have P1 := k4_P1; have P2 := k4_P2; have P3 := k4_P3
  have W1 := k4_Wl1; have W2 := k4_Wl2
  have C1 := k4_Wc1; have C2 := k4_Wc2; have C3 := k4_Wc3
  simp only [timeExp, ellOf, cLevel, ccR, sum_range_succ, sum_range_zero, max_def, Nat.reduceSub, Nat.reduceAdd,
    zero_add]
  split_ifs <;> linarith [hm.1, hm.2, P1.1, P2.1, P3.1, C1.2, C2.2, C3.2, P1.2, P2.2, P3.2, C1.1, C2.1, C3.1,
    W1.1, W1.2, W2.1, W2.2]

/-- Main theorem (heuristic, hypothesis `NestedSearchCost`): cost of the 4-tuple nested search at the minimal memory. -/
theorem main_k4 (alg : ℕ → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ) (h : NestedSearchCost alg) :
    alg 4 (memExp ts4 3) ts4 as4 ≤ 0.3045 ∧ |memExp ts4 3 - 0.172369| ≤ 1e-6 := by
  refine ⟨?_, mem_k4⟩
  rw [h 4 _ _ _ valid_k4]
  exact time_k4_le

/-! ## k = 3 (non-vacuity) -/

lemma mem3_enc : 0.18872186 ≤ memExp ts3 2 ∧ memExp ts3 2 ≤ 0.1887219 := by
  have a := k3_T1; have b := k3_T2
  simp only [memExp, sum_range_succ, sum_range_zero, Nat.cast_ofNat]
  constructor <;> norm_num <;> linarith [a.1, a.2, b.1, b.2]

/-- Non-vacuity: the same formula at k = 3 gives 0.284551 of [1, Theorem 3.1], so it is not trivially small. -/
theorem time_k3_content : 0.28455 ≤ timeExp 3 (memExp ts3 2) ts3 as3 ∧ timeExp 3 (memExp ts3 2) ts3 as3 ≤ 0.284552 := by
  have hm := mem3_enc
  have P1 := k3_P1; have P2 := k3_P2
  have W1 := k3_Wl1
  have C1 := k3_Wc1; have C2 := k3_Wc2
  simp only [timeExp, ellOf, cLevel, ccR, sum_range_succ, sum_range_zero, max_def, Nat.reduceSub, Nat.reduceAdd,
    zero_add]
  constructor <;> split_ifs <;> linarith [hm.1, hm.2, P1.1, P2.1, C1.2, C2.2, P1.2, P2.2, C1.1, C2.1, W1.1, W1.2]

/-- Non-vacuity, failure side: the bound 0.3045 is not automatic; at memory 0.3 the formula exceeds it. -/
theorem time_k4_content_fail : 0.3045 < timeExp 4 (3 / 10) ts4 as4 := by
  have P1 := k4_P1; have P2 := k4_P2; have P3 := k4_P3
  have C1 := k4_Wc1; have C2 := k4_Wc2; have C3 := k4_Wc3
  unfold timeExp
  refine lt_of_lt_of_le ?_ (le_max_left _ _)
  simp only [ellOf, sum_range_succ, sum_range_zero, Nat.reduceSub]
  linarith [P1.1, P2.1, P3.1, C1.2, C2.2, C3.2]

/-- Satisfiability of the hypothesis: the formula itself satisfies `NestedSearchCost`. -/
theorem nestedSearchCost_content : NestedSearchCost timeExp := fun _ _ _ _ _ => rfl

#print axioms mem_k4
#print axioms valid_k4
#print axioms time_k4_le
#print axioms main_k4
#print axioms time_k3_content
#print axioms time_k4_content_fail
#print axioms nestedSearchCost_content
#print axioms capExp_antitoneOn
#print axioms ccR_mono

end TupA
