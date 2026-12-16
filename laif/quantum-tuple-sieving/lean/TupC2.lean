import Mathlib
import TupA
/-!
# table rows 8 to 13 (k = 3, 4), exponents of the nested k-tuple search

Statement review block (the statements to be checked are `RowClaim`, `row08` to `row13`, `NestedSearchCost`).


Hypothesis (result of another paper, taken as argument, never an axiom):
* `NestedSearchCost`: the algorithmic model and heuristics of the 3-tuple paper [1] (classical memory
  readable in superposition, nested two-oracle search with one random product code per level,
  Sections 2.3.3, 3.3, 4, Lemmas 2.7, 2.8, 3.16): a configuration admissible in the above sense
  yields a sieve with memory exponent `m` and time exponent given by the cost formula.

Remark on row `0.1929`: the configuration listed in the source table for this row has memory
exponent `0.192930 > 0.1929`; the configuration used here is an interpolation of the rows `0.1925` and
`0.1929` with memory `0.1928993` and time `0.2796808`, within the tolerance of the tabulated `0.279680`.
Each configuration has its last chain cosine raised by `1e-6` so that the chain closes exactly
(`‖s_k‖ ≤ 1`).

Mathematics of this module (ours): the six table rows are certified inequalities between the cost
formula at explicit rational configurations and the tabulated values (tolerance `5e-6`).
Logarithms are enclosed by rational intervals from the series of `log (1 - x)` and the Mathlib
bounds on `log 2`; the enclosure checks are decided by the kernel (`decide +kernel`).
-/
namespace TupC2
open Real

/-! ## Rational enclosures of `log₂` -/

/-- Partial sum `x + x^2/2 + ... + x^n/n` over the rationals. -/
def logSer (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => logSer x n + x ^ (n + 1) / ((n : ℚ) + 1)

lemma logSer_cast (x : ℚ) (n : ℕ) :
    ((logSer x n : ℚ) : ℝ) = ∑ i ∈ Finset.range n, (x : ℝ) ^ (i + 1) / ((i : ℝ) + 1) := by
  induction n with
  | zero => simp [logSer]
  | succ n ih => rw [logSer, Finset.sum_range_succ, ← ih]; push_cast; ring

/-- Rational enclosure of `log 2` (Mathlib: `Real.log_two_gt_d9`, `Real.log_two_lt_d9`). -/
def L2lo : ℚ := 6931471803 / 10 ^ 10
def L2hi : ℚ := 6931471808 / 10 ^ 10

/-- Enclosure `[a, b]` of `log y` from the series of `log (1 - x)`, `x = 1 - 2^j y`. -/
def logEnc (y : ℚ) (j n : ℕ) : ℚ × ℚ :=
  let x := 1 - y * 2 ^ j
  let s := logSer x n
  let e := |x| ^ (n + 1) / (1 - |x|)
  (-s - e - j * L2hi, -s + e - j * L2lo)

/-- Check that `[lo, hi]` contains `log y / log 2` for all values `log 2 ∈ [L2lo, L2hi]`. -/
def logbChk (y : ℚ) (j n : ℕ) (lo hi : ℚ) : Bool :=
  decide (0 < y) && decide (|1 - y * 2 ^ j| < 1) &&
  decide (lo ≤ (if (logEnc y j n).1 < 0 then (logEnc y j n).1 / L2lo else (logEnc y j n).1 / L2hi)) &&
  decide ((if (logEnc y j n).2 < 0 then (logEnc y j n).2 / L2hi else (logEnc y j n).2 / L2lo) ≤ hi)

lemma log_enc (y : ℚ) (j n : ℕ) (hy : 0 < y) (hx : |1 - y * 2 ^ j| < 1) :
    ((logEnc y j n).1 : ℝ) ≤ Real.log y ∧ Real.log y ≤ ((logEnc y j n).2 : ℝ) := by
  set x : ℚ := 1 - y * 2 ^ j with hxdef
  have hxr : |(x : ℝ)| < 1 := by exact_mod_cast hx
  have h := Real.abs_log_sub_add_sum_range_le hxr n
  have h1x : (1 : ℝ) - x = (y : ℝ) * 2 ^ j := by rw [hxdef]; push_cast; ring
  have hlog : Real.log ((y : ℝ) * 2 ^ j) = Real.log y + j * Real.log 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  rw [h1x, hlog, ← logSer_cast] at h
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  have hlo : (L2lo : ℝ) ≤ Real.log 2 := by unfold L2lo; push_cast; norm_num; linarith
  have hhi : Real.log 2 ≤ (L2hi : ℝ) := by unfold L2hi; push_cast; norm_num; linarith
  have habs : |(x : ℝ)| = ((|x| : ℚ) : ℝ) := by push_cast; rfl
  rw [habs] at h
  have hj : (0 : ℝ) ≤ j := by positivity
  obtain ⟨h2, h3⟩ := abs_le.mp h
  have he : (((|x| : ℚ) : ℝ)) ^ (n + 1) / (1 - ((|x| : ℚ) : ℝ)) = (((|x| ^ (n + 1) / (1 - |x|) : ℚ)) : ℝ) := by
    push_cast; rfl
  rw [he] at h2 h3
  have e1 : (logEnc y j n).1 = -(logSer x n) - |x| ^ (n + 1) / (1 - |x|) - j * L2hi := rfl
  have e2 : (logEnc y j n).2 = -(logSer x n) + |x| ^ (n + 1) / (1 - |x|) - j * L2lo := rfl
  rw [e1, e2]
  push_cast
  rw [habs, he]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hhi hj]
  · nlinarith [mul_le_mul_of_nonneg_left hlo hj]

lemma logb_enc (y : ℝ) (q : ℚ) (hq : (q : ℝ) = y) (j n : ℕ) (lo hi : ℚ)
    (h : logbChk q j n lo hi = true) : (lo : ℝ) ≤ Real.logb 2 y ∧ Real.logb 2 y ≤ hi := by
  simp only [logbChk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hy, hx⟩, hlo⟩, hhi⟩ := h
  subst hq
  obtain ⟨ha, hb⟩ := log_enc q j n hy hx
  have hL : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hL1 : (L2lo : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; unfold L2lo; push_cast; norm_num; linarith
  have hL2 : Real.log 2 ≤ (L2hi : ℝ) := by
    have := Real.log_two_lt_d9; unfold L2hi; push_cast; norm_num; linarith
  have hL0 : (0 : ℝ) < L2lo := by unfold L2lo; norm_num
  have hL3 : (0 : ℝ) < L2hi := by unfold L2hi; norm_num
  set a := (logEnc q j n).1
  set b := (logEnc q j n).2
  unfold Real.logb
  have hya : (a : ℝ) ≤ Real.log q := ha
  have hyb : Real.log q ≤ (b : ℝ) := hb
  constructor
  · by_cases hneg : a < 0
    · simp only [hneg, ↓reduceIte] at hlo
      have hlo' : (lo : ℝ) ≤ (a : ℝ) / L2lo := by exact_mod_cast hlo
      have han : (a : ℝ) < 0 := by exact_mod_cast hneg
      refine le_trans hlo' ?_
      rw [div_le_div_iff₀ hL0 hL]
      nlinarith [mul_le_mul_of_nonneg_left hL1 (neg_nonneg.mpr han.le)]
    · simp only [hneg, ↓reduceIte] at hlo
      have hlo' : (lo : ℝ) ≤ (a : ℝ) / L2hi := by exact_mod_cast hlo
      have han : (0 : ℝ) ≤ a := by exact_mod_cast not_lt.mp hneg
      refine le_trans hlo' ?_
      rw [div_le_div_iff₀ hL3 hL]
      nlinarith [mul_le_mul_of_nonneg_left hL2 han]
  · by_cases hneg : b < 0
    · simp only [hneg, ↓reduceIte] at hhi
      have hhi' : (b : ℝ) / L2hi ≤ (hi : ℝ) := by exact_mod_cast hhi
      have hbn : (b : ℝ) < 0 := by exact_mod_cast hneg
      refine le_trans ?_ hhi'
      rw [div_le_div_iff₀ hL hL3]
      nlinarith [mul_le_mul_of_nonneg_left hL2 (neg_nonneg.mpr hbn.le)]
    · simp only [hneg, ↓reduceIte] at hhi
      have hhi' : (b : ℝ) / L2lo ≤ (hi : ℝ) := by exact_mod_cast hhi
      have hbn : (0 : ℝ) ≤ b := by exact_mod_cast not_lt.mp hneg
      refine le_trans ?_ hhi'
      rw [div_le_div_iff₀ hL hL0]
      nlinarith [mul_le_mul_of_nonneg_left hL1 hbn]


/-- Cap exponent `p(c) = (1/2) log₂ (1 - c²)` of a cap of cosine `c` ([1, Lemma 2.7]). -/
noncomputable def p (c : ℝ) : ℝ := (1 / 2) * Real.logb 2 (1 - c ^ 2)

/-- The quantity `γ² = (a² + b² - 2abt)/(1 - t²)` of the wedge of caps of cosines `a`, `b` around two
vectors with inner product `t`. -/
noncomputable def wq (a b t : ℝ) : ℝ := (a ^ 2 + b ^ 2 - 2 * a * b * t) / (1 - t ^ 2)

/-- Wedge exponent `W(a, b | t) = (1/2) log₂ (1 - γ²)` ([1, Lemma 2.8]). -/
noncomputable def Wf (a b t : ℝ) : ℝ := (1 / 2) * Real.logb 2 (1 - wq a b t)

/-- A level of the chain is a pair `(t, a)`: chain cosine `t = cos t_i` and bucket cosine `a = cos a_i`.
Admissibility of one level: ranges, the wedge condition `θ ≤ 2α` (as `2a² - 1 < t`) and
`γ² < 1` for the two wedges `W(a,a|t)` and `W(t,a|a)`. -/
def LevelOK (t a : ℝ) : Prop :=
  0 < t ∧ t < 1 ∧ 0 < a ∧ a < 1 ∧ 2 * a ^ 2 - 1 < t ∧ wq a a t < 1 ∧ wq t a a < 1

/-- One step `s ↦ s + 1 - 2 √s t` of the squared norms `‖s_i‖²` of the chain
`s_{i+1} = s_i - x_{i+1}` with `⟨s_i/‖s_i‖, x_{i+1}⟩ = t_i`, `‖x_j‖ = 1`. -/
noncomputable def stepS (s t : ℝ) : ℝ := s + 1 - 2 * Real.sqrt s * t

/-- The chain stays nondegenerate and ends with `‖s_k‖ ≤ 1` (start: `‖s_1‖² = 1`). -/
noncomputable def chainOK : ℝ → List ℝ → Prop
  | s, [] => s ≤ 1
  | s, t :: r => 0 < stepS s t ∧ chainOK (stepS s t) r

/-- Memory exponent `m = - Σ_i log₂ sin t_i / (k - 1) = - Σ_i p(cos t_i)/(k-1)`. -/
noncomputable def memOf (L : List (ℝ × ℝ)) : ℝ := -(L.map fun x => p x.1).sum / L.length

/-- Number of repetitions `ℓ = Σ_i (p(a_i) - W(a_i, a_i | t_i))`. -/
noncomputable def ell (L : List (ℝ × ℝ)) : ℝ := (L.map fun x => p x.2 - Wf x.2 x.2 x.1).sum

/-- Completion cost `c_i` of README Section 2: `c_{k-1} = (m + p(a_{k-1}))/2` and
`c_i = max(0, m + W(t_i,a_i|a_i))/2 + max(m + p(a_i), 2 c_{i+1})/2`; the argument lists the levels `i, ..., k-1`. -/
noncomputable def cc (m : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 0
  | [x] => (m + p x.2) / 2
  | x :: y :: r =>
    max 0 (m + Wf x.1 x.2 x.2) / 2 + max (m + p x.2) (2 * cc m (y :: r)) / 2

/-- Time exponent `max(ℓ + m, ℓ + S + max(T₀ - S, T₁ - S + 2 c₂)/2)` of README Section 2, with
`S = m - ℓ`, `T₀ = 2m + p(a₁)`, `T₁ = 2m + W(t₁, a₁ | a₁)`. -/
noncomputable def sieveTime (m : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 0
  | x :: r =>
    let l := ell (x :: r)
    max (l + m) (l + (m - l) + max ((2 * m + p x.2) - (m - l))
      ((2 * m + Wf x.1 x.2 x.2) - (m - l) + 2 * cc m r) / 2)

/-- At most one completion in expectation for the prefixes at levels `1, ..., k-2`: the number
`S` of solutions per repetition does not exceed the prefix counts
`pref_1 = 2m + W₁`, `pref_{j+1} = pref_j + m + W_{j+1}`. The argument `acc` is the current `pref` and
the list holds the later levels. -/
def noExcess (m S : ℝ) : ℝ → List (ℝ × ℝ) → Prop
  | _, [] => True
  | acc, x :: r => S ≤ acc ∧ noExcess m S (acc + m + Wf x.1 x.2 x.2) r

/-- Admissibility of the configuration `L = [(t₁,a₁), ..., (t_{k-1}, a_{k-1})]` with memory `m`:
the regime in which the cost formula is used (README Section 2). -/
def Admissible (m : ℝ) (L : List (ℝ × ℝ)) : Prop :=
  2 ≤ L.length ∧ m = memOf L ∧ (∀ x ∈ L, LevelOK x.1 x.2) ∧ chainOK 1 (L.map Prod.fst) ∧
  0 ≤ m - ell L ∧ (∀ x ∈ L, 0 ≤ m + p x.2) ∧
  (match L with
    | [] => False
    | x :: r => 0 ≤ m + Wf x.1 x.2 x.2 ∧ noExcess m (m - ell L) (2 * m + Wf x.1 x.2 x.2) r)

/-- HYPOTHESIS (algorithm and heuristics of [1], Sections 2.3.3, 3.3, 4 carried to `k - 1` levels;
the derivation of the cost formula from the algorithm is a Claim, not proved here). For a predicate
`Ach k m t` ("k-tuple sieving runs in memory exponent `m` and time exponent `t`"), every admissible
configuration achieves its cost formula. -/
def NestedSearchCost (Ach : ℕ → ℝ → ℝ → Prop) : Prop :=
  ∀ (m : ℝ) (L : List (ℝ × ℝ)), Admissible m L → Ach (L.length + 1) m (sieveTime m L)

/-- Tolerance of the six-decimal table. -/
noncomputable def eps : ℝ := 5 / 10 ^ 6

/-- A table row: for memory `M` and time `T` there is an admissible configuration with `k` tuples
(`L.length + 1 = k`) of memory `≤ M + eps`, formula value `≤ T + eps`, achieved by the sieve. -/
def RowClaim (Ach : ℕ → ℝ → ℝ → Prop) (k : ℕ) (M T : ℝ) : Prop :=
  ∃ (L : List (ℝ × ℝ)) (m : ℝ), L.length + 1 = k ∧ Admissible m L ∧ m ≤ M + eps ∧
    sieveTime m L ≤ T + eps ∧ Ach k m (sieveTime m L)

/-- Arithmetic content of a row: the configuration alone, without the hypothesis. -/
def RowArith (k : ℕ) (M T : ℝ) : Prop :=
  ∃ (L : List (ℝ × ℝ)) (m : ℝ), L.length + 1 = k ∧ Admissible m L ∧ m ≤ M + eps ∧
    sieveTime m L ≤ T + eps

theorem rowClaim_of_arith {Ach : ℕ → ℝ → ℝ → Prop} (h : NestedSearchCost Ach) {k : ℕ} {M T : ℝ}
    (ha : RowArith k M T) : RowClaim Ach k M T := by
  obtain ⟨L, m, hk, hadm, hm, ht⟩ := ha
  refine ⟨L, m, hk, hadm, hm, ht, ?_⟩
  have := h m L hadm
  rwa [hk] at this

/-! ## Enclosure lemmas for `p` and `Wf` -/

lemma p_enc (c : ℝ) (q : ℚ) (hq : (q : ℝ) = c) (j n : ℕ) (lo hi : ℚ)
    (h : logbChk (1 - q ^ 2) j n (2 * lo) (2 * hi) = true) : (lo : ℝ) ≤ p c ∧ p c ≤ hi := by
  have := logb_enc (1 - c ^ 2) (1 - q ^ 2) (by rw [← hq]; push_cast; ring) j n (2 * lo) (2 * hi) h
  unfold p
  push_cast at this
  constructor <;> linarith [this.1, this.2]

lemma Wf_enc (a b t : ℝ) (qa qb qt : ℚ) (ha : (qa : ℝ) = a) (hb : (qb : ℝ) = b) (ht : (qt : ℝ) = t)
    (j n : ℕ) (lo hi : ℚ)
    (h : logbChk (1 - (qa ^ 2 + qb ^ 2 - 2 * qa * qb * qt) / (1 - qt ^ 2)) j n (2 * lo) (2 * hi) = true) :
    (lo : ℝ) ≤ Wf a b t ∧ Wf a b t ≤ hi := by
  have := logb_enc (1 - wq a b t) (1 - (qa ^ 2 + qb ^ 2 - 2 * qa * qb * qt) / (1 - qt ^ 2))
    (by unfold wq; rw [← ha, ← hb, ← ht]; push_cast; ring) j n (2 * lo) (2 * hi) h
  unfold Wf
  push_cast at this
  constructor <;> linarith [this.1, this.2]

/-! ## Chain closure -/

lemma sqrt_between (x r s : ℝ) (_hr : 0 ≤ r) (h1 : r ^ 2 ≤ x) (h2 : x ≤ s ^ 2) (hs : 0 ≤ s) :
    r ≤ Real.sqrt x ∧ Real.sqrt x ≤ s :=
  ⟨Real.le_sqrt_of_sq_le h1 |>.trans' le_rfl |> fun h => by simpa using h,
   Real.sqrt_le_iff.mpr ⟨hs, h2⟩⟩

lemma chain3_ok (t1 t2 r2 u2 : ℝ) (ht1 : t1 < 1) (ht2 : 0 < t2) (hr2 : 0 ≤ r2)
    (h2l : r2 ^ 2 ≤ 2 - 2 * t1) (h2u : 2 - 2 * t1 ≤ u2 ^ 2) (hu2 : 0 ≤ u2)
    (hpos : 0 < (2 - 2 * t1) + 1 - 2 * u2 * t2) (hfin : (2 - 2 * t1) + 1 - 2 * r2 * t2 ≤ 1) :
    chainOK 1 [t1, t2] := by
  have hA : stepS 1 t1 = 2 - 2 * t1 := by simp [stepS]; ring
  have hS2 := sqrt_between (2 - 2 * t1) r2 u2 hr2 h2l h2u hu2
  simp only [chainOK, hA]
  refine ⟨by linarith, ?_, ?_⟩
  · unfold stepS; nlinarith [hS2.1, hS2.2]
  · unfold stepS; nlinarith [hS2.1, hS2.2]

lemma chain4_ok (t1 t2 t3 r2 u2 r3 u3 : ℝ) (ht1 : t1 < 1) (ht2 : 0 < t2) (ht3 : 0 < t3)
    (hr2 : 0 ≤ r2) (h2l : r2 ^ 2 ≤ 2 - 2 * t1) (h2u : 2 - 2 * t1 ≤ u2 ^ 2) (hu2 : 0 ≤ u2)
    (hr3 : 0 ≤ r3) (h3l : r3 ^ 2 ≤ (2 - 2 * t1) + 1 - 2 * u2 * t2)
    (h3u : (2 - 2 * t1) + 1 - 2 * r2 * t2 ≤ u3 ^ 2) (hu3 : 0 ≤ u3)
    (hB : 0 < (2 - 2 * t1) + 1 - 2 * u2 * t2)
    (hpos : 0 < ((2 - 2 * t1) + 1 - 2 * u2 * t2) + 1 - 2 * u3 * t3)
    (hfin : ((2 - 2 * t1) + 1 - 2 * r2 * t2) + 1 - 2 * r3 * t3 ≤ 1) :
    chainOK 1 [t1, t2, t3] := by
  have hA : stepS 1 t1 = 2 - 2 * t1 := by simp [stepS]; ring
  have hS2 := sqrt_between (2 - 2 * t1) r2 u2 hr2 h2l h2u hu2
  have hB1 : stepS (2 - 2 * t1) t2 = (2 - 2 * t1) + 1 - 2 * Real.sqrt (2 - 2 * t1) * t2 := rfl
  have hBl : (2 - 2 * t1) + 1 - 2 * u2 * t2 ≤ stepS (2 - 2 * t1) t2 := by
    rw [hB1]; nlinarith [hS2.2]
  have hBu : stepS (2 - 2 * t1) t2 ≤ (2 - 2 * t1) + 1 - 2 * r2 * t2 := by
    rw [hB1]; nlinarith [hS2.1]
  have hS3 := sqrt_between (stepS (2 - 2 * t1) t2) r3 u3 hr3 (by linarith) (by linarith) hu3
  simp only [chainOK, hA]
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · have : stepS (stepS (2 - 2 * t1) t2) t3 =
        stepS (2 - 2 * t1) t2 + 1 - 2 * Real.sqrt (stepS (2 - 2 * t1) t2) * t3 := rfl
    rw [this]; nlinarith [hS3.1, hS3.2]
  · have : stepS (stepS (2 - 2 * t1) t2) t3 =
        stepS (2 - 2 * t1) t2 + 1 - 2 * Real.sqrt (stepS (2 - 2 * t1) t2) * t3 := rfl
    rw [this]; nlinarith [hS3.1, hS3.2]

/-- Configuration of table row `row08` (k = 4): chain cosines and bucket cosines. -/
noncomputable def L_row08 : List (ℝ × ℝ) := [((0.391494:ℝ), (0.308039:ℝ)), ((0.413148:ℝ), (0.356505:ℝ)), ((0.571284:ℝ), (0.356505:ℝ))]

lemma row08_arith : RowArith 4 0.18 0.288084 := by
  have pt1 := p_enc (0.391494:ℝ) ((195747:ℚ)/500000) (by push_cast; norm_num) 0 14 (-600054827/5000000000) (-1200109533/10000000000) (by decide +kernel)
  have pa1 := p_enc (0.308039:ℝ) ((308039:ℚ)/1000000) (by push_cast; norm_num) 0 11 (-143831823/2000000000) (-359579497/5000000000) (by decide +kernel)
  have Wa1 := Wf_enc (0.308039:ℝ) (0.308039:ℝ) (0.391494:ℝ) ((308039:ℚ)/1000000) ((308039:ℚ)/1000000) ((195747:ℚ)/500000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 0 13 (-1057681871/10000000000) (-4230727/40000000) (by decide +kernel)
  have Wt1 := Wf_enc (0.391494:ℝ) (0.308039:ℝ) (0.308039:ℝ) ((195747:ℚ)/500000) ((308039:ℚ)/1000000) ((308039:ℚ)/1000000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 0 16 (-153863241/1000000000) (-1538632289/10000000000) (by decide +kernel)
  have pt2 := p_enc (0.413148:ℝ) ((103287:ℚ)/250000) (by push_cast; norm_num) 0 15 (-1350094137/10000000000) (-21095219/156250000) (by decide +kernel)
  have pa2 := p_enc (0.356505:ℝ) ((71301:ℚ)/200000) (by push_cast; norm_num) 0 13 (-196104803/2000000000) (-490261947/5000000000) (by decide +kernel)
  have Wa2 := Wf_enc (0.356505:ℝ) (0.356505:ℝ) (0.413148:ℝ) ((71301:ℚ)/200000) ((71301:ℚ)/200000) ((103287:ℚ)/250000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 0 16 (-715215811/5000000000) (-1430431501/10000000000) (by decide +kernel)
  have Wt2 := Wf_enc (0.413148:ℝ) (0.356505:ℝ) (0.356505:ℝ) ((103287:ℚ)/250000) ((71301:ℚ)/200000) ((71301:ℚ)/200000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 0 18 (-112500109/625000000) (-1800001623/10000000000) (by decide +kernel)
  have pt3 := p_enc (0.571284:ℝ) ((142821:ℚ)/250000) (by push_cast; norm_num) 1 26 (-2849809419/10000000000) (-1424904649/5000000000) (by decide +kernel)
  have pa3 := p_enc (0.356505:ℝ) ((71301:ℚ)/200000) (by push_cast; norm_num) 0 13 (-196104803/2000000000) (-490261947/5000000000) (by decide +kernel)
  have Wa3 := Wf_enc (0.356505:ℝ) (0.356505:ℝ) (0.571284:ℝ) ((71301:ℚ)/200000) ((71301:ℚ)/200000) ((142821:ℚ)/250000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 0 15 (-636468617/5000000000) (-1272937113/10000000000) (by decide +kernel)
  have Wt3 := Wf_enc (0.571284:ℝ) (0.356505:ℝ) (0.356505:ℝ) ((142821:ℚ)/250000) ((71301:ℚ)/200000) ((71301:ℚ)/200000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 1 22 (-1571111319/5000000000) (-3142222517/10000000000) (by decide +kernel)
  have hchain : chainOK 1 [(0.391494:ℝ), (0.413148:ℝ), (0.571284:ℝ)] := by
    apply chain4_ok _ _ _ (1.103182668:ℝ) (1.103182669:ℝ) (1.142565785:ℝ) (1.142565786:ℝ) <;> norm_num
  refine ⟨L_row08, memOf L_row08, by simp [L_row08], ?_, ?_, ?_⟩
  · refine ⟨by simp [L_row08], rfl, ?_, by simpa [L_row08] using hchain, ?_, ?_, ?_⟩
    · intro x hx
      simp only [L_row08, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num [LevelOK, wq]
    · simp only [Admissible, memOf, ell, noExcess, L_row08, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
      push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3
      generalize p (0.391494:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.308039:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.308039:ℝ) (0.308039:ℝ) (0.391494:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.391494:ℝ) (0.308039:ℝ) (0.308039:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.413148:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.356505:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.356505:ℝ) (0.356505:ℝ) (0.413148:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.413148:ℝ) (0.356505:ℝ) (0.356505:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.571284:ℝ) = x_pt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.356505:ℝ) = x_pa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.356505:ℝ) (0.356505:ℝ) (0.571284:ℝ) = x_Wa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.571284:ℝ) (0.356505:ℝ) (0.356505:ℝ) = x_Wt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      norm_num [eps, max_def] at *
      linarith
    · intro x hx
      simp only [L_row08, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      all_goals
        dsimp only
        simp only [Admissible, memOf, ell, noExcess, L_row08, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
        push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3
        generalize p (0.391494:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize p (0.308039:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize Wf (0.308039:ℝ) (0.308039:ℝ) (0.391494:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize Wf (0.391494:ℝ) (0.308039:ℝ) (0.308039:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize p (0.413148:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize p (0.356505:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize Wf (0.356505:ℝ) (0.356505:ℝ) (0.413148:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize Wf (0.413148:ℝ) (0.356505:ℝ) (0.356505:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize p (0.571284:ℝ) = x_pt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize p (0.356505:ℝ) = x_pa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize Wf (0.356505:ℝ) (0.356505:ℝ) (0.571284:ℝ) = x_Wa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize Wf (0.571284:ℝ) (0.356505:ℝ) (0.356505:ℝ) = x_Wt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        norm_num [eps, max_def] at *
        linarith
    · dsimp only [L_row08]
      simp only [Admissible, memOf, ell, noExcess, L_row08, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
      push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3
      generalize p (0.391494:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.308039:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.308039:ℝ) (0.308039:ℝ) (0.391494:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.391494:ℝ) (0.308039:ℝ) (0.308039:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.413148:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.356505:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.356505:ℝ) (0.356505:ℝ) (0.413148:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.413148:ℝ) (0.356505:ℝ) (0.356505:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.571284:ℝ) = x_pt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.356505:ℝ) = x_pa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.356505:ℝ) (0.356505:ℝ) (0.571284:ℝ) = x_Wa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.571284:ℝ) (0.356505:ℝ) (0.356505:ℝ) = x_Wt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      norm_num [eps, max_def] at *
      repeat' apply And.intro
      all_goals linarith
  · simp only [Admissible, memOf, ell, noExcess, L_row08, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
    push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3
    generalize p (0.391494:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.308039:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.308039:ℝ) (0.308039:ℝ) (0.391494:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.391494:ℝ) (0.308039:ℝ) (0.308039:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.413148:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.356505:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.356505:ℝ) (0.356505:ℝ) (0.413148:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.413148:ℝ) (0.356505:ℝ) (0.356505:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.571284:ℝ) = x_pt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.356505:ℝ) = x_pa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.356505:ℝ) (0.356505:ℝ) (0.571284:ℝ) = x_Wa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.571284:ℝ) (0.356505:ℝ) (0.356505:ℝ) = x_Wt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    norm_num [eps, max_def] at *
    linarith
  · simp only [Admissible, memOf, ell, noExcess, L_row08, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
    push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3
    generalize p (0.391494:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.308039:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.308039:ℝ) (0.308039:ℝ) (0.391494:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.391494:ℝ) (0.308039:ℝ) (0.308039:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.413148:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.356505:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.356505:ℝ) (0.356505:ℝ) (0.413148:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.413148:ℝ) (0.356505:ℝ) (0.356505:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.571284:ℝ) = x_pt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.356505:ℝ) = x_pa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.356505:ℝ) (0.356505:ℝ) (0.571284:ℝ) = x_Wa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.571284:ℝ) (0.356505:ℝ) (0.356505:ℝ) = x_Wt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    norm_num [eps, max_def] at *
    split_ifs <;> linarith

/-- Configuration of table row `row09` (k = 4): chain cosines and bucket cosines. -/
noncomputable def L_row09 : List (ℝ × ℝ) := [((0.40903:ℝ), (0.319275:ℝ)), ((0.421388:ℝ), (0.347442:ℝ)), ((0.562517:ℝ), (0.347442:ℝ))]

lemma row09_arith : RowArith 4 0.1825 0.287445 := by
  have pt1 := p_enc (0.40903:ℝ) ((40903:ℚ)/100000) (by push_cast; norm_num) 0 15 (-264140883/2000000000) (-660352147/5000000000) (by decide +kernel)
  have pa1 := p_enc (0.319275:ℝ) ((12771:ℚ)/40000) (by push_cast; norm_num) 0 12 (-15511069/200000000) (-775553329/10000000000) (by decide +kernel)
  have Wa1 := Wf_enc (0.319275:ℝ) (0.319275:ℝ) (0.40903:ℝ) ((12771:ℚ)/40000) ((12771:ℚ)/40000) ((40903:ℚ)/100000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 0 14 (-1127406493/10000000000) (-281851593/2500000000) (by decide +kernel)
  have Wt1 := Wf_enc (0.40903:ℝ) (0.319275:ℝ) (0.319275:ℝ) ((40903:ℚ)/100000) ((12771:ℚ)/40000) ((12771:ℚ)/40000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 0 17 (-836278729/5000000000) (-1672557337/10000000000) (by decide +kernel)
  have pt2 := p_enc (0.421388:ℝ) ((105347:ℚ)/250000) (by push_cast; norm_num) 0 16 (-176269649/1250000000) (-1410157071/10000000000) (by decide +kernel)
  have pa2 := p_enc (0.347442:ℝ) ((173721:ℚ)/500000) (by push_cast; norm_num) 0 13 (-463996993/5000000000) (-185598773/2000000000) (by decide +kernel)
  have Wa2 := Wf_enc (0.347442:ℝ) (0.347442:ℝ) (0.421388:ℝ) ((173721:ℚ)/500000) ((173721:ℚ)/500000) ((105347:ℚ)/250000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 0 15 (-53713447/400000000) (-671418027/5000000000) (by decide +kernel)
  have Wt2 := Wf_enc (0.421388:ℝ) (0.347442:ℝ) (0.347442:ℝ) ((105347:ℚ)/250000) ((173721:ℚ)/500000) ((173721:ℚ)/500000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 0 18 (-1824999381/10000000000) (-91249963/500000000) (by decide +kernel)
  have pt3 := p_enc (0.562517:ℝ) ((562517:ℚ)/1000000) (by push_cast; norm_num) 1 28 (-34301829/125000000) (-2744146199/10000000000) (by decide +kernel)
  have pa3 := p_enc (0.347442:ℝ) ((173721:ℚ)/500000) (by push_cast; norm_num) 0 13 (-463996993/5000000000) (-185598773/2000000000) (by decide +kernel)
  have Wa3 := Wf_enc (0.347442:ℝ) (0.347442:ℝ) (0.562517:ℝ) ((173721:ℚ)/500000) ((173721:ℚ)/500000) ((562517:ℚ)/1000000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 0 14 (-1210742403/10000000000) (-605371141/5000000000) (by decide +kernel)
  have Wt3 := Wf_enc (0.562517:ℝ) (0.347442:ℝ) (0.347442:ℝ) ((562517:ℚ)/1000000) ((173721:ℚ)/500000) ((173721:ℚ)/500000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 1 24 (-189180921/625000000) (-605378923/2000000000) (by decide +kernel)
  have hchain : chainOK 1 [(0.40903:ℝ), (0.421388:ℝ), (0.562517:ℝ)] := by
    apply chain4_ok _ _ _ (1.087170639:ℝ) (1.08717064:ℝ) (1.125032744:ℝ) (1.125032746:ℝ) <;> norm_num
  refine ⟨L_row09, memOf L_row09, by simp [L_row09], ?_, ?_, ?_⟩
  · refine ⟨by simp [L_row09], rfl, ?_, by simpa [L_row09] using hchain, ?_, ?_, ?_⟩
    · intro x hx
      simp only [L_row09, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num [LevelOK, wq]
    · simp only [Admissible, memOf, ell, noExcess, L_row09, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
      push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3
      generalize p (0.40903:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.319275:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.319275:ℝ) (0.319275:ℝ) (0.40903:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.40903:ℝ) (0.319275:ℝ) (0.319275:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.421388:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.347442:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.347442:ℝ) (0.347442:ℝ) (0.421388:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.421388:ℝ) (0.347442:ℝ) (0.347442:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.562517:ℝ) = x_pt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.347442:ℝ) = x_pa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.347442:ℝ) (0.347442:ℝ) (0.562517:ℝ) = x_Wa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.562517:ℝ) (0.347442:ℝ) (0.347442:ℝ) = x_Wt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      norm_num [eps, max_def] at *
      linarith
    · intro x hx
      simp only [L_row09, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      all_goals
        dsimp only
        simp only [Admissible, memOf, ell, noExcess, L_row09, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
        push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3
        generalize p (0.40903:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize p (0.319275:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize Wf (0.319275:ℝ) (0.319275:ℝ) (0.40903:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize Wf (0.40903:ℝ) (0.319275:ℝ) (0.319275:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize p (0.421388:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize p (0.347442:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize Wf (0.347442:ℝ) (0.347442:ℝ) (0.421388:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize Wf (0.421388:ℝ) (0.347442:ℝ) (0.347442:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize p (0.562517:ℝ) = x_pt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize p (0.347442:ℝ) = x_pa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize Wf (0.347442:ℝ) (0.347442:ℝ) (0.562517:ℝ) = x_Wa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize Wf (0.562517:ℝ) (0.347442:ℝ) (0.347442:ℝ) = x_Wt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        norm_num [eps, max_def] at *
        linarith
    · dsimp only [L_row09]
      simp only [Admissible, memOf, ell, noExcess, L_row09, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
      push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3
      generalize p (0.40903:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.319275:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.319275:ℝ) (0.319275:ℝ) (0.40903:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.40903:ℝ) (0.319275:ℝ) (0.319275:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.421388:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.347442:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.347442:ℝ) (0.347442:ℝ) (0.421388:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.421388:ℝ) (0.347442:ℝ) (0.347442:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.562517:ℝ) = x_pt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.347442:ℝ) = x_pa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.347442:ℝ) (0.347442:ℝ) (0.562517:ℝ) = x_Wa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.562517:ℝ) (0.347442:ℝ) (0.347442:ℝ) = x_Wt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      norm_num [eps, max_def] at *
      repeat' apply And.intro
      all_goals linarith
  · simp only [Admissible, memOf, ell, noExcess, L_row09, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
    push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3
    generalize p (0.40903:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.319275:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.319275:ℝ) (0.319275:ℝ) (0.40903:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.40903:ℝ) (0.319275:ℝ) (0.319275:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.421388:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.347442:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.347442:ℝ) (0.347442:ℝ) (0.421388:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.421388:ℝ) (0.347442:ℝ) (0.347442:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.562517:ℝ) = x_pt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.347442:ℝ) = x_pa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.347442:ℝ) (0.347442:ℝ) (0.562517:ℝ) = x_Wa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.562517:ℝ) (0.347442:ℝ) (0.347442:ℝ) = x_Wt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    norm_num [eps, max_def] at *
    linarith
  · simp only [Admissible, memOf, ell, noExcess, L_row09, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
    push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3
    generalize p (0.40903:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.319275:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.319275:ℝ) (0.319275:ℝ) (0.40903:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.40903:ℝ) (0.319275:ℝ) (0.319275:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.421388:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.347442:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.347442:ℝ) (0.347442:ℝ) (0.421388:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.421388:ℝ) (0.347442:ℝ) (0.347442:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.562517:ℝ) = x_pt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.347442:ℝ) = x_pa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.347442:ℝ) (0.347442:ℝ) (0.562517:ℝ) = x_Wa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.562517:ℝ) (0.347442:ℝ) (0.347442:ℝ) = x_Wt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    norm_num [eps, max_def] at *
    split_ifs <;> linarith

/-- Configuration of table row `row10` (k = 4): chain cosines and bucket cosines. -/
noncomputable def L_row10 : List (ℝ × ℝ) := [((0.421839:ℝ), (0.327592:ℝ)), ((0.427497:ℝ), (0.340665:ℝ)), ((0.556087:ℝ), (0.340665:ℝ))]

lemma row10_arith : RowArith 4 0.1846 0.287305 := by
  have pt1 := p_enc (0.421839:ℝ) ((421839:ℚ)/1000000) (by push_cast; norm_num) 0 16 (-706746749/5000000000) (-1413493377/10000000000) (by decide +kernel)
  have pa1 := p_enc (0.327592:ℝ) ((40949:ℚ)/125000) (by push_cast; norm_num) 0 12 (-204724221/2500000000) (-818896763/10000000000) (by decide +kernel)
  have Wa1 := Wf_enc (0.327592:ℝ) (0.327592:ℝ) (0.421839:ℝ) ((40949:ℚ)/125000) ((40949:ℚ)/125000) ((421839:ℚ)/1000000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 0 14 (-1180431437/10000000000) (-295107829/2500000000) (by decide +kernel)
  have Wt1 := Wf_enc (0.421839:ℝ) (0.327592:ℝ) (0.327592:ℝ) ((421839:ℚ)/1000000) ((40949:ℚ)/125000) ((40949:ℚ)/125000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 0 18 (-1775028051/10000000000) (-177502793/1000000000) (by decide +kernel)
  have pt2 := p_enc (0.427497:ℝ) ((427497:ℚ)/1000000) (by push_cast; norm_num) 0 16 (-1455785701/10000000000) (-72789279/500000000) (by decide +kernel)
  have pa2 := p_enc (0.340665:ℝ) ((68133:ℚ)/200000) (by push_cast; norm_num) 0 12 (-444919131/5000000000) (-889838141/10000000000) (by decide +kernel)
  have Wa2 := Wf_enc (0.340665:ℝ) (0.340665:ℝ) (0.427497:ℝ) ((68133:ℚ)/200000) ((68133:ℚ)/200000) ((427497:ℚ)/1000000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 0 15 (-1280021381/10000000000) (-64001063/500000000) (by decide +kernel)
  have Wt2 := Wf_enc (0.427497:ℝ) (0.340665:ℝ) (0.340665:ℝ) ((427497:ℚ)/1000000) ((68133:ℚ)/200000) ((68133:ℚ)/200000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 0 18 (-1845968819/10000000000) (-922984349/5000000000) (by decide +kernel)
  have pt3 := p_enc (0.556087:ℝ) ((556087:ℚ)/1000000) (by push_cast; norm_num) 1 29 (-2668642127/10000000000) (-1334321003/5000000000) (by decide +kernel)
  have pa3 := p_enc (0.340665:ℝ) ((68133:ℚ)/200000) (by push_cast; norm_num) 0 12 (-444919131/5000000000) (-889838141/10000000000) (by decide +kernel)
  have Wa3 := Wf_enc (0.340665:ℝ) (0.340665:ℝ) (0.556087:ℝ) ((68133:ℚ)/200000) ((68133:ℚ)/200000) ((556087:ℚ)/1000000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 0 14 (-1165197683/10000000000) (-582598781/5000000000) (by decide +kernel)
  have Wt3 := Wf_enc (0.556087:ℝ) (0.340665:ℝ) (0.340665:ℝ) ((556087:ℚ)/1000000) ((68133:ℚ)/200000) ((68133:ℚ)/200000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 1 25 (-736000387/2500000000) (-2944001427/10000000000) (by decide +kernel)
  have hchain : chainOK 1 [(0.421839:ℝ), (0.427497:ℝ), (0.556087:ℝ)] := by
    apply chain4_ok _ _ _ (1.075324137:ℝ) (1.075324138:ℝ) (1.11217189:ℝ) (1.112171891:ℝ) <;> norm_num
  refine ⟨L_row10, memOf L_row10, by simp [L_row10], ?_, ?_, ?_⟩
  · refine ⟨by simp [L_row10], rfl, ?_, by simpa [L_row10] using hchain, ?_, ?_, ?_⟩
    · intro x hx
      simp only [L_row10, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num [LevelOK, wq]
    · simp only [Admissible, memOf, ell, noExcess, L_row10, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
      push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3
      generalize p (0.421839:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.327592:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.327592:ℝ) (0.327592:ℝ) (0.421839:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.421839:ℝ) (0.327592:ℝ) (0.327592:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.427497:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.340665:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.340665:ℝ) (0.340665:ℝ) (0.427497:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.427497:ℝ) (0.340665:ℝ) (0.340665:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.556087:ℝ) = x_pt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.340665:ℝ) = x_pa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.340665:ℝ) (0.340665:ℝ) (0.556087:ℝ) = x_Wa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.556087:ℝ) (0.340665:ℝ) (0.340665:ℝ) = x_Wt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      norm_num [eps, max_def] at *
      linarith
    · intro x hx
      simp only [L_row10, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      all_goals
        dsimp only
        simp only [Admissible, memOf, ell, noExcess, L_row10, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
        push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3
        generalize p (0.421839:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize p (0.327592:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize Wf (0.327592:ℝ) (0.327592:ℝ) (0.421839:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize Wf (0.421839:ℝ) (0.327592:ℝ) (0.327592:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize p (0.427497:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize p (0.340665:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize Wf (0.340665:ℝ) (0.340665:ℝ) (0.427497:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize Wf (0.427497:ℝ) (0.340665:ℝ) (0.340665:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize p (0.556087:ℝ) = x_pt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize p (0.340665:ℝ) = x_pa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize Wf (0.340665:ℝ) (0.340665:ℝ) (0.556087:ℝ) = x_Wa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize Wf (0.556087:ℝ) (0.340665:ℝ) (0.340665:ℝ) = x_Wt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        norm_num [eps, max_def] at *
        linarith
    · dsimp only [L_row10]
      simp only [Admissible, memOf, ell, noExcess, L_row10, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
      push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3
      generalize p (0.421839:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.327592:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.327592:ℝ) (0.327592:ℝ) (0.421839:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.421839:ℝ) (0.327592:ℝ) (0.327592:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.427497:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.340665:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.340665:ℝ) (0.340665:ℝ) (0.427497:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.427497:ℝ) (0.340665:ℝ) (0.340665:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.556087:ℝ) = x_pt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.340665:ℝ) = x_pa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.340665:ℝ) (0.340665:ℝ) (0.556087:ℝ) = x_Wa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.556087:ℝ) (0.340665:ℝ) (0.340665:ℝ) = x_Wt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      norm_num [eps, max_def] at *
      repeat' apply And.intro
      all_goals linarith
  · simp only [Admissible, memOf, ell, noExcess, L_row10, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
    push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3
    generalize p (0.421839:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.327592:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.327592:ℝ) (0.327592:ℝ) (0.421839:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.421839:ℝ) (0.327592:ℝ) (0.327592:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.427497:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.340665:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.340665:ℝ) (0.340665:ℝ) (0.427497:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.427497:ℝ) (0.340665:ℝ) (0.340665:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.556087:ℝ) = x_pt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.340665:ℝ) = x_pa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.340665:ℝ) (0.340665:ℝ) (0.556087:ℝ) = x_Wa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.556087:ℝ) (0.340665:ℝ) (0.340665:ℝ) = x_Wt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    norm_num [eps, max_def] at *
    linarith
  · simp only [Admissible, memOf, ell, noExcess, L_row10, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
    push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3
    generalize p (0.421839:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.327592:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.327592:ℝ) (0.327592:ℝ) (0.421839:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.421839:ℝ) (0.327592:ℝ) (0.327592:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.427497:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.340665:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.340665:ℝ) (0.340665:ℝ) (0.427497:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.427497:ℝ) (0.340665:ℝ) (0.340665:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.556087:ℝ) = x_pt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.340665:ℝ) = x_pa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.340665:ℝ) (0.340665:ℝ) (0.556087:ℝ) = x_Wa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.556087:ℝ) (0.340665:ℝ) (0.340665:ℝ) = x_Wt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    norm_num [eps, max_def] at *
    split_ifs <;> linarith

/-- Configuration of table row `row11` (k = 3): chain cosines and bucket cosines. -/
noncomputable def L_row11 : List (ℝ × ℝ) := [((0.378609:ℝ), (0.3587:ℝ)), ((0.557402:ℝ), (0.403315:ℝ))]

lemma row11_arith : RowArith 3 0.19 0.280649 := by
  have pt1 := p_enc (0.378609:ℝ) ((378609:ℚ)/1000000) (by push_cast; norm_num) 0 14 (-111606711/1000000000) (-1116066989/10000000000) (by decide +kernel)
  have pa1 := p_enc (0.3587:ℝ) ((3587:ℚ)/10000) (by push_cast; norm_num) 0 13 (-993508773/10000000000) (-248377163/2500000000) (by decide +kernel)
  have Wa1 := Wf_enc (0.3587:ℝ) (0.3587:ℝ) (0.378609:ℝ) ((3587:ℚ)/10000) ((3587:ℚ)/10000) ((378609:ℚ)/1000000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 0 16 (-74517457/500000000) (-1490349019/10000000000) (by decide +kernel)
  have Wt1 := Wf_enc (0.378609:ℝ) (0.3587:ℝ) (0.3587:ℝ) ((378609:ℚ)/1000000) ((3587:ℚ)/10000) ((3587:ℚ)/10000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 0 17 (-1612907477/10000000000) (-403226839/2500000000) (by decide +kernel)
  have pt2 := p_enc (0.557402:ℝ) ((278701:ℚ)/500000) (by push_cast; norm_num) 1 28 (-536789791/2000000000) (-1341974417/5000000000) (by decide +kernel)
  have pa2 := p_enc (0.403315:ℝ) ((80663:ℚ)/200000) (by push_cast; norm_num) 0 15 (-1280598563/10000000000) (-640299221/5000000000) (by decide +kernel)
  have Wa2 := Wf_enc (0.403315:ℝ) (0.403315:ℝ) (0.557402:ℝ) ((80663:ℚ)/200000) ((80663:ℚ)/200000) ((278701:ℚ)/500000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 0 17 (-1690250601/10000000000) (-21128131/125000000) (by decide +kernel)
  have Wt2 := Wf_enc (0.557402:ℝ) (0.403315:ℝ) (0.403315:ℝ) ((278701:ℚ)/500000) ((80663:ℚ)/200000) ((80663:ℚ)/200000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 1 23 (-3093600993/10000000000) (-386700109/1250000000) (by decide +kernel)
  have hchain : chainOK 1 [(0.378609:ℝ), (0.557402:ℝ)] := by
    apply chain3_ok _ _ (1.114801327:ℝ) (1.114801328:ℝ) <;> norm_num
  refine ⟨L_row11, memOf L_row11, by simp [L_row11], ?_, ?_, ?_⟩
  · refine ⟨by simp [L_row11], rfl, ?_, by simpa [L_row11] using hchain, ?_, ?_, ?_⟩
    · intro x hx
      simp only [L_row11, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num [LevelOK, wq]
    · simp only [Admissible, memOf, ell, noExcess, L_row11, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
      push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2
      generalize p (0.378609:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize p (0.3587:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize Wf (0.3587:ℝ) (0.3587:ℝ) (0.378609:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize Wf (0.378609:ℝ) (0.3587:ℝ) (0.3587:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize p (0.557402:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize p (0.403315:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize Wf (0.403315:ℝ) (0.403315:ℝ) (0.557402:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize Wf (0.557402:ℝ) (0.403315:ℝ) (0.403315:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      norm_num [eps, max_def] at *
      linarith
    · intro x hx
      simp only [L_row11, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      all_goals
        dsimp only
        simp only [Admissible, memOf, ell, noExcess, L_row11, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
        push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2
        generalize p (0.378609:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
        generalize p (0.3587:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
        generalize Wf (0.3587:ℝ) (0.3587:ℝ) (0.378609:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
        generalize Wf (0.378609:ℝ) (0.3587:ℝ) (0.3587:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
        generalize p (0.557402:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
        generalize p (0.403315:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
        generalize Wf (0.403315:ℝ) (0.403315:ℝ) (0.557402:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
        generalize Wf (0.557402:ℝ) (0.403315:ℝ) (0.403315:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
        norm_num [eps, max_def] at *
        linarith
    · dsimp only [L_row11]
      simp only [Admissible, memOf, ell, noExcess, L_row11, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
      push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2
      generalize p (0.378609:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize p (0.3587:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize Wf (0.3587:ℝ) (0.3587:ℝ) (0.378609:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize Wf (0.378609:ℝ) (0.3587:ℝ) (0.3587:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize p (0.557402:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize p (0.403315:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize Wf (0.403315:ℝ) (0.403315:ℝ) (0.557402:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize Wf (0.557402:ℝ) (0.403315:ℝ) (0.403315:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      norm_num [eps, max_def] at *
      repeat' apply And.intro
      all_goals linarith
  · simp only [Admissible, memOf, ell, noExcess, L_row11, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
    push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2
    generalize p (0.378609:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize p (0.3587:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize Wf (0.3587:ℝ) (0.3587:ℝ) (0.378609:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize Wf (0.378609:ℝ) (0.3587:ℝ) (0.3587:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize p (0.557402:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize p (0.403315:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize Wf (0.403315:ℝ) (0.403315:ℝ) (0.557402:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize Wf (0.557402:ℝ) (0.403315:ℝ) (0.403315:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    norm_num [eps, max_def] at *
    linarith
  · simp only [Admissible, memOf, ell, noExcess, L_row11, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
    push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2
    generalize p (0.378609:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize p (0.3587:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize Wf (0.3587:ℝ) (0.3587:ℝ) (0.378609:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize Wf (0.378609:ℝ) (0.3587:ℝ) (0.3587:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize p (0.557402:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize p (0.403315:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize Wf (0.403315:ℝ) (0.403315:ℝ) (0.557402:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize Wf (0.557402:ℝ) (0.403315:ℝ) (0.403315:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    norm_num [eps, max_def] at *
    split_ifs <;> linarith

/-- Configuration of table row `row12` (k = 3): chain cosines and bucket cosines. -/
noncomputable def L_row12 : List (ℝ × ℝ) := [((0.410443:ℝ), (0.368552:ℝ)), ((0.542936:ℝ), (0.384974:ℝ))]

lemma row12_arith : RowArith 3 0.1925 0.279693 := by
  have pt1 := p_enc (0.410443:ℝ) ((410443:ℚ)/1000000) (by push_cast; norm_num) 0 15 (-665371099/5000000000) (-1330742077/10000000000) (by decide +kernel)
  have pa1 := p_enc (0.368552:ℝ) ((46069:ℚ)/125000) (by push_cast; norm_num) 0 13 (-131633701/1250000000) (-1053069487/10000000000) (by decide +kernel)
  have Wa1 := Wf_enc (0.368552:ℝ) (0.368552:ℝ) (0.410443:ℝ) ((46069:ℚ)/125000) ((46069:ℚ)/125000) ((410443:ℚ)/1000000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 0 16 (-771642439/5000000000) (-1543284757/10000000000) (by decide +kernel)
  have Wt1 := Wf_enc (0.410443:ℝ) (0.368552:ℝ) (0.368552:ℝ) ((410443:ℚ)/1000000) ((46069:ℚ)/125000) ((46069:ℚ)/125000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 0 18 (-1820957467/10000000000) (-910478673/5000000000) (by decide +kernel)
  have pt2 := p_enc (0.542936:ℝ) ((67867:ℚ)/125000) (by push_cast; norm_num) 1 31 (-314908559/1250000000) (-2519268351/10000000000) (by decide +kernel)
  have pa2 := p_enc (0.384974:ℝ) ((192487:ℚ)/500000) (by push_cast; norm_num) 0 14 (-231421813/2000000000) (-72319309/625000000) (by decide +kernel)
  have Wa2 := Wf_enc (0.384974:ℝ) (0.384974:ℝ) (0.542936:ℝ) ((192487:ℚ)/500000) ((192487:ℚ)/500000) ((67867:ℚ)/125000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 0 16 (-384706517/2500000000) (-1538825947/10000000000) (by decide +kernel)
  have Wt2 := Wf_enc (0.542936:ℝ) (0.384974:ℝ) (0.384974:ℝ) ((67867:ℚ)/125000) ((192487:ℚ)/500000) ((192487:ℚ)/500000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 1 25 (-116039419/400000000) (-1450492677/5000000000) (by decide +kernel)
  have hchain : chainOK 1 [(0.410443:ℝ), (0.542936:ℝ)] := by
    apply chain3_ok _ _ (1.085870157:ℝ) (1.085870158:ℝ) <;> norm_num
  refine ⟨L_row12, memOf L_row12, by simp [L_row12], ?_, ?_, ?_⟩
  · refine ⟨by simp [L_row12], rfl, ?_, by simpa [L_row12] using hchain, ?_, ?_, ?_⟩
    · intro x hx
      simp only [L_row12, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num [LevelOK, wq]
    · simp only [Admissible, memOf, ell, noExcess, L_row12, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
      push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2
      generalize p (0.410443:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize p (0.368552:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize Wf (0.368552:ℝ) (0.368552:ℝ) (0.410443:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize Wf (0.410443:ℝ) (0.368552:ℝ) (0.368552:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize p (0.542936:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize p (0.384974:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize Wf (0.384974:ℝ) (0.384974:ℝ) (0.542936:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize Wf (0.542936:ℝ) (0.384974:ℝ) (0.384974:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      norm_num [eps, max_def] at *
      linarith
    · intro x hx
      simp only [L_row12, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      all_goals
        dsimp only
        simp only [Admissible, memOf, ell, noExcess, L_row12, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
        push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2
        generalize p (0.410443:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
        generalize p (0.368552:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
        generalize Wf (0.368552:ℝ) (0.368552:ℝ) (0.410443:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
        generalize Wf (0.410443:ℝ) (0.368552:ℝ) (0.368552:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
        generalize p (0.542936:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
        generalize p (0.384974:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
        generalize Wf (0.384974:ℝ) (0.384974:ℝ) (0.542936:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
        generalize Wf (0.542936:ℝ) (0.384974:ℝ) (0.384974:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
        norm_num [eps, max_def] at *
        linarith
    · dsimp only [L_row12]
      simp only [Admissible, memOf, ell, noExcess, L_row12, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
      push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2
      generalize p (0.410443:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize p (0.368552:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize Wf (0.368552:ℝ) (0.368552:ℝ) (0.410443:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize Wf (0.410443:ℝ) (0.368552:ℝ) (0.368552:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize p (0.542936:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize p (0.384974:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize Wf (0.384974:ℝ) (0.384974:ℝ) (0.542936:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize Wf (0.542936:ℝ) (0.384974:ℝ) (0.384974:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      norm_num [eps, max_def] at *
      repeat' apply And.intro
      all_goals linarith
  · simp only [Admissible, memOf, ell, noExcess, L_row12, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
    push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2
    generalize p (0.410443:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize p (0.368552:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize Wf (0.368552:ℝ) (0.368552:ℝ) (0.410443:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize Wf (0.410443:ℝ) (0.368552:ℝ) (0.368552:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize p (0.542936:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize p (0.384974:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize Wf (0.384974:ℝ) (0.384974:ℝ) (0.542936:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize Wf (0.542936:ℝ) (0.384974:ℝ) (0.384974:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    norm_num [eps, max_def] at *
    linarith
  · simp only [Admissible, memOf, ell, noExcess, L_row12, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
    push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2
    generalize p (0.410443:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize p (0.368552:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize Wf (0.368552:ℝ) (0.368552:ℝ) (0.410443:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize Wf (0.410443:ℝ) (0.368552:ℝ) (0.368552:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize p (0.542936:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize p (0.384974:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize Wf (0.384974:ℝ) (0.384974:ℝ) (0.542936:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize Wf (0.542936:ℝ) (0.384974:ℝ) (0.384974:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    norm_num [eps, max_def] at *
    split_ifs <;> linarith

/-- Configuration of table row `row13` (k = 3): chain cosines and bucket cosines. -/
noncomputable def L_row13 : List (ℝ × ℝ) := [((0.414316:ℝ), (0.369869:ℝ)), ((0.541149:ℝ), (0.382646:ℝ))]

lemma row13_arith : RowArith 3 0.1929 0.279680 := by
  have pt1 := p_enc (0.414316:ℝ) ((103579:ℚ)/250000) (by push_cast; norm_num) 0 15 (-1358505637/10000000000) (-339626379/2500000000) (by decide +kernel)
  have pa1 := p_enc (0.369869:ℝ) ((369869:ℚ)/1000000) (by push_cast; norm_num) 0 13 (-530595963/5000000000) (-212238361/2000000000) (by decide +kernel)
  have Wa1 := Wf_enc (0.369869:ℝ) (0.369869:ℝ) (0.414316:ℝ) ((369869:ℚ)/1000000) ((369869:ℚ)/1000000) ((103579:ℚ)/250000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 0 16 (-775431597/5000000000) (-1550863073/10000000000) (by decide +kernel)
  have Wt1 := Wf_enc (0.414316:ℝ) (0.369869:ℝ) (0.369869:ℝ) ((103579:ℚ)/250000) ((369869:ℚ)/1000000) ((369869:ℚ)/1000000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 0 18 (-369635381/2000000000) (-115511049/625000000) (by decide +kernel)
  have pt2 := p_enc (0.541149:ℝ) ((541149:ℚ)/1000000) (by push_cast; norm_num) 1 31 (-1249740013/5000000000) (-499895981/2000000000) (by decide +kernel)
  have pa2 := p_enc (0.382646:ℝ) ((191323:ℚ)/500000) (by push_cast; norm_num) 0 14 (-1141991441/10000000000) (-28549783/250000000) (by decide +kernel)
  have Wa2 := Wf_enc (0.382646:ℝ) (0.382646:ℝ) (0.541149:ℝ) ((191323:ℚ)/500000) ((191323:ℚ)/500000) ((541149:ℚ)/1000000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 0 16 (-152013277/1000000000) (-1520132649/10000000000) (by decide +kernel)
  have Wt2 := Wf_enc (0.541149:ℝ) (0.382646:ℝ) (0.382646:ℝ) ((541149:ℚ)/1000000) ((191323:ℚ)/500000) ((191323:ℚ)/500000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 1 26 (-719405339/2500000000) (-575524247/2000000000) (by decide +kernel)
  have hchain : chainOK 1 [(0.414316:ℝ), (0.541149:ℝ)] := by
    apply chain3_ok _ _ (1.082297556:ℝ) (1.082297557:ℝ) <;> norm_num
  refine ⟨L_row13, memOf L_row13, by simp [L_row13], ?_, ?_, ?_⟩
  · refine ⟨by simp [L_row13], rfl, ?_, by simpa [L_row13] using hchain, ?_, ?_, ?_⟩
    · intro x hx
      simp only [L_row13, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num [LevelOK, wq]
    · simp only [Admissible, memOf, ell, noExcess, L_row13, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
      push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2
      generalize p (0.414316:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize p (0.369869:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize Wf (0.369869:ℝ) (0.369869:ℝ) (0.414316:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize Wf (0.414316:ℝ) (0.369869:ℝ) (0.369869:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize p (0.541149:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize p (0.382646:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize Wf (0.382646:ℝ) (0.382646:ℝ) (0.541149:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize Wf (0.541149:ℝ) (0.382646:ℝ) (0.382646:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      norm_num [eps, max_def] at *
      linarith
    · intro x hx
      simp only [L_row13, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      all_goals
        dsimp only
        simp only [Admissible, memOf, ell, noExcess, L_row13, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
        push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2
        generalize p (0.414316:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
        generalize p (0.369869:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
        generalize Wf (0.369869:ℝ) (0.369869:ℝ) (0.414316:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
        generalize Wf (0.414316:ℝ) (0.369869:ℝ) (0.369869:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
        generalize p (0.541149:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
        generalize p (0.382646:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
        generalize Wf (0.382646:ℝ) (0.382646:ℝ) (0.541149:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
        generalize Wf (0.541149:ℝ) (0.382646:ℝ) (0.382646:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
        norm_num [eps, max_def] at *
        linarith
    · dsimp only [L_row13]
      simp only [Admissible, memOf, ell, noExcess, L_row13, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
      push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2
      generalize p (0.414316:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize p (0.369869:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize Wf (0.369869:ℝ) (0.369869:ℝ) (0.414316:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize Wf (0.414316:ℝ) (0.369869:ℝ) (0.369869:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize p (0.541149:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize p (0.382646:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize Wf (0.382646:ℝ) (0.382646:ℝ) (0.541149:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      generalize Wf (0.541149:ℝ) (0.382646:ℝ) (0.382646:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
      norm_num [eps, max_def] at *
      repeat' apply And.intro
      all_goals linarith
  · simp only [Admissible, memOf, ell, noExcess, L_row13, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
    push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2
    generalize p (0.414316:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize p (0.369869:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize Wf (0.369869:ℝ) (0.369869:ℝ) (0.414316:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize Wf (0.414316:ℝ) (0.369869:ℝ) (0.369869:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize p (0.541149:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize p (0.382646:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize Wf (0.382646:ℝ) (0.382646:ℝ) (0.541149:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize Wf (0.541149:ℝ) (0.382646:ℝ) (0.382646:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    norm_num [eps, max_def] at *
    linarith
  · simp only [Admissible, memOf, ell, noExcess, L_row13, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
    push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2
    generalize p (0.414316:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize p (0.369869:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize Wf (0.369869:ℝ) (0.369869:ℝ) (0.414316:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize Wf (0.414316:ℝ) (0.369869:ℝ) (0.369869:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize p (0.541149:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize p (0.382646:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize Wf (0.382646:ℝ) (0.382646:ℝ) (0.541149:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    generalize Wf (0.541149:ℝ) (0.382646:ℝ) (0.382646:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 ⊢
    norm_num [eps, max_def] at *
    split_ifs <;> linarith

/-! ## Main theorems: table rows 8 to 13 -/

/-- Table row `m = 0.1800` (k = 4, time `0.288084`), assuming the nested-search cost model of [1]. -/
theorem row08 {Ach : ℕ → ℝ → ℝ → Prop} (h : NestedSearchCost Ach) :
    RowClaim Ach 4 0.18 0.288084 := rowClaim_of_arith h row08_arith

/-- Table row `m = 0.1825` (k = 4, time `0.287445`). -/
theorem row09 {Ach : ℕ → ℝ → ℝ → Prop} (h : NestedSearchCost Ach) :
    RowClaim Ach 4 0.1825 0.287445 := rowClaim_of_arith h row09_arith

/-- Table row `m = 0.1846` (k = 4, time `0.287305`). -/
theorem row10 {Ach : ℕ → ℝ → ℝ → Prop} (h : NestedSearchCost Ach) :
    RowClaim Ach 4 0.1846 0.287305 := rowClaim_of_arith h row10_arith

/-- Table row `m = 0.1900` (k = 3, time `0.280649`; implied by [1, Lemma 3.16]). -/
theorem row11 {Ach : ℕ → ℝ → ℝ → Prop} (h : NestedSearchCost Ach) :
    RowClaim Ach 3 0.19 0.280649 := rowClaim_of_arith h row11_arith

/-- Table row `m = 0.1925` (k = 3, time `0.279693`; implied by [1, Lemma 3.16]). -/
theorem row12 {Ach : ℕ → ℝ → ℝ → Prop} (h : NestedSearchCost Ach) :
    RowClaim Ach 3 0.1925 0.279693 := rowClaim_of_arith h row12_arith

/-- Table row `m = 0.1929` (k = 3, time `0.279680`; implied by [1, Lemma 3.16]). -/
theorem row13 {Ach : ℕ → ℝ → ℝ → Prop} (h : NestedSearchCost Ach) :
    RowClaim Ach 3 0.1929 0.279680 := rowClaim_of_arith h row13_arith

/-! ## Non-vacuity -/

/-- The sieve predicate that records exactly the cost formula of an admissible configuration. -/
def AchExact (k : ℕ) (m t : ℝ) : Prop :=
  ∃ L : List (ℝ × ℝ), L.length + 1 = k ∧ Admissible m L ∧ t = sieveTime m L

/-- The hypothesis `NestedSearchCost` is satisfiable. -/
lemma nestedSearchCost_content : NestedSearchCost AchExact :=
  fun _ L hL => ⟨L, rfl, hL, rfl⟩

/-- The six rows hold for the satisfying instance, so the theorems are not vacuous. -/
lemma rows_content :
    RowClaim AchExact 4 0.18 0.288084 ∧ RowClaim AchExact 4 0.1825 0.287445 ∧
    RowClaim AchExact 4 0.1846 0.287305 ∧ RowClaim AchExact 3 0.19 0.280649 ∧
    RowClaim AchExact 3 0.1925 0.279693 ∧ RowClaim AchExact 3 0.1929 0.279680 :=
  ⟨row08 nestedSearchCost_content, row09 nestedSearchCost_content, row10 nestedSearchCost_content,
   row11 nestedSearchCost_content, row12 nestedSearchCost_content, row13 nestedSearchCost_content⟩

/-- Without the hypothesis the conclusion fails: for the empty sieve predicate no row holds. -/
lemma rows_fail_without_hypothesis (k : ℕ) (M T : ℝ) :
    ¬ RowClaim (fun _ _ _ => False) k M T := by
  rintro ⟨_, _, _, _, _, _, h⟩
  exact h

#print axioms row08
#print axioms row09
#print axioms row10
#print axioms row11
#print axioms row12
#print axioms row13
#print axioms nestedSearchCost_content
#print axioms rows_content
#print axioms rows_fail_without_hypothesis

end TupC2
