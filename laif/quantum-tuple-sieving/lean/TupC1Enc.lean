import Mathlib
/-! Helper module: rational interval enclosures of `log` and the base 2 logarithm.
`IV.Mem x I` says that the real number `x` lies in the rational interval `I`.
`logEnc q N` is computed from the first `N` terms of the series of `2 artanh ((q-1)/(q+1))` with a geometric
tail bound; `lg2Enc` divides by the enclosure of `log 2` from Mathlib. -/
namespace TupC1

/-- A closed interval with rational endpoints. -/
structure IV where
  lo : ℚ
  hi : ℚ

/-- Membership of a real number in a rational interval. -/
def IV.Mem (x : ℝ) (I : IV) : Prop := (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

/-- Partial sum `sum_{k<N} 2 y^(2k+1)/(2k+1)`. -/
def atanhSum (y : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => atanhSum y n + 2 * y ^ (2 * n + 1) / (2 * n + 1)

/-- Enclosure of `log q` by `N` terms of the artanh series. -/
def logEnc (q : ℚ) (N : ℕ) : IV :=
  let y := (q - 1) / (q + 1)
  let s := atanhSum y N
  let e := 2 * |y| ^ (2 * N + 1) / ((2 * N + 1) * (1 - y ^ 2))
  ⟨s - e, s + e⟩

lemma atanhSum_cast (y : ℚ) (N : ℕ) :
    ((atanhSum y N : ℚ) : ℝ) = ∑ k ∈ Finset.range N, (2 : ℝ) * (1 / (2 * k + 1)) * (y : ℝ) ^ (2 * k + 1) := by
  induction N with
  | zero => simp [atanhSum]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [atanhSum]
    push_cast
    ring

theorem log_mem (q : ℚ) (hq : 0 < q) (N : ℕ) : IV.Mem (Real.log q) (logEnc q N) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  set y : ℝ := ((q : ℝ) - 1) / ((q : ℝ) + 1) with hy
  have hyc : (((q - 1) / (q + 1) : ℚ) : ℝ) = y := by rw [hy]; push_cast; rfl
  have hy1 : |y| < 1 := by
    rw [abs_lt, hy]
    constructor
    · rw [lt_div_iff₀ (by linarith)]; linarith
    · rw [div_lt_iff₀ (by linarith)]; linarith
  have hy2 : y ^ 2 < 1 := by
    have := abs_lt.mp hy1
    nlinarith
  have hsum := Real.hasSum_log_sub_log_of_abs_lt_one hy1
  have hlog : Real.log (1 + y) - Real.log (1 - y) = Real.log q := by
    have h1 : 1 + y = 2 * q / (q + 1) := by rw [hy]; field_simp; ring
    have h2 : 1 - y = 2 / (q + 1) := by rw [hy]; field_simp; ring
    have h3 : (1 + y) / (1 - y) = q := by rw [h1, h2]; field_simp
    rw [← Real.log_div (by rw [h1]; positivity) (by rw [h2]; positivity), h3]
  rw [hlog] at hsum
  set f : ℕ → ℝ := fun k : ℕ => (2 : ℝ) * (1 / (2 * k + 1)) * y ^ (2 * k + 1) with hf
  have htot := hsum.summable.sum_add_tsum_nat_add N
  rw [hsum.tsum_eq] at htot
  -- tail bound
  have hc0 : 0 ≤ y ^ 2 := sq_nonneg y
  have hgeo := (hasSum_geometric_of_lt_one hc0 hy2).mul_left (2 / (2 * (N : ℝ) + 1) * |y| ^ (2 * N + 1))
  have hbound : ‖∑' i, f (i + N)‖ ≤ 2 / (2 * (N : ℝ) + 1) * |y| ^ (2 * N + 1) * (1 - y ^ 2)⁻¹ := by
    refine tsum_of_norm_bounded hgeo (fun i => ?_)
    simp only [hf, Real.norm_eq_abs]
    have hN : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
    have hi : (0 : ℝ) < 2 * ((i + N : ℕ) : ℝ) + 1 := by positivity
    rw [abs_mul, abs_mul, abs_pow]
    have e1 : |(2 : ℝ)| = 2 := abs_of_pos (by norm_num)
    have e2 : |1 / (2 * ((i + N : ℕ) : ℝ) + 1)| = 1 / (2 * ((i + N : ℕ) : ℝ) + 1) := abs_of_pos (by positivity)
    rw [e1, e2]
    have hle : 1 / (2 * ((i + N : ℕ) : ℝ) + 1) ≤ 1 / (2 * (N : ℝ) + 1) := by
      apply one_div_le_one_div_of_le hN
      push_cast; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
    have hpow : |y| ^ (2 * (i + N) + 1) = |y| ^ (2 * N + 1) * (y ^ 2) ^ i := by
      rw [show 2 * (i + N) + 1 = (2 * N + 1) + 2 * i by ring, pow_add, pow_mul, sq_abs, mul_comm]
    rw [hpow]
    have hpos : 0 ≤ |y| ^ (2 * N + 1) * (y ^ 2) ^ i := by positivity
    calc 2 * (1 / (2 * ((i + N : ℕ) : ℝ) + 1)) * (|y| ^ (2 * N + 1) * (y ^ 2) ^ i)
        ≤ 2 * (1 / (2 * (N : ℝ) + 1)) * (|y| ^ (2 * N + 1) * (y ^ 2) ^ i) := by gcongr
      _ = 2 / (2 * (N : ℝ) + 1) * (|y| ^ (2 * N + 1) * (y ^ 2) ^ i) := by ring
      _ = _ := by ring
  have hcast : ((atanhSum ((q - 1) / (q + 1)) N : ℚ) : ℝ) = ∑ k ∈ Finset.range N, f k := by
    rw [atanhSum_cast, hyc]
  have hecast : (((2 * |((q - 1) / (q + 1) : ℚ)| ^ (2 * N + 1) /
      ((2 * N + 1) * (1 - ((q - 1) / (q + 1) : ℚ) ^ 2))) : ℚ) : ℝ) =
      2 / (2 * (N : ℝ) + 1) * |y| ^ (2 * N + 1) * (1 - y ^ 2)⁻¹ := by
    push_cast
    rw [hy]
    simp only [hy] at hy2
    field_simp
  have habs := abs_le.mp (by simpa [Real.norm_eq_abs] using hbound)
  unfold logEnc IV.Mem
  simp only
  push_cast at hcast hecast ⊢
  rw [hecast] at *
  constructor <;> linarith [habs.1, habs.2, htot, hcast]


/-- Enclosure of `log 2` from the Mathlib bound `|log 2 - 287209/414355| <= 10^-10`. -/
def log2Enc : IV := ⟨287209 / 414355 - 1 / 10 ^ 10, 287209 / 414355 + 1 / 10 ^ 10⟩

lemma log2_mem : IV.Mem (Real.log 2) log2Enc := by
  have h := Real.log_two_near_10
  rw [abs_le] at h
  unfold log2Enc IV.Mem
  push_cast
  constructor <;> linarith [h.1, h.2]

/-- Quotient enclosure for a positive denominator interval. -/
def IV.divPos (a d : IV) : IV :=
  ⟨min (a.lo / d.lo) (a.lo / d.hi), max (a.hi / d.lo) (a.hi / d.hi)⟩

lemma divPos_mem {x l : ℝ} {a d : IV} (hx : IV.Mem x a) (hl : IV.Mem l d) (hd : 0 < d.lo) :
    IV.Mem (x / l) (a.divPos d) := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hl1, hl2⟩ := hl
  have hd' : (0 : ℝ) < d.lo := by exact_mod_cast hd
  have hlpos : 0 < l := lt_of_lt_of_le hd' hl1
  have hdhi : (0 : ℝ) < d.hi := lt_of_lt_of_le hd' (hl1.trans hl2)
  unfold IV.divPos IV.Mem
  push_cast
  constructor
  · -- lower bound
    have h1 : (a.lo : ℝ) / l ≤ x / l := div_le_div_of_nonneg_right hx1 hlpos.le
    have h2 : min ((a.lo : ℝ) / d.lo) ((a.lo : ℝ) / d.hi) ≤ (a.lo : ℝ) / l := by
      rcases le_total 0 (a.lo : ℝ) with ha | ha
      · calc _ ≤ (a.lo : ℝ) / d.hi := min_le_right _ _
          _ ≤ _ := div_le_div_of_nonneg_left ha hlpos hl2
      · calc _ ≤ (a.lo : ℝ) / d.lo := min_le_left _ _
          _ ≤ _ := by rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_of_nonpos_left (inv_anti₀ hd' hl1) ha
    exact h2.trans h1
  · have h1 : x / l ≤ (a.hi : ℝ) / l := div_le_div_of_nonneg_right hx2 hlpos.le
    have h2 : (a.hi : ℝ) / l ≤ max ((a.hi : ℝ) / d.lo) ((a.hi : ℝ) / d.hi) := by
      rcases le_total 0 (a.hi : ℝ) with ha | ha
      · calc _ ≤ (a.hi : ℝ) / d.lo := div_le_div_of_nonneg_left ha hd' hl1
          _ ≤ _ := le_max_left _ _
      · calc _ ≤ (a.hi : ℝ) / d.hi := by rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_of_nonpos_left (inv_anti₀ hlpos hl2) ha
          _ ≤ _ := le_max_right _ _
    exact h1.trans h2

/-- Enclosure of `log q / log 2`. -/
def lg2Enc (q : ℚ) (N : ℕ) : IV := (logEnc q N).divPos log2Enc

lemma lg2Enc_mem (q : ℚ) (hq : 0 < q) (N : ℕ) :
    IV.Mem (Real.log q / Real.log 2) (lg2Enc q N) :=
  divPos_mem (log_mem q hq N) log2_mem (by unfold log2Enc; norm_num)

/-- Outward rounding of the endpoints to multiples of `10^-12` (keeps the numbers small). -/
def IV.rnd (a : IV) : IV :=
  ⟨(⌊a.lo * 10 ^ 12⌋ : ℚ) / 10 ^ 12, (⌈a.hi * 10 ^ 12⌉ : ℚ) / 10 ^ 12⟩

lemma rnd_mem {x : ℝ} {a : IV} (hx : IV.Mem x a) : IV.Mem x a.rnd := by
  obtain ⟨h1, h2⟩ := hx
  have e1 : ((⌊a.lo * 10 ^ 12⌋ : ℚ) / 10 ^ 12) ≤ a.lo := by
    rw [div_le_iff₀ (by norm_num)]; exact Int.floor_le _
  have e2 : a.hi ≤ ((⌈a.hi * 10 ^ 12⌉ : ℚ) / 10 ^ 12) := by
    rw [le_div_iff₀ (by norm_num)]; exact Int.le_ceil _
  have e1' : (((⌊a.lo * 10 ^ 12⌋ : ℚ) / 10 ^ 12 : ℚ) : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast e1
  have e2' : (a.hi : ℝ) ≤ (((⌈a.hi * 10 ^ 12⌉ : ℚ) / 10 ^ 12 : ℚ) : ℝ) := by exact_mod_cast e2
  exact ⟨e1'.trans h1, h2.trans e2'⟩

/-- Rounded enclosure of `log q / log 2`. -/
def lg2EncR (q : ℚ) (N : ℕ) : IV := (lg2Enc q N).rnd

lemma lg2EncR_mem (q : ℚ) (hq : 0 < q) (N : ℕ) :
    IV.Mem (Real.log q / Real.log 2) (lg2EncR q N) :=
  rnd_mem (lg2Enc_mem q hq N)

/-! Interval arithmetic. -/
namespace IV

def add (a b : IV) : IV := ⟨a.lo + b.lo, a.hi + b.hi⟩
def sub (a b : IV) : IV := ⟨a.lo - b.hi, a.hi - b.lo⟩
def mx (a b : IV) : IV := ⟨max a.lo b.lo, max a.hi b.hi⟩
def const (q : ℚ) : IV := ⟨q, q⟩
/-- Scaling by a rational constant of either sign. -/
def scale (r : ℚ) (a : IV) : IV := ⟨min (r * a.lo) (r * a.hi), max (r * a.lo) (r * a.hi)⟩

lemma add_mem {x y : ℝ} {a b : IV} (hx : Mem x a) (hy : Mem y b) : Mem (x + y) (a.add b) := by
  unfold add Mem at *; push_cast; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma sub_mem {x y : ℝ} {a b : IV} (hx : Mem x a) (hy : Mem y b) : Mem (x - y) (a.sub b) := by
  unfold sub Mem at *; push_cast; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma mx_mem {x y : ℝ} {a b : IV} (hx : Mem x a) (hy : Mem y b) : Mem (max x y) (a.mx b) := by
  unfold mx Mem at *; push_cast
  exact ⟨max_le_max hx.1 hy.1, max_le_max hx.2 hy.2⟩

lemma const_mem (q : ℚ) : Mem (q : ℝ) (const q) := by
  unfold const Mem; simp

lemma scale_mem {x : ℝ} {a : IV} (r : ℚ) (hx : Mem x a) : Mem ((r : ℝ) * x) (scale r a) := by
  obtain ⟨h1, h2⟩ := hx
  unfold scale Mem
  push_cast
  rcases le_total 0 (r : ℝ) with hr | hr
  · constructor
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left h1 hr)
    · exact (mul_le_mul_of_nonneg_left h2 hr).trans (le_max_right _ _)
  · constructor
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left h2 hr)
    · exact (mul_le_mul_of_nonpos_left h1 hr).trans (le_max_left _ _)

end IV

end TupC1
