import Mathlib
import U09T2_Interval
/-! # Regime conditions of the cost formula

The conditions (A1) and (A3) to (A8) of the configurations of the table (the chain closes with all squared norms
in `[0.99, 2]`, chain cosines at most `0.596`, the cap counts are positive, the first wedge count is positive, the
later wedge counts are negative, the number of solutions per repetition is positive, and the second moment condition
on the sums of the cap exponents), certified by interval arithmetic, together with two exact identities of the
exponents. -/
namespace U09T2

open TupC2

/-! ## Exact identities -/

/-- Identity of the exponents: `W(c, b | b) = p(c) + W(b, b | c) - p(b)` (the wedge count equals chain cap plus
shared-centre probability minus bucket cap), whenever all arguments of the logarithms are positive. -/
theorem wedge_identity {c b : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (h1 : wq c b b < 1) (h2 : wq b b c < 1) :
    Wf c b b = p c + Wf b b c - p b := by
  have hc : 0 < 1 - c ^ 2 := by nlinarith
  have hbb : 0 < 1 - b ^ 2 := by nlinarith
  have hq1 : 0 < 1 - wq c b b := by linarith
  have hq2 : 0 < 1 - wq b b c := by linarith
  have key : 1 - wq c b b = (1 - c ^ 2) * (1 - wq b b c) / (1 - b ^ 2) := by
    unfold wq
    have hc' : (1 - c ^ 2) ≠ 0 := hc.ne'
    have hb' : (1 - b ^ 2) ≠ 0 := hbb.ne'
    have hc2 : (1 - c) ≠ 0 := by intro h; apply hc'; nlinarith
    have hc3 : (1 + c) ≠ 0 := by intro h; apply hc'; nlinarith
    field_simp
    ring
  unfold Wf p
  rw [key, Real.logb_div (by positivity) hbb.ne', Real.logb_mul hc.ne' hq2.ne']
  ring

/-- Counting identity: with a list of size exponent `m'` split into `k = n + 1` parts, the expected number of chains
`k m' + Σ q_i` equals `m' + n (m' - m)` where `m = -(Σ q_i)/n` is the memory of the configuration. -/
theorem counting_identity (L : List (ℝ × ℝ)) (hL : L ≠ []) (m' : ℝ) :
    ((L.length : ℝ) + 1) * m' + (L.map fun x => p x.1).sum = m' + L.length * (m' - memOf L) := by
  have hpos : (0 : ℝ) < L.length := by exact_mod_cast List.length_pos_iff.mpr hL
  unfold memOf
  field_simp
  ring

/-! ## Regime conditions -/

/-- (A1): the squared norms of the chain `s_{j+1} = s_j + 1 - 2 √s_j c_j` stay in `[0.99, 2]` and the last one is
at most `1 - 10^{-5}`. -/
def A1chain : ℝ → List ℝ → Prop
  | s, [] => s ≤ 1 - 1 / 100000
  | s, t :: r => 99 / 100 ≤ stepS s t ∧ stepS s t ≤ 2 ∧ A1chain (stepS s t) r

/-- The regime conditions of the cost formula for the configuration `L` of memory `m`. -/
structure Regime (m : ℝ) (L : List (ℝ × ℝ)) : Prop where
  /-- (A1) chain norms and closing. -/
  a1 : A1chain 1 (L.map Prod.fst)
  /-- (A1) chain cosines at most `0.596`. -/
  a1c : ∀ y ∈ L, y.1 ≤ 0.596
  /-- (A3) the bucket counts are positive. -/
  a3 : ∀ y ∈ L, 0 < m + p y.2
  /-- (A4) the first wedge count is positive. -/
  a4 : ∀ (x : ℝ × ℝ) (r : List (ℝ × ℝ)), L = x :: r → 0 < m + Wf x.1 x.2 x.2
  /-- (A5) the later wedge counts are negative. -/
  a5 : ∀ (x : ℝ × ℝ) (r : List (ℝ × ℝ)), L = x :: r → ∀ y ∈ r, m + Wf y.1 y.2 y.2 < 0
  /-- (A6) the number of solutions per repetition is positive. -/
  a6 : 0 < m - ell L
  /-- (A7) second moment condition: sums of the `a - 1` cap exponents are below `a m`, for `a = 2, ..., k - 1`. -/
  a7 : ∀ S ∈ (Finset.range L.length).powerset, 1 ≤ S.card → S.card + 1 ≤ L.length →
    ∑ i ∈ S, -p (L.getD i (0, 0)).1 < ((S.card : ℝ) + 1) * m

/-- Interval check of the chain norms. -/
def chainN : ℚ → ℚ → List (ℚ × ℚ × ℚ) → Bool
  | _, hi, [] => decide (hi ≤ 1 - 1 / 100000)
  | lo, hi, (t, sl, su) :: r =>
    decide (0 ≤ sl) && decide (0 ≤ su) && decide (sl ^ 2 ≤ lo) && decide (hi ≤ su ^ 2) && decide (0 < t) &&
    decide (99 / 100 ≤ lo + 1 - 2 * su * t) && decide (hi + 1 - 2 * sl * t ≤ 2) &&
    chainN (lo + 1 - 2 * su * t) (hi + 1 - 2 * sl * t) r

lemma chainN_sound : ∀ (hs : List (ℚ × ℚ × ℚ)) (lo hi : ℚ) (s : ℝ), (lo : ℝ) ≤ s → s ≤ hi →
    chainN lo hi hs = true → A1chain s (hs.map fun h => (h.1 : ℝ))
  | [], lo, hi, s, _, hhi, h => by
    simp only [chainN, decide_eq_true_eq] at h
    simp only [List.map_nil, A1chain]
    have : (hi : ℝ) ≤ 1 - 1 / 100000 := by
      have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; exact this
    linarith
  | (t, sl, su) :: r, lo, hi, s, hlo, hhi, h => by
    simp only [chainN, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨h0, h0'⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    have c0 : (0 : ℝ) ≤ sl := by exact_mod_cast h0
    have c0'' : (0 : ℝ) ≤ su := by exact_mod_cast h0'
    have c1 : (sl : ℝ) ^ 2 ≤ lo := by exact_mod_cast h1
    have c2 : (hi : ℝ) ≤ su ^ 2 := by exact_mod_cast h2
    have c3 : (0 : ℝ) < t := by exact_mod_cast h3
    have c4 : (99 / 100 : ℝ) ≤ lo + 1 - 2 * su * t := by
      have := (Rat.cast_le (K := ℝ)).2 h4; push_cast at this; exact this
    have c5 : (hi : ℝ) + 1 - 2 * sl * t ≤ 2 := by
      have := (Rat.cast_le (K := ℝ)).2 h5; push_cast at this; exact this
    have hsq := sqrt_between s sl su c0 (by linarith) (by linarith) c0''
    have hstep : stepS s t = s + 1 - 2 * Real.sqrt s * t := rfl
    simp only [List.map_cons, A1chain]
    have e1 : ((lo + 1 - 2 * su * t : ℚ) : ℝ) ≤ stepS s t := by
      rw [hstep]; push_cast; nlinarith [hsq.2]
    have e2 : stepS s t ≤ ((hi + 1 - 2 * sl * t : ℚ) : ℝ) := by
      rw [hstep]; push_cast; nlinarith [hsq.1]
    push_cast at e1 e2
    exact ⟨by linarith, by linarith, chainN_sound r _ _ _ (by push_cast; exact e1) (by push_cast; exact e2) h6⟩

/-- Check of the regime conditions. -/
def regimeChk (L : List (ℚ × ℚ)) (sq : List (ℚ × ℚ × ℚ)) : Bool :=
  decide (L ≠ []) && L.all levelOk && chainN 1 1 sq &&
  decide ((sq.map fun h => h.1) = L.map Prod.fst) &&
  L.all (fun y => decide (y.1 ≤ 596 / 1000)) &&
  L.all (fun y => decide (0 < (Iadd (memI L) (pI y.2)).1)) &&
  (match L with
    | [] => false
    | x :: r => decide (0 < (Iadd (memI L) (WI x.1 x.2 x.2)).1) &&
        r.all (fun y => decide ((Iadd (memI L) (WI y.1 y.2 y.2)).2 < 0))) &&
  decide (0 < (Isub (memI L) (ellI L)).1) &&
  decide (∀ S ∈ (Finset.range L.length).powerset, 1 ≤ S.card → S.card + 1 ≤ L.length →
    ∑ i ∈ S, -(pI (L.getD i (0, 0)).1).1 < ((S.card : ℚ) + 1) * (memI L).1)

theorem regimeChk_sound {L : List (ℚ × ℚ)} {sq : List (ℚ × ℚ × ℚ)} (h : regimeChk L sq = true) :
    Regime (memOf (castL L)) (castL L) := by
  cases L with
  | nil => simp [regimeChk] at h
  | cons x0 r0 =>
  simp only [regimeChk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hne, hok⟩, hch⟩, hsq⟩, hc6⟩, hA3⟩, hA45⟩, hA6⟩, hA7⟩ := h
  obtain ⟨hA4, hA5⟩ := hA45
  have hm := memI_sound (x0 :: r0) hok hne
  have hl := ellI_sound (x0 :: r0) hok
  have hcast : ∀ y ∈ castL (x0 :: r0), ∃ y0 ∈ x0 :: r0, y = ((y0.1 : ℝ), (y0.2 : ℝ)) := by
    intro y hy; simpa [castL, eq_comm] using hy
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : (castL (x0 :: r0)).map Prod.fst = sq.map (fun h => (h.1 : ℝ)) := by
      have e1 : (castL (x0 :: r0)).map Prod.fst = ((x0 :: r0).map Prod.fst).map (fun q : ℚ => (q : ℝ)) := by
        simp [castL, List.map_map, Function.comp_def]
      have e2 : sq.map (fun h => (h.1 : ℝ)) = (sq.map fun h => h.1).map (fun q : ℚ => (q : ℝ)) := by
        simp [List.map_map, Function.comp_def]
      rw [e1, e2, hsq]
    rw [e]
    exact chainN_sound sq 1 1 1 (by norm_num) (by norm_num) hch
  · intro y hy
    obtain ⟨y0, hy0, rfl⟩ := hcast y hy
    have h3 : ((y0.1 : ℚ) : ℝ) ≤ ((596 / 1000 : ℚ) : ℝ) := (Rat.cast_le (K := ℝ)).2 (hc6 y0 hy0)
    push_cast at h3
    show (y0.1 : ℝ) ≤ 0.596
    norm_num; linarith
  · intro y hy
    obtain ⟨y0, hy0, rfl⟩ := hcast y hy
    have h2 := hok y0 hy0; simp only [levelOk, Bool.and_eq_true] at h2
    have := In_add hm (pI_sound h2.1.1.2)
    have h3 : (0 : ℝ) < (((Iadd (memI (x0 :: r0)) (pI y0.2)).1 : ℚ) : ℝ) := by exact_mod_cast hA3 y0 hy0
    show 0 < memOf (castL (x0 :: r0)) + p (y0.2 : ℝ)
    linarith [this.1]
  · intro x r e
    simp only [castL, List.map_cons, List.cons.injEq] at e
    obtain ⟨rfl, -⟩ := e
    have h2 := hok x0 (by simp); simp only [levelOk, Bool.and_eq_true] at h2
    have := In_add hm (WI_sound h2.2)
    have h3 : (0 : ℝ) < (((Iadd (memI (x0 :: r0)) (WI x0.1 x0.2 x0.2)).1 : ℚ) : ℝ) := by exact_mod_cast hA4
    show 0 < memOf (castL (x0 :: r0)) + Wf (x0.1 : ℝ) (x0.2 : ℝ) (x0.2 : ℝ)
    linarith [this.1]
  · intro x r e y hy
    simp only [castL, List.map_cons, List.cons.injEq] at e
    obtain ⟨-, rfl⟩ := e
    obtain ⟨y0, hy0, rfl⟩ : ∃ y0 ∈ r0, y = ((y0.1 : ℝ), (y0.2 : ℝ)) := by simpa [eq_comm] using hy
    have h2 := hok y0 (by simp [hy0]); simp only [levelOk, Bool.and_eq_true] at h2
    have := In_add hm (WI_sound h2.2)
    have h3 : (((Iadd (memI (x0 :: r0)) (WI y0.1 y0.2 y0.2)).2 : ℚ) : ℝ) < 0 := by exact_mod_cast hA5 y0 hy0
    show memOf (castL (x0 :: r0)) + Wf (y0.1 : ℝ) (y0.2 : ℝ) (y0.2 : ℝ) < 0
    linarith [this.2]
  · have := In_sub hm hl
    have h3 : (0 : ℝ) < (((Isub (memI (x0 :: r0)) (ellI (x0 :: r0))).1 : ℚ) : ℝ) := by exact_mod_cast hA6
    linarith [this.1]
  · intro S hS h1 h2
    have hlen : (castL (x0 :: r0)).length = (x0 :: r0).length := by simp [castL]
    rw [hlen] at hS h2
    have hq := hA7 S hS h1 h2
    have hqq : ∀ i ∈ S, -p ((castL (x0 :: r0)).getD i (0, 0)).1 ≤ -(((pI ((x0 :: r0).getD i (0, 0)).1).1 : ℚ) : ℝ) := by
      intro i hi
      have hi' : i < (x0 :: r0).length := by
        have := Finset.mem_range.mp (Finset.mem_powerset.mp hS hi); exact this
      have hget : (castL (x0 :: r0)).getD i (0, 0) = (((((x0 :: r0).getD i (0, 0)).1 : ℚ) : ℝ), ((((x0 :: r0).getD i (0, 0)).2 : ℚ) : ℝ)) := by
        simp only [castL, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi', Option.map_some, Option.getD_some]
      have hmem : (x0 :: r0).getD i (0, 0) ∈ x0 :: r0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
        simp
      have h2' := hok _ hmem; simp only [levelOk, Bool.and_eq_true] at h2'
      have := (pI_sound h2'.1.1.1).1
      rw [hget]; push_cast; linarith
    have h5 : ∑ i ∈ S, -p ((castL (x0 :: r0)).getD i (0, 0)).1 ≤ ((∑ i ∈ S, -(pI ((x0 :: r0).getD i (0, 0)).1).1 : ℚ) : ℝ) := by
      push_cast; exact Finset.sum_le_sum hqq
    have h6 : (((∑ i ∈ S, -(pI ((x0 :: r0).getD i (0, 0)).1).1 : ℚ) : ℝ)) < (((S.card : ℚ) + 1) * (memI (x0 :: r0)).1 : ℚ) := by
      exact_mod_cast hq
    have h7 : (((S.card : ℚ) + 1) * (memI (x0 :: r0)).1 : ℚ) ≤ (((S.card : ℝ) + 1) * memOf (castL (x0 :: r0))) := by
      push_cast
      exact mul_le_mul_of_nonneg_left hm.1 (by positivity)
    linarith

end U09T2
