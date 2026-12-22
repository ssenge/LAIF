import WildQuery.Bound
import WildQuery.Lower

/-!
# Theorem 1 and the upper bound of Corollary 2

* `thm1`: for a known pattern with `k < m` wildcards and longest run `ℓ`, the program `topProg` decides, with error at
  most `6/50`, whether the pattern occurs, and finds an occurrence, with at most
  `100 C² √((k + 1) m (1 + (n - m)/ℓ))` cost on every run (README, Theorem 1).
* `thm1_const`, `thm1_dense`: the two special cases `m ≤ c ℓ` and `m ≥ 2k`.
* `cor2_upper`: the upper bound `200 C² (k + 1) √n` for every pattern with `k` wildcards (README, Corollary 2).
-/

namespace WildQuery

open QueryModel QueryModel.Prog
open scoped ENNReal

open Classical

variable {α : Type} [Inhabited α]

/-- `ℓ` is the length of a longest run of consecutive fixed letters of `P` in `[0, m)`, starting at `o`. -/
structure IsLongestRun (P : ℕ → Option α) (m o ℓ : ℕ) : Prop where
  run : ∀ i < ℓ, ∃ c, P (o + i) = some c
  fit : o + ℓ ≤ m
  pos : 1 ≤ ℓ
  maximal : ∀ a len, a + len ≤ m → (∀ i < len, ∃ c, P (a + i) = some c) → len ≤ ℓ

theorem IsLongestRun.blk {P : ℕ → Option α} {m o ℓ : ℕ} (h : IsLongestRun P m o ℓ) :
    ∀ i < ℓ, ∃ c, P (o + i) = some c := h.run

/-- **Theorem 1.** For a known pattern `P` of length `m` with longest run `ℓ` of fixed letters, and a text of length
`n ≥ m`, the program `topProg`, which sees the text only through the primitives `Q1` and the search `SearchQ`,
(i) costs at most `B` on every run with `B ≤ 100 C² √((k + 1) m (1 + (n - m)/ℓ))`, where `k` is the number of
wildcards, and (ii) outputs a correct answer, an occurrence or `none`, with probability at least `1 - 6/50`. -/
theorem thm1 (C : ℕ) (hC : 1 ≤ C) {P : ℕ → Option α} {m n o ℓ : ℕ} (hL : IsLongestRun P m o ℓ) (hmn : m ≤ n) :
    CostLE (cost2 C) (topProg C P m n o ℓ)
        (C * sq (numBlocks m n ℓ) * blockT C P m + blockT C P m) ∧
    ((C * sq (numBlocks m n ℓ) * blockT C P m + blockT C P m : ℕ) : ℝ) ≤
        100 * (C : ℝ) ^ 2 *
          Real.sqrt (((wildCount P m : ℕ) + 1 : ℝ) * m * (1 + ((n - m : ℕ) : ℝ) / ℓ)) ∧
    ∀ (x : ℕ → α) (ans1 : (q : Q1 α) → PMF (R1 q)) (ans2 : (q : Q2 α) → PMF (R2 q)),
      (∀ q, ans2 (Sum.inl q) = ans1 q) → Spec1 ans1 x → SearchSpec ans1 C ans2 →
      (eval ans2 (cost2 C) (topProg C P m n o ℓ)).toOuterMeasure {y | ¬ Correct x P m n y.1} ≤ 6 * (1 / 50) := by
  refine ⟨upper_cost C hL.run hL.pos hL.fit hmn, ?_, fun x ans1 ans2 hcoh h1 h2 =>
    upper_correct C hL.run hL.pos hL.fit hmn ans1 ans2 hcoh h1 h2⟩
  have := bound_real C (wildCount P m) m n ℓ hC (by have := hL.pos; have := hL.fit; omega) hL.pos
  unfold blockT
  exact this

/-- The number of wildcards bounds the number of fixed letters by the runs: `m - k ≤ (k + 1) ℓ`. -/
theorem fixed_le_runs {P : ℕ → Option α} {m o ℓ : ℕ} (hL : IsLongestRun P m o ℓ) :
    m - wildCount P m ≤ (wildCount P m + 1) * ℓ := by
  let wc : ℕ → ℕ → ℕ := fun a b => ∑ i ∈ Finset.Ico a b, if P i = none then 1 else 0
  have hwc : wildCount P m = wc 0 m := by
    unfold wildCount
    rw [Finset.card_filter, Finset.range_eq_Ico]
  have key : ∀ len a, a + len ≤ m → len ≤ wc a (a + len) + (wc a (a + len) + 1) * ℓ := by
    intro len
    induction len using Nat.strong_induction_on with
    | _ len ih =>
      intro a ha
      by_cases h0 : wc a (a + len) = 0
      · rw [h0]
        have hall : ∀ i < len, ∃ c, P (a + i) = some c := by
          intro i hi
          have := (Finset.sum_eq_zero_iff.1 h0) (a + i) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
          cases hP : P (a + i) with
          | none => simp [hP] at this
          | some c => exact ⟨c, rfl⟩
        have := hL.maximal a len ha hall
        omega
      · obtain ⟨j, hj, hjn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
        rw [Finset.mem_Ico] at hj
        have hPj : P j = none := by
          by_contra hne; simp [hne] at hjn
        have e1 : wc a (a + len) = wc a j + wc j (a + len) :=
          (Finset.sum_Ico_consecutive _ (by omega) (by omega)).symm
        have e2 : wc j (a + len) = wc j (j + 1) + wc (j + 1) (a + len) :=
          (Finset.sum_Ico_consecutive _ (by omega) (by omega)).symm
        have e3 : wc j (j + 1) = 1 := by
          simp only [wc, Nat.Ico_succ_singleton, Finset.sum_singleton, hPj, if_true]
        have i1 := ih (j - a) (by omega) a (by omega)
        have i2 := ih (a + len - (j + 1)) (by omega) (j + 1) (by omega)
        rw [show a + (j - a) = j by omega] at i1
        rw [show j + 1 + (a + len - (j + 1)) = a + len by omega] at i2
        have hlen : len = (j - a) + 1 + (a + len - (j + 1)) := by omega
        rw [e1, e2, e3]
        nlinarith [i1, i2, hlen]
  have := key m 0 (by omega)
  rw [zero_add] at this
  rw [hwc]
  omega

theorem thm1_const (C : ℕ) (hC : 1 ≤ C) {P : ℕ → Option α} {m n o ℓ c : ℕ} (hL : IsLongestRun P m o ℓ)
    (hmn : m ≤ n) (hc : 1 ≤ c) (hmc : m ≤ c * ℓ) :
    ((C * sq (numBlocks m n ℓ) * blockT C P m + blockT C P m : ℕ) : ℝ) ≤
      100 * (C : ℝ) ^ 2 * Real.sqrt (c * (n * ((wildCount P m : ℕ) + 1 : ℝ))) := by
  refine le_trans (thm1 C hC hL hmn).2.1 ?_
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast hL.pos
  have hmc' : (m : ℝ) ≤ c * ℓ := by exact_mod_cast hmc
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  rw [Nat.cast_sub hmn]
  have hk : (0 : ℝ) < (wildCount P m : ℕ) + 1 := by positivity
  have h1 : (m : ℝ) * ((n : ℝ) - m) / ℓ ≤ c * ((n : ℝ) - m) := by
    rw [div_le_iff₀ hl]
    have : (0 : ℝ) ≤ (n : ℝ) - m := by linarith
    nlinarith
  have h2 : (m : ℝ) * (1 + ((n : ℝ) - m) / ℓ) ≤ c * n := by
    have : (m : ℝ) * (1 + ((n : ℝ) - m) / ℓ) = m + m * ((n : ℝ) - m) / ℓ := by ring
    rw [this]
    have h3 : (m : ℝ) ≤ c * m := by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    nlinarith
  have h4 : (((wildCount P m : ℕ) : ℝ) + 1) * m * (1 + ((n : ℝ) - m) / ℓ) ≤
      c * (n * (((wildCount P m : ℕ) : ℝ) + 1)) :=
    calc (((wildCount P m : ℕ) : ℝ) + 1) * m * (1 + ((n : ℝ) - m) / ℓ)
        = (((wildCount P m : ℕ) : ℝ) + 1) * (m * (1 + ((n : ℝ) - m) / ℓ)) := by ring
      _ ≤ (((wildCount P m : ℕ) : ℝ) + 1) * (c * n) := mul_le_mul_of_nonneg_left h2 hk.le
      _ = c * (n * (((wildCount P m : ℕ) : ℝ) + 1)) := by ring
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h4) (by positivity)

theorem thm1_dense (C : ℕ) (hC : 1 ≤ C) {P : ℕ → Option α} {m n o ℓ : ℕ} (hL : IsLongestRun P m o ℓ)
    (hmn : m ≤ n) (h2k : 2 * wildCount P m ≤ m) :
    ((C * sq (numBlocks m n ℓ) * blockT C P m + blockT C P m : ℕ) : ℝ) ≤
      200 * (C : ℝ) ^ 2 * (((wildCount P m : ℕ) : ℝ) + 1) * Real.sqrt n := by
  have hcov := fixed_le_runs hL
  set k := wildCount P m with hk
  have hm2 : m ≤ 2 * ((k + 1) * ℓ) := by omega
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast hL.pos
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hm2' : (m : ℝ) ≤ 2 * (((k : ℝ) + 1) * ℓ) := by exact_mod_cast hm2
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  refine le_trans (thm1 C hC hL hmn).2.1 ?_
  rw [Nat.cast_sub hmn]
  have h1 : (m : ℝ) / ℓ ≤ 2 * ((k : ℝ) + 1) := by
    rw [div_le_iff₀ hl]; nlinarith
  have hnm : (0 : ℝ) ≤ (n : ℝ) - m := by linarith
  have h2 : ((k : ℝ) + 1) * m * (1 + ((n : ℝ) - m) / ℓ) ≤ (2 * ((k : ℝ) + 1) * Real.sqrt n) ^ 2 := by
    have e : ((k : ℝ) + 1) * m * (1 + ((n : ℝ) - m) / ℓ)
        = ((k : ℝ) + 1) * m + ((k : ℝ) + 1) * ((n - m) * ((m : ℝ) / ℓ)) := by ring
    rw [e, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have h3 : ((n : ℝ) - m) * ((m : ℝ) / ℓ) ≤ ((n : ℝ) - m) * (2 * ((k : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left h1 hnm
    have h4 : ((k : ℝ) + 1) * m ≤ ((k : ℝ) + 1) * n := mul_le_mul_of_nonneg_left hmn' (by linarith)
    have h5 : ((k : ℝ) + 1) * ((n - m) * ((m : ℝ) / ℓ)) ≤ ((k : ℝ) + 1) * (((n : ℝ) - m) * (2 * ((k : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith [mul_nonneg hk0 hn0, mul_nonneg (mul_nonneg hk0 hk0) hn0]
  have h6 : Real.sqrt (((k : ℝ) + 1) * m * (1 + ((n : ℝ) - m) / ℓ)) ≤ 2 * ((k : ℝ) + 1) * Real.sqrt n := by
    rw [Real.sqrt_le_left (by positivity)]; exact h2
  calc 100 * (C : ℝ) ^ 2 * Real.sqrt _ ≤ 100 * (C : ℝ) ^ 2 * (2 * ((k : ℝ) + 1) * Real.sqrt n) := by gcongr
    _ = 200 * (C : ℝ) ^ 2 * ((k : ℝ) + 1) * Real.sqrt n := by ring

theorem exists_longest_run (P : ℕ → Option α) (m : ℕ) (hf : wildCount P m < m) :
    ∃ o ℓ, IsLongestRun P m o ℓ := by
  have hi0 : ∃ i0, i0 < m ∧ P i0 ≠ none := by
    by_contra hne
    push_neg at hne
    have : (Finset.range m).filter (fun i => P i = none) = Finset.range m := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => h.1, fun h => ⟨h, hne i h⟩⟩
    unfold wildCount at hf
    rw [this, Finset.card_range] at hf
    omega
  obtain ⟨i0, hi0m, hi0n⟩ := hi0
  let Rn : ℕ → Prop := fun len => ∃ a, a + len ≤ m ∧ ∀ i < len, ∃ c, P (a + i) = some c
  have h1 : Rn 1 := ⟨i0, by omega, fun i hi => by
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hi0n
    exact ⟨c, by simpa [show i = 0 by omega] using hc⟩⟩
  have hm1 : 1 ≤ m := by omega
  obtain ⟨o, ho, hrun⟩ := Nat.findGreatest_spec (P := Rn) hm1 h1
  exact ⟨o, Nat.findGreatest Rn m, hrun, ho, Nat.le_findGreatest hm1 h1, fun a len hl hr =>
    Nat.le_findGreatest (by omega) ⟨a, hl, hr⟩⟩

/-- The program that searches the starts directly, for patterns with few fixed letters. -/
noncomputable def directProg (P : ℕ → Option α) (m n : ℕ) : Prog (Q2 α) R2 (Option ℕ) :=
  Prog.lift (Prog.query (Q1.anyMatch ((List.range (n - m + 1)).map (outPairs P m 0 0)))
    fun (r : Option ℕ) => Prog.pure r)

theorem direct_safe (x : ℕ → α) (P : ℕ → Option α) (m n : ℕ) (hmn : m ≤ n) :
    SafeWithin (good1 x) (Correct x P m n)
      (Prog.query (Q1.anyMatch ((List.range (n - m + 1)).map (outPairs P m 0 0)))
        fun (r : Option ℕ) => Prog.pure r) 1 := by
  refine SafeWithin.query _ _ 0 (fun r hr => ?_)
  cases r with
  | none =>
    refine SafeWithin.pure _ ⟨fun t h => by simp at h, fun _ t htn hocc => ?_⟩ 0
    simp only [good1] at hr
    obtain ⟨p, hp, hne⟩ := hr _ (List.mem_map_of_mem (List.mem_range.2 (show t < n - m + 1 by omega)))
    exact hne (outPairs_match_iff.2 (fun i hi c hP _ => hocc i hi c hP) p hp)
  | some i =>
    simp only [good1] at hr
    obtain ⟨c, hci, hcm⟩ := hr
    rw [List.getElem?_map, Option.map_eq_some_iff] at hci
    obtain ⟨t, hti, rfl⟩ := hci
    have ht : t = i := by
      rw [List.getElem?_range (by
        by_contra hh
        rw [List.getElem?_eq_none (by simpa using hh)] at hti
        simp at hti)] at hti
      exact (Option.some.inj hti).symm
    subst ht
    have hlt : t < n - m + 1 := by
      by_contra hh
      rw [List.getElem?_eq_none (by simpa using hh)] at hti
      simp at hti
    refine SafeWithin.pure _ ⟨fun t' h => ?_, fun h => by simp at h⟩ 0
    obtain rfl := Option.some.inj h
    exact ⟨by omega, fun i hi c hP => outPairs_match_iff.1 hcm i hi c hP (by simp)⟩

theorem direct_cost (C : ℕ) (P : ℕ → Option α) (m n : ℕ) :
    CostLE (cost2 C) (directProg P m n) (C * sq (n - m + 1) * sq m) := by
  unfold directProg
  apply costLE_lift
  refine costLE_query _ _ _ _ 0 ?_ (fun r => CostLE.pure _ _)
  show C * sq ((List.range (n - m + 1)).map (outPairs P m 0 0)).length *
    sq (maxLen ((List.range (n - m + 1)).map (outPairs P m 0 0))) + 0 ≤ _
  have hl : maxLen ((List.range (n - m + 1)).map (outPairs P m 0 0)) ≤ m := by
    apply maxLen_le
    intro l hl
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hl
    exact outPairs_length _ _ _ _ _
  rw [List.length_map, List.length_range, add_zero]
  exact Nat.mul_le_mul le_rfl (sq_mono hl)

theorem direct_correct (C : ℕ) {x : ℕ → α} {P : ℕ → Option α} {m n : ℕ} (hmn : m ≤ n)
    (ans1 : (q : Q1 α) → PMF (R1 q)) (ans2 : (q : Q2 α) → PMF (R2 q))
    (hcoh : ∀ q, ans2 (Sum.inl q) = ans1 q) (h1 : Spec1 ans1 x) :
    (eval ans2 (cost2 C) (directProg P m n)).toOuterMeasure {y | ¬ Correct x P m n y.1} ≤ 6 * (1 / 50) := by
  have hans2 : GoodAnswers ans2 (good2 x) (1 / 50) := by
    intro q
    cases q with
    | inl q =>
      show (ans2 (Sum.inl q)).toOuterMeasure {r : R1 q | ¬ good1 x q r} ≤ _
      rw [hcoh q]; exact h1 q
    | inr s' => simp [good2]
  have hf := fail_le ans2 (cost2 C) hans2 (safe_lift x (direct_safe x P m n hmn))
  refine le_trans hf ?_
  push_cast
  gcongr
  norm_num

/-- **Corollary 2, upper bound.** For every pattern with `k` wildcards (`k < m`) there is a program with cost at most
`200 C² (k + 1) √n` on every run and error at most `6/50`. -/
theorem cor2_upper (C : ℕ) (hC : 1 ≤ C) (P : ℕ → Option α) (m n : ℕ) (hmn : m ≤ n) (hf : wildCount P m < m) :
    ∃ (prog : Prog (Q2 α) R2 (Option ℕ)) (B : ℕ), CostLE (cost2 C) prog B ∧
      (B : ℝ) ≤ 200 * (C : ℝ) ^ 2 * (((wildCount P m : ℕ) : ℝ) + 1) * Real.sqrt n ∧
      ∀ (x : ℕ → α) (ans1 : (q : Q1 α) → PMF (R1 q)) (ans2 : (q : Q2 α) → PMF (R2 q)),
        (∀ q, ans2 (Sum.inl q) = ans1 q) → Spec1 ans1 x → SearchSpec ans1 C ans2 →
        (eval ans2 (cost2 C) prog).toOuterMeasure {y | ¬ Correct x P m n y.1} ≤ 6 * (1 / 50) := by
  by_cases h2k : 2 * wildCount P m ≤ m
  · obtain ⟨o, ℓ, hL⟩ := exists_longest_run P m hf
    exact ⟨topProg C P m n o ℓ, _, (thm1 C hC hL hmn).1, thm1_dense C hC hL hmn h2k,
      (thm1 C hC hL hmn).2.2⟩
  · refine ⟨directProg P m n, C * sq (n - m + 1) * sq m, direct_cost C P m n, ?_,
      fun x ans1 ans2 hcoh h1 _ => direct_correct C hmn ans1 ans2 hcoh h1⟩
    set k := wildCount P m
    have hm1 : 1 ≤ m := by omega
    have hc : (1 : ℝ) ≤ C := by exact_mod_cast hC
    have a1 : (sq (n - m + 1) : ℝ) ≤ 2 * Real.sqrt n := by
      have := sq_le_two_sqrt (a := n - m + 1) (by omega)
      have h2 : Real.sqrt ((n - m + 1 : ℕ) : ℝ) ≤ Real.sqrt n :=
        Real.sqrt_le_sqrt (by exact_mod_cast (by omega : n - m + 1 ≤ n))
      linarith
    have a2 : (sq m : ℝ) ≤ 4 * ((k : ℝ) + 1) := by
      have := sq_le_two_sqrt hm1
      have h1 : Real.sqrt (m : ℝ) ≤ m := by
        rw [Real.sqrt_le_left (by positivity)]
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
        nlinarith
      have h3 : (m : ℝ) ≤ 2 * k := by exact_mod_cast (by omega : m ≤ 2 * k)
      linarith
    have hs0 : (0 : ℝ) ≤ Real.sqrt n := Real.sqrt_nonneg _
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    push_cast
    have e1 : (C : ℝ) * sq (n - m + 1) * sq m ≤ C * (2 * Real.sqrt n) * (4 * ((k : ℝ) + 1)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left a1 (by linarith)) a2 (Nat.cast_nonneg _) (by positivity)
    have e2 : (C : ℝ) * (2 * Real.sqrt n) * (4 * ((k : ℝ) + 1)) = 8 * C * ((k : ℝ) + 1) * Real.sqrt n := by ring
    have e3 : 8 * (C : ℝ) * ((k : ℝ) + 1) * Real.sqrt n ≤ 200 * (C : ℝ) ^ 2 * ((k : ℝ) + 1) * Real.sqrt n := by
      have : (C : ℝ) ≤ C ^ 2 := by nlinarith
      have h0 : 0 ≤ ((k : ℝ) + 1) * Real.sqrt n := by positivity
      nlinarith
    linarith

/-- **Corollary 2.** For a constant number `k` of wildcards: every pattern with `k` wildcards is matched with cost
`200 C² (k + 1) √n` on every run and error at most `6/50`; and for the pattern `c ?^k` every algorithm of the
explicit unitary model that decides with error `1/3` makes at least `√(n - k) / D` queries, given the cited bound
`OrLB D`. -/
theorem cor2 (C : ℕ) (hC : 1 ≤ C) {D : ℝ} (hD : OrLB D) (k : ℕ) :
    (∀ (P : ℕ → Option α) (m n : ℕ), m ≤ n → wildCount P m = k → k < m →
      ∃ (prog : Prog (Q2 α) R2 (Option ℕ)) (B : ℕ), CostLE (cost2 C) prog B ∧
        (B : ℝ) ≤ 200 * (C : ℝ) ^ 2 * ((k : ℝ) + 1) * Real.sqrt n ∧
        ∀ (x : ℕ → α) (ans1 : (q : Q1 α) → PMF (R1 q)) (ans2 : (q : Q2 α) → PMF (R2 q)),
          (∀ q, ans2 (Sum.inl q) = ans1 q) → Spec1 ans1 x → SearchSpec ans1 C ans2 →
          (eval ans2 (cost2 C) prog).toOuterMeasure {y | ¬ Correct x P m n y.1} ≤ 6 * (1 / 50)) ∧
    (∀ {n N : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] (A : QAlg N Z), k + 1 ≤ n → n ≤ N →
      DecidesPattern A (starPat k) (k + 1) n → Real.sqrt ((n - k : ℕ) : ℝ) ≤ D * A.T) := by
  refine ⟨fun P m n hmn hk hkm => ?_, fun A hn hN hA => cor2_lower hD A hn hN hA⟩
  subst hk
  exact cor2_upper C hC P m n hmn hkm

end WildQuery
