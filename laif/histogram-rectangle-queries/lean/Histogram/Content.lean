import Mathlib
import Histogram.Upper
import Histogram.Lower
import Histogram.ExactCost
import Histogram.FewCost

/-!
# Non-vacuity

The hypotheses of the main theorems hold together on concrete instances: for every histogram with `n ≥ 1` bars
there is an answer law (a point mass on a good answer) meeting the specification of the cited subroutines with
`δ = 0`. On the histogram with all heights `1` (so `OPT = n`) the theorems then give an output equal to `OPT`
with probability one, while a wrong program (constant output `0`) fails with probability one.
-/

namespace Histogram

open QueryModel QueryModel.Prog Finset Matrix
open scoped ENNReal Classical

/-- The constant histogram. -/
def constH (c : ℝ) : ℤ → ℝ := fun _ => c

theorem minH_const (c : ℝ) {l r : ℤ} (hlr : l ≤ r) : minH (constH c) l r = c :=
  le_antisymm (minH_le (h := constH c) le_rfl hlr) ((le_minH hlr).2 fun _ _ _ => le_rfl)

theorem OPT_const {n : ℕ} (hn : 1 ≤ n) : OPT (constH 1) n = n := by
  obtain ⟨l, r, hv, e⟩ := OPT_attained (constH 1) hn
  have hv0 : Valid n 0 (n - 1) := ⟨le_rfl, by have : (1 : ℤ) ≤ n := by exact_mod_cast hn
                                              omega, by omega⟩
  have h1 := area_le_OPT (h := constH 1) hv0
  unfold area at h1 e
  rw [minH_const _ hv0.2.1] at h1
  rw [minH_const _ hv.2.1] at e
  apply le_antisymm
  · rw [e]; have := hv.1; have := hv.2.2
    have : ((r - l + 1 : ℤ) : ℝ) ≤ n := by exact_mod_cast (by omega : r - l + 1 ≤ (n : ℤ))
    linarith
  · have : ((n - 1 - 0 + 1 : ℤ) : ℝ) = n := by push_cast; ring
    rw [this] at h1; linarith

theorem const_nonneg (n : ℕ) : ∀ i : ℤ, 0 ≤ i → i < n → 0 ≤ constH 1 i := fun _ _ _ => zero_le_one

theorem eval_pure_fail {Q : Type} {R : Q → Type} {α : Type} (ans : (q : Q) → PMF (R q)) (cost : Q → ℕ)
    (a : α) (P : α → Prop) :
    (eval ans cost (pure a : Prog Q R α)).toOuterMeasure {x | P x.1} = if P a then 1 else 0 := by
  simp [eval, PMF.toOuterMeasure_pure_apply]

/-! ## Corollary 2 and Theorem 4 -/

theorem exists_goodA (h : ℤ → ℝ) {n : ℕ} (hn : 1 ≤ n) (q : QA) : ∃ r : RA q, goodA h n q r := by
  cases q with
  | findMax =>
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.Ico (0 : ℤ) n) h
      ⟨0, by simp; omega⟩
    simp only [Finset.mem_Ico] at hi
    exact ⟨h i, ⟨i, hi.1, hi.2, rfl⟩, fun j hj0 hj1 => hmax j (by simp; omega)⟩
  | maxLES T =>
    by_cases hT : T.Nonempty
    · obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image T (fun t => t * (Lrun h n t : ℝ)) hT
      exact ⟨((t, Lrun h n t) : ℝ × ℕ), fun _ => ⟨ht, rfl, hmax⟩⟩
    · exact ⟨((0, 0) : ℝ × ℕ), fun hne => absurd hne hT⟩

/-- The answer law that returns a good answer with probability one. -/
noncomputable def idealA (h : ℤ → ℝ) {n : ℕ} (hn : 1 ≤ n) : (q : QA) → PMF (RA q) :=
  fun q => PMF.pure (Classical.choose (exists_goodA h hn q))

theorem idealA_good (h : ℤ → ℝ) {n : ℕ} (hn : 1 ≤ n) : GoodAnswers (idealA h hn) (goodA h n) 0 := by
  intro q
  have := Classical.choose_spec (exists_goodA h hn q)
  rw [idealA, PMF.toOuterMeasure_pure_apply]
  simp [this]

/-- Corollary 2 on the constant histogram `1, …, 1` with `T = {1}`: the program outputs `n = OPT` with
probability one; the program that outputs `0` fails with probability one. -/
theorem cor2_content {n : ℕ} (hn : 1 ≤ n) :
    (eval (idealA (constH 1) hn) (costA n 1 1 1) (cor2Prog {1})).toOuterMeasure {x | x.1 ≠ (n : ℝ)} = 0 ∧
    (eval (idealA (constH 1) hn) (costA n 1 1 1) (pure 0 : Prog QA RA ℝ)).toOuterMeasure
      {x | x.1 ≠ (n : ℝ)} = 1 := by
  constructor
  · have := (cor2 (c₁ := 1) (c₃ := 1) (c₄ := 1) zero_le_one zero_le_one (δ := 0) {1} (constH 1) n hn
      (const_nonneg n) (fun i _ _ => by simp [constH]) (idealA (constH 1) hn) (idealA_good _ hn)).1
    rw [OPT_const hn] at this
    exact le_antisymm this bot_le
  · rw [eval_pure_fail (P := fun a => a ≠ (n : ℝ))]
    have : (0 : ℝ) ≠ n := by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                             linarith
    simp [this]

/-- Theorem 4 on the constant histogram with `ε = 1` and `n ≥ 2`. -/
theorem thm4_content {n : ℕ} (hn : 2 ≤ n) (hn1 : 1 ≤ n) :
    (eval (idealA (constH 1) hn1) (costA n 1 1 1) (thm4Prog n 1)).toOuterMeasure
      {x | ¬ ((n : ℝ) / (1 + 1) ≤ x.1 ∧ x.1 ≤ n)} = 0 ∧
    (eval (idealA (constH 1) hn1) (costA n 1 1 1) (pure 0 : Prog QA RA ℝ)).toOuterMeasure
      {x | ¬ ((n : ℝ) / (1 + 1) ≤ x.1 ∧ x.1 ≤ n)} = 1 := by
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · have := (thm4 (c₁ := 1) (c₃ := 1) (c₄ := 1) zero_le_one zero_le_one zero_le_one (δ := 0) (ε := 1)
      one_pos le_rfl (constH 1) n hn (const_nonneg n) (idealA (constH 1) hn1) (idealA_good _ hn1)).1
    rw [OPT_const hn1] at this
    exact le_antisymm (by simpa using this) bot_le
  · rw [eval_pure_fail (P := fun a => ¬ ((n : ℝ) / (1 + 1) ≤ a ∧ a ≤ n))]
    have : ¬ ((n : ℝ) / (1 + 1) ≤ 0 ∧ (0 : ℝ) ≤ n) := fun ⟨h1, _⟩ => by linarith
    simp [this]
    omega

/-! ## Theorem 1 -/

theorem eval_pure_event {Q : Type} {R : Q → Type} {α : Type} (ans : (q : Q) → PMF (R q)) (cost : Q → ℕ)
    (a : α) (P : α × ℕ → Prop) :
    (eval ans cost (pure a : Prog Q R α)).toOuterMeasure {x | P x} = if P (a, 0) then 1 else 0 := by
  simp [eval, PMF.toOuterMeasure_pure_apply]

theorem cand_zero (n : ℕ) (hn : 1 ≤ n) (a : ℕ) : Cand n ((2 : ℤ) ^ a) 0 0 :=
  ⟨⟨le_rfl, le_rfl, by exact_mod_cast hn⟩, 0, dvd_zero _, le_rfl, le_rfl,
    by have : (1 : ℤ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
       omega,
    by have : (1 : ℤ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
       omega⟩

theorem exists_goodB (h : ℤ → ℝ) {n : ℕ} (hn : 1 ≤ n) (q : QB) : ∃ r : RB q, goodB h n q r := by
  cases q with
  | flag a G => exact ⟨decide (Ov h n ((2 : ℤ) ^ a) G), by
      show decide (Ov h n ((2 : ℤ) ^ a) G) = true ↔ Ov h n ((2 : ℤ) ^ a) G
      exact decide_eq_true_iff⟩
  | best a G =>
    by_cases hov : Ov h n ((2 : ℤ) ^ a) G
    · exact ⟨((0, 0, 0) : ℤ × ℤ × ℝ), fun h' => absurd hov h'⟩
    · set S := ((Finset.Icc (0 : ℤ) n) ×ˢ (Finset.Icc (0 : ℤ) n)).filter
        (fun x => Cand n ((2 : ℤ) ^ a) x.1 x.2) with hS
      have hne : S.Nonempty := ⟨(0, 0), by
        rw [hS, Finset.mem_filter]
        exact ⟨by simp, cand_zero n hn a⟩⟩
      obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image S (fun x => area h x.1 x.2) hne
      rw [hS, Finset.mem_filter] at hx
      exact ⟨((x.1, x.2, area h x.1 x.2) : ℤ × ℤ × ℝ), fun _ => ⟨hx.2.1, rfl, fun l r' hc =>
        hmax (l, r') (by
          rw [hS, Finset.mem_filter]
          refine ⟨?_, hc⟩
          obtain ⟨hv0, hv1, hv2⟩ := hc.1
          simp only [Finset.mem_product, Finset.mem_Icc]
          omega)⟩⟩

/-- The answer law of Theorem 1 that returns a good answer with probability one. -/
noncomputable def idealB (h : ℤ → ℝ) {n : ℕ} (hn : 1 ≤ n) : (q : QB) → PMF (RB q) :=
  fun q => PMF.pure (Classical.choose (exists_goodB h hn q))

theorem idealB_good (h : ℤ → ℝ) {n : ℕ} (hn : 1 ≤ n) : GoodAnswers (idealB h hn) (goodB h n) 0 := by
  intro q
  have := Classical.choose_spec (exists_goodB h hn q)
  rw [idealB, PMF.toOuterMeasure_pure_apply]
  simp [this]

/-- Theorem 1 on the constant histogram `1, …, 1`: the program outputs an optimal interval with a cost within
the bound with probability one; the program that outputs the empty-looking `(0, 0, 0)` fails with
probability one. -/
theorem thm1_content {n : ℕ} (hn : 1 ≤ n) :
    (eval (idealB (constH 1) hn) (costB n 1 1 1) (thm1Prog n)).toOuterMeasure
      {x | ¬ (Valid n x.1.1 x.1.2.1 ∧ x.1.2.2 = area (constH 1) x.1.1 x.1.2.1 ∧ x.1.2.2 = OPT (constH 1) n) ∨
        ⌈(30 * 1 * 1 + 9 * 1 * 1 + 6 * 1 + 7) * Real.sqrt (n * distinctH (constH 1) n) *
          (Real.logb 2 n + 1)⌉₊ < x.2} = 0 ∧
    (eval (idealB (constH 1) hn) (costB n 1 1 1) (pure (0, 0, 0) : Prog QB RB (ℤ × ℤ × ℝ))).toOuterMeasure
      {x | ¬ (Valid n x.1.1 x.1.2.1 ∧ x.1.2.2 = area (constH 1) x.1.1 x.1.2.1 ∧ x.1.2.2 = OPT (constH 1) n) ∨
        ⌈(30 * 1 * 1 + 9 * 1 * 1 + 6 * 1 + 7) * Real.sqrt (n * distinctH (constH 1) n) *
          (Real.logb 2 n + 1)⌉₊ < x.2} = 1 := by
  constructor
  · have := thm1 (c₂ := 1) (c₄ := 1) (c₆ := 1) zero_le_one zero_le_one zero_le_one (δ := 0) (constH 1) hn
      (const_nonneg n) (idealB (constH 1) hn) (idealB_good _ hn)
    simpa using this
  · have hne : ¬ ((0 : ℝ) = OPT (constH 1) n) := by
      rw [OPT_const hn]
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    simp [eval, PMF.toOuterMeasure_pure_apply, hne]

/-! ## Theorem 3 -/

theorem exists_goodC (h : ℤ → ℝ) {n : ℕ} (hn : 1 ≤ n) (q : QC) : ∃ r : RC q, goodC h n q r := by
  cases q with
  | flag a G => exact ⟨decide (Ov3 h n ((2 : ℤ) ^ a) G), by
      show decide (Ov3 h n ((2 : ℤ) ^ a) G) = true ↔ Ov3 h n ((2 : ℤ) ^ a) G
      exact decide_eq_true_iff⟩
  | best a G =>
    by_cases hov : Ov3 h n ((2 : ℤ) ^ a) G
    · exact ⟨((0, 0, 0) : ℤ × ℤ × ℝ), fun h' => absurd hov h'⟩
    · set S := ((Finset.Icc (0 : ℤ) n) ×ˢ (Finset.Icc (0 : ℤ) n)).filter
        (fun x => Cand n ((2 : ℤ) ^ a) x.1 x.2) with hS
      have hne : S.Nonempty := ⟨(0, 0), by
        rw [hS, Finset.mem_filter]
        exact ⟨by simp, cand_zero n hn a⟩⟩
      obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image S (fun x => area h x.1 x.2) hne
      rw [hS, Finset.mem_filter] at hx
      exact ⟨((x.1, x.2, area h x.1 x.2) : ℤ × ℤ × ℝ), fun _ => ⟨hx.2.1, rfl, fun l r' hc =>
        hmax (l, r') (by
          rw [hS, Finset.mem_filter]
          refine ⟨?_, hc⟩
          obtain ⟨hv0, hv1, hv2⟩ := hc.1
          simp only [Finset.mem_product, Finset.mem_Icc]
          omega)⟩⟩

/-- The answer law of Theorem 1 that returns a good answer with probability one. -/
noncomputable def idealC (h : ℤ → ℝ) {n : ℕ} (hn : 1 ≤ n) : (q : QC) → PMF (RC q) :=
  fun q => PMF.pure (Classical.choose (exists_goodC h hn q))

theorem idealC_good (h : ℤ → ℝ) {n : ℕ} (hn : 1 ≤ n) : GoodAnswers (idealC h hn) (goodC h n) 0 := by
  intro q
  have := Classical.choose_spec (exists_goodC h hn q)
  rw [idealC, PMF.toOuterMeasure_pure_apply]
  simp [this]

/-- Theorem 3 on the constant histogram `1, …, 1`: the program outputs an optimal interval with a cost within
the bound with probability one; the program that outputs the empty-looking `(0, 0, 0)` fails with
probability one. -/
theorem thm3_content {n : ℕ} (hn : 1 ≤ n) :
    (eval (idealC (constH 1) hn) (costC n 1 1 1 1) (thm3Prog n)).toOuterMeasure
      {x | ¬ (Valid n x.1.1 x.1.2.1 ∧ x.1.2.2 = area (constH 1) x.1.1 x.1.2.1 ∧ x.1.2.2 = OPT (constH 1) n) ∨
        ⌈(40 * 1 * 1 + 12 * 1 * 1 + 9 * 1 + 7) * Real.sqrt (n * valleyCount (constH 1) n) * (Real.logb 2 n + 1) +
          1 * (3 * 1 ^ 2 + 4 * 1 + 1) * Real.sqrt n * (Real.logb 2 n + 1) ^ 2⌉₊ < x.2} = 0 ∧
    (eval (idealC (constH 1) hn) (costC n 1 1 1 1) (pure (0, 0, 0) : Prog QC RC (ℤ × ℤ × ℝ))).toOuterMeasure
      {x | ¬ (Valid n x.1.1 x.1.2.1 ∧ x.1.2.2 = area (constH 1) x.1.1 x.1.2.1 ∧ x.1.2.2 = OPT (constH 1) n) ∨
        ⌈(40 * 1 * 1 + 12 * 1 * 1 + 9 * 1 + 7) * Real.sqrt (n * valleyCount (constH 1) n) * (Real.logb 2 n + 1) +
          1 * (3 * 1 ^ 2 + 4 * 1 + 1) * Real.sqrt n * (Real.logb 2 n + 1) ^ 2⌉₊ < x.2} = 1 := by
  constructor
  · have := thm3 (c₂ := 1) (c₄ := 1) (c₆ := 1) (c₇ := 1) zero_le_one zero_le_one zero_le_one zero_le_one (δ := 0) (constH 1) hn
      (const_nonneg n) (idealC (constH 1) hn) (idealC_good _ hn)
    simpa using this
  · have hne : ¬ ((0 : ℝ) = OPT (constH 1) n) := by
      rw [OPT_const hn]
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    simp [eval, PMF.toOuterMeasure_pure_apply, hne]


/-! ## Lower bound -/

/-- A one-query algorithm on one bit that reads the bit and outputs it as the height. -/
noncomputable def algOne : QAlg 1 1 ℝ :=
  { U := fun _ => 1, init := (0, false, 0), out := fun s => if s.2.1 then 1 else 0 }

/-- A zero-query algorithm that always outputs `1`. -/
noncomputable def algZero : QAlg 1 1 ℝ :=
  { U := fun _ => 1, init := (0, false, 0), out := fun _ => 1 }

theorem OPT_hist_one (x : Fin 1 → Bool) : OPT (hist x) 1 = if x 0 = true then 1 else 0 := by
  obtain ⟨l, r, hv, e⟩ := OPT_attained (hist x) (le_refl 1)
  have hl : l = 0 := by have := hv.1; have := hv.2.1; have := hv.2.2; push_cast at *; omega
  have hr : r = 0 := by have := hv.1; have := hv.2.1; have := hv.2.2; push_cast at *; omega
  subst hl; subst hr
  rw [e]; unfold area
  have : minH (hist x) 0 0 = hist x 0 := le_antisymm (minH_le le_rfl le_rfl)
    ((le_minH le_rfl).2 fun j h1 h2 => by have : j = 0 := le_antisymm h2 h1
                                          rw [this])
  rw [this]
  have := hist_fin x 0
  simp only [Fin.val_zero, Nat.cast_zero] at this
  rw [this]; simp

theorem algOne_U (k : ℕ) : ((algOne.U k : Matrix.unitaryGroup (Reg 1 1) ℂ) : Matrix (Reg 1 1) (Reg 1 1) ℂ) = 1 := rfl

theorem algOne_run0 (x : Fin 1 → Bool) : algOne.run x 0 = Pi.single (0, false, 0) 1 := by
  show ((algOne.U 0 : Matrix.unitaryGroup (Reg 1 1) ℂ) : Matrix (Reg 1 1) (Reg 1 1) ℂ) *ᵥ _ = _
  rw [algOne_U, Matrix.one_mulVec]; rfl

theorem algOne_run1 (x : Fin 1 → Bool) (s : Reg 1 1) :
    algOne.run x 1 s = if s = (0, x 0, 0) then 1 else 0 := by
  have : algOne.run x 1 = oracleVec x (algOne.run x 0) := by
    show ((algOne.U 1 : Matrix.unitaryGroup (Reg 1 1) ℂ) : Matrix (Reg 1 1) (Reg 1 1) ℂ) *ᵥ _ = _
    rw [algOne_U, Matrix.one_mulVec]
  rw [this, algOne_run0]
  obtain ⟨i, b, w⟩ := s
  have hi : i = 0 := Subsingleton.elim _ _
  have hw : w = 0 := Subsingleton.elim _ _
  subst hi; subst hw
  simp only [oracleVec, Pi.single_apply]
  cases b <;> cases hx : x 0 <;> simp

theorem algOne_prob (x : Fin 1 → Bool) (P : ℝ → Prop) :
    algOne.prob x 1 P = if P (if x 0 = true then 1 else 0) then 1 else 0 := by
  unfold QAlg.prob
  rw [Finset.sum_eq_single ((0, x 0, 0) : Reg 1 1)]
  · rw [algOne_run1]; simp [algOne]
  · intro s _ hs
    simp [algOne_run1, hs]
  · simp

/-- The hypothesis of the lower bound holds for `algOne` (one bit, `T = 1`) for every factor `α ≥ 1`. -/
theorem lower_content_holds {α : ℝ} (hα : 1 ≤ α) (x : Fin 1 → Bool) :
    2 / 3 ≤ algOne.prob x 1 (fun v => OPT (hist x) 1 / α ≤ v ∧ v ≤ OPT (hist x) 1) := by
  rw [algOne_prob, OPT_hist_one]
  have hα0 : 0 < α := by linarith
  have : (if x 0 = true then (1 : ℝ) else 0) / α ≤ (if x 0 = true then 1 else 0) := by
    split_ifs
    · exact div_le_self zero_le_one hα
    · simp
  rw [if_pos ⟨this, le_rfl⟩]
  norm_num

/-- The zero-query algorithm that outputs `1` violates the hypothesis on the input `x = (0)`. -/
theorem lower_content_wrong {α : ℝ} (hα : 1 ≤ α) :
    ¬ (∀ x : Fin 1 → Bool, 2 / 3 ≤ algZero.prob x 0 (fun v => OPT (hist x) 1 / α ≤ v ∧ v ≤ OPT (hist x) 1)) := by
  intro h
  have := h (fun _ => false)
  rw [OPT_hist_one] at this
  unfold QAlg.prob at this
  have hz : ∀ s : Reg 1 1, (if (0 : ℝ) / α ≤ algZero.out s ∧ algZero.out s ≤ 0 then ‖algZero.run (fun _ => false) 0 s‖ ^ 2 else 0) = 0 := by
    intro s
    have : ¬ (algZero.out s ≤ 0) := by simp [algZero]
    simp [this]
  simp only [Bool.false_eq_true, if_false] at this
  simp only [hz, Finset.sum_const_zero] at this
  norm_num at this

end Histogram
