import Mathlib
import QueryModel
import Histogram.Model
import Histogram.Safe
import Histogram.Exact
import Histogram.Valleys

/-!
# Theorem 3: the exact algorithm with guessed number of valleys

Same loop as Theorem 1, with the overflow "some staircase of weak records has more than `G + 2` runs"
(Lemma 3: at most `V + 2` runs, `V` the number of valleys).

Cited subroutines (answers specified by `goodC`, costs by `costC`):
* `flag a G`: search over the multiples of `w = 2^a` for a raised flag; evaluation = the staircase of run searches
  stopped after `G + 3` runs, `stairE3 c₂ G w = 2 c₂ √(2 (G + 3) w)` by the Cauchy-Schwarz inequality.
* `best a G`: maximum finding over the multiples of `w`; the evaluation of the best rectangle through a multiple
  is the staircase plus maximum finding over the at most `4 w` weak records, each evaluated by a binary search
  with `c₇ (log₂ w + 1)` queries.
-/

namespace Histogram

open QueryModel QueryModel.Prog Finset
open scoped ENNReal Classical

/-- Overflow at scale `w` with guess `G`: some multiple `p` of `w` in `[0, n)` has more than `G + 2` runs of weak
left records in `[max 0 (p - 2w + 1), p]` or of weak right records in `[p, min (n - 1) (p + 2w - 1)]`. -/
def Ov3 (h : ℤ → ℝ) (n : ℕ) (w : ℤ) (G : ℕ) : Prop :=
  ∃ p : ℤ, 0 ≤ p ∧ p < n ∧ w ∣ p ∧
    (G + 2 < runsL h p (max 0 (p - 2 * w + 1)) ∨
     G + 2 < runsR h p (min ((n : ℤ) - 1) (p + 2 * w - 1)))

theorem valley_unique {h : ℤ → ℝ} {n : ℕ} {x e₁ e₂ : ℤ} (v1 : IsValley h n x e₁) (v2 : IsValley h n x e₂)
    (hle : e₁ ≤ e₂) : e₁ = e₂ := by
  by_contra hne
  have hlt : e₁ < e₂ := lt_of_le_of_ne hle hne
  obtain ⟨-, hx1, he1, -, -, hr1⟩ := v1
  obtain ⟨-, -, he2, hp2, -, -⟩ := v2
  rcases hr1 with hr | hr
  · omega
  · have := hp2 (e₁ + 1) (by omega) (by omega)
    linarith

theorem valleyCount_le (h : ℤ → ℝ) (n : ℕ) : valleyCount h n ≤ n := by
  unfold valleyCount
  have hinj : Set.InjOn Prod.fst (((Finset.Icc (0 : ℤ) n) ×ˢ (Finset.Icc (0 : ℤ) n)).filter
      (fun x => IsValley h n x.1 x.2) : Set (ℤ × ℤ)) := by
    rintro ⟨x1, e1⟩ h1 ⟨x2, e2⟩ h2 hx
    simp only at hx
    subst hx
    have v1 := (Finset.mem_filter.1 h1).2
    have v2 := (Finset.mem_filter.1 h2).2
    simp only at v1 v2
    have : e1 = e2 := by
      rcases le_total e1 e2 with hle | hle
      · exact valley_unique v1 v2 hle
      · exact (valley_unique v2 v1 hle).symm
    rw [this]
  refine (Finset.card_le_card_of_injOn Prod.fst (t := Finset.Ico (0 : ℤ) n) (fun x hx => ?_) hinj).trans (by simp)
  have := (Finset.mem_filter.1 hx).2
  simp only [Finset.mem_coe, Finset.mem_Ico]
  obtain ⟨h0, h1, h2, -⟩ := this
  omega

theorem not_Ov3_of_le {h : ℤ → ℝ} {n : ℕ} {w : ℤ} {G : ℕ} (hw : 0 < w) (hG : valleyCount h n ≤ G) :
    ¬ Ov3 h n w G := by
  rintro ⟨p, hp0, hp1, -, hc⟩
  rcases hc with hc | hc
  · have := runsL_le h (n := n) (p := p) (lo := max 0 (p - 2 * w + 1)) (by omega) (by omega) hp1
    omega
  · have := runsR_le h (n := n) (p := p) (hi := min ((n : ℤ) - 1) (p + 2 * w - 1)) hp0 (by omega) (by omega)
    omega

/-- Queries: `flag a G` and `best a G` for the scale `w = 2^a` and the guess `G`. -/
inductive QC
  | flag (a G : ℕ)
  | best (a G : ℕ)

/-- Answers: a flag, resp. an interval `[l, r]` with its area. -/
def RC : QC → Type
  | .flag _ _ => Bool
  | .best _ _ => ℤ × ℤ × ℝ

/-- Specification of the answers of the cited subroutines. -/
def goodC (h : ℤ → ℝ) (n : ℕ) : (q : QC) → RC q → Prop
  | .flag a G, b => ((b : Bool) = true ↔ Ov3 h n ((2 : ℤ) ^ a) G)
  | .best a G, r => ¬ Ov3 h n ((2 : ℤ) ^ a) G →
      (Valid n (r : ℤ × ℤ × ℝ).1 (r : ℤ × ℤ × ℝ).2.1 ∧
       (r : ℤ × ℤ × ℝ).2.2 = area h (r : ℤ × ℤ × ℝ).1 (r : ℤ × ℤ × ℝ).2.1 ∧
       ∀ l r', Cand n ((2 : ℤ) ^ a) l r' → area h l r' ≤ (r : ℤ × ℤ × ℝ).2.2)


/-- Cost of one evaluation of the staircase of weak-record runs of a multiple of `w`, stopped after `G + 3` runs:
by Cauchy-Schwarz at most `2 c₂ √(2 (G + 3) w)`. -/
noncomputable def stairE3 (c₂ : ℝ) (G w : ℕ) : ℝ := 2 * c₂ * Real.sqrt (2 * (G + 3) * w)

/-- Costs: `flag` is a bounded-error search over the multiples with evaluation cost `stairE3`; `best` is maximum
finding over the multiples, each evaluation being the staircase plus maximum finding over `4 w` weak records
with a binary search of `c₇ (a + 1)` queries each (`w = 2^a`), plus one evaluation of the maximizer. -/
noncomputable def costC (n : ℕ) (c₂ c₄ c₆ c₇ : ℝ) : QC → ℕ
  | .flag a G => ⌈c₆ * Real.sqrt (numMult n (2 ^ a)) * stairE3 c₂ G (2 ^ a)⌉₊
  | .best a G => ⌈(c₄ * Real.sqrt (numMult n (2 ^ a)) + 1) *
      (stairE3 c₂ G (2 ^ a) + (c₄ * Real.sqrt (4 * 2 ^ a) + 1) * (c₇ * (a + 1)))⌉₊

/-! ## The program -/

/-- Flags of all scales in the list: `true` iff some flag is raised. -/
def anyFlagC (G : ℕ) : List ℕ → Prog QC RC Bool
  | [] => pure false
  | a :: as => query (QC.flag a G) fun (b : Bool) => (anyFlagC G as).bind fun c => pure (b || c)

/-- Best intervals of all scales in the list, keeping the one of largest area. -/
noncomputable def bestAllC (G : ℕ) (cur : ℤ × ℤ × ℝ) : List ℕ → Prog QC RC (ℤ × ℤ × ℝ)
  | [] => pure cur
  | a :: as => query (QC.best a G) fun (r : ℤ × ℤ × ℝ) => bestAllC G (if cur.2.2 < r.2.2 then r else cur) as

/-- Guessing loop: with `f` guesses left, the guess is `2^j`. -/
noncomputable def searchC (sc : List ℕ) : ℕ → ℕ → Prog QC RC (ℤ × ℤ × ℝ)
  | 0, j => bestAllC (2 ^ j) (0, 0, -1) sc
  | f + 1, j => (anyFlagC (2 ^ j) sc).bind fun b =>
      if b then searchC sc f (j + 1) else bestAllC (2 ^ j) (0, 0, -1) sc

/-- **Theorem 1** (program). The scales are `2^a`, `a ≤ ⌊log₂ n⌋`; the guesses `2^j`, `j ≤ ⌈log₂ n⌉`. -/
noncomputable def thm3Prog (n : ℕ) : Prog QC RC (ℤ × ℤ × ℝ) :=
  searchC (List.range (Nat.log 2 n + 1)) (Nat.clog 2 n) 0

/-! ## Safety of the building blocks -/

section Safe

variable (h : ℤ → ℝ) (n : ℕ) (c₂ c₄ c₆ c₇ : ℝ)

theorem anyFlagC_safe (G : ℕ) : ∀ as : List ℕ,
    SafeCost (goodC h n) (fun b => b = true ↔ ∃ a ∈ as, Ov3 h n ((2 : ℤ) ^ a) G) (costC n c₂ c₄ c₆ c₇)
      (anyFlagC G as) as.length ((as.map fun a => costC n c₂ c₄ c₆ c₇ (QC.flag a G)).sum)
  | [] => by
    simp only [anyFlagC, List.length_nil, List.map_nil, List.sum_nil]
    exact SafeCost.pure _ (by simp) _ _
  | a :: as => by
    have ih := anyFlagC_safe G as
    simp only [anyFlagC, List.map_cons, List.sum_cons, List.length_cons]
    refine SafeCost.query (QC.flag a G) _ _ _ (Nat.le_add_right _ _) fun (b : Bool) hb => ?_
    rw [Nat.add_sub_cancel_left]
    have hb' : (b = true ↔ Ov3 h n ((2 : ℤ) ^ a) G) := hb
    refine (ih.bind (f := fun c => (pure (b || c) : Prog QC RC Bool))
      (P' := fun x => x = true ↔ ∃ a' ∈ a :: as, Ov3 h n ((2 : ℤ) ^ a') G) (m' := 0) (B' := 0)
      fun c hc => SafeCost.pure _ ?_ 0 0).mono (by omega) (by omega)
    simp only [Bool.or_eq_true, hb', hc, List.mem_cons]
    constructor
    · rintro (h1 | ⟨a', ha', h2⟩)
      · exact ⟨a, Or.inl rfl, h1⟩
      · exact ⟨a', Or.inr ha', h2⟩
    · rintro ⟨a', (rfl | ha'), h2⟩
      · exact Or.inl h2
      · exact Or.inr ⟨a', ha', h2⟩

/-- A current best interval: the initial dummy, or a valid interval with its area. -/
def InvC (cur : ℤ × ℤ × ℝ) : Prop :=
  cur.2.2 = -1 ∨ (Valid n cur.1 cur.2.1 ∧ cur.2.2 = area h cur.1 cur.2.1)

theorem bestAllC_safe (G : ℕ) : ∀ (as : List ℕ) (cur : ℤ × ℤ × ℝ), InvC h n cur →
    (∀ a ∈ as, ¬ Ov3 h n ((2 : ℤ) ^ a) G) →
    SafeCost (goodC h n) (fun out => InvC h n out ∧ cur.2.2 ≤ out.2.2 ∧
      ∀ a ∈ as, ∀ l r', Cand n ((2 : ℤ) ^ a) l r' → area h l r' ≤ out.2.2) (costC n c₂ c₄ c₆ c₇)
      (bestAllC G cur as) as.length ((as.map fun a => costC n c₂ c₄ c₆ c₇ (QC.best a G)).sum)
  | [], cur, hcur, _ => by
    simp only [bestAllC, List.length_nil, List.map_nil, List.sum_nil]
    exact SafeCost.pure _ ⟨hcur, le_rfl, by simp⟩ _ _
  | a :: as, cur, hcur, hno => by
    simp only [bestAllC, List.map_cons, List.sum_cons, List.length_cons]
    refine SafeCost.query (QC.best a G) _ _ _ (Nat.le_add_right _ _) fun (r : ℤ × ℤ × ℝ) hr => ?_
    rw [Nat.add_sub_cancel_left]
    have hr' := (show goodC h n (QC.best a G) r from hr) (hno a (by simp))
    obtain ⟨hv, hval, hmax⟩ := hr'
    have hInv' : InvC h n (if cur.2.2 < r.2.2 then r else cur) := by
      split_ifs
      · exact Or.inr ⟨hv, hval⟩
      · exact hcur
    refine ((bestAllC_safe G as _ hInv' fun a' ha' => hno a' (by simp [ha'])).weaken ?_).mono
      (by omega) le_rfl
    rintro out ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, ?_⟩
    · refine le_trans ?_ h2
      split_ifs with hlt <;> linarith
    · intro a' ha' l r' hc
      rcases List.mem_cons.1 ha' with rfl | ha'
      · refine le_trans (hmax l r' hc) (le_trans ?_ h2)
        split_ifs with hlt <;> linarith
      · exact h3 a' ha' l r' hc

/-- Cost of all flag queries of the scales in `sc` at guess `G`. -/
noncomputable def FlC (sc : List ℕ) (G : ℕ) : ℕ := (sc.map fun a => costC n c₂ c₄ c₆ c₇ (QC.flag a G)).sum

/-- Cost of all best queries of the scales in `sc` at guess `G`. -/
noncomputable def BsC (sc : List ℕ) (G : ℕ) : ℕ := (sc.map fun a => costC n c₂ c₄ c₆ c₇ (QC.best a G)).sum

/-- The cost bound of the loop that starts at guess `2^j` and stops at guess `2^(j+d)`. -/
noncomputable def CdC (sc : List ℕ) : ℕ → ℕ → ℕ
  | j, 0 => FlC n c₂ c₄ c₆ c₇ sc (2 ^ j) + BsC n c₂ c₄ c₆ c₇ sc (2 ^ j)
  | j, d + 1 => FlC n c₂ c₄ c₆ c₇ sc (2 ^ j) + CdC sc (j + 1) d

theorem costC_best_mono (hc₂ : 0 ≤ c₂) (hc₄ : 0 ≤ c₄) (hc₇ : 0 ≤ c₇) (a : ℕ) {G G' : ℕ} (hG : G ≤ G') :
    costC n c₂ c₄ c₆ c₇ (QC.best a G) ≤ costC n c₂ c₄ c₆ c₇ (QC.best a G') := by
  simp only [costC]
  apply Nat.ceil_mono
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add_left
  unfold stairE3
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.sqrt_le_sqrt
  have : (G : ℝ) ≤ G' := by exact_mod_cast hG
  have : (0 : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by positivity
  nlinarith

theorem BsC_mono (sc : List ℕ) (hc₂ : 0 ≤ c₂) (hc₄ : 0 ≤ c₄) (hc₇ : 0 ≤ c₇) {j j' : ℕ} (hj : j ≤ j') :
    BsC n c₂ c₄ c₆ c₇ sc (2 ^ j) ≤ BsC n c₂ c₄ c₆ c₇ sc (2 ^ j') := by
  unfold BsC
  apply List.sum_le_sum
  intro a _
  exact costC_best_mono n c₂ c₄ c₆ c₇ hc₂ hc₄ hc₇ a (Nat.pow_le_pow_right (by norm_num) hj)

theorem BsC_le_Cd (sc : List ℕ) (hc₂ : 0 ≤ c₂) (hc₄ : 0 ≤ c₄) (hc₇ : 0 ≤ c₇) :
    ∀ (d j' j : ℕ), j ≤ j' + d → BsC n c₂ c₄ c₆ c₇ sc (2 ^ j) ≤ CdC n c₂ c₄ c₆ c₇ sc j' d
  | 0, j', j, hj => by
    simp only [CdC]
    exact le_add_left (BsC_mono n c₂ c₄ c₆ c₇ sc hc₂ hc₄ hc₇ (by omega))
  | d + 1, j', j, hj => by
    simp only [CdC]
    exact le_add_left (BsC_le_Cd sc hc₂ hc₄ hc₇ d (j' + 1) j (by omega))

/-- Output of the final stage: a valid interval of largest area among all candidates of all scales. -/
def PostC (sc : List ℕ) (out : ℤ × ℤ × ℝ) : Prop :=
  InvC h n out ∧ (-1 : ℝ) ≤ out.2.2 ∧ ∀ a ∈ sc, ∀ l r', Cand n ((2 : ℤ) ^ a) l r' → area h l r' ≤ out.2.2

theorem searchC_safe (sc : List ℕ) (hc₂ : 0 ≤ c₂) (hc₄ : 0 ≤ c₄) (hc₇ : 0 ≤ c₇) : ∀ (f j d : ℕ), d ≤ f →
    valleyCount h n ≤ 2 ^ (j + d) →
    SafeCost (goodC h n) (PostC h n sc) (costC n c₂ c₄ c₆ c₇) (searchC sc f j) ((f + 1) * sc.length)
      (CdC n c₂ c₄ c₆ c₇ sc j d)
  | 0, j, d, hd, hH => by
    have hd0 : d = 0 := by omega
    subst hd0
    simp only [searchC, CdC, zero_add, one_mul]
    have := bestAllC_safe h n c₂ c₄ c₆ c₇ (2 ^ j) sc (0, 0, -1) (Or.inl rfl)
      fun a _ => not_Ov3_of_le (by positivity) (by simpa using hH)
    exact (this.weaken fun out ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩).mono le_rfl (Nat.le_add_left _ _)
  | f + 1, j, d, hd, hH => by
    simp only [searchC]
    have hflag := anyFlagC_safe h n c₂ c₄ c₆ c₇ (2 ^ j) sc
    have hlen : (f + 1 + 1) * sc.length = sc.length + (f + 1) * sc.length := by ring
    rcases d with _ | d
    · rw [hlen]
      refine (hflag.bind (f := fun b => if b then searchC sc f (j + 1) else
        bestAllC (2 ^ j) (0, 0, -1) sc) (P' := PostC h n sc) (m' := (f + 1) * sc.length)
        (B' := BsC n c₂ c₄ c₆ c₇ sc (2 ^ j)) fun b hb => ?_)
      have hno : ∀ a ∈ sc, ¬ Ov3 h n ((2 : ℤ) ^ a) (2 ^ j) := fun a _ => not_Ov3_of_le (by positivity) (by simpa using hH)
      have hbf : b = false := by
        by_contra hbt
        have := hb.1 (by simpa using hbt)
        obtain ⟨a, ha, hov⟩ := this
        exact hno a ha hov
      subst hbf
      simp only [Bool.false_eq_true, ite_false]
      exact (bestAllC_safe h n c₂ c₄ c₆ c₇ (2 ^ j) sc (0, 0, -1) (Or.inl rfl) hno).weaken
        (fun out ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩) |>.mono (Nat.le_mul_of_pos_left _ (by omega)) le_rfl
    · rw [hlen]
      refine (hflag.bind (f := fun b => if b then searchC sc f (j + 1) else
        bestAllC (2 ^ j) (0, 0, -1) sc) (P' := PostC h n sc) (m' := (f + 1) * sc.length)
        (B' := CdC n c₂ c₄ c₆ c₇ sc (j + 1) d) fun b hb => ?_)
      by_cases hbt : b = true
      · subst hbt
        simp only [ite_true]
        exact searchC_safe sc hc₂ hc₄ hc₇ f (j + 1) d (by omega) (by
          have : j + 1 + d = j + (d + 1) := by omega
          rw [this]; exact hH)
      · have hbf : b = false := by simpa using hbt
        subst hbf
        simp only [Bool.false_eq_true, ite_false]
        have hno : ∀ a ∈ sc, ¬ Ov3 h n ((2 : ℤ) ^ a) (2 ^ j) := fun a ha hov => by
          have : (false = true) := hb.2 ⟨a, ha, hov⟩
          simp at this
        exact ((bestAllC_safe h n c₂ c₄ c₆ c₇ (2 ^ j) sc (0, 0, -1) (Or.inl rfl) hno).weaken
          (fun out ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩)).mono (Nat.le_mul_of_pos_left _ (by omega))
          (BsC_le_Cd n c₂ c₄ c₆ c₇ sc hc₂ hc₄ hc₇ d (j + 1) j (by omega))

end Safe

/-- Theorem 1 in the safe form: along every path of good answers the output is an optimal interval, with at most
`(⌈log₂ n⌉ + 1)(⌊log₂ n⌋ + 1)` queries and cost at most `CdC` for `d = ⌈log₂ H⌉`. -/
theorem thm3_safe {c₂ c₄ c₆ c₇ : ℝ} (hc₂ : 0 ≤ c₂) (hc₄ : 0 ≤ c₄) (hc₇ : 0 ≤ c₇) (h : ℤ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hnn : ∀ i : ℤ, 0 ≤ i → i < n → 0 ≤ h i) :
    SafeCost (goodC h n)
      (fun out => Valid n out.1 out.2.1 ∧ out.2.2 = area h out.1 out.2.1 ∧ out.2.2 = OPT h n)
      (costC n c₂ c₄ c₆ c₇) (thm3Prog n) ((Nat.clog 2 n + 1) * (Nat.log 2 n + 1))
      (CdC n c₂ c₄ c₆ c₇ (List.range (Nat.log 2 n + 1)) 0 (Nat.clog 2 (valleyCount h n))) := by
  have hs := searchC_safe h n c₂ c₄ c₆ c₇ (List.range (Nat.log 2 n + 1)) hc₂ hc₄ hc₇ (Nat.clog 2 n) 0
    (Nat.clog 2 (valleyCount h n)) (Nat.clog_mono_right 2 (valleyCount_le h n))
    (by simpa using Nat.le_pow_clog (by norm_num : 1 < 2) (valleyCount h n))
  rw [List.length_range] at hs
  refine hs.weaken fun out ⟨hinv, hge, hmax⟩ => ?_
  have hc0 : Cand n ((2 : ℤ) ^ 0) 0 0 :=
    ⟨⟨le_rfl, le_rfl, by exact_mod_cast hn⟩, 0, by simp⟩
  have h0 : area h 0 0 ≤ out.2.2 := hmax 0 (by simp) 0 0 hc0
  have h00 : 0 ≤ area h 0 0 := area_nonneg hnn ⟨le_rfl, le_rfl, by exact_mod_cast hn⟩
  have hv : Valid n out.1 out.2.1 ∧ out.2.2 = area h out.1 out.2.1 := by
    rcases hinv with e | e
    · linarith
    · exact e
  refine ⟨hv.1, hv.2, le_antisymm ?_ ?_⟩
  · rw [hv.2]; exact area_le_OPT hv.1
  · obtain ⟨l, r, hlr, e⟩ := OPT_attained h hn
    obtain ⟨a, ha, hc⟩ := exists_scale hlr
    rw [e]
    exact hmax a (by simpa [Nat.lt_succ_iff] using ha) l r hc

end Histogram
