import Mathlib
import QueryModel
import Histogram.Model
import Histogram.Safe

/-!
# Theorem 1: the exact algorithm with guessed number of distinct heights

The program doubles a guess `G = 2^j` of the number of distinct heights. At each guess it asks, for every
scale `w = 2^a ≤ n`, the flag query (some multiple `p` of `w` has more than `G` left or right records in its
window) and, if no flag is raised, the best-rectangle query for every scale; it outputs the best interval.

Cited subroutines (answers specified by `goodB`, costs by `costB`):
* `flag a G`: search over the multiples of `w = 2^a` for a raised flag with a bounded-error evaluation, whose
  evaluation is the staircase of record searches stopped after `G + 1` records: its cost per evaluation is
  `stairE c₂ G w`, from `2 · c₂ √(g_i)` per search and the Cauchy-Schwarz inequality `Σ √g_i ≤ √(R S)`.
* `best a G`: maximum finding over the multiples of `w`, evaluating the best rectangle through each multiple.
-/

namespace Histogram

open QueryModel QueryModel.Prog Finset
open scoped ENNReal Classical

/-! ## Records -/

theorem card_recR_le (h : ℤ → ℝ) (p : ℤ) (W : Finset ℤ) :
    (W.filter (IsRecR h p)).card ≤ (W.image h).card := by
  refine Finset.card_le_card_of_injOn h (fun j hj => ?_) ?_
  · simp only [Finset.coe_filter, Set.mem_setOf_eq] at hj
    simp only [Finset.coe_image]
    exact ⟨j, hj.1, rfl⟩
  · intro j hj j' hj' e
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hj hj'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := hj'.2.2 j hj.2.1 hlt
      have e' : h j = h j' := e
      linarith
    · have := hj.2.2 j' hj'.2.1 hlt
      have e' : h j = h j' := e
      linarith

/-! ## The problem and its subproblems -/

/-- `[l, r]` is a valid interval lying in the window of some multiple `p` of `w` (Lemma 2). -/
def Cand (n : ℕ) (w : ℤ) (l r : ℤ) : Prop :=
  Valid n l r ∧ ∃ p, w ∣ p ∧ l ≤ p ∧ p ≤ r ∧ p - 2 * w + 1 ≤ l ∧ r ≤ p + 2 * w - 1

/-- Overflow at scale `w` with guess `G`: some multiple `p` of `w` in `[0, n)` has more than `G` left records in
`[max 0 (p - 2w + 1), p]` or more than `G` right records in `[p, min (n - 1) (p + 2w - 1)]`. -/
def Ov (h : ℤ → ℝ) (n : ℕ) (w : ℤ) (G : ℕ) : Prop :=
  ∃ p : ℤ, 0 ≤ p ∧ p < n ∧ w ∣ p ∧
    (G < ((Finset.Icc (max 0 (p - 2 * w + 1)) p).filter (IsRecL h p)).card ∨
     G < ((Finset.Icc p (min ((n : ℤ) - 1) (p + 2 * w - 1))).filter (IsRecR h p)).card)

/-- The number of distinct heights. -/
noncomputable def distinctH (h : ℤ → ℝ) (n : ℕ) : ℕ := ((Finset.Ico (0 : ℤ) n).image h).card

theorem not_Ov_of_le {h : ℤ → ℝ} {n : ℕ} {w : ℤ} {G : ℕ} (hG : distinctH h n ≤ G) : ¬ Ov h n w G := by
  rintro ⟨p, hp0, hp1, -, hc⟩
  have hsub : ∀ s : Finset ℤ, (∀ j ∈ s, 0 ≤ j ∧ j < n) → (s.image h).card ≤ distinctH h n := by
    intro s hs
    apply Finset.card_le_card
    intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_image.2 ⟨j, by simpa using hs j hj, rfl⟩
  rcases hc with hc | hc
  · have h1 := (card_recL_le h p (Finset.Icc (max 0 (p - 2 * w + 1)) p)).trans
      (hsub _ fun j hj => by simp only [Finset.mem_Icc] at hj; omega)
    omega
  · have h1 := (card_recR_le h p (Finset.Icc p (min ((n : ℤ) - 1) (p + 2 * w - 1)))).trans
      (hsub _ fun j hj => by simp only [Finset.mem_Icc] at hj; omega)
    omega

/-- Lemma 2 for all valid intervals: the scale `a ≤ ⌊log₂ n⌋`. -/
theorem exists_scale {n : ℕ} {l r : ℤ} (hv : Valid n l r) :
    ∃ a, a ≤ Nat.log 2 n ∧ Cand n ((2 : ℤ) ^ a) l r := by
  obtain ⟨h0, h1, h2⟩ := hv
  set ℓ : ℕ := (r - l + 1).toNat with hℓ
  have hℓz : (ℓ : ℤ) = r - l + 1 := Int.toNat_of_nonneg (by omega)
  have hℓpos : ℓ ≠ 0 := by omega
  have hℓn : ℓ ≤ n := by omega
  refine ⟨Nat.log 2 ℓ, Nat.log_mono_right hℓn, ⟨h0, h1, h2⟩, ?_⟩
  have e1 : 2 ^ Nat.log 2 ℓ ≤ ℓ := Nat.pow_log_le_self 2 hℓpos
  have e2 : ℓ < 2 ^ (Nat.log 2 ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num) ℓ
  have hw : (0 : ℤ) < 2 ^ Nat.log 2 ℓ := by positivity
  have e1' : ((2 : ℤ) ^ Nat.log 2 ℓ) ≤ r - l + 1 := by rw [← hℓz]; exact_mod_cast e1
  have e2' : r - l + 1 < 2 * ((2 : ℤ) ^ Nat.log 2 ℓ) := by
    rw [← hℓz, ← pow_succ']; exact_mod_cast e2
  exact cover hw e1' e2'

/-! ## Queries, answers, specification, cost -/

/-- Queries: `flag a G` and `best a G` for the scale `w = 2^a` and the guess `G`. -/
inductive QB
  | flag (a G : ℕ)
  | best (a G : ℕ)

/-- Answers: a flag, resp. an interval `[l, r]` with its area. -/
def RB : QB → Type
  | .flag _ _ => Bool
  | .best _ _ => ℤ × ℤ × ℝ

/-- Specification of the answers of the cited subroutines. -/
def goodB (h : ℤ → ℝ) (n : ℕ) : (q : QB) → RB q → Prop
  | .flag a G, b => ((b : Bool) = true ↔ Ov h n ((2 : ℤ) ^ a) G)
  | .best a G, r => ¬ Ov h n ((2 : ℤ) ^ a) G →
      (Valid n (r : ℤ × ℤ × ℝ).1 (r : ℤ × ℤ × ℝ).2.1 ∧
       (r : ℤ × ℤ × ℝ).2.2 = area h (r : ℤ × ℤ × ℝ).1 (r : ℤ × ℤ × ℝ).2.1 ∧
       ∀ l r', Cand n ((2 : ℤ) ^ a) l r' → area h l r' ≤ (r : ℤ × ℤ × ℝ).2.2)

/-- Cost of one evaluation of the staircase of a multiple of `w` stopped after `G + 1` records: `2 R` searches
of total distance at most `2 · 2w`, each costing `c₂ √g`; by Cauchy-Schwarz at most `2 c₂ √(2 (G + 1) w)`. -/
noncomputable def stairE (c₂ : ℝ) (G w : ℕ) : ℝ := 2 * c₂ * Real.sqrt (2 * (G + 1) * w)

/-- Cost of the staircase: the sum of `c₂ √g_i` over searches of distances `g_i` with `Σ g_i ≤ S`. -/
theorem stair_cost_le {c₂ : ℝ} (hc : 0 ≤ c₂) {R : ℕ} (g : Fin R → ℝ) (hg : ∀ i, 0 ≤ g i) {S : ℝ}
    (hS : ∑ i, g i ≤ S) : ∑ i, c₂ * Real.sqrt (g i) ≤ c₂ * Real.sqrt (R * S) := by
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((sum_sqrt_le g hg).trans (Real.sqrt_le_sqrt (by
    exact mul_le_mul_of_nonneg_left hS (by positivity)))) hc

/-- Number of multiples of `w` in `[0, n)`. -/
noncomputable def numMult (n w : ℕ) : ℕ := ⌈(n : ℝ) / w⌉₊

/-- Costs: `flag` is a bounded-error search over the multiples with evaluation cost `stairE`; `best` is
maximum finding over the multiples plus one evaluation of the maximizer. -/
noncomputable def costB (n : ℕ) (c₂ c₄ c₆ : ℝ) : QB → ℕ
  | .flag a G => ⌈c₆ * Real.sqrt (numMult n (2 ^ a)) * stairE c₂ G (2 ^ a)⌉₊
  | .best a G => ⌈(c₄ * Real.sqrt (numMult n (2 ^ a)) + 1) * stairE c₂ G (2 ^ a)⌉₊

/-! ## The program -/

/-- Flags of all scales in the list: `true` iff some flag is raised. -/
def anyFlag (G : ℕ) : List ℕ → Prog QB RB Bool
  | [] => pure false
  | a :: as => query (QB.flag a G) fun (b : Bool) => (anyFlag G as).bind fun c => pure (b || c)

/-- Best intervals of all scales in the list, keeping the one of largest area. -/
noncomputable def bestAll (G : ℕ) (cur : ℤ × ℤ × ℝ) : List ℕ → Prog QB RB (ℤ × ℤ × ℝ)
  | [] => pure cur
  | a :: as => query (QB.best a G) fun (r : ℤ × ℤ × ℝ) => bestAll G (if cur.2.2 < r.2.2 then r else cur) as

/-- Guessing loop: with `f` guesses left, the guess is `2^j`. -/
noncomputable def search (sc : List ℕ) : ℕ → ℕ → Prog QB RB (ℤ × ℤ × ℝ)
  | 0, j => bestAll (2 ^ j) (0, 0, -1) sc
  | f + 1, j => (anyFlag (2 ^ j) sc).bind fun b =>
      if b then search sc f (j + 1) else bestAll (2 ^ j) (0, 0, -1) sc

/-- **Theorem 1** (program). The scales are `2^a`, `a ≤ ⌊log₂ n⌋`; the guesses `2^j`, `j ≤ ⌈log₂ n⌉`. -/
noncomputable def thm1Prog (n : ℕ) : Prog QB RB (ℤ × ℤ × ℝ) :=
  search (List.range (Nat.log 2 n + 1)) (Nat.clog 2 n) 0

/-! ## Safety of the building blocks -/

section Safe

variable (h : ℤ → ℝ) (n : ℕ) (c₂ c₄ c₆ : ℝ)

theorem anyFlag_safe (G : ℕ) : ∀ as : List ℕ,
    SafeCost (goodB h n) (fun b => b = true ↔ ∃ a ∈ as, Ov h n ((2 : ℤ) ^ a) G) (costB n c₂ c₄ c₆)
      (anyFlag G as) as.length ((as.map fun a => costB n c₂ c₄ c₆ (QB.flag a G)).sum)
  | [] => by
    simp only [anyFlag, List.length_nil, List.map_nil, List.sum_nil]
    exact SafeCost.pure _ (by simp) _ _
  | a :: as => by
    have ih := anyFlag_safe G as
    simp only [anyFlag, List.map_cons, List.sum_cons, List.length_cons]
    refine SafeCost.query (QB.flag a G) _ _ _ (Nat.le_add_right _ _) fun (b : Bool) hb => ?_
    rw [Nat.add_sub_cancel_left]
    have hb' : (b = true ↔ Ov h n ((2 : ℤ) ^ a) G) := hb
    refine (ih.bind (f := fun c => (pure (b || c) : Prog QB RB Bool))
      (P' := fun x => x = true ↔ ∃ a' ∈ a :: as, Ov h n ((2 : ℤ) ^ a') G) (m' := 0) (B' := 0)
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
def Inv (cur : ℤ × ℤ × ℝ) : Prop :=
  cur.2.2 = -1 ∨ (Valid n cur.1 cur.2.1 ∧ cur.2.2 = area h cur.1 cur.2.1)

theorem bestAll_safe (G : ℕ) : ∀ (as : List ℕ) (cur : ℤ × ℤ × ℝ), Inv h n cur →
    (∀ a ∈ as, ¬ Ov h n ((2 : ℤ) ^ a) G) →
    SafeCost (goodB h n) (fun out => Inv h n out ∧ cur.2.2 ≤ out.2.2 ∧
      ∀ a ∈ as, ∀ l r', Cand n ((2 : ℤ) ^ a) l r' → area h l r' ≤ out.2.2) (costB n c₂ c₄ c₆)
      (bestAll G cur as) as.length ((as.map fun a => costB n c₂ c₄ c₆ (QB.best a G)).sum)
  | [], cur, hcur, _ => by
    simp only [bestAll, List.length_nil, List.map_nil, List.sum_nil]
    exact SafeCost.pure _ ⟨hcur, le_rfl, by simp⟩ _ _
  | a :: as, cur, hcur, hno => by
    simp only [bestAll, List.map_cons, List.sum_cons, List.length_cons]
    refine SafeCost.query (QB.best a G) _ _ _ (Nat.le_add_right _ _) fun (r : ℤ × ℤ × ℝ) hr => ?_
    rw [Nat.add_sub_cancel_left]
    have hr' := (show goodB h n (QB.best a G) r from hr) (hno a (by simp))
    obtain ⟨hv, hval, hmax⟩ := hr'
    have hInv' : Inv h n (if cur.2.2 < r.2.2 then r else cur) := by
      split_ifs
      · exact Or.inr ⟨hv, hval⟩
      · exact hcur
    refine ((bestAll_safe G as _ hInv' fun a' ha' => hno a' (by simp [ha'])).weaken ?_).mono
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
noncomputable def Fl (sc : List ℕ) (G : ℕ) : ℕ := (sc.map fun a => costB n c₂ c₄ c₆ (QB.flag a G)).sum

/-- Cost of all best queries of the scales in `sc` at guess `G`. -/
noncomputable def Bs (sc : List ℕ) (G : ℕ) : ℕ := (sc.map fun a => costB n c₂ c₄ c₆ (QB.best a G)).sum

/-- The cost bound of the loop that starts at guess `2^j` and stops at guess `2^(j+d)`. -/
noncomputable def Cd (sc : List ℕ) : ℕ → ℕ → ℕ
  | j, 0 => Fl n c₂ c₄ c₆ sc (2 ^ j) + Bs n c₂ c₄ c₆ sc (2 ^ j)
  | j, d + 1 => Fl n c₂ c₄ c₆ sc (2 ^ j) + Cd sc (j + 1) d

theorem costB_best_mono (hc₂ : 0 ≤ c₂) (hc₄ : 0 ≤ c₄) (a : ℕ) {G G' : ℕ} (hG : G ≤ G') :
    costB n c₂ c₄ c₆ (QB.best a G) ≤ costB n c₂ c₄ c₆ (QB.best a G') := by
  simp only [costB]
  apply Nat.ceil_mono
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold stairE
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.sqrt_le_sqrt
  have : (G : ℝ) ≤ G' := by exact_mod_cast hG
  have : (0 : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by positivity
  nlinarith

theorem Bs_mono (sc : List ℕ) (hc₂ : 0 ≤ c₂) (hc₄ : 0 ≤ c₄) {j j' : ℕ} (hj : j ≤ j') :
    Bs n c₂ c₄ c₆ sc (2 ^ j) ≤ Bs n c₂ c₄ c₆ sc (2 ^ j') := by
  unfold Bs
  apply List.sum_le_sum
  intro a _
  exact costB_best_mono n c₂ c₄ c₆ hc₂ hc₄ a (Nat.pow_le_pow_right (by norm_num) hj)

theorem Bs_le_Cd (sc : List ℕ) (hc₂ : 0 ≤ c₂) (hc₄ : 0 ≤ c₄) :
    ∀ (d j' j : ℕ), j ≤ j' + d → Bs n c₂ c₄ c₆ sc (2 ^ j) ≤ Cd n c₂ c₄ c₆ sc j' d
  | 0, j', j, hj => by
    simp only [Cd]
    exact le_add_left (Bs_mono n c₂ c₄ c₆ sc hc₂ hc₄ (by omega))
  | d + 1, j', j, hj => by
    simp only [Cd]
    exact le_add_left (Bs_le_Cd sc hc₂ hc₄ d (j' + 1) j (by omega))

/-- Output of the final stage: a valid interval of largest area among all candidates of all scales. -/
def Post (sc : List ℕ) (out : ℤ × ℤ × ℝ) : Prop :=
  Inv h n out ∧ (-1 : ℝ) ≤ out.2.2 ∧ ∀ a ∈ sc, ∀ l r', Cand n ((2 : ℤ) ^ a) l r' → area h l r' ≤ out.2.2

theorem search_safe (sc : List ℕ) (hc₂ : 0 ≤ c₂) (hc₄ : 0 ≤ c₄) : ∀ (f j d : ℕ), d ≤ f →
    distinctH h n ≤ 2 ^ (j + d) →
    SafeCost (goodB h n) (Post h n sc) (costB n c₂ c₄ c₆) (search sc f j) ((f + 1) * sc.length)
      (Cd n c₂ c₄ c₆ sc j d)
  | 0, j, d, hd, hH => by
    have hd0 : d = 0 := by omega
    subst hd0
    simp only [search, Cd, zero_add, one_mul]
    have := bestAll_safe h n c₂ c₄ c₆ (2 ^ j) sc (0, 0, -1) (Or.inl rfl)
      fun a _ => not_Ov_of_le (by simpa using hH)
    exact (this.weaken fun out ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩).mono le_rfl (Nat.le_add_left _ _)
  | f + 1, j, d, hd, hH => by
    simp only [search]
    have hflag := anyFlag_safe h n c₂ c₄ c₆ (2 ^ j) sc
    have hlen : (f + 1 + 1) * sc.length = sc.length + (f + 1) * sc.length := by ring
    rcases d with _ | d
    · rw [hlen]
      refine (hflag.bind (f := fun b => if b then search sc f (j + 1) else
        bestAll (2 ^ j) (0, 0, -1) sc) (P' := Post h n sc) (m' := (f + 1) * sc.length)
        (B' := Bs n c₂ c₄ c₆ sc (2 ^ j)) fun b hb => ?_)
      have hno : ∀ a ∈ sc, ¬ Ov h n ((2 : ℤ) ^ a) (2 ^ j) := fun a _ => not_Ov_of_le (by simpa using hH)
      have hbf : b = false := by
        by_contra hbt
        have := hb.1 (by simpa using hbt)
        obtain ⟨a, ha, hov⟩ := this
        exact hno a ha hov
      subst hbf
      simp only [Bool.false_eq_true, ite_false]
      exact (bestAll_safe h n c₂ c₄ c₆ (2 ^ j) sc (0, 0, -1) (Or.inl rfl) hno).weaken
        (fun out ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩) |>.mono (Nat.le_mul_of_pos_left _ (by omega)) le_rfl
    · rw [hlen]
      refine (hflag.bind (f := fun b => if b then search sc f (j + 1) else
        bestAll (2 ^ j) (0, 0, -1) sc) (P' := Post h n sc) (m' := (f + 1) * sc.length)
        (B' := Cd n c₂ c₄ c₆ sc (j + 1) d) fun b hb => ?_)
      by_cases hbt : b = true
      · subst hbt
        simp only [ite_true]
        exact search_safe sc hc₂ hc₄ f (j + 1) d (by omega) (by
          have : j + 1 + d = j + (d + 1) := by omega
          rw [this]; exact hH)
      · have hbf : b = false := by simpa using hbt
        subst hbf
        simp only [Bool.false_eq_true, ite_false]
        have hno : ∀ a ∈ sc, ¬ Ov h n ((2 : ℤ) ^ a) (2 ^ j) := fun a ha hov => by
          have : (false = true) := hb.2 ⟨a, ha, hov⟩
          simp at this
        exact ((bestAll_safe h n c₂ c₄ c₆ (2 ^ j) sc (0, 0, -1) (Or.inl rfl) hno).weaken
          (fun out ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩)).mono (Nat.le_mul_of_pos_left _ (by omega))
          (Bs_le_Cd n c₂ c₄ c₆ sc hc₂ hc₄ d (j + 1) j (by omega))

end Safe

theorem distinctH_le (h : ℤ → ℝ) (n : ℕ) : distinctH h n ≤ n := by
  unfold distinctH
  exact (Finset.card_image_le).trans (by simp)

theorem distinctH_pos (h : ℤ → ℝ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ distinctH h n := by
  unfold distinctH
  exact Finset.card_pos.2 ⟨h 0, Finset.mem_image.2 ⟨0, by simp; omega, rfl⟩⟩

/-- Theorem 1 in the safe form: along every path of good answers the output is an optimal interval, with at most
`(⌈log₂ n⌉ + 1)(⌊log₂ n⌋ + 1)` queries and cost at most `Cd` for `d = ⌈log₂ H⌉`. -/
theorem thm1_safe {c₂ c₄ c₆ : ℝ} (hc₂ : 0 ≤ c₂) (hc₄ : 0 ≤ c₄) (h : ℤ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hnn : ∀ i : ℤ, 0 ≤ i → i < n → 0 ≤ h i) :
    SafeCost (goodB h n)
      (fun out => Valid n out.1 out.2.1 ∧ out.2.2 = area h out.1 out.2.1 ∧ out.2.2 = OPT h n)
      (costB n c₂ c₄ c₆) (thm1Prog n) ((Nat.clog 2 n + 1) * (Nat.log 2 n + 1))
      (Cd n c₂ c₄ c₆ (List.range (Nat.log 2 n + 1)) 0 (Nat.clog 2 (distinctH h n))) := by
  have hs := search_safe h n c₂ c₄ c₆ (List.range (Nat.log 2 n + 1)) hc₂ hc₄ (Nat.clog 2 n) 0
    (Nat.clog 2 (distinctH h n)) (Nat.clog_mono_right 2 (distinctH_le h n))
    (by simpa using Nat.le_pow_clog (by norm_num : 1 < 2) (distinctH h n))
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
