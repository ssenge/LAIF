import Mathlib

/-!
# Splitting step for classical chain states

Outcomes `y : Ω` with weights `μ y ≥ 0` carry letters `val y k` on the edges `k : K`; `x` is a base
outcome. A split `p` distributes the weight of every outcome over the edges. For a split and sets
`L k` of at most `r - 1` letters, `∑ k, ∑ y, p y k * cInd val x y k (L k)` is the weight given to
edges `k` at letters other than `x k` and outside `L k`.

* `split_exists`: there is a split, supported on edges where the outcome differs from `x`, and sets
  `S k ∋ x k` of at most `r` letters such that for every choice of sets `L k` of at most `r - 1`
  letters, the weight of outcomes that leave `S` is at most `r` times the split weight above.
  The proof takes a saddle point of the bilinear payoff (minimax theorem) and rounds the mixed
  strategy of the minimizing side at threshold `1 - 1/r`.
* `split_content`: on a two-outcome instance every admissible `S` is left with weight `1/2`, so the
  conclusion forces a positive split weight.
-/

namespace TTNSTest

open Finset

noncomputable section

open Classical

variable {Ω K A : Type*} [Fintype Ω] [Fintype K] [Fintype A]

/-- Sets of at most `r - 1` letters. -/
abbrev LSet (A : Type*) (r : ℕ) := {L : Finset A // L.card ≤ r - 1}

/-- Indicator that outcome `y` shows at edge `k` a letter other than `x k` and outside `L`. -/
def cInd (val : Ω → K → A) (x : K → A) (y : Ω) (k : K) (L : Finset A) : ℝ :=
  if val y k ≠ x k ∧ val y k ∉ L then 1 else 0

/-- Bilinear payoff between mixed choices `lam` of letter sets and splits `p`. -/
def payoff (val : Ω → K → A) (x : K → A) (r : ℕ) (lam : K → LSet A r → ℝ)
    (p : Ω → K → ℝ) : ℝ :=
  ∑ k, ∑ L : LSet A r, ∑ y, lam k L * (p y k * cInd val x y k L.1)

/-- Weight of the outcomes that leave the sets `S k` at some edge. -/
def leave (val : Ω → K → A) (μ : Ω → ℝ) (S : K → Finset A) : ℝ :=
  ∑ y, if ∃ k, val y k ∉ S k then μ y else 0

/-- Mixed choices: one probability vector on letter sets per edge. -/
def lamSet (K A : Type*) [Fintype K] [Fintype A] (r : ℕ) : Set (K → LSet A r → ℝ) :=
  {lam | ∀ k, (∀ L, 0 ≤ lam k L) ∧ ∑ L, lam k L = 1}

/-- Splits of the weights `μ` over the edges. -/
def splitSet (μ : Ω → ℝ) : Set (Ω → K → ℝ) :=
  {p | (∀ y k, 0 ≤ p y k) ∧ ∀ y, ∑ k, p y k ≤ μ y}

lemma cInd_nonneg (val : Ω → K → A) (x : K → A) (y : Ω) (k : K) (L : Finset A) :
    0 ≤ cInd val x y k L := by
  unfold cInd; split_ifs <;> norm_num

lemma lamSet_convex (r : ℕ) : Convex ℝ (lamSet K A r) := by
  intro a ha b hb s t hs ht hst k
  refine ⟨fun L => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [(ha k).1 L, (hb k).1 L]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, (ha k).2, (hb k).2]
    linarith

lemma splitSet_convex (μ : Ω → ℝ) : Convex ℝ (splitSet (K := K) μ) := by
  intro a ha b hb s t hs ht hst
  refine ⟨fun y k => ?_, fun y => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [ha.1 y k, hb.1 y k]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (ha.2 y) hs
    have h2 := mul_le_mul_of_nonneg_left (hb.2 y) ht
    have h3 : s * μ y + t * μ y = μ y := by rw [← add_mul, hst, one_mul]
    linarith

lemma lamSet_closed (r : ℕ) : IsClosed (lamSet K A r) := by
  have : lamSet K A r =
      (⋂ k, ⋂ L, {lam : K → LSet A r → ℝ | 0 ≤ lam k L}) ∩
        ⋂ k, {lam : K → LSet A r → ℝ | ∑ L, lam k L = 1} := by
    ext lam; simp [lamSet, forall_and]
  rw [this]
  refine IsClosed.inter (isClosed_iInter fun k => isClosed_iInter fun L =>
    isClosed_le continuous_const (by fun_prop)) (isClosed_iInter fun k => ?_)
  exact isClosed_eq (by fun_prop) continuous_const

lemma splitSet_closed (μ : Ω → ℝ) : IsClosed (splitSet (K := K) μ) := by
  have : splitSet (K := K) μ =
      (⋂ y, ⋂ k, {p : Ω → K → ℝ | 0 ≤ p y k}) ∩ ⋂ y, {p : Ω → K → ℝ | ∑ k, p y k ≤ μ y} := by
    ext p; simp [splitSet]
  rw [this]
  refine IsClosed.inter (isClosed_iInter fun y => isClosed_iInter fun k =>
    isClosed_le continuous_const (by fun_prop)) (isClosed_iInter fun y => ?_)
  exact isClosed_le (by fun_prop) continuous_const

lemma lamSet_compact (r : ℕ) : IsCompact (lamSet K A r) := by
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (lamSet_closed r) fun lam h k _ L _ => ⟨(h k).1 L, ?_⟩
  rw [← (h k).2]
  exact Finset.single_le_sum (fun L' _ => (h k).1 L') (Finset.mem_univ L)

lemma splitSet_compact (μ : Ω → ℝ) : IsCompact (splitSet (K := K) μ) := by
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun y => isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := μ y))
    (splitSet_closed μ) fun p h y _ k _ => ⟨h.1 y k, ?_⟩
  exact (Finset.single_le_sum (fun k' _ => h.1 y k') (Finset.mem_univ k)).trans (h.2 y)

lemma payoff_add_left (val : Ω → K → A) (x : K → A) (r : ℕ) (a b : K → LSet A r → ℝ)
    (s t : ℝ) (p : Ω → K → ℝ) :
    payoff val x r (s • a + t • b) p = s * payoff val x r a p + t * payoff val x r b p := by
  simp only [payoff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun L _ =>
    Finset.sum_congr rfl fun y _ => by ring

lemma payoff_add_right (val : Ω → K → A) (x : K → A) (r : ℕ) (lam : K → LSet A r → ℝ)
    (a b : Ω → K → ℝ) (s t : ℝ) :
    payoff val x r lam (s • a + t • b) = s * payoff val x r lam a + t * payoff val x r lam b := by
  simp only [payoff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun L _ =>
    Finset.sum_congr rfl fun y _ => by ring

/-- `lam`-probability that letter `a` lies in the set chosen at edge `k`. -/
def wt (r : ℕ) (lam : K → LSet A r → ℝ) (k : K) (a : A) : ℝ :=
  ∑ L : LSet A r, if a ∈ L.1 then lam k L else 0

/-- Rounded letter sets: letters other than `x k` with `lam`-probability above `1 - 1/r`. -/
def roundSet (x : K → A) (r : ℕ) (lam : K → LSet A r → ℝ) (k : K) : Finset A :=
  univ.filter fun a => a ≠ x k ∧ 1 - 1 / (r : ℝ) < wt r lam k a

lemma roundSet_card (x : K → A) (r : ℕ) (hr : 1 ≤ r) (lam : K → LSet A r → ℝ)
    (hlam : lam ∈ lamSet K A r) (k : K) : (roundSet x r lam k).card ≤ r - 1 := by
  simp only [lamSet, Set.mem_setOf_eq] at hlam
  have hw0 : ∀ a, 0 ≤ wt r lam k a := fun a =>
    Finset.sum_nonneg fun L _ => by split_ifs; exacts [(hlam k).1 L, le_rfl]
  have hcastL : ∀ L : LSet A r, (L.1.card : ℝ) ≤ (r : ℝ) - 1 := fun L => by
    have h2 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by push_cast [Nat.cast_sub hr]; ring
    rw [← h2]; exact_mod_cast L.2
  have htot : ∑ a, wt r lam k a ≤ (r : ℝ) - 1 := by
    have : ∑ a, wt r lam k a = ∑ L : LSet A r, lam k L * (L.1.card : ℝ) := by
      unfold wt
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [this]
    calc ∑ L : LSet A r, lam k L * (L.1.card : ℝ)
        ≤ ∑ L : LSet A r, lam k L * ((r : ℝ) - 1) :=
          Finset.sum_le_sum fun L _ => mul_le_mul_of_nonneg_left (hcastL L) ((hlam k).1 L)
      _ = (r : ℝ) - 1 := by rw [← Finset.sum_mul, (hlam k).2, one_mul]
  by_contra hc
  push_neg at hc
  have hcard : (r : ℝ) ≤ (roundSet x r lam k).card := by
    exact_mod_cast (by omega : r ≤ (roundSet x r lam k).card)
  have hne : (roundSet x r lam k).Nonempty := by
    rw [← Finset.card_pos]; omega
  have hlt := Finset.sum_lt_sum_of_nonempty hne
    (f := fun _ => 1 - 1 / (r : ℝ)) (g := wt r lam k) fun a ha => (Finset.mem_filter.1 ha).2.2
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  have hle : ∑ a ∈ roundSet x r lam k, wt r lam k a ≤ ∑ a, wt r lam k a :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ => hw0 a
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hfac : 0 ≤ 1 - 1 / (r : ℝ) := by
    rw [sub_nonneg, div_le_one hrpos]; exact_mod_cast hr
  have hid : (r : ℝ) * (1 - 1 / (r : ℝ)) = (r : ℝ) - 1 := by
    rw [mul_sub, mul_one, mul_one_div_cancel hrpos.ne']
  have := mul_le_mul_of_nonneg_right hcard hfac
  linarith

lemma charge_of_not_mem (x : K → A) (r : ℕ) (lam : K → LSet A r → ℝ)
    (hlam : lam ∈ lamSet K A r) (k : K) (a : A) (hax : a ≠ x k)
    (har : a ∉ roundSet x r lam k) :
    1 / (r : ℝ) ≤ ∑ L : LSet A r, if a ∉ L.1 then lam k L else 0 := by
  simp only [lamSet, Set.mem_setOf_eq] at hlam
  have hsplit : ∑ L : LSet A r, (if a ∉ L.1 then lam k L else 0) = 1 - wt r lam k a := by
    rw [← (hlam k).2, eq_sub_iff_add_eq, wt, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun L _ => ?_
    by_cases h : a ∈ L.1 <;> simp [h]
  have : ¬ (1 - 1 / (r : ℝ) < wt r lam k a) := fun h =>
    har (Finset.mem_filter.2 ⟨Finset.mem_univ _, hax, h⟩)
  push_neg at this
  rw [hsplit]; linarith

lemma single_mem_lamSet (r : ℕ) (Lk : K → LSet A r) :
    (fun k => Pi.single (Lk k) (1 : ℝ)) ∈ lamSet K A r := by
  simp only [lamSet, Set.mem_setOf_eq]
  intro k
  refine ⟨fun L => ?_, by simp⟩
  rw [Pi.single_apply]; split_ifs <;> norm_num

lemma payoff_single (val : Ω → K → A) (x : K → A) (r : ℕ) (Lk : K → LSet A r)
    (p : Ω → K → ℝ) :
    payoff val x r (fun k => Pi.single (Lk k) 1) p =
      ∑ k, ∑ y, p y k * cInd val x y k (Lk k).1 := by
  unfold payoff
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single (Lk k)]
  · simp
  · intro L _ hL; simp [Pi.single_apply, hL]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Splitting lemma.** -/
theorem split_exists (val : Ω → K → A) (x : K → A) (μ : Ω → ℝ) (hμ : ∀ y, 0 ≤ μ y)
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ p : Ω → K → ℝ, (∀ y k, 0 ≤ p y k) ∧ (∀ y, ∑ k, p y k ≤ μ y) ∧
      (∀ y k, val y k = x k → p y k = 0) ∧
      ∃ S : K → Finset A, (∀ k, x k ∈ S k ∧ (S k).card ≤ r) ∧
        ∀ L : K → Finset A, (∀ k, (L k).card ≤ r - 1) →
          leave val μ S ≤ r * ∑ k, ∑ y, p y k * cInd val x y k (L k) := by
  have hL0 : (∅ : Finset A).card ≤ r - 1 := by simp
  have neX : (lamSet K A r).Nonempty := ⟨_, single_mem_lamSet r fun _ => ⟨∅, hL0⟩⟩
  have neY : (splitSet (K := K) μ).Nonempty := ⟨0, by
    simp only [splitSet, Set.mem_setOf_eq]
    exact ⟨fun _ _ => le_rfl, fun y => by simpa using hμ y⟩⟩
  obtain ⟨lam, hlam, p, hp, hsad⟩ := Sion.exists_isSaddlePointOn
    (f := payoff val x r) neX (lamSet_convex r) (lamSet_compact r)
    (fun q _ => (by unfold payoff; fun_prop : Continuous fun l => payoff val x r l q)
      |>.continuousOn.lowerSemicontinuousOn)
    (fun q _ => ConvexOn.quasiconvexOn ⟨lamSet_convex r, fun a _ b _ s t _ _ _ =>
      le_of_eq (by simp only [payoff_add_left, smul_eq_mul])⟩)
    (splitSet_convex μ) neY (splitSet_compact μ)
    (fun l _ => (by unfold payoff; fun_prop : Continuous fun q => payoff val x r l q)
      |>.continuousOn.upperSemicontinuousOn)
    (fun l _ => ConcaveOn.quasiconcaveOn ⟨splitSet_convex μ, fun a _ b _ s t _ _ _ =>
      le_of_eq (by simp only [payoff_add_right, smul_eq_mul])⟩)
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  let S : K → Finset A := fun k => insert (x k) (roundSet x r lam k)
  have hg : ∀ y k, val y k ∉ S k → 1 / (r : ℝ) ≤ ∑ L : LSet A r, lam k L * cInd val x y k L.1 := by
    intro y k h
    have hx : val y k ≠ x k := fun e => h (by simp [S, e])
    have hr' : val y k ∉ roundSet x r lam k := fun e => h (Finset.mem_insert_of_mem e)
    refine (charge_of_not_mem x r lam hlam k (val y k) hx hr').trans
      (le_of_eq (Finset.sum_congr rfl fun L _ => ?_))
    by_cases hL : val y k ∈ L.1 <;> simp [cInd, hL, hx]
  -- the deviation of the maximizing side
  let q : Ω → K → ℝ := fun y k =>
    if h : ∃ k', val y k' ∉ S k' then (if k = Classical.choose h then μ y else 0) else 0
  have hqY : q ∈ splitSet (K := K) μ := by
    simp only [splitSet, Set.mem_setOf_eq]
    refine ⟨fun y k => ?_, fun y => ?_⟩
    · simp only [q]; split_ifs <;> simp [hμ y]
    · simp only [q]
      split_ifs with h
      · rw [Finset.sum_ite_eq']; simp
      · simpa using hμ y
  have hre : payoff val x r lam q =
      ∑ y, ∑ k, q y k * ∑ L : LSet A r, lam k L * cInd val x y k L.1 := by
    have hk : ∀ k, ∑ L : LSet A r, ∑ y, lam k L * (q y k * cInd val x y k L.1) =
        ∑ y, q y k * ∑ L : LSet A r, lam k L * cInd val x y k L.1 := by
      intro k
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun L _ => by ring
    simp only [payoff, hk]
    exact Finset.sum_comm
  have hlow : leave val μ S / r ≤ payoff val x r lam q := by
    rw [hre, leave, Finset.sum_div]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases h : ∃ k', val y k' ∉ S k'
    · rw [if_pos h, Finset.sum_eq_single (Classical.choose h)]
      · have hq0 : q y (Classical.choose h) = μ y := by simp [q, h]
        rw [hq0, div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (hg y _ (Classical.choose_spec h)) (hμ y)
      · intro k _ hk; simp [q, h, hk]
      · intro hk; exact absurd (Finset.mem_univ _) hk
    · rw [if_neg h, zero_div]
      exact (Finset.sum_eq_zero fun k _ => by simp [q, h]).symm.le
  -- remove weight from edges where the outcome agrees with the base
  let p₀ : Ω → K → ℝ := fun y k => if val y k = x k then 0 else p y k
  simp only [splitSet, Set.mem_setOf_eq] at hp
  have hp₀le : ∀ y k, p₀ y k ≤ p y k := fun y k => by
    simp only [p₀]; split_ifs; exacts [hp.1 y k, le_rfl]
  refine ⟨p₀, fun y k => ?_, fun y => ?_, fun y k h => by simp [p₀, h], S, fun k => ⟨?_, ?_⟩,
    fun L hL => ?_⟩
  · simp only [p₀]; split_ifs; exacts [le_rfl, hp.1 y k]
  · exact (Finset.sum_le_sum fun k _ => hp₀le y k).trans (hp.2 y)
  · exact Finset.mem_insert_self _ _
  · exact (Finset.card_insert_le _ _).trans (by have := roundSet_card x r hr lam hlam k; omega)
  · have hsame : ∑ k, ∑ y, p₀ y k * cInd val x y k (L k) =
        ∑ k, ∑ y, p y k * cInd val x y k (L k) :=
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ => by
        by_cases h : val y k = x k <;> simp [p₀, cInd, h]
    have h1 := hsad _ (single_mem_lamSet r fun k => ⟨L k, hL k⟩) q hqY
    rw [payoff_single] at h1
    rw [hsame]
    rw [div_le_iff₀ hrpos] at hlow
    nlinarith

/-- Content: on a two-outcome instance every admissible `S` is left with weight `1/2 > 0`, so the
conclusion of `split_exists` forces a positive split weight. -/
lemma split_content (S : Unit → Finset (Fin 2)) (hS : (0 : Fin 2) ∈ S () ∧ (S ()).card ≤ 1) :
    0 < leave (fun (y : Fin 2) (_ : Unit) => y) (fun _ => (1 / 2 : ℝ)) S := by
  have h1 : (1 : Fin 2) ∉ S () := fun h =>
    absurd (Finset.card_le_one.1 hS.2 0 hS.1 1 h) (by decide)
  simp only [leave, Fin.sum_univ_two]
  rw [if_pos (⟨(), h1⟩ : ∃ k : Unit, (1 : Fin 2) ∉ S k)]
  split_ifs <;> norm_num

end

end TTNSTest
