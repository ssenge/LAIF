import Mathlib

/-!
# Approximate portal values and nets of rounded patterns

Two lemmas behind the approximate eccentricities of weighted planar networks.

* `tauHat_bounds` (Lemma C): values computed from approximate first-hit distances, grouped by
  the portal above each corner, overestimate the walk values `τ` by at most `2ρ + δ(τ + ρ)`.
* `card_centres_le` (Lemma F): centres of rounded patterns that are pairwise more than `2k`
  apart in the maximum norm, with every computed pattern within `k` of the exact one, are at
  most as many as the exact patterns they carry.
* `floor_div_sub_le`: rounding at scale `ρ` turns an error `e` into at most `⌈e/ρ⌉ + 1` levels.

The walk is any symmetric function with the triangle inequality and nonnegative values, for
example the distance along a closed walk.
-/

namespace WDiamCore

open Finset

variable {O : Type*} [DecidableEq O]

/-- **Lemma C.** `S` is the set of corners reached from `v`, with walk values `f`. Every corner
`o` has a portal `p o` within walk distance `ρ`. A computed value `gh j` for a portal `j` lies
above `f o + walk o j` for some corner `o` with portal `j`, and below `1 + δ` times that sum for
every such corner. Then the value `τh` computed from `gh` lies between the exact value `τ` and
`τ + 2ρ + δ(τ + ρ)`. -/
theorem tauHat_bounds (S : Finset O) (hS : S.Nonempty) (walk : O → O → ℝ)
    (hsymm : ∀ a b, walk a b = walk b a)
    (htri : ∀ a b c, walk a c ≤ walk a b + walk b c)
    (f : O → ℝ) (hf : ∀ o ∈ S, 0 ≤ f o)
    (p : O → O) (ρ δ : ℝ) (hδ : 0 ≤ δ) (hp : ∀ o ∈ S, walk o (p o) ≤ ρ)
    (gh : O → ℝ)
    (hlow : ∀ j ∈ S.image p, ∃ o ∈ S, p o = j ∧ f o + walk o j ≤ gh j)
    (hup : ∀ o ∈ S, gh (p o) ≤ (1 + δ) * (f o + walk o (p o)))
    (i : O) :
    S.inf' hS (fun o => f o + walk o i) ≤ (S.image p).inf' (hS.image p) (fun j => gh j + walk j i)
    ∧ (S.image p).inf' (hS.image p) (fun j => gh j + walk j i)
        ≤ S.inf' hS (fun o => f o + walk o i) + 2 * ρ
          + δ * (S.inf' hS (fun o => f o + walk o i) + ρ) := by
  constructor
  · rw [Finset.le_inf'_iff]
    intro j hj
    obtain ⟨o, ho, rfl, hle⟩ := hlow j hj
    have h1 := Finset.inf'_le (fun o => f o + walk o i) ho
    have h2 := htri o (p o) i
    linarith
  · obtain ⟨o, ho, heq⟩ := Finset.exists_mem_eq_inf' hS (fun o => f o + walk o i)
    rw [heq]
    have hj : p o ∈ S.image p := Finset.mem_image_of_mem p ho
    have h1 := Finset.inf'_le (fun j => gh j + walk j i) hj
    have h2 := hup o ho
    have h3 := htri (p o) o i
    have h4 := hp o ho
    have h5 := hf o ho
    have h6 : walk (p o) o ≤ ρ := by rw [hsymm]; exact h4
    have hwi : 0 ≤ walk o i := by
      have h00 := htri o o o
      have hoi := htri o i o
      rw [hsymm i o] at hoi
      linarith
    have h7 : δ * (f o + walk o (p o)) ≤ δ * (f o + walk o i + ρ) := by
      apply mul_le_mul_of_nonneg_left _ hδ
      linarith
    nlinarith

/-- Non-vacuity of `tauHat_bounds`: its hypotheses hold on a two-corner instance in which the
computed value is strictly above the exact one. -/
theorem tauHat_bounds_nonvacuous :
    ∃ (S : Finset (Fin 2)) (hS : S.Nonempty) (walk : Fin 2 → Fin 2 → ℝ) (f : Fin 2 → ℝ)
      (p : Fin 2 → Fin 2) (gh : Fin 2 → ℝ),
      (∀ a b, walk a b = walk b a) ∧ (∀ a b c, walk a c ≤ walk a b + walk b c) ∧
      (∀ o ∈ S, 0 ≤ f o) ∧ (∀ o ∈ S, walk o (p o) ≤ 1) ∧
      (∀ j ∈ S.image p, ∃ o ∈ S, p o = j ∧ f o + walk o j ≤ gh j) ∧
      (∀ o ∈ S, gh (p o) ≤ (1 + 1) * (f o + walk o (p o))) ∧
      S.inf' hS (fun o => f o + walk o 1) < (S.image p).inf' (hS.image p) (fun j => gh j + walk j 1) := by
  refine ⟨{1}, ⟨1, by simp⟩, fun a b => if a = b then 0 else 1, fun _ => 1, fun _ => 0,
    fun _ => 3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b; by_cases h : a = b <;> simp [h, eq_comm]
  · intro a b c
    by_cases h1 : a = b <;> by_cases h2 : b = c <;> by_cases h3 : a = c <;> simp_all
  all_goals norm_num [Finset.image_singleton]

/-- **Lemma F.** Centres pairwise more than `2k` apart in the maximum norm, whose computed
patterns `rh` lie within `k` of their exact patterns `r`, carry distinct exact patterns. -/
theorem card_centres_le {V ι : Type*} [DecidableEq V] [DecidableEq (ι → ℤ)]
    (C : Finset V) (r rh : V → ι → ℤ) (k : ℤ)
    (hclose : ∀ v ∈ C, ∀ i, |rh v i - r v i| ≤ k)
    (hsep : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → ∃ i, 2 * k < |rh a i - rh b i|) :
    C.card ≤ (C.image r).card := by
  rw [Finset.card_image_of_injOn]
  intro a ha b hb hab
  by_contra hne
  obtain ⟨i, hi⟩ := hsep a ha b hb hne
  have h1 := hclose a ha i
  have h2 := hclose b hb i
  have h3 : r a i = r b i := congrFun hab i
  have : |rh a i - rh b i| ≤ |rh a i - r a i| + |rh b i - r b i| := by
    rw [h3]
    calc |rh a i - rh b i| = |(rh a i - r b i) + (r b i - rh b i)| := by ring_nf
      _ ≤ |rh a i - r b i| + |r b i - rh b i| := abs_add_le _ _
      _ = |rh a i - r b i| + |rh b i - r b i| := by rw [abs_sub_comm (r b i)]
  linarith

/-- The greedy rule gives the separation of `card_centres_le`: each new centre is a vertex not
covered by the earlier centres, so any two centres are more than `2k` apart. -/
theorem greedy_sep {V ι : Type*} (rh : V → ι → ℤ) (k : ℤ) (a b : V)
    (hnot : ¬ ∀ i, |rh b i - rh a i| ≤ 2 * k) : ∃ i, 2 * k < |rh a i - rh b i| := by
  push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  exact ⟨i, by rw [abs_sub_comm]; exact hi⟩

/-- Non-vacuity of `card_centres_le`: two centres with distinct exact patterns meet the
hypotheses, and the bound is attained. Two points with one exact pattern show that the
conclusion is not automatic. -/
theorem card_centres_le_nonvacuous :
    (∃ (C : Finset (Fin 2)) (r rh : Fin 2 → Fin 1 → ℤ),
      (∀ v ∈ C, ∀ i, |rh v i - r v i| ≤ 1) ∧
      (∀ a ∈ C, ∀ b ∈ C, a ≠ b → ∃ i, 2 * 1 < |rh a i - rh b i|) ∧
      C.card = 2 ∧ (C.image r).card = 2) ∧
    (∃ (C : Finset (Fin 2)) (r : Fin 2 → Fin 1 → ℤ), (C.image r).card < C.card) := by
  refine ⟨⟨Finset.univ, fun v _ => 10 * ((v : ℕ) : ℤ), fun v _ => 10 * ((v : ℕ) : ℤ), ?_, ?_, ?_, ?_⟩,
    ⟨Finset.univ, fun _ _ => 0, ?_⟩⟩
  · intro v _ i; simp
  · intro a _ b _ hab
    refine ⟨0, ?_⟩
    fin_cases a <;> fin_cases b <;> simp_all
  · simp
  · decide
  · decide

/-- Rounding at scale `ρ > 0` turns an error of at most `e` into at most `⌈e/ρ⌉ + 1` levels. -/
theorem floor_div_sub_le (x y e ρ : ℝ) (hρ : 0 < ρ) (h : |x - y| ≤ e) :
    |⌊x / ρ⌋ - ⌊y / ρ⌋| ≤ ⌈e / ρ⌉ + 1 := by
  have he : |x / ρ - y / ρ| ≤ e / ρ := by
    rw [← sub_div, abs_div, abs_of_pos hρ]
    exact div_le_div_of_nonneg_right h hρ.le
  have hc := Int.le_ceil (e / ρ)
  rw [abs_le] at he
  have a1 := Int.floor_le (x / ρ)
  have a2 := Int.lt_floor_add_one (x / ρ)
  have b1 := Int.floor_le (y / ρ)
  have b2 := Int.lt_floor_add_one (y / ρ)
  have hd1 : ((⌊x / ρ⌋ - ⌊y / ρ⌋ : ℤ) : ℝ) < ((⌈e / ρ⌉ + 1 : ℤ) : ℝ) := by push_cast; linarith
  have hd2 : ((-⌈e / ρ⌉ - 1 : ℤ) : ℝ) < ((⌊x / ρ⌋ - ⌊y / ρ⌋ : ℤ) : ℝ) := by push_cast; linarith
  have i1 := Int.cast_lt.mp hd1
  have i2 := Int.cast_lt.mp hd2
  rw [abs_le]; constructor <;> omega

end WDiamCore
