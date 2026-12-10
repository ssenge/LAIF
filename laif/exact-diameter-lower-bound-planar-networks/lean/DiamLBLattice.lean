import Mathlib

/-!
# Distance to a corner in the triangular lattice

The triangle `Δ(s)` has the vertices `y : Fin 3 → ℕ` with `∑ y = s`. Two vertices are adjacent
when one arises from the other by moving one unit from a coordinate `a` to a coordinate `b ≠ a`;
in the coordinates `(i, j) = (y 0, y 1)` these are the steps `±(1, 0)`, `±(0, 1)` and `±(1, -1)`.
The corner `c_k` has `y k = s`.

* `tri_dist_corner` (Lemma 1): `dist(p, c_k) = s - p k`.
* `tri_dist_corner_nonvacuous`: in `Δ(3)` the corners are at distance 3, and `(1, 1, 1)` is at
  distance 2 from each corner.
-/

namespace DiamLBLattice

open Finset

/-- The vertices of `Δ(s)`. -/
abbrev Tri (s : ℕ) := {y : Fin 3 → ℕ // ∑ k, y k = s}

/-- One unit moves from coordinate `a` of `p` to coordinate `b` of `q`. -/
def Step {s : ℕ} (p q : Tri s) : Prop :=
  ∃ a b, a ≠ b ∧ p.1 a = q.1 a + 1 ∧ q.1 b = p.1 b + 1 ∧ ∀ c, c ≠ a → c ≠ b → p.1 c = q.1 c

/-- The triangular lattice on `Δ(s)`. -/
def triGraph (s : ℕ) : SimpleGraph (Tri s) where
  Adj p q := Step p q
  symm := ⟨fun p q ⟨a, b, hab, ha, hb, hc⟩ =>
    ⟨b, a, hab.symm, hb, ha, fun c h1 h2 => (hc c h2 h1).symm⟩⟩
  loopless := ⟨fun p ⟨a, b, _, ha, _, _⟩ => by omega⟩

/-- The corner `c_k`. -/
def corner (s : ℕ) (k : Fin 3) : Tri s :=
  ⟨Pi.single k s, by simp⟩

/-- A step changes coordinate `k` by at most one. -/
theorem step_coord_le {s : ℕ} {p q : Tri s} (h : (triGraph s).Adj p q) (k : Fin 3) :
    q.1 k ≤ p.1 k + 1 := by
  obtain ⟨a, b, hab, ha, hb, hc⟩ := h
  by_cases hka : k = a
  · subst hka; omega
  by_cases hkb : k = b
  · subst hkb; omega
  · have := hc k hka hkb; omega

/-- Along a walk, coordinate `k` grows by at most the length. -/
theorem walk_coord_le {s : ℕ} {p q : Tri s} (w : (triGraph s).Walk p q) (k : Fin 3) :
    q.1 k ≤ p.1 k + w.length := by
  induction w with
  | nil => simp
  | cons h w ih =>
    have := step_coord_le h k
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- A vertex with `p k = s` is the corner `c_k`. -/
theorem eq_corner {s : ℕ} (p : Tri s) (k : Fin 3) (hk : p.1 k = s) : p = corner s k := by
  apply Subtype.ext
  funext c
  have hsum := p.2
  simp only [Fin.sum_univ_three] at hsum
  simp only [corner]
  by_cases hck : c = k
  · subst hck; simp [hk]
  · rw [Pi.single_eq_of_ne hck]
    fin_cases k <;> fin_cases c <;> simp_all <;> omega

/-- Below the corner, one step raises coordinate `k`. -/
theorem exists_step_up {s : ℕ} (p : Tri s) (k : Fin 3) (hk : p.1 k < s) :
    ∃ q : Tri s, (triGraph s).Adj p q ∧ q.1 k = p.1 k + 1 := by
  have hsum := p.2
  simp only [Fin.sum_univ_three] at hsum
  obtain ⟨a, hak, hpos⟩ : ∃ a, a ≠ k ∧ 0 < p.1 a := by
    fin_cases k
    · by_cases h1 : 0 < p.1 1
      · exact ⟨1, by decide, h1⟩
      · exact ⟨2, by decide, by simp at hk; omega⟩
    · by_cases h0 : 0 < p.1 0
      · exact ⟨0, by decide, h0⟩
      · exact ⟨2, by decide, by simp at hk; omega⟩
    · by_cases h0 : 0 < p.1 0
      · exact ⟨0, by decide, h0⟩
      · exact ⟨1, by decide, by simp at hk; omega⟩
  let f : Fin 3 → ℕ := fun c => if c = a then p.1 c - 1 else if c = k then p.1 c + 1 else p.1 c
  have hf : ∑ c, f c = s := by
    simp only [f, Fin.sum_univ_three]
    fin_cases a <;> fin_cases k <;> simp_all <;> omega
  refine ⟨⟨f, hf⟩, ⟨a, k, hak, ?_, ?_, ?_⟩, ?_⟩
  · simp [f]; omega
  · simp [f, hak.symm]
  · intro c h1 h2; simp [f, h1, h2]
  · simp [f, hak.symm]

/-- There is a walk of length `s - p k` from `p` to the corner `c_k`. -/
theorem exists_walk_corner {s : ℕ} (k : Fin 3) :
    ∀ n (p : Tri s), s - p.1 k = n → ∃ w : (triGraph s).Walk p (corner s k), w.length = n := by
  intro n
  induction n with
  | zero =>
    intro p hp
    have hle : p.1 k ≤ s := by
      have := p.2; simp only [Fin.sum_univ_three] at this
      fin_cases k <;> simp <;> omega
    rw [eq_corner p k (by omega)]
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ n ih =>
    intro p hp
    obtain ⟨q, hpq, hq⟩ := exists_step_up p k (by omega)
    obtain ⟨w, hw⟩ := ih q (by omega)
    exact ⟨SimpleGraph.Walk.cons hpq w, by simp [hw]⟩

/-- Lemma 1: the distance from `p` to the corner `c_k` is `s - p k`. -/
theorem tri_dist_corner {s : ℕ} (p : Tri s) (k : Fin 3) :
    (triGraph s).dist p (corner s k) = s - p.1 k := by
  obtain ⟨w, hw⟩ := exists_walk_corner k (s - p.1 k) p rfl
  apply le_antisymm
  · exact hw ▸ SimpleGraph.dist_le w
  · obtain ⟨w', hw'⟩ := (SimpleGraph.Walk.reachable w).exists_walk_length_eq_dist
    have h1 := walk_coord_le w' k
    have hc : (corner s k).1 k = s := by simp [corner]
    omega

/-- Non-vacuity: in `Δ(3)` two corners are at distance 3 and the centre `(1, 1, 1)` is at
distance 2 from the corner `c_0`. -/
theorem tri_dist_corner_nonvacuous :
    (triGraph 3).dist (corner 3 1) (corner 3 0) = 3 ∧
    (triGraph 3).dist ⟨fun _ => 1, by simp⟩ (corner 3 0) = 2 := by
  constructor
  · rw [tri_dist_corner]; simp [corner]
  · rw [tri_dist_corner]; rfl

end DiamLBLattice
