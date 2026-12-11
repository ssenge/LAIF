import Mathlib

/-!
# Shifted clustering: one cluster takes a whole cycle

Centres `v` in a finite set `s` have radii `R v` and distances `d v x` to the vertices `x` of a cycle
`C`. Along a cycle of weight `l`, the distances from `v` lie between `b v` and `b v + l`. A vertex
`x` is covered when some centre has `R v - d v x ≥ 0`, and joins the centre maximizing that value.

* `winner_unique`: if the top centre beats every other one by more than `l` in `R v - b v` and has
  `R w - b w ≥ l`, every vertex of the cycle is covered and joins that centre.
* `none_covered`: if `R v < b v` for every centre, no vertex of the cycle is covered.
* `cond_ge_sub`: conditioning on an event `E` lowers the probability of `A` by at most the
  probability of the complement of `E`. This compares radii drawn conditioned on a cap with
  radii drawn without it.
-/

namespace DirMWCShift

open MeasureTheory ProbabilityTheory

variable {V ι : Type*}

theorem winner_unique (s : Finset ι) (R b : ι → ℝ) (d : ι → V → ℝ) (C : Set V) (l : ℝ)
    (hb : ∀ v ∈ s, ∀ x ∈ C, b v ≤ d v x) (hl : ∀ v ∈ s, ∀ x ∈ C, d v x ≤ b v + l)
    {w : ι} (hw : w ∈ s) (h0 : l ≤ R w - b w)
    (hgap : ∀ u ∈ s, u ≠ w → R u - b u + l < R w - b w) :
    ∀ x ∈ C, 0 ≤ R w - d w x ∧ ∀ u ∈ s, u ≠ w → R u - d u x < R w - d w x := by
  intro x hx
  have h1 := hl w hw x hx
  refine ⟨by linarith, fun u hu huw => ?_⟩
  have h2 := hb u hu x hx
  have h3 := hgap u hu huw
  linarith

theorem none_covered (s : Finset ι) (R b : ι → ℝ) (d : ι → V → ℝ) (C : Set V)
    (hb : ∀ v ∈ s, ∀ x ∈ C, b v ≤ d v x) (hR : ∀ v ∈ s, R v < b v) :
    ∀ x ∈ C, ∀ v ∈ s, R v - d v x < 0 := by
  intro x hx v hv
  have h1 := hb v hv x hx
  have h2 := hR v hv
  linarith

theorem cond_ge_sub {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A E : Set Ω} (hE : MeasurableSet E) :
    μ A - μ Eᶜ ≤ μ[A|E] := by
  rw [cond_apply hE]
  have h1 : μ A ≤ μ (E ∩ A) + μ Eᶜ := by
    calc μ A ≤ μ (A ∩ E) + μ (A \ E) := measure_le_inter_add_sdiff μ A E
      _ ≤ μ (E ∩ A) + μ Eᶜ := by
          rw [Set.inter_comm]
          gcongr
          exact fun x hx => hx.2
  have h2 : μ (E ∩ A) ≤ (μ E)⁻¹ * μ (E ∩ A) :=
    le_mul_of_one_le_left (by simp) (ENNReal.one_le_inv.2 prob_le_one)
  exact (tsub_le_iff_right.2 h1).trans h2

/-- Content: with two centres at `b = 0, 1`, radii `5, 1` and `l = 2`, the first centre wins every
vertex of a cycle whose distances lie in the allowed ranges; and the bound of `cond_ge_sub` is
not trivial: for the point mass at `true` and `A = E = {true}` it equals `1`. -/
theorem shift_nonvacuous :
    (∀ x ∈ (Set.univ : Set (Fin 2)), 0 ≤ (5 : ℝ) - (fun (v : Fin 2) (x : Fin 2) => (v : ℝ) + x) 0 x ∧
      ∀ u ∈ ({0, 1} : Finset (Fin 2)), u ≠ 0 →
        (![5, 1] : Fin 2 → ℝ) u - (fun (v : Fin 2) (x : Fin 2) => (v : ℝ) + x) u x <
          5 - (fun (v : Fin 2) (x : Fin 2) => (v : ℝ) + x) 0 x) ∧
    (Measure.dirac true) {true} - (Measure.dirac true) ({true} : Set Bool)ᶜ = 1 := by
  refine ⟨?_, ?_⟩
  · have := winner_unique ({0, 1} : Finset (Fin 2)) ![5, 1] (fun v => (v : ℝ))
      (fun (v : Fin 2) (x : Fin 2) => (v : ℝ) + x) Set.univ 2
      (fun v _ x _ => by simp)
      (fun v _ x _ => by fin_cases x <;> simp)
      (w := 0) (by simp) (by simp; norm_num)
      (fun u hu huw => by
        fin_cases u
        · exact absurd rfl huw
        · simp; norm_num)
    simp
  · simp
