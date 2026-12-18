import U12Q5_Main
import U12Q5_Matrix

/-!
# Non-vacuity of the orthogonality estimate

The approximate Stein identity holds for the predicate "the event is null", so the hypothesis `Lemma55` is
satisfiable.  With it, all hypotheses of `orthogonality_arith` hold together for `n = 2`, `m = 1`, `δ = 1`,
`ε' = (1/2)^20` (with the empty set of widths and the null event of answers), and the bound is the number
`10^{-4}/4`.  The failing cases (`ε' = 1/2` for the integral and for the final bound, and the exponent `19`)
are in `U12Q5_Integral` and `U12Q5_Numbers`.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace U12Q5

/-- The approximate Stein identity is satisfiable: it holds for the predicate "the event is null". -/
theorem lemma55_nonvac {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] :
    Lemma55 (V := V) μ (fun _ A _ _ => μ A = 0) := by
  intro g A W eb _ _ _ hmix _ _ p _ _ p' _ c
  have : μ.restrict A = 0 := Measure.restrict_eq_zero.2 hmix
  simp [this]

/-- A concrete instance of `orthogonality_arith`. -/
theorem orthogonality_nonvac :
    |(1 / 2 : ℝ) * ((∫ l in Ioc (0:ℝ) 0, 2 * Real.pi *
          (∫ ω in (∅ : Set Unit), (fun (_ : ℝ) (_ : Unit) => (0:ℝ)) l ω ∂(Measure.dirac ())
            - (Measure.dirac ()).real (∅ : Set Unit) *
              ∫ ω, (fun (_ : ℝ) (_ : Unit) => (0:ℝ)) l ω ∂(Measure.dirac ())))
        + (1.6 / (2:ℕ)) * ∑ z : Unit, ∫ ω in (∅ : Set Unit),
            (2 * Real.pi * (fun (_ : Unit) (_ : Unit) => (0:ℝ)) z ω * (fun (_ : Unit) (_ : Unit) => (0:ℝ)) z ω
              - (fun (_ : Unit) => (0:ℝ)) z) / (fun (_ : Unit) => (1:ℝ)) z ∂(Measure.dirac ()))|
      ≤ 10 ^ (-4 : ℝ) * 1 / ((2:ℕ) : ℝ) ^ 2 := by
  have h := orthogonality_arith (μ := Measure.dirac ()) (V := EuclideanSpace ℝ (Fin 1))
    (Mix := fun _ A _ _ => (Measure.dirac ()) A = 0) (lemma55_nonvac (Measure.dirac ()))
    (ι := Fin 1) (Z := Unit) (n := 2) (m := 1) (hn := le_refl _) (hm := le_refl _) (δ := 1)
    (ε := (1 / 2) ^ 20) (hδ0 := one_pos) (hδ1 := le_refl _) (hε0 := by positivity)
    (hε := by norm_num) (W := ⊤) (hcard := by simp)
    (p := fun _ => EuclideanSpace.single 0 1) (p' := fun _ => EuclideanSpace.single 0 1)
    (hp := fun _ => trivial) (hp1 := fun _ => by simp) (hp'1 := fun _ => by simp) (c0 := 1)
    (hsum := by simp)
    (Υ := 0) (g := fun _ _ => 0) (A := fun _ => ∅) (Q := fun _ _ => 0)
    (hQ := by intro l ω; simp)
    (hg := fun _ => measurable_const) (hA := fun _ => MeasurableSet.empty)
    (hg2 := fun _ => by simp)
    (hmixA := by intro l hl; simp at hl)
    (hmixU := by intro l hl; simp at hl)
    (hmom := by intro l hl; simp at hl)
    (hmom2 := by intro l hl; simp at hl)
    (g0 := fun _ => 0) (Az := fun _ => ∅) (f := fun _ => 0) (f' := fun _ => 0)
    (nz := fun _ => 1) (S := 0) (wXz := fun _ _ => 0) (vXz := fun _ _ => 0) (wSv := fun _ => 0)
    (hwX := by intro z ω; simp) (hvX := by intro z ω; simp) (hwS := by intro z; simp)
    (hg0 := measurable_const) (hAz := fun _ => MeasurableSet.empty)
    (hdisj := by intro a b hab; exact absurd (Subsingleton.elim a b) hab)
    (hg02 := by simp) (hmix0 := fun _ => by simp) (hnz := fun _ => one_pos)
    (hfW := fun _ => trivial) (hf := fun _ => by simp) (hf' := fun _ => by simp)
    (hS0 := le_rfl) (hSn := by norm_num) (hD := by simp; positivity)
  simpa using h

end U12Q5
