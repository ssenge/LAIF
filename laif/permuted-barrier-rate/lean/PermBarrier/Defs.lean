import Mathlib

/-!
# Two-layer ReLU students of an orthonormal teacher: loss, global minima and the barrier after permutation
-/

open MeasureTheory

namespace PermBarrier

/-- The uniform distribution on the unit sphere of `ℝ^d`. -/
noncomputable def sphereLaw (d : ℕ) : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ)⁻¹ •
    (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere

/-- The rectified linear unit. -/
noncomputable def relu (t : ℝ) : ℝ := max t 0

/-- The student network with first-layer weights `W` and output weights `1`. -/
noncomputable def net {d m : ℕ} (W : Fin m → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, relu (inner ℝ (W i) x)

/-- The teacher weights: the first `M` standard basis vectors. -/
noncomputable def teacher {d M : ℕ} (h : M ≤ d) (j : Fin M) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single (Fin.castLE h j) 1

/-- Half the mean squared error against the teacher. -/
noncomputable def loss {d M m : ℕ} (h : M ≤ d) (W : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2) * ∫ x, (net W x - net (teacher h) x) ^ 2 ∂(sphereLaw d)

/-- A student whose neurons lie on the teacher axes: neuron `i` has a type and a mass, and the masses of each type sum
to `1`. Zero neurons are the neurons of mass `0`. -/
structure Student (m M : ℕ) where
  ty : Fin m → Fin M
  r : Fin m → ℝ
  nonneg : ∀ i, 0 ≤ r i
  sum_one : ∀ j, ∑ i, (if ty i = j then r i else 0) = 1

/-- The weights of the student. -/
noncomputable def Student.weights {d m M : ℕ} (h : M ≤ d) (A : Student m M) (i : Fin m) : EuclideanSpace ℝ (Fin d) :=
  A.r i • teacher h (A.ty i)

/-- The barrier on the segment between `A` and `B` after the hidden units of `B` are permuted by `σ`. -/
noncomputable def barrier {d m M : ℕ} (h : M ≤ d) (A B : Student m M) (σ : Equiv.Perm (Fin m)) : ℝ :=
  ⨆ t : Set.Icc (0 : ℝ) 1, loss h fun i => (t : ℝ) • A.weights h i + (1 - (t : ℝ)) • B.weights h (σ i)

/-- The cost of the assignment `σ`: the smaller mass of every matched pair of different types. -/
noncomputable def cost {m M : ℕ} (A B : Student m M) (σ : Equiv.Perm (Fin m)) : ℝ :=
  ∑ i, if A.ty i = B.ty (σ i) then 0 else min (A.r i) (B.r (σ i))

end PermBarrier
