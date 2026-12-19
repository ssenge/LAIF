import U02CM_Main

/-!
Interface definitions for collision-bearing `U02CM.Path` instances.

This module depends only on the existing `U02CM` and `U02C2` modules and
requires no upstream interface predicate. It defines concrete functions
with collisions, the restricted probe domains used in strict progress
traces, and a probability measure on `Bool` with positive fault mass.
The traces are consistent for functions with collisions; no claim is
made about the run of an algorithm.
-/

noncomputable section
namespace U02C3

open Finset MeasureTheory

/-- A function on `Fin 512` with one colliding class `{0, 1}` of size `2`
and `K = 1` colliding pair. -/
def f1 (x : Fin 512) : Fin 512 :=
  if x = 1 then 0 else x

/-- A function on `Fin 1024` with one class `{0, 1, 2}` of size `3` and
two classes `{3, 4}`, `{5, 6}` of size `2`, giving `K = 5` colliding pairs
and total class mass `7`. -/
def f2 (x : Fin 1024) : Fin 1024 :=
  if x = 1 ∨ x = 2 then 0
  else if x = 4 then 3
  else if x = 6 then 5
  else x

/-- Domain of `f2` after removing the class of value `0`. -/
def D2_two : Finset (Fin 1024) :=
  Finset.univ \ ({0, 1, 2} : Finset (Fin 1024))

/-- Domain of `f2` after removing the classes of values `0` and `3`. -/
def D2_one : Finset (Fin 1024) :=
  Finset.univ \ ({0, 1, 2, 3, 4} : Finset (Fin 1024))

/-- The first `64` elements of `Fin 1024`. -/
def S64 : Finset (Fin 1024) :=
  Finset.univ.image (Fin.castLE (by decide : 64 ≤ 1024))

/-- A function on `Fin 1024` with one class `S64` of size `64` and two
classes `{64, 65}`, `{66, 67}` of size `2`, giving total class mass `68`. -/
def f2_reset (x : Fin 1024) : Fin 1024 :=
  if x.val < 64 then 0
  else if x = 65 then 64
  else if x = 67 then 66
  else x

/-- Domain of `f2_reset` after removing the class `S64` of value `0`. -/
def D2r_two : Finset (Fin 1024) :=
  Finset.univ \ S64

/-- Domain of `f2_reset` after removing the classes of values `0` and `64`. -/
def D2r_one : Finset (Fin 1024) :=
  Finset.univ \ (S64 ∪ ({64, 65} : Finset (Fin 1024)))

/-- Positive fault probability `1 / (2 * 1024^8)` below the tail bound
at `N = 1024`. -/
def faultProb : ℝ := 1 / (2 * (1024 : ℝ) ^ 8)

/-- Probability measure on `Bool` placing mass `faultProb` on `true` and
`1 - faultProb` on `false`. -/
def faultMeasure : Measure Bool :=
  ENNReal.ofReal (1 - faultProb) • Measure.dirac false +
  ENNReal.ofReal faultProb • Measure.dirac true

end U02C3
