import U08CM_Main

/-!
# Cost of the quadric algorithm

Lean: cost model with named primitive costs.

The primitives are one oracle call, a Fourier transform on one field
register, field arithmetic, a linear solve and a rank or kernel computation.
The latter two have cubic charges in the padded system dimension. All prices
have a common bit complexity factor `(L + 1)^k` for field bit length L.
The arithmetic charge includes the circuit control and the counted classical
register programs, including their elimination instructions. Transform,
solve and rank charges are additional to these instruction costs.
-/

open U08CM
noncomputable section
namespace U08T3

structure Prices where
  oracle : ℕ
  fourier : ℕ
  arithmetic : ℕ
  solve : ℕ
  kernel : ℕ
  k : ℕ

/-- Each of B batches uses M samples with m coordinate transforms and one
line transform per sample. Each batch has a sampled system and an inversion.
Three extra systems allow for centre intersection, form recovery and
the choice of coordinates. The padding covers M rows, at most n + n²
unknowns, and up to three restricted Gram matrices. -/
def bill (c : Prices) (n L B M m calls instructions : ℕ) : ℕ :=
  (calls * c.oracle +
    B * M * (m + 1) * c.fourier +
    instructions * c.arithmetic +
    (2 * B + 3) * c.solve * (M + 4 * (n + 1) ^ 2) ^ 3 +
    (2 * B + 3) * c.kernel * (M + 4 * (n + 1) ^ 2) ^ 3) * (L + 1) ^ c.k

/-- A polynomial in dimension, bit length and rounded logarithmic precision. -/
def timeBound (c : Prices) (n L t : ℕ) : ℕ :=
  bill c n L 7 (sampleCap n t) n (14 * sampleCap n t + 1)
    (quantumPoly n t + classicalPoly n t)

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- The oracle with a sign and a flag uses one call per sample.
A value oracle allows two calls per sample. Both include the last classical query. -/
def totalTime (c : Prices) (n : ℕ) (δ : ℝ) (sign : Bool) : ℕ :=
  bill c n (Nat.clog 2 (Fintype.card F)) (sections n) (samples n δ)
    (sectionDim n) (quadricQueries n δ sign)
    (quantumSlots n δ + classicalSlots F n δ)

theorem time_le (c : Prices) (n : ℕ) (hn : 2 ≤ n) (δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (sign : Bool) :
    totalTime F c n δ sign ≤ timeBound c n (Nat.clog 2 (Fintype.card F)) (logUnits δ) := by
  have hs : sections n ≤ 7 := by unfold sections; split <;> decide
  have hm : sectionDim n ≤ n := by unfold sectionDim; split <;> omega
  have hM := (sample_bounds n hn δ hδ).2
  have hc := (query_bounds n hn δ hδ hδ1 sign).2.1
  obtain ⟨hQ,hC⟩ := slot_bounds F n hn δ hδ
  unfold totalTime timeBound bill
  gcongr

/-- The coefficient of the reciprocal field size in the failure bound. -/
def loss (n : ℕ) (δ : ℝ) : ℝ :=
  if Even n then 2 * (samples n δ : ℝ) else 14 * (samples n δ : ℝ) + 17

theorem loss_le (n : ℕ) (hn : 2 ≤ n) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    loss n δ ≤ 700 * ((n : ℝ) ^ 2 + Real.log (1 / δ)) := by
  have hM : (samples n δ : ℝ) ≤ (sampleCap n (logUnits δ) : ℝ) :=
    Nat.cast_le.mpr (sample_bounds n hn δ hδ).2
  have hl : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg ((le_div_iff₀ hδ).mpr (by simpa using hδ1))
  have ht : (logUnits δ : ℝ) < Real.log (1 / δ) + 1 := Nat.ceil_lt_add_one hl
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  unfold sampleCap at hM
  push_cast at hM
  unfold loss
  split <;> linarith

end U08T3
