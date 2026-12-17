import U05Z_Checked

/-!
Lean: cost model with named primitive costs.

The preliminary cost is one bounded run of [1, Algorithm 1] with its
associated factorization stages. The fallback uses checked extraction,
polynomial arithmetic, order finding, power sequences, splitting, squarefree
and equal-degree factorization. The input distribution is uniform on the
q^n coefficient vectors. Only an order above the cutoff incurs the fallback.
-/

namespace U05Z
open U05CM U05C2 Filter Topology

/-- The bit budget for the preliminary order calls. -/
noncomputable def precision (n : ℕ) : ℕ := ⌈(Real.logb 2 n) ^ 2⌉₊

/-- The event that the order strictly exceeds the preliminary cutoff. -/
noncomputable def largeOrders (o : ShapeOrders) (n q : ℕ) : Finset (Fin n → Fin q) :=
  Finset.univ.filter fun x => 2 ^ precision n < o n q x

noncomputable def fallbackProb (o : ShapeOrders) (n q : ℕ) : ℝ :=
  ((largeOrders o n q).card : ℝ) / (q : ℝ) ^ n

/-- [1, Theorem 4 and the average-case analysis of Theorem 1].
The fraction above the squared logarithm cutoff vanishes uniformly
over prime powers q. -/
def RareOrders (o : ShapeOrders) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ q : ℕ, IsPrimePow q → fallbackProb o n q ≤ δ

/-- The arguments are the degree, the precision and the field length. -/
abbrev AttemptCost := ℕ → ℕ → ℝ → ℝ

/-- [1, Theorem 1, Algorithm 1]. The preliminary attempt at the
squared logarithm precision has a quasilinear expected bit budget. -/
def AverageCase (C : AttemptCost) : Prop :=
  Bnd 1 (fun n L => C n (precision n) L)

/-- With r retries there are at most r + 1 charges. A trial is reached
if all previous trials failed. Above the cutoff all attempts are charged. -/
noncomputable def attempts (P : Prims) (C : AttemptCost) (r n M : ℕ) (L : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (r + 1),
    (1 - (if 2 ^ precision n < M then 0 else P.pc1)) ^ k * C n (precision n) L

/-- A fallback is charged at the supremum of the expected costs of
steps 1 and 2 over the admissible traces, with zero for an empty family. -/
noncomputable def worst (γ : ℝ) (P : Prims) (A : Small) (n : ℕ) (L : ℝ) : ℝ :=
  sSup {z : ℝ | z = 0 ∨ ∃ (M : ℕ) (R : Trace n (tpar γ n) M), z = slowCost P A R L}

/-- A uniform upper bound for steps 1 and 2 also bounds the worst charge. -/
theorem worst_bounds {γ : ℝ} {P : Prims} {A : Small} {n : ℕ} {L B : ℝ}
    (hB : 0 ≤ B) (h : ∀ M (R : Trace n (tpar γ n) M), slowCost P A R L ≤ B) :
    worst γ P A n L ≤ B ∧
    ∀ M (R : Trace n (tpar γ n) M), slowCost P A R L ≤ worst γ P A n L := by
  let S := {z : ℝ | z = 0 ∨ ∃ (M : ℕ) (R : Trace n (tpar γ n) M), z = slowCost P A R L}
  have hub : ∀ z ∈ S, z ≤ B := by
    rintro z (rfl | ⟨M, R, rfl⟩)
    · exact hB
    · exact h M R
  have hb : BddAbove S := ⟨B, hub⟩
  exact ⟨csSup_le (show S.Nonempty from ⟨0, Or.inl rfl⟩) hub,
    fun M R => le_csSup hb (show slowCost P A R L ∈ S from Or.inr ⟨M, R, rfl⟩)⟩

/-- Expected charge on one input with order M and fallback charge W. -/
noncomputable def inputCost (P : Prims) (C : AttemptCost) (r n M : ℕ) (L W : ℝ) : ℝ :=
  attempts P C r n M L + if 2 ^ precision n < M then W else 0

/-- Uniform mean over the free coefficients of a monic polynomial. -/
noncomputable def meanCost (o : ShapeOrders) (n q : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ x : Fin n → Fin q, f (o n q x)) / (q : ℝ) ^ n

/-- Averaging the indicator of the order test gives the exact
composition of the two expected charges. -/
theorem mean_eq (o : ShapeOrders) (P : Prims) (C : AttemptCost) (r n q : ℕ) (L W : ℝ) :
    meanCost o n q (fun M => inputCost P C r n M L W) =
      meanCost o n q (fun M => attempts P C r n M L) + fallbackProb o n q * W := by
  unfold meanCost inputCost fallbackProb largeOrders
  rw [Finset.sum_add_distrib,
    ← Finset.sum_filter (fun x : Fin n → Fin q => 2 ^ precision n < o n q x) (fun _ => W),
    Finset.sum_const, nsmul_eq_mul, add_div]
  ring

theorem attempts_le {P : Prims} (hc : ReductionCosts P) {C : AttemptCost}
    (hC : AverageCase C) (r n M : ℕ) {L : ℝ} (hn : 1 ≤ n) (hL : 2 ≤ L) :
    attempts P C r n M L ≤ ((r + 1 : ℕ) : ℝ) * C n (precision n) L := by
  let p := if 2 ^ precision n < M then 0 else P.pc1
  have hp : 0 ≤ p ∧ p ≤ 1 := by
    unfold p
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨hc.1.2.1.le, hc.1.2.2⟩
  have ht : 0 ≤ C n (precision n) L :=
    (show Bnd 1 (fun m l => C m (precision m) l) from hC).nonneg hn hL
  calc
    _ ≤ ∑ _k ∈ Finset.range (r + 1), C n (precision n) L := by
      apply Finset.sum_le_sum
      intro k _
      exact mul_le_of_le_one_left ht (pow_le_one₀ (sub_nonneg.mpr hp.2) (sub_le_self 1 hp.1))
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem mean_le {o : ShapeOrders} {n q : ℕ} (hq : IsPrimePow q)
    {f : ℕ → ℝ} {B : ℝ} (h : ∀ M, f M ≤ B) : meanCost o n q f ≤ B := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  unfold meanCost
  rw [div_le_iff₀ (by positivity : 0 < (q : ℝ) ^ n)]
  calc
    _ ≤ ∑ _x : Fin n → Fin q, B := Finset.sum_le_sum fun x _ => h (o n q x)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_comm]

/-- Every upper bound on the order tail transfers with the same rate
to the fraction exceeding the ordinary input budget. -/
theorem expensive_fraction {o : ShapeOrders} {n q : ℕ} {f : ℕ → ℝ} {B : ℝ}
    (h : ∀ x : Fin n → Fin q, x ∉ largeOrders o n q → f (o n q x) ≤ B) :
    (((Finset.univ.filter fun x : Fin n → Fin q => B < f (o n q x)).card : ℕ) : ℝ) /
      (q : ℝ) ^ n ≤ fallbackProb o n q := by
  unfold fallbackProb
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro x hx
  by_contra hx'
  exact (Finset.mem_filter.mp hx).2.not_ge (h x hx')

end U05Z
