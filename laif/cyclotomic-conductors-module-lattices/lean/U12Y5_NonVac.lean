import Mathlib
import U12Y5_Inst
import U12Y5_Oracle
import U12Y5_Run
import U12Y5_Spec
import U12Y5_Main

/-!
# Non-vacuity at `p = 5`
-/

open CycA U12A1 Matrix
open CycD (powGram)

namespace U12Y5

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

lemma powGram4_apply (i j : Fin 4) :
    powGram 4 i j = if i = j then 1 else -1 / 4 := by
  by_cases h : i = j <;> simp [powGram, CycD.J, h, Matrix.one_apply] <;> norm_num

lemma powGram4_symm : (powGram 4).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, powGram4_apply]
  by_cases h : i = j
  · subst h; rfl
  · simp [h, Ne.symm h]

lemma powGram4_pos : (powGram 4).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · exact powGram4_symm
  · intro x hx
    have hq : x ⬝ᵥ (powGram 4).mulVec x = 5 / 4 * (∑ i, x i * x i) - 1 / 4 * (∑ i, x i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, powGram4_apply, Fin.sum_univ_four]
      simp
      ring
    have hne : ∃ i, x i ≠ 0 := by
      by_contra h; push_neg at h; exact hx (funext h)
    obtain ⟨i, hi⟩ := hne
    simp only [star_trivial]
    rw [hq]
    have hpos : 0 < ∑ i, x i * x i := by
      have : 0 < x i * x i := mul_self_pos.2 hi
      exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun i => x i * x i)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ i))
    simp only [Fin.sum_univ_four] at hpos ⊢
    nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 - x 2), sq_nonneg (x 0 - x 3),
      sq_nonneg (x 1 - x 2), sq_nonneg (x 1 - x 3), sq_nonneg (x 2 - x 3)]

/-- The companion matrix of `Φ_5`. -/
def Z5 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, -1; 1, 0, 0, -1; 0, 1, 0, -1; 0, 0, 1, -1]

lemma Z5_iso : (Z5.map (Int.cast : ℤ → ℚ))ᵀ * powGram 4 * Z5.map Int.cast = powGram 4 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Z5, Matrix.mul_apply, Fin.sum_univ_four, powGram4_apply] <;> norm_num

lemma Z5_root : Polynomial.aeval Z5 (Polynomial.cyclotomic 5 ℤ) = 0 := by
  rw [Polynomial.cyclotomic_prime]
  simp only [map_sum, map_pow, Polynomial.aeval_X, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Z5, pow_succ, Matrix.mul_apply, Fin.sum_univ_four]

/-- The instance `Z[ζ_5]` with the power basis Gram matrix. -/
def inst5 : FiltInst 5 where
  r := 4
  G := powGram 4
  symm := powGram4_symm
  pd := powGram4_pos
  Z := Z5
  iso := Z5_iso
  root := Z5_root
  hr := ⟨by simp [Nat.totient_prime (by norm_num : Nat.Prime 5)], by norm_num⟩


/-- The existence of canonical filtrations of Euclidean lattices. -/
def CanonExists : Prop := ∀ L : EucLat, ∃ C : Chain L, IsCanonChain L C

/-- The specification is satisfiable when canonical filtrations exist: choose the canonical
filtration of each instance, at one step per query. -/
theorem spec_satisfiable (h : CanonExists) (c : ℕ) :
    ∃ O : FiltOracle c, O.Spec (fun _ _ => 1) := by
  refine ⟨fun x => ((h x.toEuc).choose, 1), fun x β _ => ⟨(h x.toEuc).choose_spec, le_rfl⟩⟩

/-- The trivial argument predicates. -/
def trivArgs (c : ℕ) : Thm1011Args c :=
  ⟨fun _ _ => True, fun _ _ => True, fun _ _ => True, fun _ _ => True, fun _ _ => True,
    fun _ _ => True, fun _ _ => True⟩

/-- The transfer at `p = 5` with the trivial predicates: it holds for a specified oracle. -/
theorem transfer_five (h : CanonExists) :
    ∃ O : FiltOracle 5, O.Spec (fun _ _ => 1) ∧
      (Thm1011 5 (trivArgs 5) O (fun _ _ => 1) ∧ ¬ 4 ∣ 5 ∧ ConstantsP 5) := by
  obtain ⟨O, hO⟩ := spec_satisfiable h 5
  exact ⟨O, hO, theorem18_transfer 5 (by norm_num) (trivArgs 5)
    (fun _ _ _ => by simp [Thm1011, trivArgs]) O _ hO⟩

/-- A wrong oracle: the chain with `s = 1` and `X 0 = X 1 = ⊥`, at one step. -/
def O_bad (c : ℕ) : FiltOracle c := fun x => (⟨1, fun _ => ⊥⟩, 1)

/-- The wrong oracle violates the strictness clause on the instance `Z[ζ_5]`. -/
theorem O_bad_not_spec (T : ℕ → ℕ → ℕ) : ¬ (O_bad 5).Spec T := by
  intro h
  have := (h inst5 inst5.bits le_rfl).1.2.2.1 0 (by simp [O_bad])
  simp [O_bad] at this

/-- Failing case of the hypothesis `p` prime: `12 = 3 * 4` is divisible by `4`. -/
theorem not_prime_failing : 4 ∣ 12 ∧ ¬ Nat.Prime 12 := by
  refine ⟨by norm_num, by norm_num⟩

/-- Failing case without the range of `γ0`: `γ0 = 0` does not give `γ0 ν_5 > 2`. -/
theorem gamma_failing : ¬ (2 < (0 : ℝ) * U12T18.nuP 5) := by simp

end U12Y5
