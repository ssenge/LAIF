import U12L16_Fixed
/-! # Degree of the fixed field and traces

`[Ffix H : Q] = (p - 1)/|H|`, and for `x` in the fixed field `Tr_{K/Q}(x) = |H| Tr_{F/Q}(x)`. -/
open Classical CycD

namespace U12L16

variable (p : ℕ) [hp : Fact p.Prime] {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {p} ℚ K]
  [FiniteDimensional ℚ K]

lemma finrank_K : Module.finrank ℚ K = p - 1 := by
  rw [IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat hp.out.pos),
    Nat.totient_prime hp.out]

/-- `[K : F] = |H|` for `F` the fixed field of `H`. -/
lemma finrank_K_Ffix (H : Subgroup (ZMod p)ˣ) :
    Module.finrank (Ffix p (K := K) H) K = Nat.card H := by
  unfold Ffix
  rw [IntermediateField.finrank_fixedField_eq_card, card_Hgal]

/-- `[F : Q] = N` when `|H| N = p - 1`. -/
lemma finrank_Ffix (H : Subgroup (ZMod p)ˣ) (N : ℕ) (hf : Nat.card H * N = p - 1) :
    Module.finrank ℚ (Ffix p (K := K) H) = N := by
  have h := Module.finrank_mul_finrank ℚ (Ffix p (K := K) H) K
  rw [finrank_K_Ffix p, finrank_K p (K := K), ← hf] at h
  have hpos : 0 < Nat.card H := Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_left hpos (by linarith [h])

/-- `Tr_{K/Q}(x) = |H| Tr_{F/Q}(x)` for `x ∈ F`. -/
lemma trace_K_eq (F : IntermediateField ℚ K) (x : F) :
    Algebra.trace ℚ K (x : K) = (Module.finrank F K : ℚ) * Algebra.trace ℚ F x := by
  rw [← Algebra.trace_trace (S := F) (x : K)]
  have : (x : K) = algebraMap F K x := rfl
  rw [this, Algebra.trace_algebraMap]
  rw [map_nsmul, nsmul_eq_mul]

end U12L16
