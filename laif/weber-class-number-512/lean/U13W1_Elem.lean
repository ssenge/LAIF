import U13W1_Norm

open NumberField Weber512.Pow2

namespace U13W1

variable {j : ℕ} {L : Type*} [Field L] [NumberField L]
  [IsCyclotomicExtension {2 ^ (j + 2 + 1)} ℚ L] {ζ : L}

lemma ev_cons_replicate (c : ℤ) (n : ℕ) : ev ζ (c :: List.replicate n 0) = c := by
  have : ev ζ (List.replicate n 0) = (0 : L) := by
    induction n with
    | zero => simp [ev]
    | succ t ih => simp [List.replicate_succ, ev, ih]
  simp [ev, this]

/-- An algebraic integer of the real subfield given by an integer coefficient list, whose norm
is the constant term of the iterated product over the Galois group. -/
theorem exists_elem (hζ : IsPrimitiveRoot ζ (2 ^ (j + 2 + 1)))
    (hexp : 3 ^ (2 ^ j) % 2 ^ (j + 2 + 1) = 2 ^ (j + 2) + 1)
    (a : List ℤ) (ha : a.length ≤ 2 ^ (j + 2) + 1) (c : ℤ) (n : ℕ)
    (hc : liter (2 ^ (j + 2)) 3 (j + 1) (alphaList (2 ^ (j + 2)) a) = c :: List.replicate n 0) :
    ∃ x : 𝓞 (realSub ζ), Algebra.norm ℚ ((x : realSub ζ)) = c ∧
      (((x : realSub ζ) : L) = ev ζ (alphaList (2 ^ (j + 2)) a)) := by
  have hz := zeta_pow_half hζ
  have hθ : ζ + ζ⁻¹ ∈ realSub ζ := IntermediateField.mem_adjoin_simple_self ℚ _
  have hB := cheb_mem (realSub ζ) hθ
  have hmem := ev_alphaList_mem (realSub ζ) hB hz a ha
  set x : realSub ζ := ⟨ev ζ (alphaList (2 ^ (j + 2)) a), hmem⟩ with hx
  have hint : IsIntegral ℤ x := by
    have h1 : IsIntegral ℤ (ev ζ (alphaList (2 ^ (j + 2)) a)) :=
      ev_integral (hζ.isIntegral (by positivity)) _
    exact (isIntegral_algebraMap_iff (R := ℤ) (A := realSub ζ) (B := L)
      (x := x)).mp h1
  refine ⟨⟨x, hint⟩, ?_⟩
  refine ⟨?_, rfl⟩
  show Algebra.norm ℚ x = c
  have hn := norm_eq_liter hζ hexp x (alphaList (2 ^ (j + 2)) a) rfl
  rw [hc, ev_cons_replicate] at hn
  apply (algebraMap ℚ L).injective
  rw [hn]; simp

end U13W1
