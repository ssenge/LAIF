import U12L16_Degree
/-! # The Gaussian periods form a `Z`-basis of the ring of integers of `F`

If `|Δ_F| = p^(N-1)`, then the periods `η_0, ..., η_{N-1}` of the fixed field `F` of `H` are a `Z`-basis of
`O_F`.  The Gram matrix of the periods for `Tr_{F/Q}` is `p I - f J` of determinant `p^(N-1)`; the transition
matrix to an integral basis has determinant squared equal to the quotient of the two discriminants. -/
open Classical CycD NumberField Matrix

namespace U12L16

variable (p : ℕ) [hp : Fact p.Prime] {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {p} ℚ K]
  [FiniteDimensional ℚ K]

/-- The period `η_i` as an element of the fixed field. -/
noncomputable def etaF (ζ : K) (hζ : IsPrimitiveRoot ζ p) (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (i : ℕ) :
    Ffix p (K := K) H :=
  ⟨eta p ζ g H i, eta_mem_Ffix p ζ hζ g H i⟩

lemma coe_etaF (ζ : K) (hζ : IsPrimitiveRoot ζ p) (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (i : ℕ) :
    ((etaF p ζ hζ g H i : Ffix p (K := K) H) : K) = eta p ζ g H i := rfl

lemma isIntegral_eZ (ζ : K) (hζ : IsPrimitiveRoot ζ p) (a : ZMod p) : IsIntegral ℤ (eZ p ζ a) :=
  (hζ.isIntegral hp.out.pos).pow _

lemma isIntegral_eta (ζ : K) (hζ : IsPrimitiveRoot ζ p) (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (i : ℕ) :
    IsIntegral ℤ (eta p ζ g H i) := by
  unfold eta
  exact IsIntegral.sum _ (fun h _ => isIntegral_eZ p ζ hζ _)

lemma isIntegral_etaF (ζ : K) (hζ : IsPrimitiveRoot ζ p) (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (i : ℕ) :
    IsIntegral ℤ (etaF p ζ hζ g H i) := by
  have h := isIntegral_eta p ζ hζ g H i
  rw [← coe_etaF p ζ hζ g H i] at h
  exact (isIntegral_algebraMap_iff (A := Ffix p (K := K) H) (B := K)).1 h

/-- The period as an algebraic integer of `F`. -/
noncomputable def etaO (ζ : K) (hζ : IsPrimitiveRoot ζ p) (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (i : ℕ) :
    𝓞 (Ffix p (K := K) H) :=
  ⟨etaF p ζ hζ g H i, isIntegral_etaF p ζ hζ g H i⟩

/-- Gram matrix of the periods for `Tr_{F/Q}`. -/
lemma trace_etaF (ζ : K) (hζ : IsPrimitiveRoot ζ p) (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (N : ℕ)
    (hd : PeriodData p g H N) (i j : Fin N) :
    Algebra.trace ℚ (Ffix p (K := K) H) (etaF p ζ hζ g H i * etaF p ζ hζ g H j) =
      (gramP p (Nat.card H) N) i j := by
  have h1 := trace_K_eq (Ffix p (K := K) H) (etaF p ζ hζ g H i * etaF p ζ hζ g H j)
  rw [finrank_K_Ffix p H] at h1
  have h2 := congrFun (congrFun (gram_periods_eq p ζ hζ g H N hd) i) j
  rw [Matrix.of_apply] at h2
  rw [← h2]
  have hf : (0 : ℚ) < Nat.card H := by
    have := Nat.card_pos (α := H)
    exact_mod_cast this
  rw [show ((etaF p ζ hζ g H i * etaF p ζ hζ g H j : Ffix p (K := K) H) : K) = eta p ζ g H i * eta p ζ g H j from rfl] at h1
  rw [h1]
  field_simp


instance numberField_Ffix (H : Subgroup (ZMod p)ˣ) : NumberField (Ffix p (K := K) H) :=
  ⟨⟩

lemma N_pos (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (N : ℕ) (hd : PeriodData p g H N) : 1 ≤ N := by
  have h := card_mul_N p g H N hd
  have h2 := hp.out.two_le
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · rw [h0] at h; omega
  · exact h0

/-- If `|Δ_F| = p^(N-1)` then the periods are a `Z`-basis of `O_F`. -/
theorem etaO_basis (ζ : K) (hζ : IsPrimitiveRoot ζ p) (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (N : ℕ)
    (hd : PeriodData p g H N)
    (hdisc : |NumberField.discr (Ffix p (K := K) H)| = (p : ℤ) ^ (N - 1)) :
    ∃ B : Module.Basis (Fin N) ℤ (𝓞 (Ffix p (K := K) H)), ∀ i : Fin N, B i = etaO p ζ hζ g H i := by
  have hN1 := N_pos p g H N hd
  set F := Ffix p (K := K) H with hF
  have hfN : Module.finrank ℚ (Ffix p (K := K) H) = N := finrank_Ffix p H N (card_mul_N p g H N hd)
  have hrank : Module.finrank ℤ (𝓞 (Ffix p (K := K) H)) = N := by
    rw [RingOfIntegers.rank, hfN]
  let b := Module.finBasisOfFinrankEq ℤ (𝓞 (Ffix p (K := K) H)) hrank
  let P : Matrix (Fin N) (Fin N) ℤ := Matrix.of fun i j => b.repr (etaO p ζ hζ g H i) j
  have hP : ∀ i : Fin N, (etaF p ζ hζ g H i : Ffix p (K := K) H) = ∑ j, ((P i j : ℤ) : Ffix p (K := K) H) * ((b j : 𝓞 (Ffix p (K := K) H)) : Ffix p (K := K) H) := by
    intro i
    have := b.sum_repr (etaO p ζ hζ g H i)
    have h2 := congrArg (algebraMap (𝓞 (Ffix p (K := K) H)) (Ffix p (K := K) H)) this
    rw [map_sum] at h2
    simp only [zsmul_eq_mul] at h2
    refine Eq.trans ?_ h2.symm
    rfl
  -- discriminant of the integral basis `b`, over `Q`
  have hdiscb : ((NumberField.discr F : ℤ) : ℚ) = Algebra.discr ℚ (fun j => ((b j : 𝓞 F) : F)) := by
    have h := Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) (Rₘ := ℚ) F b
    have hfun : ⇑(b.localizationLocalization ℚ (nonZeroDivisors ℤ) F) = fun j => ((b j : 𝓞 F) : F) := by
      ext j
      rw [Module.Basis.localizationLocalization_apply]
    rw [hfun] at h
    rw [← NumberField.discr_eq_discr F b, ← eq_intCast (algebraMap ℤ ℚ)]
    exact h.symm
  -- discriminant of the periods via the transition matrix
  have h1 : Algebra.discr ℚ (fun i : Fin N => (etaF p ζ hζ g H i : F)) = ((P.det : ℤ) : ℚ) ^ 2 * ((NumberField.discr F : ℤ) : ℚ) := by
    have h := Algebra.discr_of_matrix_mulVec (A := ℚ) (B := F) (fun j => ((b j : 𝓞 F) : F))
      (P.map (Int.cast : ℤ → ℚ))
    have hv : (P.map (Int.cast : ℤ → ℚ)).map (algebraMap ℚ F) *ᵥ (fun j => ((b j : 𝓞 F) : F))
        = fun i : Fin N => (etaF p ζ hζ g H i : F) := by
      ext i
      rw [hP i]
      simp [Matrix.mulVec, dotProduct]
    rw [hv] at h
    rw [h, hdiscb]
    congr 2
    exact (RingHom.map_det (Int.castRingHom ℚ) P).symm
  -- discriminant of the periods via the Gram matrix
  have h2 : Algebra.discr ℚ (fun i : Fin N => (etaF p ζ hζ g H i : F)) = (p : ℚ) ^ (N - 1) := by
    rw [Algebra.discr_def]
    have : Algebra.traceMatrix ℚ (fun i : Fin N => (etaF p ζ hζ g H i : F)) = gramP p (Nat.card H) N := by
      ext i j
      rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
      exact trace_etaF p ζ hζ g H N hd i j
    rw [this]
    exact det_gramP p _ N hN1 (by have := card_mul_N p g H N hd; have := hp.out.two_le; omega)
  have h3 : ((P.det ^ 2 * NumberField.discr F : ℤ) : ℚ) = (((p : ℤ) ^ (N - 1) : ℤ) : ℚ) := by
    rw [Int.cast_mul, Int.cast_pow, ← h1, h2, Int.cast_pow, Int.cast_natCast]
  have h4 : P.det ^ 2 * NumberField.discr F = (p : ℤ) ^ (N - 1) := by exact_mod_cast h3
  have hq : (0 : ℤ) < (p : ℤ) ^ (N - 1) := by
    have := hp.out.pos
    positivity
  have hdpos : 0 < NumberField.discr F := by
    by_contra hneg
    push Not at hneg
    have : P.det ^ 2 * NumberField.discr F ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg
    omega
  have hdeq : NumberField.discr F = (p : ℤ) ^ (N - 1) := by
    rw [← hdisc, abs_of_pos hdpos]
  have h5 : P.det ^ 2 = 1 := by
    rw [hdeq] at h4
    exact (mul_eq_right₀ hq.ne').1 h4 |> fun h => by simpa using h
  have hunit : IsUnit P.det := IsUnit.of_pow_eq_one h5 (by norm_num)
  have hdet : b.det (fun i : Fin N => etaO p ζ hζ g H i) = P.det := by
    rw [Module.Basis.det_apply]
    have : b.toMatrix (fun i : Fin N => etaO p ζ hζ g H i) = P.transpose := by
      ext i j
      simp [Module.Basis.toMatrix_apply, P]
    rw [this, Matrix.det_transpose]
  have hb := (Module.Basis.is_basis_iff_det b (v := fun i : Fin N => etaO p ζ hζ g H i)).2 (hdet ▸ hunit)
  exact ⟨Module.Basis.mk hb.1 hb.2.ge, fun i => by simp⟩

end U12L16
