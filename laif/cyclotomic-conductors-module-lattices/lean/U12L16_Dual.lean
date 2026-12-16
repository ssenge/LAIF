import U12L16_Basis
/-! # The dual basis of the periods and `p D_F^{-1} ⊆ O_F`

The family `((η_j - f)/p)_j` is the basis of `F` dual to `(η_i)` for `Tr_{F/Q}`.  Every `x ∈ F` with
`Tr_{F/Q}(x O_F) ⊆ Z` (that is, every element of the inverse different) satisfies `p x ∈ O_F`. -/
open Classical CycD NumberField Matrix

namespace U12L16

variable (p : ℕ) [hp : Fact p.Prime] {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {p} ℚ K]
  [FiniteDimensional ℚ K]

/-- The dual period `(η_j - f)/p` as an element of `F`. -/
noncomputable def dualF (ζ : K) (hζ : IsPrimitiveRoot ζ p) (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (j : ℕ) :
    Ffix p (K := K) H :=
  ((p : ℚ)⁻¹) • (etaF p ζ hζ g H j - ((Nat.card H : ℚ)) • (1 : Ffix p (K := K) H))

lemma coe_dualF (ζ : K) (hζ : IsPrimitiveRoot ζ p) (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (j : ℕ) :
    ((dualF p ζ hζ g H j : Ffix p (K := K) H) : K) = etaDual p ζ g H j := by
  unfold dualF etaDual
  rfl

/-- Duality for `Tr_{F/Q}`: `Tr_{F/Q}(η_i (η_j - f)/p) = δ_{ij}`. -/
lemma trace_etaF_dualF (ζ : K) (hζ : IsPrimitiveRoot ζ p) (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (N : ℕ)
    (hd : PeriodData p g H N) (i j : Fin N) :
    Algebra.trace ℚ (Ffix p (K := K) H) (etaF p ζ hζ g H i * dualF p ζ hζ g H j) =
      if i = j then 1 else 0 := by
  have h1 := trace_K_eq (Ffix p (K := K) H) (etaF p ζ hζ g H i * dualF p ζ hζ g H j)
  rw [finrank_K_Ffix p H] at h1
  have h2 := dual_basis p ζ hζ g H N hd i j i.2 j.2
  have hf : (0 : ℚ) < Nat.card H := by
    have := Nat.card_pos (α := H)
    exact_mod_cast this
  have h3 : (((etaF p ζ hζ g H i * dualF p ζ hζ g H j : Ffix p (K := K) H)) : K) =
      eta p ζ g H i * etaDual p ζ g H j := by
    change eta p ζ g H i * ((dualF p ζ hζ g H j : Ffix p (K := K) H) : K) = _
    rw [coe_dualF]
  rw [h3] at h1
  rw [h1, mul_div_cancel_left₀ _ hf.ne'] at h2
  rw [h2]
  simp [Fin.val_inj]


/-- `Tr_{F/Q}(x (η_j - f)/p) = (Tr(x η_j) - f Tr(x))/p`. -/
lemma trace_mul_dualF (ζ : K) (hζ : IsPrimitiveRoot ζ p) (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (j : ℕ)
    (x : Ffix p (K := K) H) :
    Algebra.trace ℚ (Ffix p (K := K) H) (x * dualF p ζ hζ g H j) =
      ((p : ℚ)⁻¹) * (Algebra.trace ℚ (Ffix p (K := K) H) (x * etaF p ζ hζ g H j) -
        (Nat.card H : ℚ) * Algebra.trace ℚ (Ffix p (K := K) H) x) := by
  unfold dualF
  rw [mul_smul_comm, mul_sub, mul_smul_comm, mul_one, map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul]

/-- `p D_F^{-1} ⊆ O_F`: if `Tr_{F/Q}(x y) ∈ Z` for all `y ∈ O_F`, then `p x ∈ O_F`. -/
theorem p_dual_subset (ζ : K) (hζ : IsPrimitiveRoot ζ p) (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (N : ℕ)
    (hd : PeriodData p g H N) (B : Module.Basis (Fin N) ℤ (𝓞 (Ffix p (K := K) H)))
    (hB : ∀ i : Fin N, B i = etaO p ζ hζ g H i) (x : Ffix p (K := K) H)
    (hx : ∀ y : 𝓞 (Ffix p (K := K) H), ∃ n : ℤ, Algebra.trace ℚ (Ffix p (K := K) H) (x * (y : Ffix p (K := K) H)) = n) :
    ∃ z : 𝓞 (Ffix p (K := K) H), (p : Ffix p (K := K) H) * x = (z : Ffix p (K := K) H) := by
  let Bq := B.localizationLocalization ℚ (nonZeroDivisors ℤ) (Ffix p (K := K) H)
  have hBq : ∀ i, Bq i = etaF p ζ hζ g H i := by
    intro i
    rw [Module.Basis.localizationLocalization_apply, hB i]
    rfl
  set a := Bq.repr x with ha_def
  have hxs : x = ∑ i, a i • etaF p ζ hζ g H i := by
    have := Bq.sum_repr x
    simp only [hBq] at this
    exact this.symm
  have ha : ∀ j : Fin N, a j = Algebra.trace ℚ (Ffix p (K := K) H) (x * dualF p ζ hζ g H j) := by
    intro j
    conv_rhs => rw [hxs, Finset.sum_mul]
    rw [map_sum]
    simp only [smul_mul_assoc, map_smul, trace_etaF_dualF p ζ hζ g H N hd, smul_eq_mul]
    simp
  choose m hm using fun j : Fin N => hx (etaO p ζ hζ g H j)
  obtain ⟨n0, hn0⟩ := hx 1
  refine ⟨∑ j : Fin N, (m j - (Nat.card H : ℤ) * n0) • etaO p ζ hζ g H j, ?_⟩
  have hpa : ∀ j : Fin N, (p : ℚ) * a j = (m j : ℚ) - (Nat.card H : ℚ) * n0 := by
    intro j
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    rw [ha j, trace_mul_dualF p ζ hζ g H j x]
    have e1 : Algebra.trace ℚ (Ffix p (K := K) H) (x * etaF p ζ hζ g H j) = m j := hm j
    have e2 : Algebra.trace ℚ (Ffix p (K := K) H) x = n0 := by
      have := hn0
      simpa using this
    rw [e1, e2]
    field_simp
  have : (p : (Ffix p (K := K) H)) * x = ∑ j, ((p : ℚ) * a j) • etaF p ζ hζ g H j := by
    conv_lhs => rw [hxs]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [mul_smul_comm, mul_comm (p : ℚ) (a j), mul_smul]
    congr 1
    rw [Rat.smul_def]
    simp
  rw [this]
  push_cast
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [hpa j]
  simp [zsmul_eq_mul, Rat.smul_def]
  left
  rfl

end U12L16
