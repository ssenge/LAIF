import Mathlib
import U12A8_Null

/-!
# Rounded samples: `e = e' + χ(A s + e')` coefficientwise
-/

open MeasureTheory NumberField RingOfIntegers U12L13

namespace U12A8

variable (c : ℕ) [NeZero c] (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {c} ℚ K]
variable (q : ℕ) [NeZero q] {d m : ℕ}

/-- The coefficients modulo `q` of a class in `R / qR`, computed on the fixed lift. -/
noncomputable def cfQ (v : 𝓞 K ⧸ qI K q) : Fin (nn c K) → ZMod q := cf c K q (Quotient.out v)

theorem cf_congr {x y : 𝓞 K} (h : Ideal.Quotient.mk (qI K q) x = Ideal.Quotient.mk (qI K q) y) :
    cf c K q x = cf c K q y := by
  have h1 : x - y ∈ qI K q := Ideal.Quotient.eq.1 h
  have h2 : (q : 𝓞 K) ∣ x - y := Ideal.mem_span_singleton.1 h1
  have := (cf_eq_zero_iff c K q (x - y)).2 h2
  rw [map_sub, sub_eq_zero] at this
  exact this

theorem cfQ_mk (x : 𝓞 K) : cfQ c K q (Ideal.Quotient.mk (qI K q) x) = cf c K q x :=
  cf_congr c K q (Quotient.out_eq' _)

theorem cfQ_add (v w : 𝓞 K ⧸ qI K q) : cfQ c K q (v + w) = cfQ c K q v + cfQ c K q w := by
  have hv : Ideal.Quotient.mk (qI K q) (Quotient.out v) = v := Quotient.out_eq' _
  have hw : Ideal.Quotient.mk (qI K q) (Quotient.out w) = w := Quotient.out_eq' _
  unfold cfQ
  rw [← map_add]
  exact cf_congr c K q (by rw [map_add, hv, hw]; exact Quotient.out_eq' _)

theorem cfQ_ofCoef (z : Fin (nn c K) → ℤ) (j : Fin (nn c K)) :
    cfQ c K q (Ideal.Quotient.mk (qI K q) (ofCoef c K z)) j = (z j : ZMod q) := by
  rw [cfQ_mk, cf_apply, ofCoef_repr]

/-- The coefficients modulo `q` of the entries of `A a`. -/
noncomputable def winOf (A : Matrix (Fin m) (Fin d) (𝓞 K ⧸ qI K q)) (a : Fin d → 𝓞 K) (i : Fin m) (j : Fin (nn c K)) :
    ZMod q :=
  cfQ c K q ((A.mulVec fun l => Ideal.Quotient.mk (qI K q) (a l)) i) j

/-- The rounded error `e = e' + χ(A s + e')`, coefficientwise. -/
noncomputable def eC (χ : ZMod q → ℤ) (x : Omega c K q d m) (i : Fin m) (j : Fin (nn c K)) : ℤ :=
  x.2.2 i j + χ (cfQ c K q (uQ c K q x i) j)

theorem eC_eq (χ : ZMod q → ℤ) (x : Omega c K q d m) (i : Fin m) (j : Fin (nn c K)) :
    eC c K q χ x i j = x.2.2 i j + χ (winOf c K q x.1 (sOf c K q x) i j + (x.2.2 i j : ZMod q)) := by
  unfold eC winOf uQ
  simp only [Pi.add_apply]
  rw [cfQ_add]
  simp only [Pi.add_apply, eOf]
  rw [cfQ_ofCoef]

/-- The sample with the rounded error. -/
noncomputable def toE (χ : ZMod q → ℤ) (x : Omega c K q d m) : Omega c K q d m :=
  (x.1, x.2.1, fun i j => eC c K q χ x i j)

/-- The failure event for rounded samples: the decoder run on `u = A s + e` does not return a list containing the
point `(s, u - e)`. -/
noncomputable def FailC (χ : ZMod q → ℤ) {d m : ℕ} (I : LatIface K q d m) (dec : ∀ A, (Fin m → 𝓞 K) → ℝ → DecOut (I.LatA A))
    (ρ : ℝ) : Set (Omega c K q d m) :=
  toE c K q χ ⁻¹' Fail c K q I dec ρ

/-- The event that the secret is zero. -/
def Zero0 : Set (Omega c K q d m) := {x | ∀ i j, x.2.1 i j = 0}

/-- The part of the weighted squared sum of the coefficients over the window `J` for the rounded sample. -/
noncomputable def SXJ (χ : ZMod q → ℤ) (ω : ℝ) (J : Finset (Fin (nn c K))) (x : Omega c K q d m) : ℝ :=
  ω ^ 2 * ∑ i, ∑ j ∈ J, ((x.2.1 i j : ℤ) : ℝ) ^ 2 + ∑ i, ∑ j ∈ J, ((eC c K q χ x i j : ℤ) : ℝ) ^ 2

/-- The lower half window. -/
noncomputable def Jlo : Finset (Fin (nn c K)) := Finset.univ.filter fun j => (j : ℕ) < nn c K / 2

/-- The upper half window. -/
noncomputable def Jhi : Finset (Fin (nn c K)) := Finset.univ.filter fun j => ¬ (j : ℕ) < nn c K / 2

theorem SX_toE_split (χ : ZMod q → ℤ) (ω : ℝ) (x : Omega c K q d m) :
    SXof c K q ω (toE c K q χ x) = SXJ c K q χ ω (Jlo c K) x + SXJ c K q χ ω (Jhi c K) x := by
  have hs : ∀ (f : Fin (nn c K) → ℝ), ∑ j, f j = ∑ j ∈ Jlo c K, f j + ∑ j ∈ Jhi c K, f j := by
    intro f
    unfold Jlo Jhi
    rw [Finset.sum_filter_add_sum_filter_not]
  unfold SXof SXJ toE
  simp only
  have e1 : ∀ i, ∑ j, ((x.2.1 i j : ℤ) : ℝ) ^ 2 =
      ∑ j ∈ Jlo c K, ((x.2.1 i j : ℤ) : ℝ) ^ 2 + ∑ j ∈ Jhi c K, ((x.2.1 i j : ℤ) : ℝ) ^ 2 :=
    fun i => hs _
  have e2 : ∀ i, ∑ j, ((eC c K q χ x i j : ℤ) : ℝ) ^ 2 =
      ∑ j ∈ Jlo c K, ((eC c K q χ x i j : ℤ) : ℝ) ^ 2 + ∑ j ∈ Jhi c K, ((eC c K q χ x i j : ℤ) : ℝ) ^ 2 :=
    fun i => hs _
  simp only [e1, e2, Finset.sum_add_distrib]
  ring

theorem card_Jlo_add_Jhi : (Jlo c K).card + (Jhi c K).card = nn c K := by
  unfold Jlo Jhi
  rw [Finset.card_filter_add_card_filter_not]; simp

theorem card_Jlo (hn : Even (nn c K)) : (Jlo c K).card = nn c K / 2 := by
  unfold Jlo
  have : (Finset.univ.filter fun j : Fin (nn c K) => (j : ℕ) < nn c K / 2) =
      Finset.univ.image (Fin.castLE (Nat.div_le_self _ 2) : Fin (nn c K / 2) → Fin (nn c K)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h; exact ⟨⟨j, h⟩, by ext; rfl⟩
    · rintro ⟨i, rfl⟩; exact i.2
  rw [this, Finset.card_image_of_injective _ (Fin.castLE_injective _)]; simp

theorem card_Jhi (hn : Even (nn c K)) : (Jhi c K).card = nn c K / 2 := by
  have h1 := card_Jlo_add_Jhi c K
  have h2 := card_Jlo c K hn
  obtain ⟨r, hr⟩ := hn
  omega

end U12A8
