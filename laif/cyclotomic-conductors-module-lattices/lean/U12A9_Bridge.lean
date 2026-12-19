import Mathlib
import U12A1_Defs
import U12A2_Main
import U12A4_Main
import U12A8_Space

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false

/-!
# Bridges between concrete cyclotomic lattices, Gaussian masses, and norms

Connects the concrete module lattices of `U12A2` (`subLat`, `idealLat`, `LamA`, `omegaWt`),
the Gaussian mass functions `U12A4.massA` and `U12A4.massIdeal`, the uniform matrix measures
`U12A4.μA` and `U12A8.μA`, and the Hermitian norm `U12A8.Nrm` with `U12L19.form`.
-/

open scoped NumberField
open CycA U12A1 NumberField RingOfIntegers MeasureTheory Matrix

namespace U12A9

section ConcreteLattices

variable (c : ℕ) [NeZero c] (K : Type) [Field K] [NumberField K]
  [IsCyclotomicExtension {c} ℚ K] (q : ℕ) [NeZero q]

/-- The concrete weighted `q`-ary module lattice `Λ_A^ω` on `U12A2.LamA q A` with weights
`U12A2.omegaWt d m ω2`. -/
noncomputable def concreteLatA {d m : ℕ} (ω2 : ℚ) (hω2 : 0 < ω2)
    (A : Matrix (Fin m) (Fin d) (U12A4.Rq K q)) : EucLat :=
  U12A2.subLat c K (U12A2.LamA q A) (U12A2.omegaWt d m ω2) (U12A2.omegaWt_pos d m hω2)

/-- The concrete ideal lattice family `a ↦ idealLat c K a ha` on nonzero ideals `a` of `𝓞 K`
(defaulting to the unit ideal `⊤` when `a = ⊥`). -/
noncomputable def concreteIdealLat (a : Ideal (𝓞 K)) : EucLat :=
  open Classical in
  if ha : a ≠ ⊥ then U12A2.idealLat c K a ha else U12A2.idealLat c K ⊤ top_ne_bot

theorem concreteIdealLat_of_ne_bot {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) :
    concreteIdealLat c K a = U12A2.idealLat c K a ha := by
  simp [concreteIdealLat, ha]

/-- The concrete `U12A8.LatIface` built from `U12A2.subLat`, `U12A2.LamA`, `U12A2.omegaWt`,
`U12A1.nd`, and `U12A1.ndmin`. -/
noncomputable def concreteLatIface (d m : ℕ) (ω2 : ℚ) (hω2 : 0 < ω2) :
    U12A8.LatIface K q d m where
  LatA := fun A => concreteLatA c K q ω2 hω2 A
  pt := fun A p =>
    ⟨Fin.append p.1.1 p.1.2, (U12A2.mem_LamA_iff q A _).2 fun j => by
      simpa [Fin.append_left, Fin.append_right, Matrix.mulVec, dotProduct] using p.2 j⟩
  nd := fun A D => U12A1.nd (concreteLatA c K q ω2 hω2 A) D
  ndmin := fun A => U12A1.ndmin (concreteLatA c K q ω2 hω2 A)

/-- The equivalence between pairs `(x, y) ∈ R^d × R^m` satisfying `A x ≡ y mod q` and points of
the lattice `Λ_A^ω`. -/
noncomputable def lamAPairEquiv {d m : ℕ} (A : Matrix (Fin m) (Fin d) (U12A4.Rq K q))
    (ω2 : ℚ) (hω2 : 0 < ω2) :
    {p : (Fin d → 𝓞 K) × (Fin m → 𝓞 K) //
        A.mulVec (fun i => Ideal.Quotient.mk (U12L13.qI K q) (p.1 i)) =
          fun j => Ideal.Quotient.mk (U12L13.qI K q) (p.2 j)} ≃
      (⊤ : Set (U12A2.subLat c K (U12A2.LamA q A) (U12A2.omegaWt d m ω2)
        (U12A2.omegaWt_pos d m hω2)).Λ) where
  toFun p :=
    ⟨⟨Fin.append p.1.1 p.1.2, (U12A2.mem_LamA_iff q A _).2 fun j => by
      have hj := congrFun p.2 j
      simpa [Fin.append_left, Fin.append_right, Matrix.mulVec, dotProduct] using hj.symm⟩,
      Set.mem_univ _⟩
  invFun v :=
    ⟨(fun i => v.1.1 (Fin.castAdd m i), fun j => v.1.1 (Fin.natAdd d j)), funext fun j => by
      have hj := (U12A2.mem_LamA_iff q A v.1.1).1 v.1.2 j
      simpa [Matrix.mulVec, dotProduct] using hj.symm⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · funext i; exact Fin.append_left p.1.1 p.1.2 i
    · funext j; exact Fin.append_right p.1.1 p.1.2 j
  right_inv v := by
    apply Subtype.ext
    apply Subtype.ext
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · exact Fin.append_left _ _ i
    · exact Fin.append_right _ _ j

private lemma lamAPairEquiv_val {d m : ℕ} (A : Matrix (Fin m) (Fin d) (U12A4.Rq K q))
    (ω2 : ℚ) (hω2 : 0 < ω2)
    (p : {p : (Fin d → 𝓞 K) × (Fin m → 𝓞 K) //
        A.mulVec (fun i => Ideal.Quotient.mk (U12L13.qI K q) (p.1 i)) =
          fun j => Ideal.Quotient.mk (U12L13.qI K q) (p.2 j)}) :
    (lamAPairEquiv c K q A ω2 hω2 p).1.1 = Fin.append p.1.1 p.1.2 :=
  rfl

private lemma subLat_omegaWt_B_eq {d m : ℕ} (A : Matrix (Fin m) (Fin d) (U12A4.Rq K q))
    (ω2 : ℚ) (hω2 : 0 < ω2)
    (v : (U12A2.subLat c K (U12A2.LamA q A) (U12A2.omegaWt d m ω2)
      (U12A2.omegaWt_pos d m hω2)).Λ)
    (x : Fin d → 𝓞 K) (y : Fin m → 𝓞 K) (hv : v.1 = Fin.append x y) :
    ((U12A2.subLat c K (U12A2.LamA q A) (U12A2.omegaWt d m ω2)
      (U12A2.omegaWt_pos d m hω2)).B v v : ℝ) =
      (ω2 : ℝ) * ∑ i : Fin d, (U12L19.form c K (x i : K) (x i : K) : ℝ) +
        ∑ j : Fin m, (U12L19.form c K (y j : K) (y j : K) : ℝ) := by
  have hq : (U12A2.subLat c K (U12A2.LamA q A) (U12A2.omegaWt d m ω2)
      (U12A2.omegaWt_pos d m hω2)).B v v =
      ω2 * ∑ i : Fin d, U12L19.form c K (x i : K) (x i : K) +
        ∑ j : Fin m, U12L19.form c K (y j : K) (y j : K) := by
    rw [U12A2.subLat_B, hv, Fin.sum_univ_add]
    simp only [U12A2.omegaWt_castAdd, U12A2.omegaWt_natAdd, Fin.append_left,
      Fin.append_right, one_mul, ← Finset.mul_sum]
  rw [hq]
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_sum]

/-- Bridge for the `q`-ary lattice Gaussian mass: `U12A4.massA` coincides with `U12A1.rho` on
`subLat c K (LamA q A) (omegaWt d m ω2) _`. -/
theorem massA_eq_rho {d m : ℕ} (A : Matrix (Fin m) (Fin d) (U12A4.Rq K q))
    (ω2 : ℚ) (hω2 : 0 < ω2) (lam : ℝ) :
    U12A4.massA c K q A (ω2 : ℝ) lam =
      U12A1.rho (U12A2.subLat c K (U12A2.LamA q A) (U12A2.omegaWt d m ω2)
        (U12A2.omegaWt_pos d m hω2)) lam ⊤ := by
  unfold U12A4.massA U12A1.rho
  rw [← Equiv.tsum_eq (lamAPairEquiv c K q A ω2 hω2)]
  refine tsum_congr fun p => ?_
  rw [subLat_omegaWt_B_eq c K q A ω2 hω2 (lamAPairEquiv c K q A ω2 hω2 p).1
    p.1.1 p.1.2 (lamAPairEquiv_val c K q A ω2 hω2 p)]

/-- The equivalence between elements of an ideal `a` of `𝓞 K` and points of `idealLat c K a ha`. -/
def idealPointEquiv (a : Ideal (𝓞 K)) (ha : a ≠ ⊥) :
    ↥a ≃ (⊤ : Set (U12A2.idealLat c K a ha).Λ) where
  toFun x := ⟨⟨fun _ => x.1, fun _ _ => x.2⟩, Set.mem_univ _⟩
  invFun v := ⟨v.1.1 0, v.1.2 0 (Set.mem_univ 0)⟩
  left_inv _ := Subtype.ext rfl
  right_inv v := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    rw [Subsingleton.elim i 0]

/-- Bridge for the ideal Gaussian mass: `U12A4.massIdeal` coincides with `U12A1.rho` on
`idealLat c K a ha`. -/
theorem massIdeal_eq_rho (a : Ideal (𝓞 K)) (ha : a ≠ ⊥) (lam : ℝ) :
    U12A4.massIdeal c K a lam = U12A1.rho (U12A2.idealLat c K a ha) lam ⊤ := by
  unfold U12A4.massIdeal U12A1.rho
  rw [← Equiv.tsum_eq (idealPointEquiv c K a ha)]
  refine tsum_congr fun x => ?_
  rw [U12A2.idealLat_B]
  rfl

/-- Identification of the normalized determinant of `Λ_A^ω` with `ν_c · λ_q`. -/
theorem nd_LamA_eq {d m : ℕ} (hd : 0 < d + m) (hq : 0 < q)
    (A : Matrix (Fin m) (Fin d) (U12A4.Rq K q)) (ω2 : ℚ) (hω2 : 0 < ω2) :
    U12A1.nd (U12A2.subLat c K (U12A2.LamA q A) (U12A2.omegaWt d m ω2)
      (U12A2.omegaWt_pos d m hω2)) ⊤ =
    CycC.nu c * U12XT10.lamq (Real.sqrt (ω2 : ℝ)) q d m (d + m) :=
  U12A2.nd_LamA c K hd q hq A ω2 hω2

/-- Equality of the two uniform matrix measures `U12A4.μA` and `U12A8.μA`. -/
theorem muA_eq (d m : ℕ) : U12A4.μA K q d m = U12A8.μA K q d m := by
  unfold U12A4.μA U12A8.μA
  congr 1

/-- Identification of `U12A8.Nrm` with the rational Hermitian form `U12L19.form`. -/
theorem Nrm_eq_form (x : 𝓞 K) :
    U12A8.Nrm K x = ((U12L19.form c K (x : K) (x : K) : ℚ) : ℝ) := by
  unfold U12A8.Nrm
  rw [U12L19.form_self_real c K (x : K), one_div, inv_mul_eq_div]
  have hsum : ∑ φ : K →+* ℂ, ‖φ (x : K)‖ ^ 2 = ∑ τ : K →ₐ[ℚ] ℂ, ‖τ (x : K)‖ ^ 2 :=
    Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ) _ _ fun _ => rfl
  have hcard : Fintype.card (K →+* ℂ) = Module.finrank ℚ K := by
    rw [Fintype.card_congr (RingHom.equivRatAlgHom K ℂ), AlgHom.card ℚ K ℂ]
  rw [hsum, hcard]

/-- The Hermitian form of `1 ∈ K` equals `1`. -/
theorem form_one_one : ((U12L19.form c K 1 1 : ℚ) : ℝ) = 1 := by
  rw [U12L19.form_self_real c K 1]
  simp only [map_one, norm_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, AlgHom.card ℚ K ℂ]
  have hfin : (0 : ℝ) < Module.finrank ℚ K := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  exact one_div_mul_cancel hfin.ne'

end ConcreteLattices

end U12A9
