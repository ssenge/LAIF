import Mathlib
import CycA
import CycC
import U12A1_Defs
import U12L19_RdLat
import U12Y2_Sub
import U12Y2_Prim
import U12Y2_Hyp
import U12Y2_Chain
import U12Y2_L115
import U12Y2_Index

/-!
# The ring `ℤ[ζ]` as a module lattice: the power basis

The powers `ζ^i`, `i < φ(c)`, form a `ℤ`-basis of `ℤ[ζ]`; the squared covolume of `ℤ[ζ]` with the
form of the Setting is the Gram determinant of this basis.
-/

open CycA U12A1 Polynomial U12L19

set_option linter.unusedSectionVars false

namespace U12Y2

variable {K : Type} [Field K] [CharZero K] {c : ℕ} [NeZero c] [IsCyclotomicExtension {c} ℚ K]
  [NumberField K] {ζ : K} (hζ : IsPrimitiveRoot ζ c)
include hζ

/-- The ring `ℤ[ζ]` as a Euclidean lattice. -/
noncomputable abbrev REuc : EucLat := RdEuc hζ (dvd_refl c)

/-- The multiplication by `ζ` on `ℤ[ζ]`. -/
noncomputable abbrev RMod : ModLat (REuc hζ) c 1 := RdMod hζ (dvd_refl c)

theorem RMod_zeta_pow (i : ℕ) (x : ↥(Rd c c ζ)) :
    ((RMod hζ).ζ ^ i) x = ((xiR ζ c c) ^ i : ↥(Rd c c ζ)) * x := by
  show ((LinearMap.mulLeft ℤ (xiR ζ c c)) ^ i) x = _
  rw [LinearMap.pow_mulLeft]; rfl

theorem RMod_zeta_aeval (p : ℤ[X]) (x : ↥(Rd c c ζ)) :
    aeval (RMod hζ).ζ p x = (aeval (xiR ζ c c) p : ↥(Rd c c ζ)) * x := by
  have := Polynomial.aeval_algHom_apply (Algebra.lmul ℤ ↥(Rd c c ζ)) (xiR ζ c c) p
  show (aeval (LinearMap.mulLeft ℤ (xiR ζ c c)) p) x = _
  have h2 : (LinearMap.mulLeft ℤ (xiR ζ c c)) = Algebra.lmul ℤ ↥(Rd c c ζ) (xiR ζ c c) := rfl
  rw [h2, this]; rfl

/-- The unit of `ℤ[ζ]` as a vector of the lattice. -/
noncomputable def oneR : (REuc hζ).Λ := (1 : ↥(Rd c c ζ))

theorem xi_span : ⊤ ≤ Rz (RMod hζ) (oneR hζ) := by
  intro (x' : ↥(Rd c c ζ)) _
  have hx : (x' : K) ∈ Algebra.adjoin ℤ {ζ ^ (c / c)} := x'.2
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨p, hp⟩ := hx
  have hxe : x' = aeval (xiR ζ c c) p := by
    apply Subtype.ext
    have := Polynomial.aeval_algHom_apply (Rd c c ζ).val (xiR ζ c c) p
    rw [← hp]
    exact this
  have hmem := mem_of_zeta_stable (RMod hζ) (Rz (RMod hζ) (oneR hζ)) (Rz_stable (RMod hζ) _) p
    (oneR hζ) (mem_Rz_self (RMod hζ) _)
  rw [oneR, RMod_zeta_aeval, mul_one] at hmem
  rw [hxe]
  exact hmem

theorem xi_span' : ⊤ ≤ Submodule.span ℤ
    (Set.range fun i : Fin (Nat.totient c) => ((xiR ζ c c) ^ (i : ℕ) : ↥(Rd c c ζ))) := by
  refine (xi_span hζ).trans ?_
  rw [Rz_eq_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  refine ⟨i, ?_⟩
  have h := RMod_zeta_pow hζ (i : ℕ) (1 : ↥(Rd c c ζ))
  rw [mul_one] at h
  exact h.symm

theorem finrank_R : Module.finrank ℤ ↥(Rd c c ζ) = Nat.totient c := finrank_Rd hζ (dvd_refl c)

theorem xi_li : LinearIndependent ℤ
    (fun i : Fin (Nat.totient c) => ((xiR ζ c c) ^ (i : ℕ) : ↥(Rd c c ζ))) := by
  haveI := Fd_numberField hζ (dvd_refl c)
  exact linearIndependent_of_top_le_span_of_card_eq_finrank (xi_span' hζ)
    (by rw [Fintype.card_fin, finrank_R hζ])

/-- The power basis of `ℤ[ζ]`. -/
noncomputable def xiB : Module.Basis (Fin (Nat.totient c)) ℤ ↥(Rd c c ζ) :=
  Module.Basis.mk (xi_li hζ) (xi_span' hζ)

theorem xiB_apply (i : Fin (Nat.totient c)) :
    xiB hζ i = ((xiR ζ c c) ^ (i : ℕ) : ↥(Rd c c ζ)) := by
  simp [xiB]

/-- The normalized determinant of `ℤ[ζ]` is `ν_c`. -/
theorem nd_REuc : nd (REuc hζ) ⊤ = CycC.nu c := by
  haveI := Fd_numberField hζ (dvd_refl c)
  have h := nd_RdGramDet hζ (dvd_refl c)
  have hdS : detSq (REuc hζ) ⊤ = (((RdGramDet hζ (dvd_refl c) : ℚ)) : ℝ) := by
    rw [detSq_eq_gram_det (REuc hζ) ⊤ ((RdBasis hζ (dvd_refl c)).map (Submodule.topEquiv (R := ℤ) (M := (REuc hζ).Λ)).symm)]
    rfl
  have hpos := detSq_pos (REuc hζ) ⊤
  rw [hdS] at hpos
  have hrk : rkL (REuc hζ) ⊤ = Module.finrank ℤ ↥(Rd c c ζ) := finrank_top ℤ (REuc hζ).Λ
  rw [← h]
  unfold nd ndOfGram
  rw [hrk, hdS, Real.sqrt_eq_rpow, ← Real.rpow_mul hpos.le]
  congr 1
  have : (Module.finrank ℤ ↥(Rd c c ζ) : ℝ) ≠ 0 := by
    rw [finrank_R hζ]; exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne c))).ne'
  field_simp

end U12Y2
