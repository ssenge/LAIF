import Mathlib
import CycA
import CycC
import U12A1_Defs
import U12L19_RdLat
import U12XT11_NTRU
import U12Y2_Sub
import U12Y2_Prim
import U12Y2_Hyp
import U12Y2_Chain
import U12Y2_L115
import U12Y2_Index
import U12Y2_Prod
import U12Y2_Ring
import U12Y2_Rank2

/-!
# Theorem 11(c): the NTRU lattice

`ntruLat c ζ q h` is the sublattice `{(u, v) ∈ ℤ[ζ]^2 | v ≡ u h mod q}` of the orthogonal sum of
two copies of `ℤ[ζ]`, a module lattice of rank two with index `q^n` in `ℤ[ζ]^2`.
-/

open CycA U12A1 Polynomial U12L19

set_option linter.unusedSectionVars false

namespace U12Y2

variable {K : Type} [Field K] [CharZero K] {c : ℕ} [NeZero c] [IsCyclotomicExtension {c} ℚ K]
  [NumberField K] {ζ : K} (hζ : IsPrimitiveRoot ζ c)

/-- Two copies of `ℤ[ζ]`. -/
noncomputable abbrev Rsq : EucLat := prodEuc (REuc hζ) (REuc hζ)

/-- The diagonal multiplication by `ζ` on `ℤ[ζ]^2`. -/
noncomputable abbrev Msq : ModLat (Rsq hζ) c 2 := prodMod (RMod hζ) (RMod hζ)

/-- The identification of the vectors of the lattice `ℤ[ζ]` with elements of the ring. -/
@[reducible] def toR (x : (REuc hζ).Λ) : ↥(Rd c c ζ) := x

/-- The subgroup `q ℤ[ζ]`. -/
noncomputable def qR (q : ℕ) : AddSubgroup ↥(Rd c c ζ) := (nsmulAddMonoidHom (α := ↥(Rd c c ζ)) q).range

/-- The map `(u, v) ↦ [v - u h]` to `ℤ[ζ] / q ℤ[ζ]`. -/
noncomputable def ntruMap (q : ℕ) (h : ↥(Rd c c ζ)) :
    (↥(Rd c c ζ) × ↥(Rd c c ζ)) →+ (↥(Rd c c ζ) ⧸ qR (ζ := ζ) q) :=
  (QuotientAddGroup.mk' (qR (ζ := ζ) q)).comp
    (AddMonoidHom.snd _ _ - (AddMonoidHom.mulRight h).comp (AddMonoidHom.fst _ _))

/-- The sublattice `{(u, v) | v ≡ u h mod q}` of `ℤ[ζ]^2`. -/
noncomputable def ntruSub (q : ℕ) (h : ↥(Rd c c ζ)) : Submodule ℤ (Rsq hζ).Λ :=
  (ntruMap (ζ := ζ) q h).ker.toIntSubmodule

theorem mem_ntruSub (q : ℕ) (h : ↥(Rd c c ζ)) (p : (Rsq hζ).Λ) :
    p ∈ ntruSub hζ q h ↔
      ∃ r : ↥(Rd c c ζ), toR hζ p.2 - toR hζ p.1 * h = q • r := by
  show ntruMap (ζ := ζ) q h p = 0 ↔ _
  have e : ntruMap (ζ := ζ) q h p =
      ((toR hζ p.2 - toR hζ p.1 * h : ↥(Rd c c ζ)) : ↥(Rd c c ζ) ⧸ qR (ζ := ζ) q) := rfl
  rw [e, QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨r, hr⟩; exact ⟨r, hr.symm⟩
  · rintro ⟨r, hr⟩; exact ⟨r, hr.symm⟩

theorem ntru_stable (q : ℕ) (h : ↥(Rd c c ζ)) : Stable (Msq hζ) (ntruSub hζ q h) := by
  intro p hp
  obtain ⟨r, hr⟩ := (mem_ntruSub hζ q h p).1 hp
  refine (mem_ntruSub hζ q h _).2 ⟨(xiR ζ c c) * r, ?_⟩
  have e1 : toR hζ ((Msq hζ).ζ p).2 = (xiR ζ c c) * toR hζ p.2 := rfl
  have e2 : toR hζ ((Msq hζ).ζ p).1 = (xiR ζ c c) * toR hζ p.1 := rfl
  rw [e1, e2]
  calc (xiR ζ c c) * toR hζ p.2 - (xiR ζ c c) * toR hζ p.1 * h
      = (xiR ζ c c) * (toR hζ p.2 - toR hζ p.1 * h) := by ring
    _ = (xiR ζ c c) * (q • r) := by rw [hr]
    _ = q • ((xiR ζ c c) * r) := by rw [mul_smul_comm]

theorem ntru_torsion (q : ℕ) (h : ↥(Rd c c ζ)) (y : (Rsq hζ).Λ) : q • y ∈ ntruSub hζ q h := by
  refine (mem_ntruSub hζ q h _).2 ⟨toR hζ y.2 - toR hζ y.1 * h, ?_⟩
  have e1 : toR hζ (q • y).2 = q • toR hζ y.2 := rfl
  have e2 : toR hζ (q • y).1 = q • toR hζ y.1 := rfl
  rw [e1, e2, smul_sub, smul_mul_assoc]

theorem finrank_ntruSub {q : ℕ} (hq : 0 < q) (h : ↥(Rd c c ζ)) :
    Module.finrank ℤ (ntruSub hζ q h) = 2 * Nat.totient c := by
  have := finrank_eq_of_torsion (X := ntruSub hζ q h) (Y := ⊤) le_top
    (fun y _ => ⟨q, hq, ntru_torsion hζ q h y⟩)
  rw [this, finrank_top]
  exact (Msq hζ).rank

/-- The NTRU lattice `{(u, v) ∈ ℤ[ζ]^2 | v ≡ u h mod q}` with the form of the Setting. -/
noncomputable def ntruLat (q : ℕ) (h : ↥(Rd c c ζ)) : EucLat := subEuc (Rsq hζ) (ntruSub hζ q h)

/-- The module lattice structure of the NTRU lattice, of rank two over `ℤ[ζ]`. -/
noncomputable def ntruMod {q : ℕ} (hq : 0 < q) (h : ↥(Rd c c ζ)) :
    ModLat (ntruLat hζ q h) c 2 :=
  subMod (Msq hζ) (ntru_stable hζ q h) (by rw [finrank_ntruSub hζ hq h])

theorem card_quot_ntru (q : ℕ) (h : ↥(Rd c c ζ)) :
    Nat.card ((Rsq hζ).Λ ⧸ ntruSub hζ q h) = q ^ Nat.totient c := by
  have hsurj : Function.Surjective (ntruMap (ζ := ζ) q h) := by
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H a =>
      refine ⟨((0 : ↥(Rd c c ζ)), a), ?_⟩
      show QuotientAddGroup.mk (a - 0 * h) = _
      rw [zero_mul, sub_zero]
  have h1 : Nat.card ((Rsq hζ).Λ ⧸ ntruSub hζ q h) = (ntruMap (ζ := ζ) q h).ker.index := rfl
  have h2 := Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective (ntruMap (ζ := ζ) q h)
    hsurj).toEquiv
  have h3 : Nat.card (↥(Rd c c ζ) ⧸ qR (ζ := ζ) q) = q ^ Nat.totient c := by
    have := AddSubgroup.index_range_nsmul (REuc hζ).Λ q
    have hr : Module.finrank ℤ (REuc hζ).Λ = Nat.totient c := finrank_R hζ
    rw [hr] at this
    exact this
  rw [h1, AddSubgroup.index, h2, h3]

theorem detSq_Rsq : detSq (Rsq hζ) ⊤ = (CycC.nu c ^ (2 * Nat.totient c)) ^ 2 := by
  rw [detSq_prod]
  have hφ : 0 < Nat.totient c := Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne c))
  have hD : detSq (REuc hζ) ⊤ = CycC.nu c ^ (2 * Nat.totient c) := by
    have h := nd_REuc hζ
    have hpos := detSq_pos (REuc hζ) ⊤
    have hrk : rkL (REuc hζ) ⊤ = Nat.totient c := by
      rw [rkL_top]; exact finrank_R hζ
    unfold nd at h
    rw [hrk] at h
    rw [← h, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    have : (1 / (2 * (Nat.totient c : ℝ))) * ((2 * Nat.totient c : ℕ) : ℝ) = 1 := by
      push_cast; field_simp
    rw [this, Real.rpow_one]
  rw [hD]; ring

theorem nd_ntruLat {q : ℕ} (hq : 0 < q) (h : ↥(Rd c c ζ)) :
    nd (ntruLat hζ q h) ⊤ = CycC.nu c * (q : ℝ) ^ (1 / (2 : ℝ)) := by
  have hφ : 0 < Nat.totient c := Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne c))
  have hnu : 0 < CycC.nu c := by rw [← nd_REuc hζ]; exact nd_pos _ _
  have h1 : nd (ntruLat hζ q h) ⊤ = nd (Rsq hζ) (ntruSub hζ q h) := by
    have := nd_img (Rsq hζ) (ntruSub hζ q h) ⊤
    rw [img_top] at this
    exact this.symm
  have hrk : rkL (Rsq hζ) (ntruSub hζ q h) = 2 * Nat.totient c := finrank_ntruSub hζ hq h
  have hrkT : rkL (Rsq hζ) ⊤ = 2 * Nat.totient c := by rw [rkL_top]; exact (Msq hζ).rank
  have h2 := detSq_index (Rsq hζ) (ntruSub hζ q h) (by rw [hrk, hrkT])
  rw [card_quot_ntru, detSq_Rsq] at h2
  rw [h1]
  unfold nd
  rw [hrk, h2]
  have := U12XT11.nd_ntru (n := Nat.totient c) hφ hnu.le (Nat.cast_nonneg q)
  unfold U12XT11.ndOf at this
  have e : (((q ^ Nat.totient c : ℕ) : ℝ) ^ 2 * (CycC.nu c ^ (2 * Nat.totient c)) ^ 2) =
      ((q : ℝ) ^ Nat.totient c * CycC.nu c ^ (2 * Nat.totient c)) ^ 2 := by
    push_cast; ring
  rw [e]
  push_cast at this ⊢
  exact this

end U12Y2
