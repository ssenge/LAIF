import Mathlib
import CycA
import CycC
import U12A1_Defs
import U12XT11_NTRU
import U12Y2_Hyp
import U12Y2_Sub
import U12Y2_Prim
import U12Y2_Chain
import U12Y2_L115
import U12Y2_Rank2
import U12Y2_Ring
import U12Y2_Ntru
import U12Y2_NtruGram
import U12Y2_T11a

/-!
# Theorem 11(c) in oracle form

For `z = (f, g)` in the NTRU lattice `M_h` with `u = f f̄ + g ḡ`, the lattice `R z` has normalized
determinant `ν_c Nm(u)^(1/(2n))`; when `Nm(u)^(1/n) < q` it is denser than `M_h`, the canonical
filtration of `M_h` has two terms and the first one contains `z`.
-/

open CycA U12A1 Polynomial U12L19 Matrix

set_option linter.unusedSectionVars false

namespace U12Y2

section Sub

variable {L : EucLat} {c k : ℕ} (M : ModLat L c k) {F : Submodule ℤ L.Λ} (hF : Stable M F)
  {k' : ℕ} (hr : Module.finrank ℤ F = k' * Nat.totient c)

theorem subMod_pow (i : ℕ) (x : F) :
    ((((subMod M hF hr).ζ ^ i) x : F) : L.Λ) = (M.ζ ^ i) (x : L.Λ) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    show ((zetaF M hF (((subMod M hF hr).ζ ^ i) x) : F) : L.Λ) = _
    rw [show ((zetaF M hF (((subMod M hF hr).ζ ^ i) x) : F) : L.Λ) =
      M.ζ ((((subMod M hF hr).ζ ^ i) x : F) : L.Λ) from rfl, ih]

theorem img_Rz (z : F) : img L F (Rz (subMod M hF hr) z) = Rz M (z : L.Λ) := by
  unfold img Rz
  rw [Submodule.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, (subMod_pow M hF hr i z).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, subMod_pow M hF hr i z⟩

end Sub

variable {K : Type} [Field K] [CharZero K] {c : ℕ} [NeZero c] [IsCyclotomicExtension {c} ℚ K]
  [NumberField K] {ζ : K} (hζ : IsPrimitiveRoot ζ c)
include hζ

theorem detSq_REuc : detSq (REuc hζ) ⊤ = CycC.nu c ^ (2 * Nat.totient c) := by
  have h := nd_REuc hζ
  have hpos := detSq_pos (REuc hζ) ⊤
  have hrk : rkL (REuc hζ) ⊤ = Nat.totient c := by
    rw [rkL_top]; exact finrank_R hζ
  unfold nd at h
  rw [hrk] at h
  rw [← h, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
  have : (1 / (2 * (Nat.totient c : ℝ))) * ((2 * Nat.totient c : ℕ) : ℝ) = 1 := by
    have hφ : 0 < Nat.totient c := Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne c))
    push_cast; field_simp
  rw [this, Real.rpow_one]

theorem nd_Rz_sq {z : (Rsq hζ).Λ} (hz : z ≠ 0) :
    nd (Rsq hζ) (Rz (Msq hζ) z) =
      CycC.nu c * (((Algebra.norm ℚ (uOf hζ z) : ℚ) : ℝ)) ^ (1 / (2 * (Nat.totient c : ℝ))) := by
  have hc : 0 < c := Nat.pos_of_ne_zero (NeZero.ne c)
  have hnu : 0 < CycC.nu c := by rw [← nd_REuc hζ]; exact nd_pos _ _
  have hNm : 0 ≤ ((Algebra.norm ℚ (uOf hζ z) : ℚ) : ℝ) := by
    rw [norm_uOf]; exact Finset.prod_nonneg fun σ _ => Dw_nonneg hζ z σ
  unfold nd
  rw [show rkL (Rsq hζ) (Rz (Msq hζ) z) = Nat.totient c from finrank_Rz_eq (Msq hζ) hc hz,
    detSq_Rz hζ hz, detSq_REuc hζ, Real.mul_rpow hNm (by positivity), mul_comm]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnu.le]
  have hφ : 0 < Nat.totient c := Nat.totient_pos.2 hc
  have : ((2 * Nat.totient c : ℕ) : ℝ) * (1 / (2 * (Nat.totient c : ℝ))) = 1 := by
    push_cast; field_simp
  rw [this, Real.rpow_one]

/-- The vector of `ℤ[ζ]^2` underlying a vector of the NTRU lattice. -/
@[reducible] def zv (q : ℕ) (h : ↥(Rd c c ζ)) (z : (ntruLat hζ q h).Λ) : (Rsq hζ).Λ :=
  Subtype.val (show ↥(ntruSub hζ q h) from z)

theorem nd_Rz_ntru {q : ℕ} (hq : 0 < q) (h : ↥(Rd c c ζ)) {z : (ntruLat hζ q h).Λ}
    (hz : z ≠ 0) :
    nd (ntruLat hζ q h) (Rz (ntruMod hζ hq h) z) =
      CycC.nu c * (((Algebra.norm ℚ (uOf hζ (zv hζ q h z)) : ℚ) : ℝ)) ^
        (1 / (2 * (Nat.totient c : ℝ))) := by
  have hz' : zv hζ q h z ≠ 0 := fun h0 => hz (Subtype.ext h0)
  rw [← nd_Rz_sq hζ hz', ← img_Rz (Msq hζ) (ntru_stable hζ q h) _ z, nd_img]
  rfl

/-- Theorem 11(c) in oracle form. -/
theorem theorem11c (hU : CanonUnique) (h112 : Cor112aSemi) (h105 : L105Idx)
    {CF : FiltOracle} (hCF : IsCanonFilt CF) {q : ℕ} (hq : 0 < q) (h : ↥(Rd c c ζ))
    (z : (ntruLat hζ q h).Λ) (hz : z ≠ 0)
    (hcond : (((Algebra.norm ℚ (uOf hζ (zv hζ q h z)) : ℚ) : ℝ)) ^ (1 / (Nat.totient c : ℝ)) < q ∨
      (CycC.nu c ≤ 1 ∧
        Real.sqrt (((ntruLat hζ q h).B z z : ℚ) : ℝ) < CycC.nu c * (q : ℝ) ^ (1 / (2 : ℝ)))) :
    nd (ntruLat hζ q h) ⊤ = CycC.nu c * (q : ℝ) ^ (1 / (2 : ℝ)) ∧
    detSq (Rsq hζ) (Rz (Msq hζ) (zv hζ q h z)) =
      ((Algebra.norm ℚ (uOf hζ (zv hζ q h z)) : ℚ) : ℝ) * CycC.nu c ^ (2 * Nat.totient c) ∧
    nd (ntruLat hζ q h) (Rz (ntruMod hζ hq h) z) < nd (ntruLat hζ q h) ⊤ ∧
    ∃ Lx, rank2Out CF (ntruLat hζ q h) = some Lx ∧ Line (ntruMod hζ hq h) Lx ∧ z ∈ Lx ∧
      nd (ntruLat hζ q h) Lx < nd (ntruLat hζ q h) ⊤ := by
  have hc : 0 < c := Nat.pos_of_ne_zero (NeZero.ne c)
  have hφ : 0 < Nat.totient c := Nat.totient_pos.2 hc
  have hnu : 0 < CycC.nu c := by rw [← nd_REuc hζ]; exact nd_pos _ _
  have hz' : zv hζ q h z ≠ 0 := fun h0 => hz (Subtype.ext h0)
  have hnd := nd_ntruLat hζ hq h
  have hNm : 0 ≤ ((Algebra.norm ℚ (uOf hζ (zv hζ q h z)) : ℚ) : ℝ) := by
    rw [norm_uOf]; exact Finset.prod_nonneg fun σ _ => Dw_nonneg hζ _ σ
  have hfield : (((Algebra.norm ℚ (uOf hζ (zv hζ q h z)) : ℚ) : ℝ)) ^ (1 / (Nat.totient c : ℝ)) <
      q := by
    rcases hcond with h1 | ⟨hν1, h2⟩
    · exact h1
    · -- reindex the embeddings by `Fin φ`
      let e : Fin (Nat.totient c) ≃ (K →ₐ[ℚ] ℂ) :=
        (Fintype.equivFinOfCardEq (card_emb hζ)).symm
      have hsum : ∀ g : (K →ₐ[ℚ] ℂ) → ℝ, ∑ σ, g σ = ∑ j, g (e j) := fun g =>
        (Equiv.sum_comp e g).symm
      have hprod : ∀ g : (K →ₐ[ℚ] ℂ) → ℝ, ∏ σ, g σ = ∏ j, g (e j) := fun g =>
        (Equiv.prod_comp e g).symm
      rw [norm_uOf, hprod]
      refine U12XT11.norm_lt_imp hφ hnu hν1 (Nat.cast_nonneg q) (fun j => Dw hζ (zv hζ q h z) (e j))
        (fun j => Dw_nonneg hζ _ _) ?_
      have := sq_len hζ (zv hζ q h z)
      rw [hsum] at this
      have h3 : (((ntruLat hζ q h).B z z : ℚ) : ℝ) =
          (∑ j, Dw hζ (zv hζ q h z) (e j)) / (Nat.totient c : ℝ) := by
        rw [show ((ntruLat hζ q h).B z z : ℚ) = (Rsq hζ).B (zv hζ q h z) (zv hζ q h z) from rfl,
          this]
        ring
      rwa [h3] at h2
  have hlt : nd (ntruLat hζ q h) (Rz (ntruMod hζ hq h) z) < nd (ntruLat hζ q h) ⊤ := by
    rw [nd_Rz_ntru hζ hq h hz, hnd]
    have := U12XT11.nd_Rz_lt hφ hnu (Nat.cast_nonneg q) hNm hfield
    exact this
  refine ⟨hnd, detSq_Rz hζ hz' |>.trans (by rw [detSq_REuc hζ]), hlt, ?_⟩
  obtain ⟨hb1, hb2, hb3⟩ := theorem11b hU h112 h105 hCF (ntruMod hζ hq h) hc
  have hsome : ∃ Lx, rank2Out CF (ntruLat hζ q h) = some Lx := by
    by_contra hno
    have hnone : rank2Out CF (ntruLat hζ q h) = none := by
      cases hr : rank2Out CF (ntruLat hζ q h) with
      | none => rfl
      | some Lx => exact absurd ⟨Lx, hr⟩ hno
    have hsem := hb1.1 hnone
    have hline := line_sat_Rz (ntruMod hζ hq h) hc hz
    have h1 := hb2 hsem _ hline
    have h2 := nd_sat_Rz_le h105 (ntruMod hζ hq h) z
    linarith
  obtain ⟨Lx, hLx⟩ := hsome
  obtain ⟨hl, hlt2, _, _, hzz⟩ := hb3 Lx hLx
  refine ⟨Lx, hLx, hl, hzz z hz ?_, hlt2⟩
  have hndL := nd_pos (ntruLat hζ q h) Lx
  have hndT := nd_pos (ntruLat hζ q h) ⊤
  rw [lt_div_iff₀ hndL]
  nlinarith

end U12Y2
