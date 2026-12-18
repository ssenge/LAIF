import Mathlib
import U12Q2_Defs
import U12Q2_Basic
import U12Q2_Lat
import U12Q2_Num
import U12Q2_Run
import U12Q2_Peel
import U12Q2_Pres

/-!
# DilateReduce for module lattices: the invariant is preserved by the calls of `Sub`
-/

open Finset InnerProductSpace Submodule

namespace U12Q2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma GSle_mono {B : ℕ → E} {r : ℕ} {X Y : ℝ} (h : GSle B r X) (hXY : X ≤ Y) : GSle B r Y :=
  fun i hi => (h i hi).trans hXY

/-- Data about the lattice at the first call. -/
lemma first_data {P : Par E} {Th : LatThy E} (H : Hyps P Th) {S : St E} (hI : Inv P Th S) :
    HasBasis (if S.fst then S.L1 else lat S.B S.r) ∧ Prim (if S.fst then S.L1 else lat S.B S.r) (lat P.B0 P.r0) ∧
    (S.ok → Ls P Th ≤ (if S.fst then S.L1 else lat S.B S.r)) ∧
    rk (if S.fst then S.L1 else lat S.B S.r) = (if S.fst then S.r1 else S.r) ∧
    S.r ≤ (if S.fst then S.r1 else S.r) ∧ (if S.fst then S.r1 else S.r) ≤ P.n := by
  cases hf : S.fst
  · obtain ⟨hJ0, hA, _⟩ := hI.nofst hf
    simp only [Bool.false_eq_true, if_false]
    have hprim := hI.prim
    rw [hA] at hprim
    have h1 : img (LinearEquiv.refl ℝ E).symm.toLinearMap (lat S.B S.r) = lat S.B S.r := img_refl _
    rw [h1] at hprim
    refine ⟨⟨S.B, S.r, hI.basis, rfl⟩, hprim, fun hok => ?_, rk_lat hI.basis, le_rfl, hI.r_le⟩
    have := (hI.smb hok).1
    rw [hA, img_refl] at this
    exact this
  · simpa using hI.fst1 hf

lemma G2_ge_Gc {P : Par E} {Th : LatThy E} (H : Hyps P Th) : Gc P ≤ G2 P :=
  Gc_le_G2 (by have := H.n2; omega) H.dpos

lemma inv_call_stop {P : Par E} {Th : LatThy E} (H : Hyps P Th) {S S' : St E} (hI : Inv P Th S)
    (hrun : S.st = Status.run) (hpre : S.pre = false)
    (stN : Status E) (hst : stN ≠ Status.run) (okN : Prop) (hok : okN → S.ok)
    (hS' : S' = { S with st := stN, calls := S.calls + 1, ok := okN, fst := true,
                         r1 := if S.fst then S.r1 else S.r,
                         L1 := if S.fst then S.L1 else lat S.B S.r }) : Inv P Th S' := by
  subst hS'
  have hFD := first_data H hI
  have hadm := hI.adm hrun hpre
  have hcr := hI.calls_run hrun
  refine ⟨hI.basis, hI.tst, hI.ainv, hI.prim, hI.gs0, ?_, fun h => absurd h hst, hI.J_le, hI.r_le,
    fun h => absurd h hst, fun _ => GSle_mono hadm.2.2 (G2_ge_Gc H), fun h => by simp at h,
    fun h => ?_, fun _ => ?_, fun _ hok' => ?_⟩
  · show S.calls + 1 ≤ S.J + 1; omega
  · exact (hI.smb (hok h))
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hFD
    exact ⟨a1, a2, fun h => a3 (hok h), a4, a5, a6⟩
  · show Th.det (if S.fst then S.L1 else lat S.B S.r) * (1.97 : ℝ) ^ S.J ≤
      Th.det (lat S.B S.r) * G2 P ^ ((if S.fst then S.r1 else S.r) - S.r)
    cases hf : S.fst
    · obtain ⟨hJ0, _, _⟩ := hI.nofst hf
      simp [hJ0]
    · simpa using hI.detInv hf (hok hok')

lemma inv_call_dil {P : Par E} {Th : LatThy E} (H : Hyps P Th) {S S' : St E} (hI : Inv P Th S)
    (hrun : S.st = Status.run) (hpre : S.pre = false) (a : E) (ha : a ≠ 0) (hJ : S.J < 3 * P.n ^ 2)
    (hS' : S' = { S with B := fun i => P.Dil (P.rnd a) (S.B i), A := S.A.trans (P.Dil (P.rnd a)),
                         J := S.J + 1, calls := S.calls + 1, pre := true, ok := S.ok ∧ OrthOK P Th (lat S.B S.r) a,
                         fst := true, r1 := if S.fst then S.r1 else S.r,
                         L1 := if S.fst then S.L1 else lat S.B S.r }) : Inv P Th S' := by
  subst hS'
  set D := P.Dil (P.rnd a) with hD
  obtain ⟨hcomm, hnorm, hdd⟩ := H.dil a ha
  have hFD := first_data H hI
  have hadm := hI.adm hrun hpre
  have hcr := hI.calls_run hrun
  have hMb : HasBasis (lat S.B S.r) := ⟨S.B, S.r, hI.basis, rfl⟩
  have hlatD : lat (fun i => D (S.B i)) S.r = img D.toLinearMap (lat S.B S.r) := (img_lat _ _ _).symm
  have hgsD : GSle (fun i => D (S.B i)) S.r (G2 P) := by
    intro i hi
    have h1 := H.f21map S.B S.r D.toLinearMap 2 hI.basis D.injective (by norm_num)
      (fun y => (hnorm y).2) i hi
    have h2 := hadm.2.2 i hi
    have h3 := G2_eq (P := P) (by have := H.n2; omega)
    have h4 := G2_ge_Gc H
    show gsn (fun j => D.toLinearMap (S.B j)) i ≤ G2 P
    linarith
  refine ⟨isBasis_comp D.injective hI.basis, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hI.r_le, fun _ h => by simp at h,
    fun _ => hgsD, fun h => by simp at h, fun hok => ?_, fun _ => ?_, fun hf hok => ?_⟩
  · intro x hx
    rw [hlatD] at hx ⊢
    obtain ⟨y, hy, rfl⟩ := mem_img.1 hx
    exact mem_img.2 ⟨P.T y, hI.tst y hy, (hcomm y).symm⟩
  · intro y
    show ‖S.A.symm (D.symm y)‖ ≤ ‖y‖
    refine (hI.ainv _).trans ?_
    have := (hnorm (D.symm y)).1
    rwa [show P.Dil (P.rnd a) (D.symm y) = y from D.apply_symm_apply y] at this
  · show Prim (img (S.A.trans D).symm.toLinearMap (lat (fun i => D (S.B i)) S.r)) _
    have : (S.A.trans D).symm.toLinearMap = S.A.symm.toLinearMap ∘ₗ D.symm.toLinearMap := rfl
    rw [this, img_comp, hlatD, img_symm_img]
    exact hI.prim
  · exact GSle_mono hgsD (le_max_right _ _)
  · show S.calls + 1 ≤ S.J + 1 + 1; omega
  · intro _; show S.calls + 1 = S.J + 1; omega
  · show S.J + 1 ≤ 3 * P.n ^ 2; omega
  · -- smb
    obtain ⟨hok1, hok2⟩ := hok
    have hS := hI.smb hok1
    have hsm := lam0_le H hI.J_le hS.2 hMb hS.1
    refine ⟨?_, ?_⟩
    · show img (D.toLinearMap ∘ₗ S.A.toLinearMap) (Ls P Th) ≤ lat (fun i => D (S.B i)) S.r
      rw [img_comp, hlatD]; exact img_le_img hS.1
    · intro y hy
      have hAy : S.A y ∈ span ℝ (img S.A.toLinearMap (Ls P Th) : Set E) := (span_img S.A _ _).2 (by simpa using hy)
      have hAy' : S.A y ∈ span ℝ (Th.sm (2 * (P.η * P.d)) (lat S.B S.r) : Set E) :=
        span_mono (fun z hz => hsm hz) hAy
      have h1 := (hdd (lat S.B S.r) hMb hI.tst hok2.2.2).1 (S.A y) hAy'
      have h2 := hS.2 y hy
      show ‖D (S.A y)‖ ^ 2 ≤ (1 + 0.07 / (P.n : ℝ) ^ 2) ^ (S.J + 1) * ‖y‖ ^ 2
      have hpos : (0 : ℝ) ≤ 1 + 0.07 / (P.n : ℝ) ^ 2 := by positivity
      calc ‖D (S.A y)‖ ^ 2 ≤ (1 + 0.07 / (P.n : ℝ) ^ 2) * ‖S.A y‖ ^ 2 := h1
        _ ≤ (1 + 0.07 / (P.n : ℝ) ^ 2) * ((1 + 0.07 / (P.n : ℝ) ^ 2) ^ S.J * ‖y‖ ^ 2) := by gcongr
        _ = _ := by rw [pow_succ]; ring
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hFD
    exact ⟨a1, a2, fun h => a3 h.1, a4, a5, a6⟩
  · obtain ⟨hok1, hok2⟩ := hok
    have hdet := (hdd (lat S.B S.r) hMb hI.tst hok2.2.2).2
    rw [← hlatD] at hdet
    show Th.det (if S.fst then S.L1 else lat S.B S.r) * (1.97 : ℝ) ^ (S.J + 1) ≤
      Th.det (lat (fun i => D (S.B i)) S.r) * G2 P ^ ((if S.fst then S.r1 else S.r) - S.r)
    have hG := G2_nonneg H
    cases hf' : S.fst
    · obtain ⟨hJ0, _, _⟩ := hI.nofst hf'
      simp only [Bool.false_eq_true, if_false, hJ0]
      simp only [Bool.false_eq_true, ite_false, hJ0, zero_add, pow_one, Nat.sub_self, pow_zero, mul_one]
      linarith [hdet]
    · have := hI.detInv hf' hok1
      simp only [if_true] at this ⊢
      calc Th.det S.L1 * (1.97 : ℝ) ^ (S.J + 1) = (Th.det S.L1 * (1.97 : ℝ) ^ S.J) * 1.97 := by ring
        _ ≤ (Th.det (lat S.B S.r) * G2 P ^ (S.r1 - S.r)) * 1.97 := by gcongr
        _ = (1.97 * Th.det (lat S.B S.r)) * G2 P ^ (S.r1 - S.r) := by ring
        _ ≤ _ := by gcongr

end U12Q2
