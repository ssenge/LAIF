import Mathlib
import U12Q2_Defs
import U12Q2_Basic
import U12Q2_Lat
import U12Q2_Num
import U12Q2_Run
import U12Q2_Peel
import U12Q2_Pres
import U12Q2_Call

/-!
# DilateReduce for module lattices: the counting argument of Theorem 4.5 (c)

At every call after which no failure happens the number of dilations is at most `2 n^2`, by comparing the
determinant of the lattice with the determinant of `L(s)` (inequality (4.1) with `1.97`).
-/

open Finset InnerProductSpace Submodule

namespace U12Q2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma rk_img {A : E ≃ₗ[ℝ] E} {X : Submodule ℤ E} (h : HasBasis X) : rk (img A.toLinearMap X) = rk X := by
  obtain ⟨B, r, hB, rfl⟩ := h
  rw [img_lat, rk_lat (isBasis_comp A.injective hB), rk_lat hB]

lemma det_pos_of_hasBasis {Th : LatThy E} (hD : Fact21fDet Th) {X : Submodule ℤ E} (h : HasBasis X) :
    0 < Th.det X := by
  obtain ⟨B, r, hB, rfl⟩ := h
  rw [hD B r hB]; exact detB_pos hB

lemma hh_ge_one (n : ℕ) : 1 ≤ hh n := by
  unfold hh
  exact one_le_pow₀ (by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num))

lemma Gc_eq {P : Par E} (hn : 1 ≤ P.n) : Gc P = hh P.n * P.d := by
  unfold Gc; rw [hh_eq _ hn]; ring

lemma count_le {P : Par E} {Th : LatThy E} (H : Hyps P Th) {S : St E} (hI : Inv P Th S)
    (hrun : S.st = Status.run) (hpre : S.pre = false) (hok : S.ok) : S.J ≤ 2 * P.n ^ 2 := by
  have hn2 := H.n2
  have hn1 : 1 ≤ P.n := by omega
  cases hf : S.fst
  · rw [(hI.nofst hf).1]; exact Nat.zero_le _
  obtain ⟨hL1b, hL1p, hL1s, hL1r, hrr1, hr1n⟩ := hI.fst1 hf
  have hL1s := hL1s hok
  have hdet := hI.detInv hf hok
  obtain ⟨hlsB, hlsS, hlsP⟩ := Ls_props H
  have hS := hI.smb hok
  have hadm := hI.adm hrun hpre
  have hMb : HasBasis (lat S.B S.r) := ⟨S.B, S.r, hI.basis, rfl⟩
  have hnorm : ∀ y ∈ span ℝ (Ls P Th : Set E), ‖S.A.toLinearMap y‖ ≤ 1.2 * ‖y‖ := fun y hy =>
    norm_le_of_growth hn1 hI.J_le (norm_nonneg _) (hS.2 y hy) (norm_nonneg _)
  have hΛb : HasBasis (img S.A.toLinearMap (Ls P Th)) := hasBasis_img hlsB
  have hrkΛ : rk (img S.A.toLinearMap (Ls P Th)) = rk (Ls P Th) := rk_img hlsB
  -- Λ0 is primitive in M
  have hprimΛ : Prim (img S.A.toLinearMap (Ls P Th)) (lat S.B S.r) := by
    refine ⟨hS.1, fun x hx hxs => ?_⟩
    have h1 : S.A.symm x ∈ span ℝ (Ls P Th : Set E) := (span_img S.A _ x).1 hxs
    have h2 : S.A.symm x ∈ lat P.B0 P.r0 := hI.prim.1 (mem_img.2 ⟨x, hx, rfl⟩)
    have h3 := hlsP.2 _ h2 h1
    exact mem_img.2 ⟨_, h3, by simp⟩
  -- (i)
  have h22 := H.l22 S.B S.r _ (hh P.n * P.d) hI.basis hΛb hprimΛ
    (by have := H.dpos; have := hh_ge_one P.n; positivity)
    (by rw [← Gc_eq hn1]; exact hadm.2.2)
  rw [hrkΛ] at h22
  have hmap := H.f21dmap (Ls P Th) S.A.toLinearMap 1.2 hlsB S.A.injective (by norm_num) hnorm
  have hDs := det_pos_of_hasBasis H.f21det hlsB
  have hMd : Th.det (lat S.B S.r) ≤ 1.2 ^ rk (Ls P Th) * Th.det (Ls P Th) * (hh P.n * P.d) ^ (S.r - rk (Ls P Th)) :=
    h22.trans (mul_le_mul_of_nonneg_right hmap (pow_nonneg (by have := H.dpos; have := hh_ge_one P.n; positivity) _))
  -- (ii)
  have hsmL1 : Th.sm (sP P) S.L1 = Ls P Th :=
    (H.p33 _ (hasBasis_L H) _ (sP_pos H)).2.2.2.2.2 S.L1 hL1p.1 hL1s (sP P) (sP_pos H) le_rfl
  have h37 := H.l37 S.L1 hL1b (sP P) (sP_pos H)
  rw [hsmL1, hL1r] at h37
  have hr0r1 : rk (Ls P Th) ≤ S.r1 := by
    obtain ⟨B1, r1', hB1, hL⟩ := hL1b
    have h1 := rk_le_of_le hB1 (le_of_le_of_eq hL1s hL.symm)
    have h2 := rk_lat hB1
    rw [hL] at h2
    omega
  have hprod : (P.d / Real.sqrt P.n) ^ (S.r1 - rk (Ls P Th)) ≤
      ∏ i ∈ Finset.Ioc (rk (Ls P Th)) S.r1, (Th.smin S.L1 i / (P.η * Real.sqrt (S.r1 : ℝ))) := by
    have hcard : (Finset.Ioc (rk (Ls P Th)) S.r1).card = S.r1 - rk (Ls P Th) := Nat.card_Ioc _ _
    rw [← hcard, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun i _ => by have := H.dpos; positivity) fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ioc.1 hi
    have hlt := h37.1 i hi1 hi2
    have hr1pos : (0 : ℝ) < S.r1 := by exact_mod_cast (by omega : 0 < S.r1)
    have hsq1 : 0 < Real.sqrt (S.r1 : ℝ) := Real.sqrt_pos.2 hr1pos
    have hsqn : Real.sqrt (S.r1 : ℝ) ≤ Real.sqrt P.n := Real.sqrt_le_sqrt (by exact_mod_cast hr1n)
    have he := H.etapos; have hd := H.dpos
    calc P.d / Real.sqrt P.n ≤ P.d / Real.sqrt (S.r1 : ℝ) := by gcongr
      _ = (P.η * P.d) / (P.η * Real.sqrt (S.r1 : ℝ)) := by field_simp
      _ ≤ _ := by
        unfold sP at hlt
        gcongr
  have hL1 : Th.det (Ls P Th) * (P.d / Real.sqrt P.n) ^ (S.r1 - rk (Ls P Th)) ≤ Th.det S.L1 :=
    (mul_le_mul_of_nonneg_left hprod hDs.le).trans h37.2
  have hr0r : rk (Ls P Th) ≤ S.r := by
    have := rk_le_of_le hI.basis hS.1
    rwa [hrkΛ] at this
  have hG2 : G2 P = 2 * hh P.n * P.d := rfl
  rw [hG2] at hdet
  have key := count_alg (J := S.J) hn2 (hh_ge_one P.n) H.dpos hDs hr0r hrr1 hr1n
    hL1 hdet hMd
  have h5 := key.trans H.cnt
  have : S.J ≤ 2 * P.n ^ 2 := by
    by_contra hcon
    push Not at hcon
    have : (1.97 : ℝ) ^ (2 * P.n ^ 2) < (1.97 : ℝ) ^ S.J := pow_lt_pow_right₀ (by norm_num) hcon
    linarith
  exact this

end U12Q2
