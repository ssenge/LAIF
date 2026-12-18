import Mathlib
import U12Q2_Defs
import U12Q2_Basic
import U12Q2_Lat
import U12Q2_Num
import U12Q2_Run
import U12Q2_Peel

/-!
# DilateReduce for module lattices: the invariant is preserved (initial state and step 1)
-/

open Finset InnerProductSpace Submodule

namespace U12Q2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma G2_nonneg {P : Par E} {Th : LatThy E} (H : Hyps P Th) : 0 ≤ G2 P := by
  unfold G2 hh; have := H.dpos; positivity

lemma inv_init {P : Par E} {Th : LatThy E} (H : Hyps P Th) : Inv P Th (init P) where
  basis := H.b0
  tst := H.t0
  ainv := fun y => by simp [init]
  prim := by
    have : img (init P).A.symm.toLinearMap (lat P.B0 P.r0) = lat P.B0 P.r0 := by
      ext x; simp [mem_img, init]
    show Prim (img (init P).A.symm.toLinearMap (lat P.B0 P.r0)) _
    rw [this]; exact ⟨le_rfl, fun x hx _ => hx⟩
  gs0 := fun i hi => (H.g0 i hi).trans (le_max_left _ _)
  calls_le := by simp [init]
  calls_run := by simp [init]
  J_le := by simp [init]
  r_le := H.r0n
  adm := fun _ h => by simp [init] at h
  fstB := fun h => by simp [init] at h
  nofst := fun _ => by simp [init]
  smb := fun _ => by
    refine ⟨?_, fun y _ => by simp [init]⟩
    show img (LinearEquiv.refl ℝ E).toLinearMap (Ls P Th) ≤ lat P.B0 P.r0
    rw [img_refl]; exact (Ls_props H).2.2.1
  fst1 := fun h => by simp [init] at h
  detInv := fun h => by simp [init] at h

lemma inv_step1 {P : Par E} {Th : LatThy E} (H : Hyps P Th) {S S' : St E} (hI : Inv P Th S)
    (hs : Step1 P S S') : Inv P Th S' := by
  obtain ⟨hrun, hpre, Bl, hBl, hlat, hsieg, hgs, k, hk, hk0, hkg, hk1, hk2⟩ := hs
  have hn1 : 1 ≤ P.n := by have := H.n2; omega
  rcases Nat.lt_or_ge k S.r with hlt | hge
  · -- the trimmed case
    obtain ⟨B', r', hB', hlat', hsieg', hgs', rfl⟩ := hk2 hlt
    have hMle : lat B' r' ≤ lat Bl S.r := by rw [hlat']; exact inf_le_left
    have hMS : lat B' r' ≤ (modSpan P Bl k).restrictScalars ℤ := by rw [hlat']; exact inf_le_right
    have hr'le : r' ≤ S.r := by
      have := rk_le_of_le hBl hMle; rwa [rk_lat hB'] at this
    have hBlk : IsBasis Bl k := isBasis_mono hBl hk
    have hgsk : ∀ X, GSle S.B S.r X → GSle B' r' X := fun X hX =>
      hgs' X (fun i hi => hgs X hX i (lt_of_lt_of_le hi hk))
    have hk_pos : 1 ≤ k ∨ r' = 0 := by
      by_contra hcon
      push Not at hcon
      have hk0' : k = 0 := by omega
      subst hk0'
      have : lat B' r' ≤ lat Bl 0 := by
        rw [lat_zero]
        intro x hx
        have := hMS hx
        have h0 : modSpan P Bl 0 = ⊥ := by
          unfold modSpan; simp
        simp only [Submodule.restrictScalars_mem, h0, Submodule.mem_bot] at this
        simpa using this
      have := rk_le_of_le (isBasis_mono hBl (Nat.zero_le _)) this
      rw [rk_lat hB'] at this; omega
    have hLam : ∀ hok : S.ok, img S.A.toLinearMap (Ls P Th) ≤ lat Bl k := fun hok => by
      have hb := hI.smb hok
      have hle : img S.A.toLinearMap (Ls P Th) ≤ lat Bl S.r := by rw [hlat]; exact hb.1
      exact peel H hI.J_le hb.2 hBl hk hkg hle
    have hlatk : lat Bl k ≤ lat B' r' := by
      rw [hlat']
      refine le_inf ?_ ?_
      · exact lat_mono hk
      · unfold lat
        refine span_le.2 ?_
        rintro _ ⟨i, hi, rfl⟩
        exact B_mem_modSpan P Bl (Set.mem_Iio.1 hi)
    have hprim' : Prim (lat B' r') (lat Bl S.r) := by
      refine ⟨hMle, fun x hx hxs => ?_⟩
      have h1 : x ∈ modSpan P Bl k := by
        have : span ℝ (lat B' r' : Set E) ≤ modSpan P Bl k := by
          refine span_le.2 ?_
          intro y hy
          have := hMS hy
          simpa using this
        exact this hxs
      rw [hlat']
      exact ⟨hx, by simpa using h1⟩
    have hGS : ∀ X, GSle S.B S.r X → GSle B' r' X := hgsk
    refine ⟨hB', ?_, hI.ainv, ?_, ?_, hI.calls_le, ?_, hI.J_le, ?_, ?_, ?_, hI.nofst, ?_, ?_, ?_⟩
    · -- tst
      intro x hx
      rw [hlat'] at hx ⊢
      refine ⟨?_, ?_⟩
      · have hx1 : x ∈ lat S.B S.r := by rw [← hlat]; exact hx.1
        have := hI.tst x hx1
        rw [← hlat] at this
        exact this
      · have := modSpan_T P Bl k (by simpa using hx.2)
        simpa using this
    · -- prim
      show Prim (img S.A.symm.toLinearMap (lat B' r')) _
      have h1 := prim_img S.A.symm hprim'
      have h2 : Prim (img S.A.symm.toLinearMap (lat Bl S.r)) (lat P.B0 P.r0) := by
        rw [hlat]; exact hI.prim
      exact prim_trans h1 h2
    · -- gs0
      exact hGS _ hI.gs0
    · -- calls_run
      intro h; exact hI.calls_run hrun
    · exact hr'le.trans hI.r_le
    · -- adm
      intro h1 _
      have hr' : r' ≠ 0 := by
        intro h0; simp [h0] at h1
      have hk1' : 1 ≤ k := by rcases hk_pos with h | h; exact h; exact absurd h hr'
      have hk0' : gsn Bl (k - 1) ≤ 2 * P.d := by
        rcases hk0 with h | h
        · omega
        · exact h
      refine ⟨Nat.pos_of_ne_zero hr', hsieg', hgs' _ ?_⟩
      exact gs_bound hsieg hk hk1' hk0' (by have := H.dpos; positivity) P.n (hk.trans hI.r_le)
    · -- fstB
      intro h; exact hGS _ (hI.fstB h)
    · -- smb
      intro hok
      exact ⟨(hLam hok).trans hlatk, (hI.smb hok).2⟩
    · -- fst1
      intro h
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hI.fst1 h
      exact ⟨a1, a2, a3, a4, hr'le.trans a5, a6⟩
    · -- detInv
      intro hf hok
      have hd := hI.detInv hf hok
      have hfB := hI.fstB hf
      rw [← hlat] at hd
      have h22 := H.l22 Bl S.r (lat B' r') (G2 P) hBl ⟨B', r', hB', rfl⟩ hprim' (G2_nonneg H)
        (hgs _ hfB)
      rw [rk_lat hB'] at h22
      obtain ⟨_, _, _, _, a5, _⟩ := hI.fst1 hf
      show Th.det S.L1 * (1.97 : ℝ) ^ S.J ≤ Th.det (lat B' r') * G2 P ^ (S.r1 - r')
      calc Th.det S.L1 * (1.97 : ℝ) ^ S.J ≤ Th.det (lat Bl S.r) * G2 P ^ (S.r1 - S.r) := hd
        _ ≤ (Th.det (lat B' r') * G2 P ^ (S.r - r')) * G2 P ^ (S.r1 - S.r) := by
            gcongr
            exact pow_nonneg (G2_nonneg H) _
        _ = Th.det (lat B' r') * G2 P ^ (S.r1 - r') := by
            rw [mul_assoc, ← pow_add]; congr 2; omega
  · -- no removal
    have hk' : k = S.r := le_antisymm hk hge
    obtain rfl := hk1 hk'
    refine ⟨hBl, ?_, hI.ainv, ?_, ?_, hI.calls_le, ?_, hI.J_le, hI.r_le, ?_, ?_, hI.nofst, ?_, ?_, ?_⟩
    · show TStable P.T (lat Bl S.r); rw [hlat]; exact hI.tst
    · show Prim (img S.A.symm.toLinearMap (lat Bl S.r)) _; rw [hlat]; exact hI.prim
    · exact hgs _ hI.gs0
    · intro h; exact hI.calls_run hrun
    · intro h1 _
      have hr : S.r ≠ 0 := by intro h0; simp [h0] at h1
      have hk0' : gsn Bl (S.r - 1) ≤ 2 * P.d := by
        rcases hk0 with h | h
        · omega
        · rw [hk'] at h; exact h
      exact ⟨Nat.pos_of_ne_zero hr, hsieg, gs_bound (k := S.r) hsieg le_rfl (Nat.pos_of_ne_zero hr) hk0' (by have := H.dpos; positivity) P.n hI.r_le⟩
    · intro h; exact hgs _ (hI.fstB h)
    · intro hok
      have hb := hI.smb hok
      exact ⟨by show _ ≤ lat Bl S.r; rw [hlat]; exact hb.1, hb.2⟩
    · intro h; exact hI.fst1 h
    · intro hf hok
      have := hI.detInv hf hok
      show _ ≤ Th.det (lat Bl S.r) * _
      rw [hlat]; exact this

end U12Q2
