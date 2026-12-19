import Mathlib
import CycA
import U12A1_Defs
import U12XT10_Thm10
import U12A6_Hyp
import U12A6_Emb
import U12A6_Dec

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# Correctness of the one-query decoder over `ℤ[ζ_c]`

Proves the module-lattice consequences over `R = ℤ[ζ_c]` (for arbitrary conductor `c`, not
restricted to powers of two):
* `lemma115_zeta_stable`: `ζ`-stability of `F = X^{≤λ}` and `D = F ⊓ (M × 0)`, rank divisibility
  by `φ(c)`, and `rk F = rk D + φ(c)` when `1 ∈ z(F)` ([1, Lemma 11.5] over `ℤ[ζ_c]`).
* `prop118_ineq`: equation (11.3), `nd(D)^j * nd(P) ≤ λ^(j + 1)` ([1, Proposition 11.8] over
  `ℤ[ζ_c]`).
* `decode1_correct_at` and `decode1_correct`: clauses (i), (ii), (iii) of [1, Theorem 11.14] for
  `J = 1` over `R = ℤ[ζ_c]`.
* `decoderSpec_form`: the `DecoderSpec` shape of `U12XT10_Thm10` as a theorem for `γ0 * ν_c > 2`.
-/

open CycA U12A1 NumberField

namespace U12A6

/-- Every nonzero sublattice of a Euclidean lattice has strictly positive `ℤ`-rank. -/
theorem rkL_pos_of_ne_bot (L : EucLat) (W : Submodule ℤ L.Λ) (hW : W ≠ ⊥) :
    0 < rkL L W := by
  have : Module.Finite ℤ ↥W := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian W)
  have : Module.Free ℤ ↥W := Module.free_of_finite_type_torsion_free'
  exact (Module.finrank_pos_iff_of_free ℤ ↥W).mpr (Submodule.nontrivial_iff_ne_bot.mpr hW)

section ModuleLemmas

variable (c : ℕ) [NeZero c] (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {c} ℚ K]
variable {k : ℕ} (M : Submodule (𝓞 K) (Fin k → 𝓞 K)) (wt : Fin k → ℚ) (hwt : ∀ i, 0 < wt i)
variable (t : Fin k → K) (w2 : ℚ) (hw : 0 < w2)

/-- Module-lattice version of [1, Lemma 11.5 (a)] for `F = X^{≤λ}` in `embLat`:
`F` and `D_emb = F ⊓ ker zProj` are `ζ`-stable, `φ(c) ∣ rkL X D_emb`, and when `1 ∈ zProj(F)`
we have `rkL P (zProj(F)) = φ(c)` and `rkL X F = rkL X D_emb + φ(c)`. -/
theorem lemma115_zeta_stable (C : Chain (embLat c K k M wt hwt t w2 hw)) (lam : ℝ)
    (h112c : Cor112cAt (embLat c K k M wt hwt t w2 hw) C lam)
    (h1 : ∃ v ∈ Xle (embLat c K k M wt hwt t w2 hw) C lam,
      zProj c K k M wt hwt t w2 hw v = 1) :
    let X := embLat c K k M wt hwt t w2 hw
    let P := ringLat c K w2 hw
    let F := Xle X C lam
    let z := zProj c K k M wt hwt t w2 hw
    let Demb := F ⊓ LinearMap.ker z
    F.map (embZetaEquiv c K k M wt hwt t w2 hw).toLinearMap = F ∧
    Demb.map (embZetaEquiv c K k M wt hwt t w2 hw).toLinearMap ≤ Demb ∧
    c.totient ∣ rkL X Demb ∧
    rkL P (F.map z) = c.totient ∧
    rkL X F = rkL X Demb + c.totient := by
  intro X P F z Demb
  have hF_stab : F.map (embZetaEquiv c K k M wt hwt t w2 hw).toLinearMap = F :=
    h112c (embZetaEquiv c K k M wt hwt t w2 hw) (embZetaEquiv_iso c K k M wt hwt t w2 hw)
  have hD_stab : Demb.map (embZetaEquiv c K k M wt hwt t w2 hw).toLinearMap ≤ Demb := by
    rintro _ ⟨v, ⟨hvF, hvz⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← hF_stab]; exact ⟨v, hvF, rfl⟩
    · change zProj c K k M wt hwt t w2 hw v = 0 at hvz
      show zProj c K k M wt hwt t w2 hw (embZetaEquiv c K k M wt hwt t w2 hw v) = 0
      rw [zProj_embZetaEquiv, hvz, mul_zero]
  have hdvd : c.totient ∣ rkL X Demb :=
    finrank_dvd_of_zeta_stable c K k M wt hwt t w2 hw Demb hD_stab
  have himg : rkL P (F.map z) = c.totient :=
    finrank_zProj_eq_totient c K k M wt hwt t w2 hw F hF_stab.le h1
  let zF : (subEuc X F).Λ →ₗ[ℤ] P.Λ :=
    { toFun := fun u => z u.1
      map_add' := fun u v => map_add z u.1 v.1
      map_smul' := fun m u => map_smul z m u.1 }
  have hrange : LinearMap.range zF = (F.map z : Submodule ℤ P.Λ) := by
    ext a
    constructor
    · rintro ⟨⟨v, hv⟩, h⟩; exact ⟨v, hv, h⟩
    · rintro ⟨v, hv, h⟩; exact ⟨⟨v, hv⟩, h⟩
  have hker : (LinearMap.ker zF).map (F.subtype : (subEuc X F).Λ →ₗ[ℤ] X.Λ) = Demb := by
    ext v
    constructor
    · rintro ⟨⟨u, hu⟩, huz, rfl⟩; exact ⟨hu, huz⟩
    · rintro ⟨hvF, hvz⟩; exact ⟨⟨v, hvF⟩, hvz, rfl⟩
  have hrk_ker : rkL (subEuc X F) (LinearMap.ker zF) = rkL X Demb :=
    (rkL_subEuc_sub X F (LinearMap.ker zF)).trans (congrArg (rkL X) hker)
  have hrk_range : rkL P (LinearMap.range zF) = c.totient :=
    (congrArg (rkL P) hrange).trans himg
  have hrk_sum := finrank_ker_add_finrank_range zF
  rw [rkL_subEuc_top, hrk_ker, hrk_range] at hrk_sum
  exact ⟨hF_stab, hD_stab, hdvd, himg, hrk_sum.symm⟩

/-- Module-lattice version of [1, Proposition 11.8], equation (11.3):
with `F = X^{≤λ}`, `D_emb = F ⊓ ker zProj` of rank `j * φ(c)` (`j ≥ 1`), and `1 ∈ zProj(F)`,
`nd(D_emb)^j * nd(P) ≤ λ^(j + 1)`. -/
theorem prop118_ineq (C : Chain (embLat c K k M wt hwt t w2 hw)) (lam : ℝ) (hlam : 0 < lam)
    (h112b : Cor112bAt (embLat c K k M wt hwt t w2 hw) C lam)
    (h112c : Cor112cAt (embLat c K k M wt hwt t w2 hw) C lam)
    (hImg : L105ImgAt (subEuc (embLat c K k M wt hwt t w2 hw)
      (Xle (embLat c K k M wt hwt t w2 hw) C lam)) (ringLat c K w2 hw))
    (hIdx : L105IdxAt (ringLat c K w2 hw))
    (h1 : ∃ v ∈ Xle (embLat c K k M wt hwt t w2 hw) C lam,
      zProj c K k M wt hwt t w2 hw v = 1)
    {j : ℕ} (hj : 1 ≤ j)
    (hrkD : rkL (embLat c K k M wt hwt t w2 hw)
      (Xle (embLat c K k M wt hwt t w2 hw) C lam ⊓
        LinearMap.ker (zProj c K k M wt hwt t w2 hw)) = j * c.totient) :
    (nd (embLat c K k M wt hwt t w2 hw)
        (Xle (embLat c K k M wt hwt t w2 hw) C lam ⊓
          LinearMap.ker (zProj c K k M wt hwt t w2 hw))) ^ j *
      nd (ringLat c K w2 hw) ⊤ ≤ lam ^ (j + 1) := by
  let X := embLat c K k M wt hwt t w2 hw
  let P := ringLat c K w2 hw
  let F := Xle X C lam
  let z := zProj c K k M wt hwt t w2 hw
  let Demb := F ⊓ LinearMap.ker z
  have hL115 := lemma115_zeta_stable c K M wt hwt t w2 hw C lam h112c h1
  have himg_rk : rkL P (F.map z) = c.totient := hL115.2.2.2.1
  have hF_rk : rkL X F = rkL X Demb + c.totient := hL115.2.2.2.2
  let subF := subEuc X F
  let zF : subF.Λ →ₗ[ℤ] P.Λ :=
    { toFun := fun u => z u.1
      map_add' := fun u v => map_add z u.1 v.1
      map_smul' := fun m u => map_smul z m u.1 }
  have hrange : LinearMap.range zF = (F.map z : Submodule ℤ P.Λ) := by
    ext a
    constructor
    · rintro ⟨⟨v, hv⟩, h⟩; exact ⟨v, hv, h⟩
    · rintro ⟨v, hv, h⟩; exact ⟨⟨v, hv⟩, h⟩
  have hker : (LinearMap.ker zF).map (F.subtype : subF.Λ →ₗ[ℤ] X.Λ) = Demb := by
    ext v
    constructor
    · rintro ⟨⟨u, hu⟩, huz, rfl⟩; exact ⟨hu, huz⟩
    · rintro ⟨hvF, hvz⟩; exact ⟨⟨v, hvF⟩, hvz, rfl⟩
  have hcontr : ∀ u : subF.Λ, P.B (zF u) (zF u) ≤ subF.B u u := fun u =>
    zProj_contraction c K k M wt hwt t w2 hw u.1
  have h105_img : detSq P (LinearMap.range zF) ≤ detSq subF ⊤ / detSq subF (LinearMap.ker zF) :=
    hImg zF hcontr
  have hdet_top : detSq subF ⊤ = detSq X F := detSq_subEuc_top X F
  have hdet_ker : detSq subF (LinearMap.ker zF) = detSq X Demb :=
    (detSq_subEuc_sub X F (LinearMap.ker zF)).trans (congrArg (detSq X) hker)
  rw [hdet_top, hdet_ker] at h105_img
  have hrkP : rkL P ⊤ = c.totient := rkL_ringLat_top c K w2 hw
  have himg_rk' : rkL P (LinearMap.range zF) = c.totient :=
    (congrArg (rkL P) hrange).trans himg_rk
  have h105_idx : detSq P ⊤ ≤ detSq P (LinearMap.range zF) :=
    hIdx (LinearMap.range zF) ⊤ le_top (by rw [himg_rk', hrkP])
  have hdet_mul : detSq X Demb * detSq P ⊤ ≤ detSq X F := by
    have hDpos : 0 < detSq X Demb := detSq_pos X Demb
    have h1 : detSq P ⊤ ≤ detSq X F / detSq X Demb := h105_idx.trans h105_img
    rw [le_div_iff₀ hDpos] at h1
    rwa [mul_comm]
  have hdet_F : detSq X F ≤ lam ^ (2 * rkL X F) := h112b
  have hprod_le : detSq X Demb * detSq P ⊤ ≤ lam ^ (2 * ((j + 1) * c.totient)) := by
    have hFrk2 : rkL X F = (j + 1) * c.totient := by rw [hF_rk, hrkD]; ring
    rw [← hFrk2]
    exact hdet_mul.trans hdet_F
  set n := c.totient
  have hn_pos : 0 < n := Nat.totient_pos.mpr (NeZero.pos c)
  have h2n_ne : 2 * n ≠ 0 := by omega
  have hdetD_eq : detSq X Demb = (nd X Demb) ^ (2 * (j * n)) := by
    rw [nd, hrkD, ← Real.rpow_natCast, ← Real.rpow_mul (detSq_pos X Demb).le]
    have hjn_ne : ((j * n : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_pos (by omega) hn_pos).ne'
    have hexp : 1 / (2 * ((j * n : ℕ) : ℝ)) * ((2 * (j * n) : ℕ) : ℝ) = 1 := by
      rw [show ((2 * (j * n) : ℕ) : ℝ) = 2 * ((j * n : ℕ) : ℝ) by push_cast; ring]
      exact one_div_mul_cancel (mul_ne_zero two_ne_zero hjn_ne)
    rw [hexp, Real.rpow_one]
  have hdetP_eq : detSq P ⊤ = (nd P ⊤) ^ (2 * n) := by
    rw [nd, hrkP, ← Real.rpow_natCast, ← Real.rpow_mul (detSq_pos P ⊤).le]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hexp : 1 / (2 * (n : ℝ)) * ((2 * n : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, one_div_mul_cancel (mul_ne_zero two_ne_zero hn_ne)]
    rw [hexp, Real.rpow_one]
  have hpow_le : ((nd X Demb) ^ j * nd P ⊤) ^ (2 * n) ≤ (lam ^ (j + 1)) ^ (2 * n) := by
    calc ((nd X Demb) ^ j * nd P ⊤) ^ (2 * n)
        = (nd X Demb) ^ (2 * (j * n)) * (nd P ⊤) ^ (2 * n) := by
          rw [mul_pow, ← pow_mul]; congr 2; ring
      _ = detSq X Demb * detSq P ⊤ := by rw [hdetD_eq, hdetP_eq]
      _ ≤ lam ^ (2 * ((j + 1) * n)) := hprod_le
      _ = (lam ^ (j + 1)) ^ (2 * n) := by rw [← pow_mul]; congr 1; ring
  exact le_of_pow_le_pow_left₀ h2n_ne (by positivity) hpow_le

end ModuleLemmas

section Correctness

variable (CF : FiltOracle)
variable (c : ℕ) [NeZero c] (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {c} ℚ K]
variable {k : ℕ} (M : Submodule (𝓞 K) (Fin k → 𝓞 K)) (wt : Fin k → ℚ) (hwt : ∀ i, 0 < wt i)
variable (t : Fin k → K) (ϱ : ℝ) (r : ℚ) (hr : 0 < r)

/-- Pointwise correctness of `decode1` using only the pointwise fragment hypotheses at `X`,
`subEuc X F`, and `ringLat`. -/
theorem decode1_correct_at
    (h112a : Cor112aAt (embLat c K k M wt hwt t r hr)
      (CF (embLat c K k M wt hwt t r hr)) (Real.sqrt 2 * ϱ))
    (h112b : Cor112bAt (embLat c K k M wt hwt t r hr)
      (CF (embLat c K k M wt hwt t r hr)) (Real.sqrt 2 * ϱ))
    (h112c : Cor112cAt (embLat c K k M wt hwt t r hr)
      (CF (embLat c K k M wt hwt t r hr)) (Real.sqrt 2 * ϱ))
    (_h112p : Cor112pAt (embLat c K k M wt hwt t r hr)
      (CF (embLat c K k M wt hwt t r hr)) (Real.sqrt 2 * ϱ))
    (hImg : L105ImgAt (subEuc (embLat c K k M wt hwt t r hr)
      (Xle (embLat c K k M wt hwt t r hr) (CF (embLat c K k M wt hwt t r hr)) (Real.sqrt 2 * ϱ)))
      (ringLat c K r hr))
    (hIdx : L105IdxAt (ringLat c K r hr))
    (_hAdd : L105AddAt (subEuc (embLat c K k M wt hwt t r hr)
      (Xle (embLat c K k M wt hwt t r hr) (CF (embLat c K k M wt hwt t r hr)) (Real.sqrt 2 * ϱ)))
      (ringLat c K r hr))
    (hϱ : 0 < ϱ) (hϱr : ϱ ^ 2 = (r : ℝ)) (hν : CycC.nu c ≤ 1) :
    (∀ L, decode1 CF c K M wt hwt t ϱ r hr = DecOut.list L →
      (L : Set ↥M) = {x : ↥M | wtNorm c K wt (fun i => t i - (x.1 i : K)) ≤ ϱ}) ∧
    (∀ D, decode1 CF c K M wt hwt t ϱ r hr = DecOut.sub D →
      D ≠ ⊥ ∧ D.map (M.restrictScalars ℤ).subtype ≤ M.restrictScalars ℤ ∧
      nd (subLat c K k M wt hwt) D ≤ 2 * ϱ / CycC.nu c) ∧
    (2 * ϱ / CycC.nu c < ndmin (subLat c K k M wt hwt) →
      ∃ L, decode1 CF c K M wt hwt t ϱ r hr = DecOut.list L ∧ L.card ≤ 1) := by
  have hclause1 : ∀ L, decode1 CF c K M wt hwt t ϱ r hr = DecOut.list L →
      (L : Set ↥M) = {x : ↥M | wtNorm c K wt (fun i => t i - (x.1 i : K)) ≤ ϱ} :=
    fun _ hL => decode1_list_eq_ball_at CF c K M wt hwt t ϱ r hr h112a hϱ hϱr hL
  have hclause2 : ∀ D, decode1 CF c K M wt hwt t ϱ r hr = DecOut.sub D →
      D ≠ ⊥ ∧ D.map (M.restrictScalars ℤ).subtype ≤ M.restrictScalars ℤ ∧
      nd (subLat c K k M wt hwt) D ≤ 2 * ϱ / CycC.nu c := by
    intro D hsub
    obtain ⟨hDne, h1, hDeq⟩ := decode1_sub_spec CF c K M wt hwt t ϱ r hr hsub
    refine ⟨hDne, ?_, ?_⟩
    · rintro _ ⟨x, _, rfl⟩; exact x.2
    · let X := embLat c K k M wt hwt t r hr
      let P := ringLat c K r hr
      let F := Xle X (CF X) (Real.sqrt 2 * ϱ)
      let z := zProj c K k M wt hwt t r hr
      let Demb := F ⊓ LinearMap.ker z
      let D' : Submodule ℤ (subLat c K k M wt hwt).Λ := D
      have hDeq' : D' = Demb.comap (embIncl c K k M wt hwt t r hr) := hDeq
      have hDmap : D'.map (embIncl c K k M wt hwt t r hr) = Demb := by
        rw [hDeq', Submodule.map_comap_eq, range_embIncl]
        exact inf_eq_right.mpr inf_le_right
      have hnd_eq : nd (subLat c K k M wt hwt) D' = nd X Demb := by
        rw [← hDmap]
        exact (nd_map_isom (embIncl c K k M wt hwt t r hr)
          (embIncl_isom c K k M wt hwt t r hr) D').symm
      change nd (subLat c K k M wt hwt) D' ≤ 2 * ϱ / CycC.nu c
      rw [hnd_eq]
      have hL115 := lemma115_zeta_stable c K M wt hwt t r hr (CF X) (Real.sqrt 2 * ϱ) h112c h1
      obtain ⟨j, hj_eq⟩ := hL115.2.2.1
      have hDemb_ne : Demb ≠ ⊥ := by
        intro hbot
        apply hDne
        change D' = ⊥
        rw [hDeq', hbot, Submodule.comap_bot]
        exact LinearMap.ker_eq_bot.mpr (isom_injective _ (embIncl_isom c K k M wt hwt t r hr))
      have hrkD_pos : 0 < rkL X Demb := rkL_pos_of_ne_bot X Demb hDemb_ne
      have hj_pos : 1 ≤ j := by
        by_contra hj0
        have hjz : j = 0 := by omega
        change rkL X Demb = c.totient * j at hj_eq
        rw [hjz, mul_zero] at hj_eq
        omega
      have h113 := prop118_ineq c K M wt hwt t r hr (CF X) (Real.sqrt 2 * ϱ) (by positivity)
        h112b h112c hImg hIdx h1 hj_pos (by rw [hj_eq, mul_comm])
      have hndP : nd P ⊤ = ϱ * CycC.nu c := by
        show nd (ringLat c K r hr) ⊤ = ϱ * CycC.nu c
        rw [nd_ringLat_top c K r hr, ← hϱr, Real.sqrt_sq hϱ.le]
      rw [hndP] at h113
      have hnu_pos : 0 < CycC.nu c := nu_pos_uncond c
      have hndD_pos : 0 < nd X Demb := nd_pos X Demb
      have hstep1 : (nd X Demb) ^ j * CycC.nu c ≤ (Real.sqrt 2) ^ (j + 1) * ϱ ^ j := by
        have hmul : ((nd X Demb) ^ j * CycC.nu c) * ϱ ≤
            ((Real.sqrt 2) ^ (j + 1) * ϱ ^ j) * ϱ := by
          calc ((nd X Demb) ^ j * CycC.nu c) * ϱ
              = (nd X Demb) ^ j * (ϱ * CycC.nu c) := by ring
            _ ≤ (Real.sqrt 2 * ϱ) ^ (j + 1) := h113
            _ = (Real.sqrt 2) ^ (j + 1) * ϱ ^ (j + 1) := mul_pow _ _ _
            _ = ((Real.sqrt 2) ^ (j + 1) * ϱ ^ j) * ϱ := by rw [pow_succ]; ring
        exact le_of_mul_le_mul_right hmul hϱ
      have hsqrt_le : (Real.sqrt 2) ^ (j + 1) ≤ (2 : ℝ) ^ j := by
        have h1le : (1 : ℝ) ≤ Real.sqrt 2 := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        calc (Real.sqrt 2) ^ (j + 1)
            ≤ (Real.sqrt 2) ^ (2 * j) := pow_le_pow_right₀ h1le (by omega)
          _ = ((Real.sqrt 2) ^ 2) ^ j := by rw [pow_mul]
          _ = (2 : ℝ) ^ j := by rw [Real.sq_sqrt (by norm_num)]
      have hnu_pow : (CycC.nu c) ^ j ≤ CycC.nu c := by
        have : (CycC.nu c) ^ j ≤ (CycC.nu c) ^ 1 := pow_le_pow_of_le_one hnu_pos.le hν hj_pos
        simpa using this
      have hpow_bound : (nd X Demb * CycC.nu c) ^ j ≤ (2 * ϱ) ^ j := by
        calc (nd X Demb * CycC.nu c) ^ j
            = (nd X Demb) ^ j * (CycC.nu c) ^ j := mul_pow _ _ _
          _ ≤ (nd X Demb) ^ j * CycC.nu c :=
              mul_le_mul_of_nonneg_left hnu_pow (pow_nonneg hndD_pos.le _)
          _ ≤ (Real.sqrt 2) ^ (j + 1) * ϱ ^ j := hstep1
          _ ≤ (2 : ℝ) ^ j * ϱ ^ j :=
              mul_le_mul_of_nonneg_right hsqrt_le (pow_nonneg hϱ.le _)
          _ = (2 * ϱ) ^ j := (mul_pow 2 ϱ j).symm
      have hlin : nd X Demb * CycC.nu c ≤ 2 * ϱ :=
        le_of_pow_le_pow_left₀ (by omega : j ≠ 0) (by positivity) hpow_bound
      exact (le_div_iff₀ hnu_pos).mpr hlin
  refine ⟨hclause1, hclause2, ?_⟩
  intro hlt
  cases hdec : decode1 CF c K M wt hwt t ϱ r hr with
  | list L =>
    exact ⟨L, rfl, decode1_list_card_le_one CF c K M wt hwt t ϱ r hr hdec⟩
  | sub D =>
    obtain ⟨hDne, _, hDnd⟩ := hclause2 D hdec
    have hmin : ndmin (subLat c K k M wt hwt) ≤ nd (subLat c K k M wt hwt) D :=
      ndmin_le_nd (subLat c K k M wt hwt) D hDne
    linarith

/-- Correctness of the explicit one-query decoder `decode1` over `R = ℤ[ζ_c]` for `J = 1`
([1, Theorem 11.14] for `J = 1` proved over `ℤ[ζ_c]` from the Euclidean-lattice filtration
properties `Cor112a/b/c/p` and `L105Img/Idx/Add`). -/
theorem decode1_correct
    (hCF : IsCanonFilt CF)
    (h112a : Cor112a) (h112b : Cor112b) (h112c : Cor112c) (h112p : Cor112p)
    (hImg : L105Img) (hIdx : L105Idx) (hAdd : L105Add)
    (_hM : Module.finrank ℤ ↥M = k * c.totient)
    (hϱ : 0 < ϱ) (hϱr : ϱ ^ 2 = (r : ℝ)) (hν : CycC.nu c ≤ 1) :
    (∀ L, decode1 CF c K M wt hwt t ϱ r hr = DecOut.list L →
      (L : Set ↥M) = {x : ↥M | wtNorm c K wt (fun i => t i - (x.1 i : K)) ≤ ϱ}) ∧
    (∀ D, decode1 CF c K M wt hwt t ϱ r hr = DecOut.sub D →
      D ≠ ⊥ ∧ D.map (M.restrictScalars ℤ).subtype ≤ M.restrictScalars ℤ ∧
      nd (subLat c K k M wt hwt) D ≤ 2 * ϱ / CycC.nu c) ∧
    (2 * ϱ / CycC.nu c < ndmin (subLat c K k M wt hwt) →
      ∃ L, decode1 CF c K M wt hwt t ϱ r hr = DecOut.list L ∧ L.card ≤ 1) := by
  let X := embLat c K k M wt hwt t r hr
  have hC : IsCanonChain X (CF X) := hCF X
  have hlam : 0 < Real.sqrt 2 * ϱ := by positivity
  exact decode1_correct_at CF c K M wt hwt t ϱ r hr
    (h112a X (CF X) hC _ hlam)
    (h112b X (CF X) hC _ hlam)
    (h112c X (CF X) hC _ hlam)
    (h112p X (CF X) hC _ hlam)
    (hImg _ _) (hIdx _) (hAdd _ _) hϱ hϱr hν

/-- Abstract `DecoderSpec` shape matching `U12XT10.DecoderSpec` on positive radii with rational
square: whenever `γ0 * ρ < ndmin` and `nrm ≤ ρ`, the target point lies in the returned list of
size at most one. -/
theorem decoderSpec_form
    (hCF : IsCanonFilt CF)
    (h112a : Cor112a) (h112b : Cor112b) (h112c : Cor112c) (h112p : Cor112p)
    (hImg : L105Img) (hIdx : L105Idx) (hAdd : L105Add)
    (hM : Module.finrank ℤ ↥M = k * c.totient)
    (hν : CycC.nu c ≤ 1)
    (γ0 : ℝ) (hγ : 2 < γ0 * CycC.nu c)
    (x : ↥M) :
    ∀ (ρ : ℝ) (q : ℚ) (hρ : 0 < ρ) (hq : ρ ^ 2 = (q : ℝ)),
      γ0 * ρ < ndmin (subLat c K k M wt hwt) →
      wtNorm c K wt (fun i => t i - (x.1 i : K)) ≤ ρ →
      ∃ L : Finset ↥M,
        decode1 CF c K M wt hwt t ρ q
          (by exact_mod_cast (by nlinarith [sq_pos_of_pos hρ] : (0 : ℝ) < (q : ℝ))) =
          DecOut.list L ∧
        x ∈ L ∧ L.card ≤ 1 := by
  intro ρ q hρ hq hnd hball
  have hqpos : 0 < q := by exact_mod_cast (by nlinarith [sq_pos_of_pos hρ] : (0 : ℝ) < (q : ℝ))
  have hnu_pos : 0 < CycC.nu c := nu_pos_uncond c
  have h2lt : 2 * ρ / CycC.nu c < γ0 * ρ := by
    rw [div_lt_iff₀ hnu_pos]
    nlinarith [mul_lt_mul_of_pos_right hγ hρ]
  have hcor := decode1_correct CF c K M wt hwt t ρ q hqpos
    hCF h112a h112b h112c h112p hImg hIdx hAdd hM hρ hq hν
  obtain ⟨L, hL, hcard⟩ := hcor.2.2 (h2lt.trans hnd)
  have hset := hcor.1 L hL
  have hxL : x ∈ L := by
    have : x ∈ (L : Set ↥M) := by rw [hset]; exact hball
    exact Finset.mem_coe.mp this
  exact ⟨L, hL, hxL, hcard⟩

/-- Direct match with `U12XT10.DecoderSpec` over an arbitrary parameter space `Ω` for positive
distances. -/
theorem decoderSpec_U12XT10 {Ω : Type*}
    (hCF : IsCanonFilt CF)
    (h112a : Cor112a) (h112b : Cor112b) (h112c : Cor112c) (h112p : Cor112p)
    (hImg : L105Img) (hIdx : L105Idx) (hAdd : L105Add)
    (hν : CycC.nu c ≤ 1)
    (γ0 : ℝ) (hγ : 2 < γ0 * CycC.nu c)
    (Mω : Ω → Submodule (𝓞 K) (Fin k → 𝓞 K))
    (hMω : ∀ ω, Module.finrank ℤ ↥(Mω ω) = k * c.totient)
    (tω : Ω → Fin k → K)
    (xω : ∀ ω, ↥(Mω ω))
    (ρ₀ : ℝ) (r₀ : ℚ) (hρ₀ : 0 < ρ₀) (hr₀ : ρ₀ ^ 2 = (r₀ : ℝ)) :
    ∀ ω : Ω,
      γ0 * ρ₀ < ndmin (subLat c K k (Mω ω) wt hwt) →
      wtNorm c K wt (fun i => tω ω i - ((xω ω).1 i : K)) ≤ ρ₀ →
      ∃ L : Finset ↥(Mω ω),
        decode1 CF c K (Mω ω) wt hwt (tω ω) ρ₀ r₀
          (by exact_mod_cast (by nlinarith [sq_pos_of_pos hρ₀] : (0 : ℝ) < (r₀ : ℝ))) =
          DecOut.list L ∧
        xω ω ∈ L ∧ L.card ≤ 1 :=
  fun ω hnd hball =>
    decoderSpec_form CF c K (Mω ω) wt hwt (tω ω)
      hCF h112a h112b h112c h112p hImg hIdx hAdd (hMω ω) hν γ0 hγ (xω ω)
      ρ₀ r₀ hρ₀ hr₀ hnd hball

end Correctness

end U12A6
