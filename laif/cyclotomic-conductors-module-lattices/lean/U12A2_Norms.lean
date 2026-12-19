import Mathlib
import U12A1_Defs
import U12A2_Index
import U12A2_Defs
import Units.T10_Gram_ideal
import U12XT10_Main

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false

/-!
# Determinants, indices, and normalized determinants of concrete cyclotomic lattices

Proves the normalized determinant formula for ideal lattices `nd_idealLat`, the squared covolume
of the weighted product lattice `detSq_powLat`, the index `q^(m φ(c))` of the `q`-ary module
lattice `index_LamA`, and its normalized determinant `nd_LamA`.
-/

open scoped NumberField
open CycA U12A1 NumberField RingOfIntegers Matrix

namespace U12A2

section Bridges

/-- On `CyclotomicField c ℚ`, the rational form `U12L19.form` coincides with `Targets.hip`. -/
theorem form_eq_hip (c : ℕ) [NeZero c] (x y : Targets.Kc c) :
    ((U12L19.form c (Targets.Kc c) x y : ℚ) : ℝ) = Targets.hip c x y := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_ratCast, U12L19.form_cast, Targets.hip_eq, Targets.finrank_Kc]
  congr 1
  unfold Targets.sCx
  exact Fintype.sum_equiv (RingHom.equivRatAlgHom (Targets.Kc c) ℂ).symm _ _ fun _ => rfl

/-- Any `ℚ`-algebra isomorphism between two cyclotomic extensions of conductor `c` preserves
`U12L19.form c`. -/
theorem form_algEquiv (c : ℕ) [NeZero c] {K K' : Type*}
    [Field K] [NumberField K] [IsCyclotomicExtension {c} ℚ K]
    [Field K'] [NumberField K'] [IsCyclotomicExtension {c} ℚ K']
    (e : K ≃ₐ[ℚ] K') (x y : K) :
    U12L19.form c K' (e x) (e y) = U12L19.form c K x y := by
  have hC : ((U12L19.form c K' (e x) (e y) : ℚ) : ℂ) = ((U12L19.form c K x y : ℚ) : ℂ) := by
    rw [U12L19.form_cast, U12L19.form_cast, e.toLinearEquiv.finrank_eq]
    congr 1
    let embEquiv : (K' →ₐ[ℚ] ℂ) ≃ (K →ₐ[ℚ] ℂ) :=
      { toFun := fun τ => τ.comp e.toAlgHom
        invFun := fun σ => σ.comp e.symm.toAlgHom
        left_inv := fun τ => by ext z; simp
        right_inv := fun σ => by ext z; simp }
    exact Fintype.sum_equiv embEquiv _ _ fun τ => by simp [embEquiv]
  exact_mod_cast hC

/-- An isometry between two Euclidean lattices preserves `detSq _ ⊤`. -/
theorem detSq_top_of_isom {L₁ L₂ : EucLat} (φ : L₁.Λ ≃ₗ[ℤ] L₂.Λ)
    (hφ : ∀ x y, L₂.B (φ x) (φ y) = L₁.B x y) :
    detSq L₁ ⊤ = detSq L₂ ⊤ := by
  let b₁ : Module.Basis (Fin (Module.finrank ℤ L₁.Λ)) ℤ (⊤ : Submodule ℤ L₁.Λ) :=
    (Module.finBasis ℤ L₁.Λ).map Submodule.topEquiv.symm
  let eTop : (⊤ : Submodule ℤ L₁.Λ) ≃ₗ[ℤ] (⊤ : Submodule ℤ L₂.Λ) :=
    (Submodule.topEquiv.trans φ).trans Submodule.topEquiv.symm
  rw [detSq_eq L₁ ⊤ b₁, detSq_eq L₂ ⊤ (b₁.map eTop)]
  apply congrArg (fun M : Matrix _ _ ℝ => |M.det|)
  ext i j
  simp [b₁, eTop, hφ]

/-- `CycC.nu c > 0` for every `c ≠ 0`. -/
theorem nu_pos (c : ℕ) [NeZero c] : 0 < CycC.nu c := by
  have hnn : 0 ≤ CycC.nu c := by unfold CycC.nu; exact Real.sqrt_nonneg _
  have hpow : 0 < CycC.nu c ^ (2 * c.totient) := by
    rw [Targets.nu_pow]
    have hdiscr : (0 : ℝ) < |(NumberField.discr (Targets.Kc c) : ℝ)| :=
      abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero (Targets.Kc c)))
    have htot : (0 : ℝ) < (c.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (NeZero.pos c)
    exact div_pos hdiscr (pow_pos htot _)
  exact lt_of_le_of_ne hnn fun h0 => by
    have hpos : 0 < 2 * c.totient := mul_pos two_pos (Nat.totient_pos.mpr (NeZero.pos c))
    rw [← h0, zero_pow hpos.ne'] at hpow
    exact lt_irrefl _ hpow

end Bridges

section IdealLat

variable (c : ℕ) [NeZero c]

/-- For a nonzero ideal `a` of `𝓞 K`, `idealSub a` has finite index in `Fin 1 → 𝓞 K`. -/
theorem idealSub_index_ne_zero (K : Type) [Field K] [NumberField K]
    (a : Ideal (𝓞 K)) (ha : a ≠ ⊥) :
    (idealSub a).toAddSubgroup.index ≠ 0 := by
  let f : (Fin 1 → 𝓞 K) →+ 𝓞 K :=
    { toFun := fun v => v 0
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hfsurj : Function.Surjective f := fun x => ⟨fun _ => x, rfl⟩
  have hcomap : (idealSub a).toAddSubgroup = a.toAddSubgroup.comap f := by
    ext v
    simp only [Submodule.mem_toAddSubgroup, AddSubgroup.mem_comap, idealSub, Submodule.mem_pi,
      Set.mem_univ, forall_const, f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    exact ⟨fun h => h 0, fun h i => by rw [Subsingleton.elim i 0]; exact h⟩
  rw [hcomap, AddSubgroup.index_comap_of_surjective _ hfsurj]
  have hcard : a.toAddSubgroup.index = Ideal.absNorm a := by
    rw [Ideal.absNorm_eq_natCard]
    rfl
  rw [hcard]
  exact mt Ideal.absNorm_eq_zero_iff.mp ha

/-- The `ℤ`-rank of `idealLat c K a ha` equals `φ(c)`. -/
theorem rkL_idealLat (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {c} ℚ K]
    (a : Ideal (𝓞 K)) (ha : a ≠ ⊥) :
    rkL (idealLat c K a ha) ⊤ = c.totient := by
  rw [rkL_top]
  change Module.finrank ℤ ↥(idealSub a) = c.totient
  rw [finrank_of_index_ne_zero c K (idealSub a) (idealSub_index_ne_zero K a ha), one_mul]

/-- Squared covolume of an ideal lattice on `Targets.Kc c`. -/
private lemma detSq_idealLat_Kc (hc : 3 ≤ c) (a : Ideal (Targets.Rc c)) (ha : a ≠ ⊥) :
    detSq (idealLat c (Targets.Kc c) a ha) ⊤ =
      (Ideal.absNorm a : ℝ) ^ 2 * CycC.nu c ^ (2 * c.totient) := by
  let eIdeal : a ≃ₗ[ℤ] (idealLat c (Targets.Kc c) a ha).Λ :=
    { toFun := fun x => ⟨fun _ => x.1, fun _ _ => x.2⟩
      invFun := fun y => ⟨y.1 0, y.2 0 (Set.mem_univ 0)⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun y => Subtype.ext (funext fun i => by rw [Subsingleton.elim i 0])
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => by
        apply Subtype.ext; funext _
        have h1 : ((r • x : a) : Targets.Rc c) = r • x.1 := Submodule.coe_smul_of_tower r x
        have h2 : (r • (⟨fun _ => x.1, fun _ _ => x.2⟩ :
            (idealLat c (Targets.Kc c) a ha).Λ)).1 0 = r • x.1 := rfl
        exact h1.trans h2.symm }
  have hrkL : Module.finrank ℤ (idealLat c (Targets.Kc c) a ha).Λ = c.totient := by
    have h := rkL_idealLat c (Targets.Kc c) a ha
    rw [rkL_top] at h
    exact h
  let bL : Module.Basis (Fin c.totient) ℤ (idealLat c (Targets.Kc c) a ha).Λ :=
    (Module.finBasis ℤ (idealLat c (Targets.Kc c) a ha).Λ).reindex (finCongr hrkL)
  let b : Module.Basis (Fin c.totient) ℤ a := bL.map eIdeal.symm
  let bTop : Module.Basis (Fin c.totient) ℤ (⊤ : Submodule ℤ (idealLat c (Targets.Kc c) a ha).Λ) :=
    bL.map Submodule.topEquiv.symm
  rw [detSq_eq (idealLat c (Targets.Kc c) a ha) ⊤ bTop]
  have hbi : ∀ i, ((bTop i : (idealLat c (Targets.Kc c) a ha).Λ).1 0) = (b i : Targets.Rc c) :=
    fun _ => rfl
  have hmat :
      (Matrix.of fun i j => (((idealLat c (Targets.Kc c) a ha).B (bTop i) (bTop j) : ℚ) : ℝ)) =
        Matrix.of fun i j => Targets.hip c ((b i : Targets.Rc c) : Targets.Kc c)
          ((b j : Targets.Rc c) : Targets.Kc c) := by
    ext i j
    simp only [Matrix.of_apply, idealLat_B, hbi]
    exact form_eq_hip c _ _
  rw [hmat]
  change |Targets.gramDet c (fun i => ((b i : Targets.Rc c) : Targets.Kc c))| = _
  rw [Targets.gramDet_ideal c hc a ha b, mul_div_assoc, ← Targets.nu_pow c]
  have hnn : 0 ≤ ((Ideal.absNorm a : ℕ) : ℝ) ^ 2 * CycC.nu c ^ (2 * c.totient) := by
    have := (nu_pos c).le
    positivity
  exact abs_of_nonneg hnn

/-- Squared covolume of a nonzero ideal lattice: `detSq (idealLat c K a ha) ⊤ = Nm(a)² ν_c^(2 φ(c))`. -/
theorem detSq_idealLat (hc : 3 ≤ c) (K : Type) [Field K] [NumberField K]
    [IsCyclotomicExtension {c} ℚ K] (a : Ideal (𝓞 K)) (ha : a ≠ ⊥) :
    detSq (idealLat c K a ha) ⊤ =
      (Ideal.absNorm a : ℝ) ^ 2 * CycC.nu c ^ (2 * c.totient) := by
  let e : K ≃ₐ[ℚ] Targets.Kc c := IsCyclotomicExtension.algEquiv {c} ℚ K (Targets.Kc c)
  let eO : 𝓞 K ≃+* 𝓞 (Targets.Kc c) := NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv
  let a' : Ideal (𝓞 (Targets.Kc c)) := a.map eO.toRingHom
  have ha' : a' ≠ ⊥ := by
    intro hbot
    apply ha
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx' : eO x ∈ a' := Ideal.mem_map_of_mem eO.toRingHom hx
    rw [hbot, Submodule.mem_bot] at hx'
    exact eO.injective (hx'.trans (map_zero eO).symm)
  have hnorm : Ideal.absNorm a' = Ideal.absNorm a := by
    rw [Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_natCard]
    exact (Nat.card_congr (Ideal.quotientEquiv a a' eO rfl).toEquiv).symm
  have hinv_mem : ∀ y ∈ a', eO.symm y ∈ a := by
    intro y hy
    rcases (Ideal.mem_map_iff_of_surjective eO.toRingHom eO.surjective).mp hy with ⟨w, hw, hwy⟩
    rw [← hwy]
    change eO.symm (eO w) ∈ a
    rwa [eO.symm_apply_apply]
  let φ : (idealLat c K a ha).Λ ≃ₗ[ℤ] (idealLat c (Targets.Kc c) a' ha').Λ :=
    { toFun := fun x => ⟨fun i => eO (x.1 i), fun i _ => Ideal.mem_map_of_mem _ (x.2 i (Set.mem_univ i))⟩
      invFun := fun y => ⟨fun i => eO.symm (y.1 i), fun i _ => hinv_mem _ (y.2 i (Set.mem_univ i))⟩
      left_inv := fun x => Subtype.ext (funext fun i => eO.symm_apply_apply (x.1 i))
      right_inv := fun y => Subtype.ext (funext fun i => eO.apply_symm_apply (y.1 i))
      map_add' := fun x y => Subtype.ext (funext fun i => map_add eO (x.1 i) (y.1 i))
      map_smul' := fun r x => Subtype.ext (funext fun i => map_zsmul eO r (x.1 i)) }
  have hφ : ∀ x y, (idealLat c (Targets.Kc c) a' ha').B (φ x) (φ y) =
      (idealLat c K a ha).B x y := by
    intro x y
    simp only [idealLat_B]
    change U12L19.form c (Targets.Kc c) (e (x.1 0 : K)) (e (y.1 0 : K)) =
      U12L19.form c K (x.1 0 : K) (y.1 0 : K)
    exact form_algEquiv c e (x.1 0 : K) (y.1 0 : K)
  rw [detSq_top_of_isom φ hφ, detSq_idealLat_Kc c hc a' ha', hnorm]

/-- Normalized determinant of a nonzero ideal lattice:
`nd (idealLat c K a ha) ⊤ = CycC.nu c * (Ideal.absNorm a : ℝ) ^ (1 / φ(c))`. -/
theorem nd_idealLat (hc : 3 ≤ c) (K : Type) [Field K] [NumberField K]
    [IsCyclotomicExtension {c} ℚ K] (a : Ideal (𝓞 K)) (ha : a ≠ ⊥) :
    nd (idealLat c K a ha) ⊤ =
      CycC.nu c * (Ideal.absNorm a : ℝ) ^ (1 / (Nat.totient c : ℝ)) := by
  have hn_pos : (0 : ℝ) < (c.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos c)
  have hnu_nn : 0 ≤ CycC.nu c := (nu_pos c).le
  have hNm_nn : (0 : ℝ) ≤ (Ideal.absNorm a : ℝ) := Nat.cast_nonneg _
  rw [nd, detSq_idealLat c hc K a ha, rkL_idealLat c K a ha,
    Real.mul_rpow (sq_nonneg _) (pow_nonneg hnu_nn _)]
  have h1 : ((Ideal.absNorm a : ℝ) ^ 2) ^ (1 / (2 * (c.totient : ℝ))) =
      (Ideal.absNorm a : ℝ) ^ (1 / (c.totient : ℝ)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hNm_nn]
    congr 1
    rw [Nat.cast_ofNat, mul_one_div, ← div_div, div_self two_ne_zero]
  have h2 : (CycC.nu c ^ (2 * c.totient)) ^ (1 / (2 * (c.totient : ℝ))) = CycC.nu c := by
    rw [← Real.rpow_natCast _ (2 * c.totient), ← Real.rpow_mul hnu_nn]
    have hexp : ((2 * c.totient : ℕ) : ℝ) * (1 / (2 * (c.totient : ℝ))) = 1 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_one_div_cancel (mul_ne_zero two_ne_zero hn_pos.ne')]
    rw [hexp, Real.rpow_one]
  rw [h1, h2, mul_comm]

end IdealLat

section PowLatAndLamA

variable (c : ℕ) [NeZero c]

/-- Squared covolume of `(Targets.Rc c)^k` with arbitrary positive rational coordinate weights `wt`. -/
private lemma detSq_top_subLat_Kc {k : ℕ} (wt : Fin k → ℚ) (hwt : ∀ i, 0 < wt i) :
    detSq (subLat c (Targets.Kc c) ⊤ wt hwt) ⊤ =
      (∏ i : Fin k, (wt i : ℝ) ^ c.totient) * CycC.nu c ^ (2 * k * c.totient) := by
  let idxEquiv : (Σ _ : Fin k, Fin c.totient) ≃ Fin c.totient × Fin k :=
    (Equiv.sigmaEquivProd (Fin k) (Fin c.totient)).trans (Equiv.prodComm (Fin k) (Fin c.totient))
  let bPi : Module.Basis (Fin c.totient × Fin k) ℤ (Fin k → Targets.Rc c) :=
    (Pi.basis (fun _ : Fin k => Targets.pbasis c)).reindex idxEquiv
  have hbPi_eq : ∀ (a : Fin c.totient) (i : Fin k),
      bPi (a, i) = Pi.single i (Targets.pbasis c a) := by
    intro a i
    dsimp only [bPi]
    rw [Module.Basis.reindex_apply]
    exact Pi.basis_apply (fun _ : Fin k => Targets.pbasis c) ⟨i, a⟩
  let eTop : (Fin k → Targets.Rc c) ≃ₗ[ℤ]
      (⊤ : Submodule ℤ (subLat c (Targets.Kc c) ⊤ wt hwt).Λ) :=
    { toFun := fun v => ⟨⟨v, Submodule.mem_top⟩, Submodule.mem_top⟩
      invFun := fun x => x.1.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let bTop : Module.Basis (Fin c.totient × Fin k) ℤ
      (⊤ : Submodule ℤ (subLat c (Targets.Kc c) ⊤ wt hwt).Λ) :=
    bPi.map eTop
  let G0 : Matrix (Fin c.totient) (Fin c.totient) ℝ :=
    Matrix.of fun a b => Targets.hip c ((Targets.pbasis c a : Targets.Rc c) : Targets.Kc c)
      ((Targets.pbasis c b : Targets.Rc c) : Targets.Kc c)
  have hmat :
      (Matrix.of fun p q : Fin c.totient × Fin k =>
          (((subLat c (Targets.Kc c) ⊤ wt hwt).B (bTop p) (bTop q) : ℚ) : ℝ)) =
        Matrix.blockDiagonal (fun i : Fin k => (wt i : ℝ) • G0) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [Matrix.of_apply, subLat_B, Rat.cast_sum, Rat.cast_mul]
    change ∑ l : Fin k, (wt l : ℝ) *
        ((U12L19.form c (Targets.Kc c) (bPi (a, i) l : Targets.Kc c)
          (bPi (b, j) l : Targets.Kc c) : ℚ) : ℝ) = _
    by_cases hij : i = j
    · subst hij
      rw [Matrix.blockDiagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · simp only [hbPi_eq, Pi.single_eq_same]
        congr 1
        exact form_eq_hip c _ _
      · intro l _ hli
        simp [hbPi_eq, Pi.single_eq_of_ne hli, U12L19.form]
      · intro h; exact absurd (Finset.mem_univ i) h
    · rw [Matrix.blockDiagonal_apply_ne _ _ _ hij]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hli : l = i
      · subst hli
        simp [hbPi_eq, Pi.single_eq_of_ne hij, U12L19.form]
      · simp [hbPi_eq, Pi.single_eq_of_ne hli, U12L19.form]
  rw [detSq_eq (subLat c (Targets.Kc c) ⊤ wt hwt) ⊤ bTop, hmat, Matrix.det_blockDiagonal]
  have hG0_det : G0.det = CycC.nu c ^ (2 * c.totient) := by
    change Targets.gramDet c (fun a => ((Targets.pbasis c a : Targets.Rc c) : Targets.Kc c)) = _
    rw [Targets.gramDet_pbasis c, ← Targets.nu_pow c]
  have hdet_each : ∀ i : Fin k, ((wt i : ℝ) • G0).det =
      (wt i : ℝ) ^ c.totient * CycC.nu c ^ (2 * c.totient) := by
    intro i
    rw [Matrix.det_smul, Fintype.card_fin, hG0_det]
  simp_rw [hdet_each]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  have hexp : 2 * c.totient * k = 2 * k * c.totient := by ring
  rw [hexp]
  have hnn : 0 ≤ (∏ i : Fin k, (wt i : ℝ) ^ c.totient) * CycC.nu c ^ (2 * k * c.totient) := by
    refine mul_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg (Rat.cast_pos.mpr (hwt i)).le _)
      (pow_nonneg (nu_pos c).le _)
  exact abs_of_nonneg hnn

/-- Squared covolume of `(𝓞 K)^k` with arbitrary positive rational coordinate weights `wt`. -/
theorem detSq_top_subLat (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {c} ℚ K]
    {k : ℕ} (wt : Fin k → ℚ) (hwt : ∀ i, 0 < wt i) :
    detSq (subLat c K ⊤ wt hwt) ⊤ =
      (∏ i : Fin k, (wt i : ℝ) ^ c.totient) * CycC.nu c ^ (2 * k * c.totient) := by
  let e : K ≃ₐ[ℚ] Targets.Kc c := IsCyclotomicExtension.algEquiv {c} ℚ K (Targets.Kc c)
  let eO : 𝓞 K ≃+* 𝓞 (Targets.Kc c) := NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv
  let φ : (subLat c K ⊤ wt hwt).Λ ≃ₗ[ℤ] (subLat c (Targets.Kc c) ⊤ wt hwt).Λ :=
    { toFun := fun x => ⟨fun i => eO (x.1 i), Submodule.mem_top⟩
      invFun := fun y => ⟨fun i => eO.symm (y.1 i), Submodule.mem_top⟩
      left_inv := fun x => Subtype.ext (funext fun i => eO.symm_apply_apply (x.1 i))
      right_inv := fun y => Subtype.ext (funext fun i => eO.apply_symm_apply (y.1 i))
      map_add' := fun x y => Subtype.ext (funext fun i => map_add eO (x.1 i) (y.1 i))
      map_smul' := fun r x => Subtype.ext (funext fun i => map_zsmul eO r (x.1 i)) }
  have hφ : ∀ x y, (subLat c (Targets.Kc c) ⊤ wt hwt).B (φ x) (φ y) =
      (subLat c K ⊤ wt hwt).B x y := by
    intro x y
    simp only [subLat_B]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    change U12L19.form c (Targets.Kc c) (e (x.1 i : K)) (e (y.1 i : K)) =
      U12L19.form c K (x.1 i : K) (y.1 i : K)
    exact form_algEquiv c e (x.1 i : K) (y.1 i : K)
  rw [detSq_top_of_isom φ hφ]
  exact detSq_top_subLat_Kc c wt hwt

/-- Squared covolume of `(𝓞 K)^(d+m)` with weights `omegaWt d m ω2`:
`detSq = ω2^(d φ(c)) · ν_c^(2 (d + m) φ(c))`. -/
theorem detSq_powLat (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {c} ℚ K]
    (d m : ℕ) (ω2 : ℚ) (hω2 : 0 < ω2) :
    detSq (subLat c K ⊤ (omegaWt d m ω2) (omegaWt_pos d m hω2)) ⊤ =
      (ω2 : ℝ) ^ (d * c.totient) * CycC.nu c ^ (2 * (d + m) * c.totient) := by
  rw [detSq_top_subLat c K (omegaWt d m ω2) (omegaWt_pos d m hω2)]
  congr 1
  rw [Fin.prod_univ_add]
  simp only [omegaWt_castAdd, omegaWt_natAdd, Rat.cast_one, one_pow, Finset.prod_const_one,
    mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  rw [mul_comm c.totient d]

/-- Cardinality of `𝓞 K ⧸ q 𝓞 K` for any `q : ℕ` (without primality assumptions). -/
theorem card_R_mod_q_any (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {c} ℚ K]
    (q : ℕ) :
    Nat.card (𝓞 K ⧸ U12L13.qI K q) = q ^ c.totient := by
  rw [← Ideal.absNorm_eq_natCard, U12L13.qI, Ideal.absNorm_span_singleton]
  have hq : (q : 𝓞 K) = algebraMap ℤ (𝓞 K) (q : ℤ) := by simp
  rw [hq, Algebra.norm_algebraMap, finrank_ringOfIntegers c K]
  simp

/-- The linear map `LamAMap q A` is surjective onto `(𝓞 K / q 𝓞 K)^m`. -/
theorem LamAMap_surjective {K : Type} [Field K] [NumberField K] {d m : ℕ} (q : ℕ)
    (A : Matrix (Fin m) (Fin d) (𝓞 K ⧸ U12L13.qI K q)) :
    Function.Surjective (LamAMap q A) := by
  intro y
  choose r hr using fun j : Fin m => Ideal.Quotient.mk_surjective (I := U12L13.qI K q) (y j)
  refine ⟨Fin.append (fun _ : Fin d => (0 : 𝓞 K)) r, ?_⟩
  ext j
  simp [LamAMap, Fin.append_left, Fin.append_right, hr]

/-- The `q`-ary module lattice `LamA q A` has additive index `q^(m φ(c))` in `(𝓞 K)^(d+m)`. -/
theorem index_LamA (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {c} ℚ K]
    {d m : ℕ} (q : ℕ) (A : Matrix (Fin m) (Fin d) (𝓞 K ⧸ U12L13.qI K q)) :
    (LamA q A).toAddSubgroup.index = q ^ (m * c.totient) := by
  have hcomap : (LamA q A).toAddSubgroup =
      (⊥ : AddSubgroup (Fin m → 𝓞 K ⧸ U12L13.qI K q)).comap (LamAMap q A).toAddMonoidHom := by
    ext v
    simp [LamA]
  rw [hcomap, AddSubgroup.index_comap_of_surjective _ (LamAMap_surjective q A), AddSubgroup.index_bot,
    Nat.card_fun]
  have hcard_m : Nat.card (Fin m) = m := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [hcard_m, card_R_mod_q_any c K q, ← pow_mul, mul_comm c.totient m]

/-- Normalized determinant of the `ω`-weighted `q`-ary module lattice `Λ_A^ω`:
`nd (Λ_A^ω) = ν_c · λ_q` where `λ_q = (√ω2)^(d/(d+m)) · q^(m/(d+m))`. -/
theorem nd_LamA (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {c} ℚ K]
    {d m : ℕ} (hd : 0 < d + m) (q : ℕ) (hq : 0 < q)
    (A : Matrix (Fin m) (Fin d) (𝓞 K ⧸ U12L13.qI K q)) (ω2 : ℚ) (hω2 : 0 < ω2) :
    nd (subLat c K (LamA q A) (omegaWt d m ω2) (omegaWt_pos d m hω2)) ⊤ =
      CycC.nu c * U12XT10.lamq (Real.sqrt (ω2 : ℝ)) q d m (d + m) := by
  let hwt := omegaWt_pos d m hω2
  let Ltop := subLat c K (⊤ : Submodule (𝓞 K) (Fin (d + m) → 𝓞 K)) (omegaWt d m ω2) hwt
  let L := subLat c K (LamA q A) (omegaWt d m ω2) hwt
  let W : Submodule ℤ Ltop.Λ :=
    ((LamA q A).restrictScalars ℤ).comap
      ((⊤ : Submodule (𝓞 K) (Fin (d + m) → 𝓞 K)).subtype.restrictScalars ℤ)
  let eW : (⊤ : Submodule ℤ L.Λ) ≃ₗ[ℤ] W :=
    { toFun := fun x => ⟨⟨x.1.1, Submodule.mem_top⟩, x.1.2⟩
      invFun := fun y => ⟨⟨y.1.1, y.2⟩, Submodule.mem_top⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hdet_eq : detSq L ⊤ = detSq Ltop W := by
    let b := Module.finBasis ℤ (⊤ : Submodule ℤ L.Λ)
    rw [detSq_eq L ⊤ b, detSq_eq Ltop W (b.map eW)]
    apply congrArg (fun M : Matrix _ _ ℝ => |M.det|)
    ext i j
    rfl
  have hrk_eq : rkL L ⊤ = rkL Ltop W := eW.finrank_eq
  have hW_index : W.toAddSubgroup.index = q ^ (m * c.totient) := by
    let g : Ltop.Λ →+ (Fin (d + m) → 𝓞 K) :=
      { toFun := fun x => x.1
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hgsurj : Function.Surjective g := fun v => ⟨⟨v, Submodule.mem_top⟩, rfl⟩
    have hcomap : W.toAddSubgroup = (LamA q A).toAddSubgroup.comap g := by
      ext x; rfl
    rw [hcomap, AddSubgroup.index_comap_of_surjective _ hgsurj, index_LamA c K q A]
  have hfin_W : W.toAddSubgroup.index ≠ 0 := by
    rw [hW_index]
    exact pow_ne_zero _ hq.ne'
  have hdet_top : detSq Ltop ⊤ =
      (ω2 : ℝ) ^ (d * c.totient) * CycC.nu c ^ (2 * (d + m) * c.totient) :=
    detSq_powLat c K d m ω2 hω2
  have hdet_W : detSq Ltop W =
      ((q : ℝ) ^ (m * c.totient)) ^ 2 *
        ((ω2 : ℝ) ^ (d * c.totient) * CycC.nu c ^ (2 * (d + m) * c.totient)) := by
    rw [detSq_index_top Ltop W hfin_W, hW_index, hdet_top, Nat.cast_pow]
  have hfin_LamA : (LamA q A).toAddSubgroup.index ≠ 0 := by
    rw [index_LamA c K q A]
    exact pow_ne_zero _ hq.ne'
  have hrk_L : rkL L ⊤ = (d + m) * c.totient := by
    rw [rkL_top]
    exact finrank_of_index_ne_zero c K (LamA q A) hfin_LamA
  have hω2_pos : (0 : ℝ) < (ω2 : ℝ) := Rat.cast_pos.mpr hω2
  have hω_pos : 0 < Real.sqrt (ω2 : ℝ) := Real.sqrt_pos.mpr hω2_pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hnu_pos : 0 < CycC.nu c := nu_pos c
  have hn_pos : 0 < c.totient := Nat.totient_pos.mpr (NeZero.pos c)
  set X : ℝ :=
    Real.sqrt (ω2 : ℝ) ^ (d * c.totient) * (q : ℝ) ^ (m * c.totient) *
      CycC.nu c ^ ((d + m) * c.totient) with hX_def
  have hX_nn : 0 ≤ X := by rw [hX_def]; positivity
  have hdet_sq : detSq L ⊤ = X ^ 2 := by
    rw [hdet_eq, hdet_W, hX_def]
    have hsq : (Real.sqrt (ω2 : ℝ) ^ (d * c.totient)) ^ 2 = (ω2 : ℝ) ^ (d * c.totient) := by
      rw [← pow_mul, mul_comm (d * c.totient) 2, pow_mul, Real.sq_sqrt hω2_pos.le]
    have hnu_sq : (CycC.nu c ^ ((d + m) * c.totient)) ^ 2 =
        CycC.nu c ^ (2 * (d + m) * c.totient) := by
      rw [← pow_mul]; congr 1; ring
    calc ((q : ℝ) ^ (m * c.totient)) ^ 2 *
          ((ω2 : ℝ) ^ (d * c.totient) * CycC.nu c ^ (2 * (d + m) * c.totient))
        = (Real.sqrt (ω2 : ℝ) ^ (d * c.totient)) ^ 2 * ((q : ℝ) ^ (m * c.totient)) ^ 2 *
            (CycC.nu c ^ ((d + m) * c.totient)) ^ 2 := by rw [hsq, hnu_sq]; ring
      _ = (Real.sqrt (ω2 : ℝ) ^ (d * c.totient) * (q : ℝ) ^ (m * c.totient) *
            CycC.nu c ^ ((d + m) * c.totient)) ^ 2 := by ring
  change nd L ⊤ = _
  rw [nd, hdet_sq, hrk_L, ← Real.rpow_natCast X 2, ← Real.rpow_mul hX_nn]
  have hexp : ((2 : ℕ) : ℝ) * (1 / (2 * (((d + m) * c.totient : ℕ) : ℝ))) =
      1 / (((d + m) * c.totient : ℕ) : ℝ) := by
    rw [Nat.cast_ofNat, mul_one_div, ← div_div, div_self two_ne_zero]
  rw [hexp]
  exact U12XT10.nd_Lambda (Real.sqrt (ω2 : ℝ)) (q : ℝ) (CycC.nu c) d m c.totient
    hω_pos hq_pos hnu_pos hn_pos hd

end PowLatAndLamA

end U12A2
