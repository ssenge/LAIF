import Mathlib
import CycA
import CycF
import U12L22_Setup
import U12L22_Det
import U12L22_Ring
import U12L22_Mod
import U12L22_Gen
import U12L22_Free
import U12L22_Prob

/-!
# Lemma 22(b): `X/qX ≅ q^{-1}X/X`

For an injective `R`-linear map `f : X → Y` into a module `Y` on which multiplication by `q` is bijective, the
map `x ↦ q^{-1} f(x)` induces an isomorphism from `X/qX` to `q^{-1}f(X) / f(X)`.
-/

open Polynomial

namespace U12L22

noncomputable section

section qinv

variable {R X Y : Type*} [CommRing R] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]

/-- `q^{-1} f(X)`: the elements of `Y` whose `q`-multiple lies in `f(X)`. -/
def qinvSub (f : X →ₗ[R] Y) (q : ℕ) : Submodule R Y :=
  (LinearMap.range f).comap ((q : R) • (LinearMap.id : Y →ₗ[R] Y))

lemma mem_qinvSub (f : X →ₗ[R] Y) (q : ℕ) (y : Y) : y ∈ qinvSub f q ↔ (q : R) • y ∈ LinearMap.range f := by
  simp [qinvSub]

/-- `f(X)` as a submodule of `q^{-1} f(X)`. -/
def fSub (f : X →ₗ[R] Y) (q : ℕ) : Submodule R (qinvSub f q) :=
  (LinearMap.range f).comap (qinvSub f q).subtype

/-- `q^{-1} f(X) / f(X)`. -/
abbrev QinvQuot (f : X →ₗ[R] Y) (q : ℕ) := (qinvSub f q) ⧸ (fSub f q)

variable (f : X →ₗ[R] Y) (q : ℕ)

/-- Division by `q` on `Y`. -/
def divq (hq : Function.Bijective ((q : R) • (LinearMap.id : Y →ₗ[R] Y))) : Y ≃ₗ[R] Y :=
  (LinearEquiv.ofBijective _ hq).symm

lemma smul_divq (hq : Function.Bijective ((q : R) • (LinearMap.id : Y →ₗ[R] Y))) (y : Y) :
    (q : R) • divq q hq y = y := by
  exact (LinearEquiv.ofBijective _ hq).apply_symm_apply y

lemma divq_smul (hq : Function.Bijective ((q : R) • (LinearMap.id : Y →ₗ[R] Y))) (y : Y) :
    divq q hq ((q : R) • y) = y := by
  exact (LinearEquiv.ofBijective _ hq).symm_apply_apply y

variable (hq : Function.Bijective ((q : R) • (LinearMap.id : Y →ₗ[R] Y)))

/-- `x ↦ q^{-1} f(x)`, into `q^{-1} f(X)`. -/
def theta0 : X →ₗ[R] qinvSub f q :=
  LinearMap.codRestrict (qinvSub f q) ((divq q hq : Y →ₗ[R] Y) ∘ₗ f) (fun x => by
    rw [mem_qinvSub]
    show (q : R) • divq q hq (f x) ∈ _
    rw [smul_divq]
    exact ⟨x, rfl⟩)

lemma theta0_coe (x : X) : ((theta0 f q hq x : qinvSub f q) : Y) = divq q hq (f x) := rfl

/-- The map `X/qX → q^{-1} f(X) / f(X)`. -/
def theta (P : Submodule R X) (hP : ∀ x, x ∈ P ↔ ∃ z, (q : R) • z = x) : X ⧸ P →ₗ[R] QinvQuot f q :=
  P.liftQ ((fSub f q).mkQ ∘ₗ theta0 f q hq) (by
    intro x hx
    obtain ⟨z, rfl⟩ := (hP x).1 hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    show divq q hq (f ((q : R) • z)) ∈ LinearMap.range f
    rw [map_smul, divq_smul]
    exact ⟨z, rfl⟩)

lemma theta_mk (P : Submodule R X) (hP : ∀ x, x ∈ P ↔ ∃ z, (q : R) • z = x) (x : X) :
    theta f q hq P hP (Submodule.Quotient.mk x) = Submodule.Quotient.mk (theta0 f q hq x) := rfl

/-- `X/qX ≅ q^{-1} f(X) / f(X)`. -/
theorem theta_bijective (hf : Function.Injective f) (P : Submodule R X)
    (hP : ∀ x, x ∈ P ↔ ∃ z, (q : R) • z = x) : Function.Bijective (theta f q hq P hP) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    rw [theta_mk, Submodule.Quotient.mk_eq_zero] at ha
    obtain ⟨z, hz⟩ : divq q hq (f x) ∈ LinearMap.range f := ha
    have h1 : f x = f ((q : R) • z) := by
      rw [map_smul, hz, smul_divq]
    have h2 : x = (q : R) • z := hf h1
    rw [Submodule.Quotient.mk_eq_zero, hP]
    exact ⟨z, h2.symm⟩
  · intro a
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨x, hx⟩ : (q : R) • y ∈ LinearMap.range f := (mem_qinvSub f q y).1 hy
    refine ⟨Submodule.Quotient.mk x, ?_⟩
    rw [theta_mk]
    congr 1
    apply Subtype.ext
    rw [theta0_coe, hx, divq_smul]

end qinv

section concrete

variable {L : CycA.EucLat} {c k : ℕ} [NeZero c]

/-- The nonzero integers, inside `R`. -/
abbrev Sq (c : ℕ) [NeZero c] : Submonoid (Rc c) := Algebra.algebraMapSubmonoid (Rc c) (nonZeroDivisors ℤ)

/-- `R ⊗ Q`. -/
abbrev RQ (c : ℕ) [NeZero c] := Localization (Sq c)

/-- `M ⊗ Q`. -/
abbrev VQ (M : CycA.ModLat L c k) := LocalizedModule (Sq c) (RMod M)

/-- The inclusion `M → M ⊗ Q`. -/
abbrev locQ (M : CycA.ModLat L c k) : RMod M →ₗ[Rc c] VQ M := LocalizedModule.mkLinearMap (Sq c) (RMod M)

lemma Sq_le : Sq c ≤ nonZeroDivisors (Rc c) :=
  map_le_nonZeroDivisors_of_injective _ (FaithfulSMul.algebraMap_injective _ _) le_rfl

lemma natCast_mem_Sq (q : ℕ) (hq : q ≠ 0) : (q : Rc c) ∈ Sq c :=
  Submonoid.mem_map.2 ⟨(q : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hq), by simp⟩

lemma bij_RQ (q : ℕ) (hq : q ≠ 0) :
    Function.Bijective ((q : Rc c) • (LinearMap.id : RQ c →ₗ[Rc c] RQ c)) := by
  have hu : IsUnit (algebraMap (Rc c) (RQ c) (q : Rc c)) :=
    IsLocalization.map_units (RQ c) ⟨(q : Rc c), natCast_mem_Sq q hq⟩
  have : ⇑((q : Rc c) • (LinearMap.id : RQ c →ₗ[Rc c] RQ c)) =
      fun y => algebraMap (Rc c) (RQ c) (q : Rc c) * y := by
    ext y; simp [Algebra.smul_def]
  rw [this]
  exact (Units.mulLeft hu.unit).bijective

lemma bij_VQ (M : CycA.ModLat L c k) (q : ℕ) (hq : q ≠ 0) :
    Function.Bijective ((q : Rc c) • (LinearMap.id : VQ M →ₗ[Rc c] VQ M)) := by
  have hu := IsLocalizedModule.map_units (locQ M) (⟨(q : Rc c), natCast_mem_Sq q hq⟩ : Sq c)
  have h2 : (algebraMap (Rc c) (Module.End (Rc c) (VQ M)) (q : Rc c)) =
      ((q : Rc c) • (LinearMap.id : VQ M →ₗ[Rc c] VQ M)) := by
    ext y; simp [Nat.cast_smul_eq_nsmul]
  rw [← h2]
  exact Module.End.isUnit_iff _ |>.1 hu

lemma locQ_injective (M : CycA.ModLat L c k) : Function.Injective (locQ M) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (Sq c) (locQ M)).1 hx
  exact (smul_eq_zero.1 hs).resolve_left (nonZeroDivisors.ne_zero (Sq_le s.2))

/-- the inclusion `R → R ⊗ Q` -/
abbrev fR (c : ℕ) [NeZero c] : Rc c →ₗ[Rc c] RQ c := Algebra.linearMap (Rc c) (RQ c)

lemma fR_injective : Function.Injective (fR c) := IsLocalization.injective (RQ c) Sq_le

lemma qIdeal_hP (q : ℕ) : ∀ x, x ∈ qIdeal c q ↔ ∃ z : Rc c, (q : Rc c) • z = x := by
  intro x
  rw [qIdeal_mem_iff]
  constructor
  · rintro ⟨y, rfl⟩; exact ⟨y, by rw [zsmul_eq_mul, smul_eq_mul]; simp⟩
  · rintro ⟨y, rfl⟩; exact ⟨y, by rw [zsmul_eq_mul, smul_eq_mul]; simp⟩

lemma qM_hP (M : CycA.ModLat L c k) (q : ℕ) :
    ∀ x, x ∈ qIdeal c q • (⊤ : Submodule (Rc c) (RMod M)) ↔ ∃ z : RMod M, (q : Rc c) • z = x := by
  intro x
  rw [mem_qsmul_iff]
  simp only [natCast_smul_R]

/-- `R/qR → q^{-1}R/R` -/
def thetaR (q : ℕ) (hq : q ≠ 0) : Rq c q →ₗ[Rc c] QinvQuot (fR c) q :=
  theta (fR c) q (bij_RQ q hq) (qIdeal c q) (qIdeal_hP q)

/-- `M/qM → q^{-1}M/M` -/
def thetaM (M : CycA.ModLat L c k) (q : ℕ) (hq : q ≠ 0) : MQ M q →ₗ[Rc c] QinvQuot (locQ M) q :=
  theta (locQ M) q (bij_VQ M q hq) (qIdeal c q • (⊤ : Submodule (Rc c) (RMod M))) (qM_hP M q)

lemma thetaR_bijective (q : ℕ) (hq : q ≠ 0) : Function.Bijective (thetaR (c := c) q hq) :=
  theta_bijective _ q _ fR_injective _ _

lemma thetaM_bijective (M : CycA.ModLat L c k) (q : ℕ) (hq : q ≠ 0) :
    Function.Bijective (thetaM M q hq) :=
  theta_bijective _ q _ (locQ_injective M) _ _

lemma psi0_mem (M : CycA.ModLat L c k) (q : ℕ) (g : RMod M) (x : qinvSub (fR c) q) :
    (x : RQ c) • locQ M g ∈ qinvSub (locQ M) q := by
  obtain ⟨r, hr⟩ := (mem_qinvSub (fR c) q x.1).1 x.2
  rw [mem_qinvSub]
  refine ⟨r • g, ?_⟩
  have h1 : algebraMap (Rc c) (RQ c) r = (q : Rc c) • (x : RQ c) := hr
  rw [map_smul, ← algebraMap_smul (RQ c) r (locQ M g), h1, smul_assoc]

/-- `x ↦ x g`, from `q^{-1}R` into `q^{-1}M`. -/
def psi0 (M : CycA.ModLat L c k) (q : ℕ) (g : RMod M) :
    qinvSub (fR c) q →ₗ[Rc c] qinvSub (locQ M) q where
  toFun x := ⟨(x : RQ c) • locQ M g, psi0_mem M q g x⟩
  map_add' x y := by apply Subtype.ext; simp [add_smul]
  map_smul' r x := by apply Subtype.ext; simp [smul_assoc]

/-- `x ↦ x g`, from `q^{-1}R/R` to `q^{-1}M/M`. -/
def psi (M : CycA.ModLat L c k) (q : ℕ) (g : RMod M) : QinvQuot (fR c) q →ₗ[Rc c] QinvQuot (locQ M) q :=
  Submodule.mapQ _ _ (psi0 M q g) (by
    intro x hx
    obtain ⟨r, hr⟩ : (x : RQ c) ∈ LinearMap.range (fR c) := hx
    show (psi0 M q g x : VQ M) ∈ LinearMap.range (locQ M)
    refine ⟨r • g, ?_⟩
    show locQ M (r • g) = (x : RQ c) • locQ M g
    rw [map_smul, ← hr]
    exact (algebraMap_smul (RQ c) r (locQ M g)).symm)

/-- The map `(c_i) ↦ ∑ c_i g_i`, from `(q^{-1}R/R)^k` to `q^{-1}M/M`. -/
def Psi (M : CycA.ModLat L c k) (q : ℕ) (g : Fin k → RMod M) :
    (Fin k → QinvQuot (fR c) q) →ₗ[Rc c] QinvQuot (locQ M) q :=
  ∑ i, (psi M q (g i)).comp (LinearMap.proj i)

lemma psi_one (M : CycA.ModLat L c k) (q : ℕ) (hq : q ≠ 0) (g : RMod M) :
    psi M q g (thetaR q hq (1 : Rq c q)) = thetaM M q hq (Submodule.Quotient.mk g) := by
  have h1 : (1 : Rq c q) = Submodule.Quotient.mk (1 : Rc c) := rfl
  rw [h1]
  show psi M q g (Submodule.Quotient.mk (theta0 (fR c) q (bij_RQ q hq) 1)) =
    Submodule.Quotient.mk (theta0 (locQ M) q (bij_VQ M q hq) g)
  show Submodule.Quotient.mk (psi0 M q g (theta0 (fR c) q (bij_RQ q hq) 1)) = _
  congr 1
  apply Subtype.ext
  show (divq q (bij_RQ (c := c) q hq) (fR c 1)) • locQ M g = divq q (bij_VQ M q hq) (locQ M g)
  apply (bij_VQ M q hq).1
  show (q : Rc c) • ((divq q (bij_RQ (c := c) q hq) (fR c 1)) • locQ M g) =
    (q : Rc c) • divq q (bij_VQ M q hq) (locQ M g)
  rw [smul_divq, ← smul_assoc, smul_divq]
  simp

lemma Psi_theta (M : CycA.ModLat L c k) (q : ℕ) (hq : q ≠ 0) (g : Fin k → RMod M)
    (a : Fin k → Rq c q) :
    Psi M q g (fun i => thetaR q hq (a i)) =
      thetaM M q hq (Fintype.linearCombination (Rq c q)
        (fun i => (Submodule.Quotient.mk (g i) : MQ M q)) a) := by
  rw [Fintype.linearCombination_apply, map_sum]
  simp only [Psi, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (a i)
  have h1 : a i = r • (1 : Rq c q) := by
    rw [← hr, Algebra.smul_def]; simp
  have h2 : a i • (Submodule.Quotient.mk (g i) : MQ M q) = r • Submodule.Quotient.mk (g i) := by
    rw [h1, smul_assoc, one_smul]
  rw [h2, h1, map_smul, map_smul, psi_one, map_smul]

/-- **Lemma 22(b).** If the determinant is prime to `q`, then `(c_i) ↦ ∑ c_i g_i` is an isomorphism of
`R`-modules from `(q^{-1}R/R)^k` to `q^{-1}M/M`. -/
theorem lemma22b (M : CycA.ModLat L c k) (b : Module.Basis (Fin k × Fin (Nat.totient c)) ℤ L.Λ)
    (q : ℕ) [NeZero q] (g : Fin k → L.Λ) (hg : IsCoprime (Dmat M b g).det (q : ℤ)) :
    Function.Bijective (Psi M q (fun i => toR M (g i))) := by
  have hq : q ≠ 0 := NeZero.ne q
  have hspan := (isCoprime_det_iff_span M b q g).1 hg
  have hΦ := linComb_bijective M q b g hspan
  let E : (Fin k → Rq c q) ≃ₗ[Rc c] (Fin k → QinvQuot (fR c) q) :=
    LinearEquiv.piCongrRight fun _ => LinearEquiv.ofBijective (thetaR q hq) (thetaR_bijective q hq)
  have hfun : ⇑(Psi M q (fun i => toR M (g i))) =
      (thetaM M q hq) ∘ (Fintype.linearCombination (Rq c q)
        (fun i => (Submodule.Quotient.mk (toR M (g i)) : MQ M q))) ∘ E.symm := by
    funext y
    have h1 : y = fun i => thetaR q hq ((E.symm y) i) := by
      funext i
      have := E.apply_symm_apply y
      exact (congrFun this i).symm
    conv_lhs => rw [h1]
    exact Psi_theta M q hq _ _
  rw [hfun]
  exact (thetaM_bijective M q hq).comp (hΦ.comp E.symm.bijective)

end concrete

end

end U12L22
