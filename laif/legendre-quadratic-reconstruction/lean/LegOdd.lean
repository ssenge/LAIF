import Mathlib
import LegA
import LegB
import LegE
import LegWhole
import LegModel

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

noncomputable section

namespace LegOdd

open Finset Matrix LegModel

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ### Perpendicular bases and base points (odd `n = m + 1`) -/

/-- The linear form `x ↦ ν · x`. -/
def dotForm {n : ℕ} (ν : Fin n → F) : (Fin n → F) →ₗ[F] F where
  toFun x := ν ⬝ᵥ x
  map_add' x y := dotProduct_add _ _ _
  map_smul' c x := by simp [dotProduct_smul]

theorem exists_basePt {n : ℕ} {ν : Fin n → F} (hν : ν ≠ 0) (b : F) : ∃ x : Fin n → F, ν ⬝ᵥ x = b := by
  obtain ⟨i, hi⟩ : ∃ i, ν i ≠ 0 := by
    by_contra hc
    exact hν (funext fun i => by by_contra h; exact hc ⟨i, h⟩)
  refine ⟨(b / ν i) • Pi.single i 1, ?_⟩
  simp [dotProduct_smul, dotProduct_single, hi]

theorem exists_perpBasis {m : ℕ} {ν : Fin (m + 1) → F} (hν : ν ≠ 0) :
    ∃ P : Matrix (Fin (m + 1)) (Fin m) F, LegE.IsPerpBasis ν P := by
  have hsurj : Function.Surjective (dotForm ν) := fun b => by
    obtain ⟨x, hx⟩ := exists_basePt hν b; exact ⟨x, hx⟩
  have hrange : LinearMap.range (dotForm ν) = ⊤ := LinearMap.range_eq_top.2 hsurj
  have hrk := LinearMap.finrank_range_add_finrank_ker (dotForm ν)
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrk
  have hker : Module.finrank F (LinearMap.ker (dotForm ν)) = m := by omega
  let bs := Module.finBasisOfFinrankEq F (LinearMap.ker (dotForm ν)) hker
  refine ⟨Matrix.of fun i j => ((bs j : LinearMap.ker (dotForm ν)) : Fin (m + 1) → F) i, ?_, ?_⟩
  · have hmul : ∀ y : Fin m → F, (Matrix.of fun i j => ((bs j : LinearMap.ker (dotForm ν)) : Fin (m + 1) → F) i) *ᵥ y =
        ((bs.equivFun.symm y : LinearMap.ker (dotForm ν)) : Fin (m + 1) → F) := by
      intro y
      ext i
      simp [Matrix.mulVec, dotProduct, Module.Basis.equivFun_symm_apply, mul_comm]
    intro y y' h
    rw [hmul, hmul] at h
    exact bs.equivFun.symm.injective (Subtype.ext h)
  · intro x
    have hmul : ∀ y : Fin m → F, (Matrix.of fun i j => ((bs j : LinearMap.ker (dotForm ν)) : Fin (m + 1) → F) i) *ᵥ y =
        ((bs.equivFun.symm y : LinearMap.ker (dotForm ν)) : Fin (m + 1) → F) := by
      intro y
      ext i
      simp [Matrix.mulVec, dotProduct, Module.Basis.equivFun_symm_apply, mul_comm]
    constructor
    · intro hx
      have hxk : x ∈ LinearMap.ker (dotForm ν) := by rw [LinearMap.mem_ker]; exact hx
      refine ⟨bs.equivFun ⟨x, hxk⟩, ?_⟩
      rw [hmul]; simp
    · rintro ⟨y, rfl⟩
      rw [hmul]
      have := (bs.equivFun.symm y).2
      rwa [LinearMap.mem_ker] at this

/-! ### The restricted quadric on a hyperplane -/

section Restr

variable {m : ℕ}

/-- A fixed basis of `ν^⊥` (zero if `ν = 0`). -/
def pBasis (ν : Fin (m + 1) → F) : Matrix (Fin (m + 1)) (Fin m) F :=
  if h : ν ≠ 0 then Classical.choose (exists_perpBasis h) else 0

theorem pBasis_spec {ν : Fin (m + 1) → F} (h : ν ≠ 0) : LegE.IsPerpBasis ν (pBasis ν) := by
  unfold pBasis; rw [dif_pos h]; exact Classical.choose_spec (exists_perpBasis h)

/-- A fixed point of the hyperplane `ν · x = b`. -/
def basePt (ν : Fin (m + 1) → F) (b : F) : Fin (m + 1) → F :=
  if h : ν ≠ 0 then Classical.choose (exists_basePt h b) else 0

theorem basePt_spec {ν : Fin (m + 1) → F} (h : ν ≠ 0) (b : F) : ν ⬝ᵥ basePt ν b = b := by
  unfold basePt; rw [dif_pos h]; exact Classical.choose_spec (exists_basePt h b)

variable (A : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (s : Fin (m + 1) → F) (D : F)

/-- Gram matrix `Pᵀ A P` of the restriction to `ν · x = b`. -/
def rA (ν : Fin (m + 1) → F) : Matrix (Fin m) (Fin m) F := (pBasis ν)ᵀ * A * pBasis ν

/-- The shift `s_H = A_H⁻¹ Pᵀ A (x₀ + s)` of the restriction. -/
def rS (ν : Fin (m + 1) → F) (b : F) : Fin m → F :=
  (rA A ν)⁻¹ *ᵥ ((pBasis ν)ᵀ *ᵥ (A *ᵥ (basePt ν b + s)))

/-- The constant `D_H' = s_Hᵀ A_H s_H - f(x₀)` of the restriction. -/
def rD (ν : Fin (m + 1) → F) (b : F) : F :=
  rS A s ν b ⬝ᵥ (rA A ν *ᵥ rS A s ν b) - LegB.fval A s D (basePt ν b)

theorem rA_symm (hA : A.IsSymm) (ν : Fin (m + 1) → F) : (rA A ν).IsSymm := by
  unfold rA Matrix.IsSymm
  simp [Matrix.transpose_mul, hA.eq, Matrix.mul_assoc]

theorem dot_P (P : Matrix (Fin (m + 1)) (Fin m) F) (y : Fin m → F) (w : Fin (m + 1) → F) :
    (P *ᵥ y) ⬝ᵥ w = y ⬝ᵥ (Pᵀ *ᵥ w) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

/-- The restricted quadric: `f(x₀ + P y) = (y + s_H)ᵀ A_H (y + s_H) - D_H'` for all `y`. -/
theorem restr_fval (hA : A.IsSymm) (hdet : IsUnit A.det) {ν : Fin (m + 1) → F} (hν : ν ≠ 0)
    (hQ : LegE.Qstar A ν ≠ 0) (b : F) (y : Fin m → F) :
    LegB.fval A s D (basePt ν b + pBasis ν *ᵥ y) = LegB.fval (rA A ν) (rS A s ν b) (rD A s D ν b) y := by
  have hAH : IsUnit (rA A ν).det := LegE.perp_gram_det_iff hA hdet hν (pBasis_spec hν) |>.2 hQ
  have hsolve : rA A ν *ᵥ rS A s ν b = (pBasis ν)ᵀ *ᵥ (A *ᵥ (basePt ν b + s)) := by
    unfold rS
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAH, Matrix.one_mulVec]
  have hsym := rA_symm A hA ν
  have h1 := LegE.restriction_expansion hA s D (basePt ν b) (pBasis ν) y
  have h2 : (pBasis ν *ᵥ y) ⬝ᵥ (A *ᵥ (basePt ν b + s)) = y ⬝ᵥ (rA A ν *ᵥ rS A s ν b) := by
    rw [hsolve, dot_P]
  change LegE.fq A s D (basePt ν b + pBasis ν *ᵥ y) = _
  rw [h1, h2]
  unfold LegB.fval rD
  have h3 : (y + rS A s ν b) ⬝ᵥ (rA A ν *ᵥ (y + rS A s ν b)) =
      y ⬝ᵥ (rA A ν *ᵥ y) + 2 * (y ⬝ᵥ (rA A ν *ᵥ rS A s ν b)) + rS A s ν b ⬝ᵥ (rA A ν *ᵥ rS A s ν b) := by
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      LegE.dot_mulVec_symm hsym (rS A s ν b) y]
    ring
  rw [h3]
  simp only [rA, LegE.fq, LegB.fval]
  ring

theorem rA_unit (hA : A.IsSymm) (hdet : IsUnit A.det) {ν : Fin (m + 1) → F} (hν : ν ≠ 0)
    (hQ : LegE.Qstar A ν ≠ 0) : IsUnit (rA A ν).det :=
  (LegE.perp_gram_det_iff hA hdet hν (pBasis_spec hν)).2 hQ

theorem rA_rS (hA : A.IsSymm) (hdet : IsUnit A.det) {ν : Fin (m + 1) → F} (hν : ν ≠ 0)
    (hQ : LegE.Qstar A ν ≠ 0) (b : F) :
    rA A ν *ᵥ rS A s ν b = (pBasis ν)ᵀ *ᵥ (A *ᵥ (basePt ν b + s)) := by
  unfold rS
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (rA_unit A hA hdet hν hQ), Matrix.one_mulVec]

/-- The centre of the restriction is `x₀ - P s_H`. -/
theorem centre_eq (hA : A.IsSymm) (hdet : IsUnit A.det) {ν : Fin (m + 1) → F} (hν : ν ≠ 0)
    (hQ : LegE.Qstar A ν ≠ 0) (b : F) :
    basePt ν b - pBasis ν *ᵥ rS A s ν b = LegE.cH A s ν b := by
  have hP := pBasis_spec hν
  refine LegE.stationary_point_unique hdet s ν hν b hQ hP _ ?_ ?_
  · rw [dotProduct_sub, basePt_spec hν, dotProduct_comm, dot_P, LegE.Pt_nu_eq_zero hP]; simp
  · intro y
    have e : basePt ν b - pBasis ν *ᵥ rS A s ν b + s = (basePt ν b + s) - pBasis ν *ᵥ rS A s ν b := by abel
    rw [e, Matrix.mulVec_sub, dotProduct_sub, dot_P, ← rA_rS A s hA hdet hν hQ b]
    have := LegE.bilin_of_gram A (pBasis ν) y (rS A s ν b)
    rw [this]; unfold rA; simp

theorem rD_eq (hA : A.IsSymm) (hdet : IsUnit A.det) {ν : Fin (m + 1) → F} (hν : ν ≠ 0)
    (hQ : LegE.Qstar A ν ≠ 0) (b : F) : rD A s D ν b = LegE.DH A s D ν b := by
  have h := LegE.restriction_at_centre hA hdet s ν D b hQ (pBasis_spec hν) (rS A s ν b)
  have e : LegE.cH A s ν b + pBasis ν *ᵥ rS A s ν b = basePt ν b := by
    rw [← centre_eq A s hA hdet hν hQ b]; abel
  rw [e] at h
  unfold rD
  change LegE.fq A s D (basePt ν b) = _ at h
  have : LegB.fval A s D (basePt ν b) = LegE.fq A s D (basePt ν b) := rfl
  rw [this, h]; unfold rA; ring

end Restr

/-! ### Phase 1: the two lines of centres meet in `-s` -/

section Lines

variable {n : ℕ}

/-- `p` lies on the affine line through `c` and `c'`. -/
def OnLine (c c' p : Fin n → F) : Prop := ∃ t : F, p = c + t • (c' - c)

/-- The estimate of `-s`: the intersection point of the line through `c₁, c₁'` and the line through
`c₂, c₂'`, negated (zero if the intersection is not a single point). -/
def lineInter (c₁ c₁' c₂ c₂' : Fin n → F) : Fin n → F := by
  classical exact if h : ∃! p, OnLine c₁ c₁' p ∧ OnLine c₂ c₂' p then -h.choose else 0

theorem onLine_cH {A : Matrix (Fin n) (Fin n) F} (s ν : Fin n → F) (hQ : LegE.Qstar A ν ≠ 0) {b b' : F}
    (hb : b ≠ b') (p : Fin n → F) :
    OnLine (LegE.cH A s ν b) (LegE.cH A s ν b') p ↔ ∃ a : F, p = -s + a • (A⁻¹ *ᵥ ν) := by
  have hbb : b' - b ≠ 0 := sub_ne_zero.2 hb.symm
  have hshift := LegE.centre_shift A s ν b b'
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨LegE.mu A s ν b + t * ((b' - b) / LegE.Qstar A ν), ?_⟩
    rw [hshift]; unfold LegE.cH; rw [add_smul, smul_smul]; abel
  · rintro ⟨a, rfl⟩
    refine ⟨(a - LegE.mu A s ν b) * LegE.Qstar A ν / (b' - b), ?_⟩
    rw [hshift, smul_smul]; unfold LegE.cH
    have : (a - LegE.mu A s ν b) * LegE.Qstar A ν / (b' - b) * ((b' - b) / LegE.Qstar A ν) = a - LegE.mu A s ν b := by
      field_simp
    rw [this, sub_smul]; abel

theorem lineInter_eq {A : Matrix (Fin n) (Fin n) F} (hdet : IsUnit A.det) (s : Fin n → F)
    {ν₁ ν₂ : Fin n → F} (hind : LinearIndependent F ![ν₁, ν₂]) (hQ₁ : LegE.Qstar A ν₁ ≠ 0)
    (hQ₂ : LegE.Qstar A ν₂ ≠ 0) {b b' : F} (hb : b ≠ b') :
    lineInter (LegE.cH A s ν₁ b) (LegE.cH A s ν₁ b') (LegE.cH A s ν₂ b) (LegE.cH A s ν₂ b') = s := by
  have hex : ∃! p, OnLine (LegE.cH A s ν₁ b) (LegE.cH A s ν₁ b') p ∧
      OnLine (LegE.cH A s ν₂ b) (LegE.cH A s ν₂ b') p := by
    refine ⟨-s, ⟨?_, ?_⟩, ?_⟩
    · rw [onLine_cH s ν₁ hQ₁ hb]; exact ⟨0, by simp⟩
    · rw [onLine_cH s ν₂ hQ₂ hb]; exact ⟨0, by simp⟩
    · rintro p ⟨h1, h2⟩
      rw [onLine_cH s ν₁ hQ₁ hb] at h1
      rw [onLine_cH s ν₂ hQ₂ hb] at h2
      exact (LegE.lines_meet_in_neg_s hdet s hind p).1 ⟨h1, h2⟩
  unfold lineInter
  classical
  rw [dif_pos hex]
  have : hex.choose = -s := (hex.choose_spec.2 (-s) ⟨by
      rw [onLine_cH s ν₁ hQ₁ hb]; exact ⟨0, by simp⟩, by
      rw [onLine_cH s ν₂ hQ₂ hb]; exact ⟨0, by simp⟩⟩).symm
  rw [this, neg_neg]

end Lines

/-! ### Independent pairs of runs -/

section Pairs

variable {Ωa Ωb : Type*} [Fintype Ωa] [Fintype Ωb]

/-- The product distribution of two independent runs. -/
def pairPmf (μ : Ωa → ℝ) (ν : Ωb → ℝ) : Ωa × Ωb → ℝ := fun p => μ p.1 * ν p.2

theorem pairPmf_sum (μ : Ωa → ℝ) (ν : Ωb → ℝ) : ∑ p, pairPmf μ ν p = (∑ a, μ a) * ∑ b, ν b := by
  unfold pairPmf; rw [Fintype.sum_prod_type, sum_mul_sum]

theorem pairPmf_nonneg {μ : Ωa → ℝ} {ν : Ωb → ℝ} (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ b, 0 ≤ ν b) :
    ∀ p, 0 ≤ pairPmf μ ν p := fun p => mul_nonneg (hμ _) (hν _)

/-- Marginal on the first component. -/
theorem runsExp_pair_fst (μ : Ωa → ℝ) (ν : Ωb → ℝ) (hν : ∑ b, ν b = 1) (M : ℕ) :
    ∀ g : List Ωa → ℝ, runsExp (pairPmf μ ν) M (fun L => g (L.map Prod.fst)) = runsExp μ M g := by
  induction M with
  | zero => intro g; simp [runsExp_zero]
  | succ M ih =>
    intro g
    rw [runsExp_succ, runsExp_succ, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    have h1 := ih (fun l => g (a :: l))
    simp only [pairPmf, List.map_cons]
    rw [h1, ← sum_mul, ← mul_sum, hν]; ring

/-- Marginal on the second component. -/
theorem runsExp_pair_snd (μ : Ωa → ℝ) (ν : Ωb → ℝ) (hμ : ∑ a, μ a = 1) (M : ℕ) :
    ∀ g : List Ωb → ℝ, runsExp (pairPmf μ ν) M (fun L => g (L.map Prod.snd)) = runsExp ν M g := by
  induction M with
  | zero => intro g; simp [runsExp_zero]
  | succ M ih =>
    intro g
    rw [runsExp_succ, runsExp_succ, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun b _ => ?_
    have h1 := ih (fun l => g (b :: l))
    simp only [pairPmf, List.map_cons]
    rw [h1, ← sum_mul, ← sum_mul, hμ]; ring

end Pairs

/-! ### The classical post-processing of the odd-`n` algorithm -/

section Post

variable {m : ℕ}

/-- The centre of the restriction to `ν · x = b` estimated from the samples `l` of the even algorithm:
`x₀ - P s'` where `(s', M')` is the solution of the linear system. -/
def centreOf (ν : Fin (m + 1) → F) (b : F) (l : List (Outcome m F)) : Fin (m + 1) → F :=
  match recover l with
  | some u => basePt ν b - pBasis ν *ᵥ u.1
  | none => 0

/-- The matrix `(s' s'ᵀ - M')⁻¹` estimated from the samples `l` (`= A_H / D_H` when the solve is correct). -/
def Gmat (l : List (Outcome m F)) : Matrix (Fin m) (Fin m) F :=
  match recover l with
  | some u => (Matrix.vecMulVec u.1 u.1 - u.2)⁻¹
  | none => 0

/-- The matrix `C'` with `P_iᵀ C' P_i = G_i` for the three hyperplanes (zero if not unique). -/
def Cest (ν : Fin 3 → Fin (m + 1) → F) (G : Fin 3 → Matrix (Fin m) (Fin m) F) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) F := by
  classical exact if h : ∃! C : Matrix (Fin (m + 1)) (Fin (m + 1)) F, ∀ i, (pBasis (ν i))ᵀ * C * pBasis (ν i) = G i
    then h.choose else 0

/-- The final output is correct: `χ(c ((x + s')ᵀ C' (x + s') - 1)) = χ(f(x))` for all `x`, for every `c ≠ 0`
with `χ(c) = χ(-1) χ(f(-s'))` (one classical query). -/
def OutOK {n : ℕ} (χ : MulChar F ℂ) (A : Matrix (Fin n) (Fin n) F) (s : Fin n → F) (D : F)
    (s' : Fin n → F) (C' : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ c : F, c ≠ 0 → χ c = χ (-1) * χ (LegB.fval A s D (-s')) →
    ∀ x : Fin n → F, χ (c * (((x + s') ⬝ᵥ (C' *ᵥ (x + s'))) - 1)) = χ (LegB.fval A s D x)

theorem OutOK_true {n : ℕ} (χ : MulChar F ℂ) (hq : χ.IsQuadratic) (A : Matrix (Fin n) (Fin n) F)
    (hdet : IsUnit A.det) (s : Fin n → F) {D : F} (hD : D ≠ 0) : OutOK χ A s D s (D⁻¹ • A) := by
  intro c hc hcq x
  have hf : LegB.fval A s D (-s) = -D := by unfold LegB.fval; simp
  have hcD : χ c = χ D := by
    rw [hcq, hf, show -D = (-1) * D by ring, map_mul, ← mul_assoc,
      LegendreRecon.chi_mul_self χ hq (by simp : (-1 : F) ≠ 0), one_mul]
  have hinv : (D • A⁻¹)⁻¹ = D⁻¹ • A := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hD, one_smul,
      Matrix.nonsing_inv_mul _ hdet]
  have := LegendreRecon.output_equiv χ hq A hdet hD c hc hcD s x
  rw [hinv] at this
  exact this

theorem centreOf_eq {A : Matrix (Fin (m + 1)) (Fin (m + 1)) F} (hA : A.IsSymm) (hdet : IsUnit A.det)
    (s : Fin (m + 1) → F) (D : F) {ν : Fin (m + 1) → F} (hν : ν ≠ 0) (hQ : LegE.Qstar A ν ≠ 0) (b : F)
    {l : List (Outcome m F)} (hl : recover l = some (uTrue (rA A ν) (rS A s ν b) (rD A s D ν b))) :
    centreOf ν b l = LegE.cH A s ν b := by
  unfold centreOf
  rw [hl]
  exact centre_eq A s hA hdet hν hQ b

theorem Gmat_eq {A : Matrix (Fin (m + 1)) (Fin (m + 1)) F} (hA : A.IsSymm) (hdet : IsUnit A.det)
    (s : Fin (m + 1) → F) {D : F} (hD : D ≠ 0) {ν : Fin (m + 1) → F} (hν : ν ≠ 0) (hQ : LegE.Qstar A ν ≠ 0)
    {l : List (Outcome m F)} (hl : recover l = some (uTrue (rA A ν) (rS A s ν (-(ν ⬝ᵥ s))) (rD A s D ν (-(ν ⬝ᵥ s))))) :
    Gmat l = (pBasis ν)ᵀ * (D⁻¹ • A) * pBasis ν := by
  unfold Gmat
  rw [hl]
  have hDH : rD A s D ν (-(ν ⬝ᵥ s)) = D := by
    rw [rD_eq A s D hA hdet hν hQ]; exact (LegE.through_neg_s A s ν D).2
  have hAH := rA_unit A hA hdet hν hQ
  have hB : Matrix.vecMulVec (rS A s ν (-(ν ⬝ᵥ s))) (rS A s ν (-(ν ⬝ᵥ s))) -
      Mtrue (rA A ν) (rS A s ν (-(ν ⬝ᵥ s))) (rD A s D ν (-(ν ⬝ᵥ s))) = D • (rA A ν)⁻¹ := by
    unfold Mtrue; rw [hDH]; abel
  show (Matrix.vecMulVec (rS A s ν (-(ν ⬝ᵥ s))) (rS A s ν (-(ν ⬝ᵥ s))) -
      Mtrue (rA A ν) (rS A s ν (-(ν ⬝ᵥ s))) (rD A s D ν (-(ν ⬝ᵥ s))))⁻¹ = _
  rw [hB]
  have hinv : (D • (rA A ν)⁻¹)⁻¹ = D⁻¹ • rA A ν := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hD, one_smul,
      Matrix.nonsing_inv_mul _ hAH]
  rw [hinv]
  unfold rA
  rw [Matrix.mul_smul, Matrix.smul_mul]

theorem Cest_eq {ν : Fin 3 → Fin (m + 1) → F} (hind : LinearIndependent F ν) (C₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
    (G : Fin 3 → Matrix (Fin m) (Fin m) F) (hG : ∀ i, G i = (pBasis (ν i))ᵀ * C₀ * pBasis (ν i)) :
    Cest ν G = C₀ := by
  classical
  have hν : ∀ i, ν i ≠ 0 := fun i => hind.ne_zero i
  have hex : ∃! C : Matrix (Fin (m + 1)) (Fin (m + 1)) F, ∀ i, (pBasis (ν i))ᵀ * C * pBasis (ν i) = G i := by
    refine ⟨C₀, fun i => (hG i).symm, fun C hC => ?_⟩
    exact LegE.three_normals_determine hind (fun i => pBasis_spec (hν i)) (fun i => (hC i).trans (hG i))
  unfold Cest
  rw [dif_pos hex]
  exact LegE.three_normals_determine hind (fun i => pBasis_spec (hν i))
    (fun i => hex.choose_spec.1 i |>.trans (hG i))

end Post

/-! ### The odd-`n` algorithm: model -/

section Odd

variable (χ : MulChar F ℂ) (ψ : AddChar F ℂ) {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
  (s : Fin (m + 1) → F) (D : F) (ν : Fin 3 → Fin (m + 1) → F)

/-- Output distribution of one run of the even algorithm on the hyperplane `ν i · x = b`: the even model
(`LegModel.runProb`) of the restricted quadric `f(x₀ + P y) = (y + s_H)ᵀ A_H (y + s_H) - D_H`
(`restr_fval`), `P` a basis of `(ν i)^⊥`. -/
def hpP (i : Fin 3) (b : F) : Outcome m F → ℝ :=
  runProb ψ (rA A (ν i)) (rS A s (ν i) b) (rD A s D (ν i) b)

/-- Outcomes of one round of phase 1: four hyperplane runs `(ν₀, β), (ν₀, β+1), (ν₁, β), (ν₁, β+1)`. -/
abbrev O1 (m : ℕ) (F : Type*) [Field F] := (Outcome m F × Outcome m F) × (Outcome m F × Outcome m F)

/-- Outcomes of one round of phase 2: three hyperplane runs through the estimated `-s'`. -/
abbrev O2 (m : ℕ) (F : Type*) [Field F] := (Outcome m F × Outcome m F) × Outcome m F

/-- Distribution of one round of phase 1. -/
def mu1 (β : F) : O1 m F → ℝ :=
  pairPmf (pairPmf (hpP ψ A s D ν 0 β) (hpP ψ A s D ν 0 (β + 1)))
    (pairPmf (hpP ψ A s D ν 1 β) (hpP ψ A s D ν 1 (β + 1)))

/-- Distribution of one round of phase 2 for the estimate `s'`: hyperplanes `ν i · x = -ν i · s'`. -/
def mu2 (s' : Fin (m + 1) → F) : O2 m F → ℝ :=
  pairPmf (pairPmf (hpP ψ A s D ν 0 (-(ν 0 ⬝ᵥ s'))) (hpP ψ A s D ν 1 (-(ν 1 ⬝ᵥ s'))))
    (hpP ψ A s D ν 2 (-(ν 2 ⬝ᵥ s')))

/-- The estimate of `s` after phase 1 (intersection of the two lines of centres). -/
def sEst (β : F) (L : List (O1 m F)) : Fin (m + 1) → F :=
  lineInter (centreOf (ν 0) β (L.map (·.1.1))) (centreOf (ν 0) (β + 1) (L.map (·.1.2)))
    (centreOf (ν 1) β (L.map (·.2.1))) (centreOf (ν 1) (β + 1) (L.map (·.2.2)))

/-- The estimate of `C = A / D` after phase 2. -/
def cEst (R : List (O2 m F)) : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
  Cest ν ![Gmat (R.map (·.1.1)), Gmat (R.map (·.1.2)), Gmat (R.map (·.2))]

open scoped Classical in
/-- Failure probability of the odd-`n` algorithm with `M` rounds per phase: phase 1 (four hyperplane runs per
round, `M` rounds) estimates `s`; phase 2 (three runs per round through `-s'`, with the distribution
depending on the phase-1 estimate `s'`) estimates `C = A/D`; failure means that the output is not correct
(`OutOK`). The nested sums are the product distribution of all `7M` runs. -/
def oddFail (β : F) (M : ℕ) : ℝ :=
  runsExp (mu1 ψ A s D ν β) M fun L =>
    runsExp (mu2 ψ A s D ν (sEst ν β L)) M fun R =>
      if OutOK χ A s D (sEst ν β L) (cEst ν R) then 0 else 1

/-- A run list is correct for the hyperplane `(i, b)` if the linear solve returns the true restricted unknowns. -/
def RecAt (i : Fin 3) (b : F) (l : List (Outcome m F)) : Prop :=
  recover l = some (uTrue (rA A (ν i)) (rS A s (ν i) b) (rD A s D (ν i) b))

open scoped Classical in
/-- Indicator of an incorrect hyperplane run list. -/
def nrec (i : Fin 3) (b : F) (l : List (Outcome m F)) : ℝ := if RecAt A s D ν i b l then 0 else 1

theorem nrec_nonneg (i : Fin 3) (b : F) (l : List (Outcome m F)) : 0 ≤ nrec A s D ν i b l := by
  unfold nrec; split_ifs <;> norm_num

/-- Genericity of the random choices `(ν, β)`: independent normals, `Q*(ν i) ≠ 0`, and the four phase-1
restrictions are nondegenerate (`D_H ≠ 0`). -/
structure Generic (β : F) : Prop where
  ind : LinearIndependent F ν
  Q : ∀ i, LegE.Qstar A (ν i) ≠ 0
  D00 : LegE.DH A s D (ν 0) β ≠ 0
  D01 : LegE.DH A s D (ν 0) (β + 1) ≠ 0
  D10 : LegE.DH A s D (ν 1) β ≠ 0
  D11 : LegE.DH A s D (ν 1) (β + 1) ≠ 0

theorem recAt_of_not {i : Fin 3} {b : F} {l : List (Outcome m F)} (h : ¬ RecAt A s D ν i b l) :
    nrec A s D ν i b l = 1 := by
  unfold nrec; rw [if_neg h]

theorem recAt_of {i : Fin 3} {b : F} {l : List (Outcome m F)} (h : RecAt A s D ν i b l) :
    nrec A s D ν i b l = 0 := by
  unfold nrec; rw [if_pos h]

/-- Pointwise: if the seven hyperplane runs are correct, the output is correct. -/
theorem pointwise (hq : χ.IsQuadratic) (hA : A.IsSymm) (hdet : IsUnit A.det) (hD : D ≠ 0) (β : F)
    (hg : Generic A s D ν β) (L : List (O1 m F)) (R : List (O2 m F)) :
    (open scoped Classical in if OutOK χ A s D (sEst ν β L) (cEst ν R) then (0 : ℝ) else 1) ≤
      nrec A s D ν 0 β (L.map (·.1.1)) + nrec A s D ν 0 (β + 1) (L.map (·.1.2)) +
        nrec A s D ν 1 β (L.map (·.2.1)) + nrec A s D ν 1 (β + 1) (L.map (·.2.2)) +
        (open scoped Classical in if sEst ν β L = s then
          nrec A s D ν 0 (-(ν 0 ⬝ᵥ s)) (R.map (·.1.1)) + nrec A s D ν 1 (-(ν 1 ⬝ᵥ s)) (R.map (·.1.2)) +
            nrec A s D ν 2 (-(ν 2 ⬝ᵥ s)) (R.map (·.2)) else 0) := by
  classical
  have hν : ∀ i, ν i ≠ 0 := fun i => hg.ind.ne_zero i
  have n1 := nrec_nonneg A s D ν 0 β (L.map (·.1.1))
  have n2 := nrec_nonneg A s D ν 0 (β + 1) (L.map (·.1.2))
  have n3 := nrec_nonneg A s D ν 1 β (L.map (·.2.1))
  have n4 := nrec_nonneg A s D ν 1 (β + 1) (L.map (·.2.2))
  have m1 := nrec_nonneg A s D ν 0 (-(ν 0 ⬝ᵥ s)) (R.map (·.1.1))
  have m2 := nrec_nonneg A s D ν 1 (-(ν 1 ⬝ᵥ s)) (R.map (·.1.2))
  have m3 := nrec_nonneg A s D ν 2 (-(ν 2 ⬝ᵥ s)) (R.map (·.2))
  by_cases H4 : RecAt A s D ν 0 β (L.map (·.1.1)) ∧ RecAt A s D ν 0 (β + 1) (L.map (·.1.2)) ∧
      RecAt A s D ν 1 β (L.map (·.2.1)) ∧ RecAt A s D ν 1 (β + 1) (L.map (·.2.2))
  · obtain ⟨r1, r2, r3, r4⟩ := H4
    have hind2 : LinearIndependent F ![ν 0, ν 1] := by
      have := hg.ind.comp ![0, 1] (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all)
      convert this using 1
      ext i; fin_cases i <;> rfl
    have hs : sEst ν β L = s := by
      unfold sEst
      rw [centreOf_eq hA hdet s D (hν 0) (hg.Q 0) β r1, centreOf_eq hA hdet s D (hν 0) (hg.Q 0) (β + 1) r2,
        centreOf_eq hA hdet s D (hν 1) (hg.Q 1) β r3, centreOf_eq hA hdet s D (hν 1) (hg.Q 1) (β + 1) r4]
      exact lineInter_eq hdet s hind2 (hg.Q 0) (hg.Q 1) (by simp)
    rw [if_pos hs]
    by_cases H3 : RecAt A s D ν 0 (-(ν 0 ⬝ᵥ s)) (R.map (·.1.1)) ∧ RecAt A s D ν 1 (-(ν 1 ⬝ᵥ s)) (R.map (·.1.2)) ∧
        RecAt A s D ν 2 (-(ν 2 ⬝ᵥ s)) (R.map (·.2))
    · obtain ⟨t1, t2, t3⟩ := H3
      have hC : cEst ν R = D⁻¹ • A := by
        unfold cEst
        apply Cest_eq hg.ind
        intro i
        fin_cases i
        · exact Gmat_eq hA hdet s hD (hν 0) (hg.Q 0) t1
        · exact Gmat_eq hA hdet s hD (hν 1) (hg.Q 1) t2
        · exact Gmat_eq hA hdet s hD (hν 2) (hg.Q 2) t3
      have : OutOK χ A s D (sEst ν β L) (cEst ν R) := by rw [hs, hC]; exact OutOK_true χ hq A hdet s hD
      rw [if_pos this]; linarith
    · have : OutOK χ A s D (sEst ν β L) (cEst ν R) ∨ ¬ OutOK χ A s D (sEst ν β L) (cEst ν R) := em _
      by_cases hok : OutOK χ A s D (sEst ν β L) (cEst ν R)
      · rw [if_pos hok]; linarith
      · rw [if_neg hok]
        rw [recAt_of A s D ν r1, recAt_of A s D ν r2, recAt_of A s D ν r3, recAt_of A s D ν r4]
        by_cases a : RecAt A s D ν 0 (-(ν 0 ⬝ᵥ s)) (R.map (·.1.1))
        · by_cases b : RecAt A s D ν 1 (-(ν 1 ⬝ᵥ s)) (R.map (·.1.2))
          · have c : ¬ RecAt A s D ν 2 (-(ν 2 ⬝ᵥ s)) (R.map (·.2)) := fun c => H3 ⟨a, b, c⟩
            rw [recAt_of_not A s D ν c]; linarith
          · rw [recAt_of_not A s D ν b]; linarith
        · rw [recAt_of_not A s D ν a]; linarith
  · have hle : (open scoped Classical in if OutOK χ A s D (sEst ν β L) (cEst ν R) then (0 : ℝ) else 1) ≤ 1 := by
      split_ifs <;> norm_num
    have hif : 0 ≤ (if sEst ν β L = s then
          nrec A s D ν 0 (-(ν 0 ⬝ᵥ s)) (R.map (·.1.1)) + nrec A s D ν 1 (-(ν 1 ⬝ᵥ s)) (R.map (·.1.2)) +
            nrec A s D ν 2 (-(ν 2 ⬝ᵥ s)) (R.map (·.2)) else 0) := by
      split_ifs <;> linarith
    have h1 : 1 ≤ nrec A s D ν 0 β (L.map (·.1.1)) + nrec A s D ν 0 (β + 1) (L.map (·.1.2)) +
        nrec A s D ν 1 β (L.map (·.2.1)) + nrec A s D ν 1 (β + 1) (L.map (·.2.2)) := by
      by_cases a : RecAt A s D ν 0 β (L.map (·.1.1))
      · by_cases b : RecAt A s D ν 0 (β + 1) (L.map (·.1.2))
        · by_cases c : RecAt A s D ν 1 β (L.map (·.2.1))
          · have d : ¬ RecAt A s D ν 1 (β + 1) (L.map (·.2.2)) := fun d => H4 ⟨a, b, c, d⟩
            rw [recAt_of_not A s D ν d]; linarith
          · rw [recAt_of_not A s D ν c]; linarith
        · rw [recAt_of_not A s D ν b]; linarith
      · rw [recAt_of_not A s D ν a]; linarith
    linarith

/-! ### Expectations -/

section Marg

variable {Ω₁ Ω₂ Ω₃ Ω₄ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype Ω₃] [Fintype Ω₄]

theorem mm_11 (a : Ω₁ → ℝ) (b : Ω₂ → ℝ) (c : Ω₃ → ℝ) (hb : ∑ x, b x = 1) (hc : ∑ x, c x = 1) (M : ℕ)
    (g : List Ω₁ → ℝ) :
    runsExp (pairPmf (pairPmf a b) c) M (fun L => g (L.map (·.1.1))) = runsExp a M g := by
  have h1 := runsExp_pair_fst (pairPmf a b) c hc M (fun L' => g (L'.map Prod.fst))
  have h2 := runsExp_pair_fst a b hb M g
  have e : (fun L : List ((Ω₁ × Ω₂) × Ω₃) => g (L.map (·.1.1))) =
      fun L => (fun L' : List (Ω₁ × Ω₂) => g (L'.map Prod.fst)) (L.map Prod.fst) := by
    funext L; simp [List.map_map, Function.comp_def]
  rw [e, h1, h2]

theorem mm_12 (a : Ω₁ → ℝ) (b : Ω₂ → ℝ) (c : Ω₃ → ℝ) (ha : ∑ x, a x = 1) (hc : ∑ x, c x = 1) (M : ℕ)
    (g : List Ω₂ → ℝ) :
    runsExp (pairPmf (pairPmf a b) c) M (fun L => g (L.map (·.1.2))) = runsExp b M g := by
  have h1 := runsExp_pair_fst (pairPmf a b) c hc M (fun L' => g (L'.map Prod.snd))
  have h2 := runsExp_pair_snd a b ha M g
  have e : (fun L : List ((Ω₁ × Ω₂) × Ω₃) => g (L.map (·.1.2))) =
      fun L => (fun L' : List (Ω₁ × Ω₂) => g (L'.map Prod.snd)) (L.map Prod.fst) := by
    funext L; simp [List.map_map, Function.comp_def]
  rw [e, h1, h2]

theorem mm_2 (a : Ω₁ → ℝ) (b : Ω₂ → ℝ) (c : Ω₃ → ℝ) (ha : ∑ x, a x = 1) (hb : ∑ x, b x = 1) (M : ℕ)
    (g : List Ω₃ → ℝ) :
    runsExp (pairPmf (pairPmf a b) c) M (fun L => g (L.map (·.2))) = runsExp c M g := by
  have := runsExp_pair_snd (pairPmf a b) c (by rw [pairPmf_sum, ha, hb, one_mul]) M g
  exact this

theorem mm_21 (a : Ω₁ → ℝ) (c : Ω₂ → ℝ) (d : Ω₃ → ℝ) (ha : ∑ x, a x = 1) (hd : ∑ x, d x = 1) (M : ℕ)
    (g : List Ω₂ → ℝ) :
    runsExp (pairPmf a (pairPmf c d)) M (fun L => g (L.map (·.2.1))) = runsExp c M g := by
  have h1 := runsExp_pair_snd a (pairPmf c d) ha M (fun L' => g (L'.map Prod.fst))
  have h2 := runsExp_pair_fst c d hd M g
  have e : (fun L : List (Ω₁ × (Ω₂ × Ω₃)) => g (L.map (·.2.1))) =
      fun L => (fun L' : List (Ω₂ × Ω₃) => g (L'.map Prod.fst)) (L.map Prod.snd) := by
    funext L; simp [List.map_map, Function.comp_def]
  rw [e, h1, h2]

theorem mm_22 (a : Ω₁ → ℝ) (c : Ω₂ → ℝ) (d : Ω₃ → ℝ) (ha : ∑ x, a x = 1) (hc : ∑ x, c x = 1) (M : ℕ)
    (g : List Ω₃ → ℝ) :
    runsExp (pairPmf a (pairPmf c d)) M (fun L => g (L.map (·.2.2))) = runsExp d M g := by
  have h1 := runsExp_pair_snd a (pairPmf c d) ha M (fun L' => g (L'.map Prod.snd))
  have h2 := runsExp_pair_snd c d hc M g
  have e : (fun L : List (Ω₁ × (Ω₂ × Ω₃)) => g (L.map (·.2.2))) =
      fun L => (fun L' : List (Ω₂ × Ω₃) => g (L'.map Prod.snd)) (L.map Prod.snd) := by
    funext L; simp [List.map_map, Function.comp_def]
  rw [e, h1, h2]

theorem runsExp_const {μ : Ω₁ → ℝ} (h : ∑ x, μ x = 1) (M : ℕ) (c : ℝ) : runsExp μ M (fun _ => c) = c := by
  have := runsExp_const_mul μ M c (fun _ => 1)
  simp only [runsExp_one h] at this
  simpa using this

end Marg

/-- The failure bound for a single hyperplane (even algorithm applied to the restriction). -/
theorem rec_failure (hχ : χ ≠ 1) (hq : χ.IsQuadratic) (hψ : ψ.IsPrimitive) (h2 : (2 : F) ≠ 0)
    (hm : Even m) (hm2 : 2 ≤ m) (hA : A.IsSymm) (hdet : IsUnit A.det) (hD : D ≠ 0)
    {i : Fin 3} (hν : ν i ≠ 0) (hQ : LegE.Qstar A (ν i) ≠ 0) {b : F} (hDH : LegE.DH A s D (ν i) b ≠ 0)
    (hq62 : (62 : ℝ) ≤ Fintype.card F) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (M : ℕ)
    (hM : 8 * (numUnknowns m : ℝ) + 16 * Real.log (1 / δ) ≤ M) :
    runsExp (hpP ψ A s D ν i b) M (nrec A s D ν i b) ≤ δ + 2 * M / Fintype.card F := by
  classical
  have hDH' : rD A s D (ν i) b ≠ 0 := by rw [rD_eq A s D hA hdet hν hQ b]; exact hDH
  have := even_failure χ hχ hq ψ hψ h2 hm hm2 (rA A (ν i)) (rA_symm A hA (ν i)) (rA_unit A hA hdet hν hQ)
    hDH' (rS A s (ν i) b) hq62 δ hδ hδ1 M hM
  refine le_trans (runsExp_mono (runProb_nonneg ψ _ _ _ hψ) M ?_) this
  intro l _
  unfold nrec RecAt
  by_cases hg : Good (rA A (ν i)) (rS A s (ν i) b) (rD A s D (ν i) b) χ l
  · rw [if_pos hg.1, if_pos hg]
  · rw [if_neg hg]; split_ifs <;> norm_num

/-- **Core bound for odd `n`**: for generic choices `(ν, β)`, the failure probability of the two-phase
algorithm is at most seven times the single-hyperplane failure bound. -/
theorem odd_core (hχ : χ ≠ 1) (hq : χ.IsQuadratic) (hψ : ψ.IsPrimitive) (h2 : (2 : F) ≠ 0)
    (hm : Even m) (hm2 : 2 ≤ m) (hA : A.IsSymm) (hdet : IsUnit A.det) (hD : D ≠ 0) (β : F)
    (hg : Generic A s D ν β) (hq62 : (62 : ℝ) ≤ Fintype.card F) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (M : ℕ)
    (hM : 8 * (numUnknowns m : ℝ) + 16 * Real.log (1 / δ) ≤ M) :
    oddFail χ ψ A s D ν β M ≤ 7 * (δ + 2 * M / Fintype.card F) := by
  classical
  set ε := δ + 2 * M / (Fintype.card F : ℝ) with hε
  have hν : ∀ i, ν i ≠ 0 := fun i => hg.ind.ne_zero i
  have hs1 : ∀ i b, ∑ x, hpP ψ A s D ν i b x = 1 := fun i b => runProb_sum ψ _ _ _ hψ
  have hp0 : ∀ i b x, 0 ≤ hpP ψ A s D ν i b x := fun i b x => runProb_nonneg ψ _ _ _ hψ x
  have hmu1_nn : ∀ β x, 0 ≤ mu1 ψ A s D ν β x := by
    intro β x; unfold mu1 pairPmf
    exact mul_nonneg (mul_nonneg (hp0 _ _ _) (hp0 _ _ _)) (mul_nonneg (hp0 _ _ _) (hp0 _ _ _))
  have hmu2_nn : ∀ s' x, 0 ≤ mu2 ψ A s D ν s' x := by
    intro s' x; unfold mu2 pairPmf
    exact mul_nonneg (mul_nonneg (hp0 _ _ _) (hp0 _ _ _)) (hp0 _ _ _)
  have hmu2_sum : ∀ s', ∑ x, mu2 ψ A s D ν s' x = 1 := by
    intro s'; unfold mu2
    rw [pairPmf_sum, pairPmf_sum, hs1, hs1, hs1]; norm_num
  have hmu1_sum : ∀ β, ∑ x, mu1 ψ A s D ν β x = 1 := by
    intro β; unfold mu1
    rw [pairPmf_sum, pairPmf_sum, pairPmf_sum, hs1, hs1, hs1, hs1]; norm_num
  -- single hyperplane bounds
  have hb : ∀ i b, LegE.DH A s D (ν i) b ≠ 0 → runsExp (hpP ψ A s D ν i b) M (nrec A s D ν i b) ≤ ε :=
    fun i b hb => rec_failure χ ψ A s D ν hχ hq hψ h2 hm hm2 hA hdet hD (hν i) (hg.Q i) hb hq62 δ hδ hδ1 M hM
  have hthru : ∀ i, LegE.DH A s D (ν i) (-(ν i ⬝ᵥ s)) ≠ 0 := fun i => by
    rw [(LegE.through_neg_s A s (ν i) D).2]; exact hD
  have b1 := hb 0 β hg.D00
  have b2 := hb 0 (β + 1) hg.D01
  have b3 := hb 1 β hg.D10
  have b4 := hb 1 (β + 1) hg.D11
  have c1 := hb 0 _ (hthru 0)
  have c2 := hb 1 _ (hthru 1)
  have c3 := hb 2 _ (hthru 2)
  -- inner bound
  have hinner : ∀ L : List (O1 m F),
      runsExp (mu2 ψ A s D ν (sEst ν β L)) M (fun R => if OutOK χ A s D (sEst ν β L) (cEst ν R) then 0 else 1) ≤
        (nrec A s D ν 0 β (L.map (·.1.1)) + nrec A s D ν 0 (β + 1) (L.map (·.1.2)) +
          nrec A s D ν 1 β (L.map (·.2.1)) + nrec A s D ν 1 (β + 1) (L.map (·.2.2))) + 3 * ε := by
    intro L
    set a := nrec A s D ν 0 β (L.map (·.1.1)) + nrec A s D ν 0 (β + 1) (L.map (·.1.2)) +
          nrec A s D ν 1 β (L.map (·.2.1)) + nrec A s D ν 1 (β + 1) (L.map (·.2.2)) with ha
    have a0 : 0 ≤ a := by
      have := nrec_nonneg A s D ν 0 β (L.map (·.1.1)); have := nrec_nonneg A s D ν 0 (β + 1) (L.map (·.1.2))
      have := nrec_nonneg A s D ν 1 β (L.map (·.2.1)); have := nrec_nonneg A s D ν 1 (β + 1) (L.map (·.2.2))
      linarith
    have hε0 : 0 ≤ ε := by
      have := runsExp_mono (hp0 0 β) M (fun l _ => nrec_nonneg A s D ν 0 β l) |>.trans b1
      have e : runsExp (hpP ψ A s D ν 0 β) M (fun _ => (0 : ℝ)) = 0 := runsExp_const (hs1 0 β) M 0
      linarith
    refine le_trans (runsExp_mono (hmu2_nn _) M (fun R _ => pointwise χ A s D ν hq hA hdet hD β hg L R)) ?_
    by_cases hs : sEst ν β L = s
    · simp only [hs, if_true]
      rw [runsExp_add, runsExp_const (hmu2_sum _) M, runsExp_add, runsExp_add]
      unfold mu2
      rw [mm_11 _ _ _ (hs1 _ _) (hs1 _ _) M (nrec A s D ν 0 (-(ν 0 ⬝ᵥ s))),
        mm_12 _ _ _ (hs1 _ _) (hs1 _ _) M (nrec A s D ν 1 (-(ν 1 ⬝ᵥ s))),
        mm_2 _ _ _ (hs1 _ _) (hs1 _ _) M (nrec A s D ν 2 (-(ν 2 ⬝ᵥ s)))]
      linarith
    · simp only [hs, if_false, add_zero]
      rw [runsExp_const (hmu2_sum _) M]
      linarith
  -- outer
  unfold oddFail
  refine le_trans (runsExp_mono (hmu1_nn _) M (fun L _ => hinner L)) ?_
  rw [runsExp_add, runsExp_const (hmu1_sum _) M, runsExp_add, runsExp_add, runsExp_add]
  unfold mu1
  have hab : ∑ x, pairPmf (hpP ψ A s D ν 0 β) (hpP ψ A s D ν 0 (β + 1)) x = 1 := by
    rw [pairPmf_sum, hs1, hs1]; norm_num
  have hcd : ∑ x, pairPmf (hpP ψ A s D ν 1 β) (hpP ψ A s D ν 1 (β + 1)) x = 1 := by
    rw [pairPmf_sum, hs1, hs1]; norm_num
  rw [mm_11 _ _ _ (hs1 _ _) hcd M (nrec A s D ν 0 β), mm_12 _ _ _ (hs1 _ _) hcd M (nrec A s D ν 0 (β + 1)),
    mm_21 _ _ _ hab (hs1 _ _) M (nrec A s D ν 1 β), mm_22 _ _ _ hab (hs1 _ _) M (nrec A s D ν 1 (β + 1))]
  linarith

/-- **Theorem 3, `n = m + 1` odd (`m` even), failure bound** for every generic choice of the three normals
and the offset: with `M ≥ 8 d + 16 ln(7/δ)` rounds per phase, `d = m + m(m+1)/2`, the two-phase algorithm
fails with probability at most `δ + 14 M / q`. -/
theorem odd_failure (hχ : χ ≠ 1) (hq : χ.IsQuadratic) (hψ : ψ.IsPrimitive) (h2 : (2 : F) ≠ 0)
    (hm : Even m) (hm2 : 2 ≤ m) (hA : A.IsSymm) (hdet : IsUnit A.det) (hD : D ≠ 0) (β : F)
    (hg : Generic A s D ν β) (hq62 : (62 : ℝ) ≤ Fintype.card F) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (M : ℕ)
    (hM : 8 * (numUnknowns m : ℝ) + 16 * Real.log (7 / δ) ≤ M) :
    oddFail χ ψ A s D ν β M ≤ δ + 14 * M / Fintype.card F := by
  have h := odd_core χ ψ A s D ν hχ hq hψ h2 hm hm2 hA hdet hD β hg hq62 (δ / 7) (by positivity)
    (by linarith) M (by
      have : 1 / (δ / 7) = 7 / δ := by field_simp
      rw [this]; exact hM)
  have e : 7 * (δ / 7 + 2 * (M : ℝ) / Fintype.card F) = δ + 14 * M / Fintype.card F := by ring
  linarith

end Odd

end LegOdd
