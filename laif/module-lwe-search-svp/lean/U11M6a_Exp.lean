import Mathlib
import U11G_Model
import U11H2_Lattice
import U11H3_Lat
import U11V2_Main

/-!
# The slot experiment: sample space, path of linear maps, and the experiment structure

The sample space of one sample is `V × R^N` with the lattice `Y` in the first factor and the
noise in the second. The weight of a sample `y` along the path `M_a = 1 + (e^{-a} - 1) E_i` is
`exp (-π ‖M_a y‖²)`. The structure `Exp` collects the acceptance function, the kernel lattice, the
slot data and the rotation data of the experiment.
-/

noncomputable section

open Real MeasureTheory Set U11G U11H3
open scoped RealInnerProductSpace

namespace U11M6

variable {n N : ℕ}

/-- Scalar multiplication on `E` is continuous (it is bounded). -/
instance instContinuousSMulES (n N : ℕ) : ContinuousSMul ℝ (ES n N) := IsBoundedSMul.continuousSMul

/-- One sample in the coordinates `(z, e)` of `V × R^N`. -/
abbrev Y1 (n N : ℕ) := VS n × RN N

/-- The orthogonal sum `V ⊕ R^N` from the pair of coordinates, as a continuous linear map. -/
def toESL (n N : ℕ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (VS n) (RN N)).symm.toContinuousLinearMap

/-- The underlying map of `toESL`. -/
def toES (n N : ℕ) (y : VS n × RN N) : ES n N := WithLp.toLp 2 y

/-- The pair of coordinates of a point of `E`. -/
def ofES (n N : ℕ) (x : ES n N) : VS n × RN N := WithLp.ofLp x

theorem toESL_apply (y : VS n × RN N) : toESL n N y = toES n N y := rfl

/-- The counting measure on the lattice with basis `b` inside `V`. -/
def νY (b : Fin n → VS n) : Measure (VS n) :=
  Measure.sum fun z : Fin n → ℤ => Measure.dirac (latPt b z)

/-- The measure on one sample: counting measure on the lattice times Lebesgue measure on `R^N`. -/
def ν1 (b : Fin n → VS n) (N : ℕ) : Measure (VS n × RN N) := (νY b).prod volume

/-- The measure on `m` independent samples. -/
def νm (b : Fin n → VS n) (N m : ℕ) : Measure (Fin m → VS n × RN N) :=
  Measure.pi fun _ => ν1 b N

/-- The path of linear maps `M_a = 1 + (e^{-a} - 1) E`. -/
def Mμ (Ei : ES n N →L[ℝ] ES n N) (a : ℝ) : ES n N →L[ℝ] ES n N :=
  1 + (Real.exp (-a) - 1) • Ei

/-- The Gaussian weight `exp (-π ∑_i ‖M_a y_i‖²)` of `m` samples. -/
def wt (Ei : ES n N →L[ℝ] ES n N) {m : ℕ} (a : ℝ) (y : Fin m → VS n × RN N) : ℝ :=
  Real.exp (-π * ∑ i, ‖Mμ Ei a (toES n N (y i))‖ ^ 2)

/-- The set `G0`: points of `E` whose `V`-part lies in the lattice with basis `b`. -/
def G0 (b : Fin n → VS n) (N : ℕ) : Set (ES n N) :=
  {x | ∃ z : Fin n → ℤ, ∃ r : RN N, x = toES n N (latPt b z, r)}

/-- The offset along the path: the slot-`i` part of `u0` is scaled by `e^{-a}`. -/
def ubarOf (Pi : VS n →L[ℝ] VS n) (u0 : VS n) (a : ℝ) : VS n :=
  u0 - (1 - Real.exp (-a)) • Pi u0

/-- The embedding `w ↦ (w, -ip_ū w)` of `V` into `E`, with `ip` linear in the offset `ū`. -/
def Jof (ipm : VS n →ₗ[ℝ] (VS n →L[ℝ] RN N)) (Pi : VS n →L[ℝ] VS n) (u0 : VS n) (a : ℝ) :
    VS n →L[ℝ] ES n N :=
  (toESL n N) ∘L
    (ContinuousLinearMap.id ℝ (VS n)).prod (-(ipm (ubarOf Pi u0 a)))

/-- The fixed embedding for the offset with the slot-`i` part removed. -/
def Kof (ipm : VS n →ₗ[ℝ] (VS n →L[ℝ] RN N)) (Pi : VS n →L[ℝ] VS n) (u0 : VS n) :
    VS n →L[ℝ] ES n N :=
  (toESL n N) ∘L
    (ContinuousLinearMap.id ℝ (VS n)).prod (-(ipm (u0 - Pi u0)))

/-- The experiment: the acceptance function `Φ0` of `m` samples, the kernel lattice `Λ0`, the slot
data, the rotation data, and the offsets. -/
structure Exp (n N : ℕ) where
  m : ℕ
  b : Fin n → VS n
  hb : LinearIndependent ℝ b
  Φ0 : (Fin m → VS n × RN N) → ℝ
  Φ0_meas : Measurable Φ0
  Φ0_bd : ∀ y, 1 / 2 ≤ Φ0 y ∧ Φ0 y ≤ 1
  Λ0 : Submodule ℤ (ES n N)
  Λ0_lat : U11H2.IsLat Λ0
  Λ0_le : ∀ x ∈ Λ0, x ∈ G0 b N
  Φ0_per : ∀ (y : Fin m → VS n × RN N) (l : Fin m → ES n N), (∀ i, l i ∈ Λ0) →
    Φ0 (fun i => ofES n N (toES n N (y i) + l i)) = Φ0 y
  Ei : ES n N →L[ℝ] ES n N
  Pi : VS n →L[ℝ] VS n
  e : RN N
  u0 : VS n
  spanX : Submodule ℝ (VS n)
  Smooth : Prop
  lnF0 : ℝ → ℝ
  Ei_sa : IsSelfAdjoint Ei
  Ei_idem : Ei ∘L Ei = Ei
  Ei_tr : trE Ei = 2
  Pi_sa : IsSelfAdjoint Pi
  Pi_idem : Pi ∘L Pi = Pi
  Ei_e : Ei (toES n N (0, e)) = toES n N (0, e)
  e_norm : Real.sqrt ((N : ℝ) / 2) * ‖e‖ = 1
  Ei_noise : ∀ v : VS n, Ei (toES n N (v, 0)) = 0 ∧
    ∀ r : RN N, (ofES n N (Ei (toES n N (0, r)))).1 = 0
  R : ES n N →ₗ[ℝ] ES n N
  hR : ∀ a c, ⟪R a, R c⟫ = ⟪a, c⟫
  hRN : R ^ N = -1
  P : ES n N →ₗ[ℝ] ES n N
  j : ℕ
  hj : 2 * j + 1 < N
  hP : U11V2.IsOrthProj P (U11V2.slotSpace R (Real.cos (U11V2.theta N j)))
  hEi : U11V2.IsOrthProj Ei.toLinearMap ((U11V2.coordPart R (toES n N (0, e))).map P)
  hRY : ∃ ρ : (Fin n → ℤ) ≃ (Fin n → ℤ), ∀ z,
    R (toES n N (latPt b z, 0)) = toES n N (latPt b (ρ z), 0)
  Φ0_rot : ∀ᵐ y ∂(νm b N m), Φ0 (fun i => ofES n N (R (toES n N (y i)))) = Φ0 y
  ipm : VS n →ₗ[ℝ] (VS n →L[ℝ] RN N)
  σ0 : ℝ
  hσ0 : 0 < σ0
  X : Submodule ℤ (VS n)
  hX : ∀ v ∈ X, v ∈ spanX
  hΛ : ∀ (μ : ℝ) (v : VS n), v ∈ X →
    σ0⁻¹ • (Jof ipm Pi u0 μ v) ∈ (fun x => Mμ Ei μ x) '' (Λ0 : Set (ES n N))

/-! ### Derived objects -/

namespace Exp

variable (E : Exp n N)

/-- The offset `ū_μ`. -/
def ubar (μ : ℝ) : VS n := ubarOf E.Pi E.u0 μ

/-- The embedding `J_μ`. -/
def Jμ (μ : ℝ) : VS n →L[ℝ] ES n N := Jof E.ipm E.Pi E.u0 μ

/-- The fixed embedding `K`. -/
def Kmap : VS n →L[ℝ] ES n N := Kof E.ipm E.Pi E.u0

/-- The numerator `∫ Φ0 · wt`. -/
def Fnum (μ : ℝ) : ℝ := ∫ y, E.Φ0 y * wt E.Ei μ y ∂(νm E.b N E.m)

/-- The denominator `∫ wt`. -/
def Fden (μ : ℝ) : ℝ := ∫ y, wt E.Ei μ y ∂(νm E.b N E.m)

/-- The acceptance probability `F(μ) = Fnum μ / Fden μ`. -/
def Fμ (μ : ℝ) : ℝ := E.Fnum μ / E.Fden μ

/-- The logarithm of the acceptance probability. -/
def lnF (μ : ℝ) : ℝ := Real.log (E.Fμ μ)

end Exp

/-! ### The path `M_a` -/

section Path

variable {Ei : ES n N →L[ℝ] ES n N}

theorem Mμ_apply (a : ℝ) (y : ES n N) : Mμ Ei a y = y + (Real.exp (-a) - 1) • Ei y := by
  simp [Mμ]

/-- `M_a` commutes with `E`. -/
theorem Mμ_comm_Ei (a : ℝ) : Mμ Ei a ∘L Ei = Ei ∘L Mμ Ei a := by
  ext y
  simp [Mμ]

theorem Mμ_zero : Mμ Ei 0 = 1 := by
  ext y
  simp [Mμ]

/-- `M_a` is invertible with inverse `M_{-a}`, on both sides. -/
theorem Mμ_invertible (hid : Ei ∘L Ei = Ei) (a : ℝ) :
    Mμ Ei a ∘L Mμ Ei (-a) = 1 ∧ Mμ Ei (-a) ∘L Mμ Ei a = 1 := by
  have hE : ∀ y, Ei (Ei y) = Ei y := fun y => by
    have := congrArg (fun T : ES n N →L[ℝ] ES n N => T y) hid
    simpa using this
  have h1 : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
  constructor
  · ext y
    simp only [Mμ_apply, neg_neg, ContinuousLinearMap.comp_apply, map_add, map_smul, hE,
      ContinuousLinearMap.one_apply]
    simp only [smul_add, smul_smul, ← add_smul, add_assoc]
    rw [show Real.exp (-a) - 1 + (Real.exp a - 1 + (Real.exp a - 1) * (Real.exp (-a) - 1)) = 0 by
      nlinarith [h1], zero_smul, add_zero]
  · ext y
    simp only [Mμ_apply, neg_neg, ContinuousLinearMap.comp_apply, map_add, map_smul, hE,
      ContinuousLinearMap.one_apply]
    simp only [smul_add, smul_smul, ← add_smul, add_assoc]
    rw [show Real.exp a - 1 + (Real.exp (-a) - 1 + (Real.exp (-a) - 1) * (Real.exp a - 1)) = 0 by
      nlinarith [h1], zero_smul, add_zero]

/-- On the range of `E`, `M_a` is multiplication by `e^{-a}`. -/
theorem Mμ_Ei (hid : Ei ∘L Ei = Ei) (a : ℝ) (y : ES n N) :
    Mμ Ei a (Ei y) = Real.exp (-a) • Ei y := by
  have hE : Ei (Ei y) = Ei y := by
    have := congrArg (fun T : ES n N →L[ℝ] ES n N => T y) hid
    simpa using this
  rw [Mμ_apply, hE, sub_smul, one_smul]
  abel

theorem inner_sub_Ei_Ei (hsa : IsSelfAdjoint Ei) (hid : Ei ∘L Ei = Ei) (y : ES n N) :
    ⟪y - Ei y, Ei y⟫ = 0 := by
  have hE : Ei (Ei y) = Ei y := by
    have := congrArg (fun T : ES n N →L[ℝ] ES n N => T y) hid
    simpa using this
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa
  have h := hs y (Ei y)
  simp only [ContinuousLinearMap.coe_coe] at h
  rw [inner_sub_left, h, hE, sub_self]

/-- The squared norm along the path. -/
theorem norm_Mμ_sq (hsa : IsSelfAdjoint Ei) (hid : Ei ∘L Ei = Ei) (a : ℝ) (y : ES n N) :
    ‖Mμ Ei a y‖ ^ 2 = ‖y - Ei y‖ ^ 2 + Real.exp (-2 * a) * ‖Ei y‖ ^ 2 := by
  have hm : Mμ Ei a y = (y - Ei y) + Real.exp (-a) • Ei y := by
    rw [Mμ_apply, sub_smul, one_smul]; abel
  have hi : ⟪y - Ei y, Real.exp (-a) • Ei y⟫ = 0 := by
    rw [inner_smul_right, inner_sub_Ei_Ei hsa hid, mul_zero]
  rw [hm, norm_add_sq_real, hi, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← Real.exp_nat_mul]
  have : ((2 : ℕ) : ℝ) * -a = -2 * a := by push_cast; ring
  rw [this]
  ring

theorem norm_sq_split (hsa : IsSelfAdjoint Ei) (hid : Ei ∘L Ei = Ei) (y : ES n N) :
    ‖y‖ ^ 2 = ‖y - Ei y‖ ^ 2 + ‖Ei y‖ ^ 2 := by
  have := norm_Mμ_sq hsa hid 0 y
  simpa [Mμ_zero] using this

/-- Lower bound for the norm along the path. -/
theorem norm_Mμ_ge (hsa : IsSelfAdjoint Ei) (hid : Ei ∘L Ei = Ei) (a : ℝ) (y : ES n N) :
    Real.exp (-(|a|)) * ‖y‖ ≤ ‖Mμ Ei a y‖ := by
  have h1 := norm_Mμ_sq hsa hid a y
  have h2 := norm_sq_split hsa hid y
  have hc : Real.exp (-2 * |a|) ≤ Real.exp (-2 * a) :=
    Real.exp_le_exp.2 (by nlinarith [le_abs_self a, neg_abs_le a, abs_nonneg a])
  have hc1 : Real.exp (-2 * |a|) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg a])
  have hsq : Real.exp (-2 * |a|) = Real.exp (-(|a|)) ^ 2 := by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have key : (Real.exp (-(|a|)) * ‖y‖) ^ 2 ≤ ‖Mμ Ei a y‖ ^ 2 := by
    rw [mul_pow, ← hsq, h1, h2]
    nlinarith [sq_nonneg ‖y - Ei y‖, sq_nonneg ‖Ei y‖, mul_nonneg (sub_nonneg.2 hc) (sq_nonneg ‖Ei y‖),
      mul_nonneg (sub_nonneg.2 hc1) (sq_nonneg ‖y - Ei y‖), Real.exp_pos (-2 * |a|)]
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 key

/-- Upper bound for the norm along the path. -/
theorem norm_Mμ_le (hsa : IsSelfAdjoint Ei) (hid : Ei ∘L Ei = Ei) (a : ℝ) (y : ES n N) :
    ‖Mμ Ei a y‖ ≤ Real.exp |a| * ‖y‖ := by
  have h1 := norm_Mμ_sq hsa hid a y
  have h2 := norm_sq_split hsa hid y
  have hc : Real.exp (-2 * a) ≤ Real.exp (2 * |a|) :=
    Real.exp_le_exp.2 (by nlinarith [le_abs_self a, neg_abs_le a, abs_nonneg a])
  have hc1 : 1 ≤ Real.exp (2 * |a|) := Real.one_le_exp (by positivity)
  have hsq : Real.exp (2 * |a|) = Real.exp |a| ^ 2 := by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have key : ‖Mμ Ei a y‖ ^ 2 ≤ (Real.exp |a| * ‖y‖) ^ 2 := by
    rw [mul_pow, ← hsq, h1, h2]
    nlinarith [sq_nonneg ‖y - Ei y‖, sq_nonneg ‖Ei y‖, mul_nonneg (sub_nonneg.2 hc) (sq_nonneg ‖Ei y‖),
      mul_nonneg (sub_nonneg.2 hc1) (sq_nonneg ‖y - Ei y‖)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 key

/-- The derivative of the path: `d/da M_a y = -e^{-a} E y`. -/
theorem hasDerivAt_Mμ (a : ℝ) (y : ES n N) :
    HasDerivAt (fun t : ℝ => Mμ Ei t y) (((-Real.exp (-a) : ℝ)) • (Ei y : ES n N)) a := by
  have h : HasDerivAt (fun a : ℝ => Real.exp (-a) - 1) (-Real.exp (-a)) a := by
    have := ((hasDerivAt_neg a).exp).sub_const 1
    rw [mul_neg_one] at this
    exact this
  have e : (fun t : ℝ => Mμ Ei t y) = fun t : ℝ => y + (Real.exp (-t) - 1) • Ei y :=
    funext fun t => Mμ_apply t y
  rw [e]
  exact (h.smul_const (Ei y)).const_add y

end Path

end U11M6
