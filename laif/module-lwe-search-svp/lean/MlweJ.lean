import Mathlib
import MlweD
import MlweH0
import MlweI
/-! A concrete lattice model of the output predicate `OutW` (sub-job 11J).

Setting.  A lattice is the `ℤ`-span of a linearly independent family in a Euclidean space.  Its
dual set is `{y | ∀ x ∈ L, ⟪y, x⟫ ∈ ℤ}`.  The smoothing parameter is
`η_ε(L) = inf {s > 0 : ∑_{y ∈ L* \ 0} exp(-π s² ‖y‖²) ≤ ε}`, valued in `[0, ∞]`.
`OutW` says that `d` linearly independent lattice vectors of norm at most `f · η_ε(L)` exist.

Proved from these definitions: monotonicity of `η_ε` in `ε` (`OutMonoW`), positivity of `η_ε`
for lattices of positive rank, and `InitOut` (the input basis is an output with a finite factor).
Cited as named hypotheses: `WorldOK`, `PinskerAll`, `GaussKL`, `Prop22`.  Poisson summation is not
needed. -/
open Real MlweC MlweE MlweH

namespace MlweJ

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The lattice spanned over `ℤ` by a family. -/
def lat {n d : ℕ} (b : Fin d → E n) : Submodule ℤ (E n) := Submodule.span ℤ (Set.range b)

/-- The dual set: vectors with integral inner product against every lattice vector. -/
def dualSet {n : ℕ} (L : Submodule ℤ (E n)) : Set (E n) := {y | ∀ x ∈ L, ∃ z : ℤ, inner ℝ y x = (z : ℝ)}

/-- The Gaussian mass `∑_{y ∈ L* \ 0} exp(-π s² ‖y‖²)` of the nonzero dual vectors. -/
noncomputable def dualG {n : ℕ} (L : Submodule ℤ (E n)) (s : ℝ) : ENNReal :=
  ∑' y : {y : E n // y ∈ dualSet L ∧ y ≠ 0}, ENNReal.ofReal (Real.exp (-π * s ^ 2 * ‖y.1‖ ^ 2))

/-- Scales `s > 0` at which the dual Gaussian mass is at most `ε`. -/
def smoothSet {n : ℕ} (L : Submodule ℤ (E n)) (ε : ℝ) : Set ENNReal :=
  {t | ∃ s : ℝ, 0 < s ∧ t = ENNReal.ofReal s ∧ dualG L s ≤ ENNReal.ofReal ε}

/-- The smoothing parameter `η_ε(L) ∈ [0, ∞]`. -/
noncomputable def eta {n : ℕ} (L : Submodule ℤ (E n)) (ε : ℝ) : ENNReal := sInf (smoothSet L ε)

/-- `d` linearly independent vectors of `L` of norm at most `f · η_ε(L)`. -/
def OutL {n : ℕ} (L : Submodule ℤ (E n)) (d : ℕ) (ε f : ℝ) : Prop :=
  ∃ v : Fin d → E n, LinearIndependent ℝ v ∧ ∀ i, v i ∈ L ∧
    ENNReal.ofReal ‖v i‖ ≤ ENNReal.ofReal f * eta L ε

lemma eta_anti {n : ℕ} (L : Submodule ℤ (E n)) {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    eta L ε₂ ≤ eta L ε₁ := by
  refine sInf_le_sInf ?_
  rintro t ⟨s, hs, ht, hg⟩
  exact ⟨s, hs, ht, hg.trans (ENNReal.ofReal_le_ofReal h)⟩

lemma outL_mono {n : ℕ} (L : Submodule ℤ (E n)) (d : ℕ) {ε₁ ε₂ f₁ f₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (hf : f₁ ≤ f₂) (h : OutL L d ε₂ f₁) : OutL L d ε₁ f₂ := by
  obtain ⟨v, hv, hn⟩ := h
  refine ⟨v, hv, fun i => ⟨(hn i).1, (hn i).2.trans ?_⟩⟩
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hf) (eta_anti L hε)

/-- A nonzero dual vector, for a lattice spanned by a nonempty independent family. -/
lemma exists_dual {n d : ℕ} (b : Fin d → E n) (hb : LinearIndependent ℝ b) (hd : 1 ≤ d) :
    ∃ y : E n, y ≠ 0 ∧ y ∈ dualSet (lat b) := by
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_eq_one
    (hb.linearIndepOn (s := (Set.univ : Set (Fin d))))
  let g : StrongDual ℝ (E n) := LinearMap.toContinuousLinearMap f
  refine ⟨(InnerProductSpace.toDual ℝ (E n)).symm g, ?_, ?_⟩
  · intro h0
    have h1 := hf ⟨0, hd⟩ (Set.mem_univ _)
    have h2 : g (b ⟨0, hd⟩) = 1 := h1
    have h3 : g = 0 := by
      have := (InnerProductSpace.toDual ℝ (E n)).symm.map_eq_zero_iff.1 h0
      simpa using this
    rw [h3] at h2; simp at h2
  · intro x hx
    rw [InnerProductSpace.toDual_symm_apply]
    unfold lat at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨1, by rw [Int.cast_one]; exact hf i (Set.mem_univ _)⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx; obtain ⟨c, hc⟩ := hy
      exact ⟨a + c, by simp [map_add, ha, hc]⟩
    | smul k x _ hx =>
      obtain ⟨a, ha⟩ := hx
      exact ⟨k * a, by simp [ha]⟩

lemma dual_smul {n : ℕ} {L : Submodule ℤ (E n)} {y : E n} (hy : y ∈ dualSet L) (k : ℤ) :
    k • y ∈ dualSet L := by
  intro x hx
  obtain ⟨z, hz⟩ := hy x hx
  exact ⟨k * z, by rw [← Int.cast_smul_eq_zsmul ℝ k y, real_inner_smul_left, hz]; push_cast; ring⟩

/-- Many dual vectors give a large Gaussian mass at small scales. -/
lemma dualG_large {n : ℕ} {L : Submodule ℤ (E n)} {y : E n} (hy0 : y ≠ 0) (hy : y ∈ dualSet L)
    (ε : ℝ) : ∃ s0 : ℝ, 0 < s0 ∧ ∀ s, 0 < s → s ≤ s0 → ENNReal.ofReal ε < dualG L s := by
  set N : ℕ := ⌈2 * ε⌉₊ + 1 with hN
  have hNpos : (0 : ℝ) < N := by positivity
  have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy0
  refine ⟨1 / (N * ‖y‖ * 4), by positivity, fun s hs0' hs => ?_⟩
  let ι : Fin N → {y : E n // y ∈ dualSet L ∧ y ≠ 0} := fun i =>
    ⟨((i : ℕ) + 1 : ℤ) • y, dual_smul hy _, by
      intro h
      rw [← Int.cast_smul_eq_zsmul ℝ] at h
      rcases smul_eq_zero.1 h with h | h
      · have : ((i : ℕ) + 1 : ℤ) = 0 := by exact_mod_cast h
        omega
      · exact hy0 h⟩
  have hinj : Function.Injective ι := by
    intro i j h
    have h1 : (((i : ℕ) + 1 : ℤ)) • y = (((j : ℕ) + 1 : ℤ)) • y := congrArg Subtype.val h
    rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ] at h1
    have h2 := smul_left_injective ℝ hy0 h1
    have h3 : ((i : ℕ) + 1 : ℤ) = ((j : ℕ) + 1 : ℤ) := by exact_mod_cast h2
    exact Fin.ext (by omega)
  have hle : ∑ i : Fin N, ENNReal.ofReal (Real.exp (-π * s ^ 2 * ‖(ι i).1‖ ^ 2)) ≤ dualG L s := by
    have := ENNReal.sum_le_tsum (f := fun y : {y : E n // y ∈ dualSet L ∧ y ≠ 0} =>
      ENNReal.ofReal (Real.exp (-π * s ^ 2 * ‖y.1‖ ^ 2))) (Finset.univ.image ι)
    rwa [Finset.sum_image (fun i _ j _ h => hinj h)] at this
  -- each term is at least one half
  have hterm : ∀ i : Fin N, (1 / 2 : ℝ) ≤ Real.exp (-π * s ^ 2 * ‖(ι i).1‖ ^ 2) := by
    intro i
    have hk : ‖(ι i).1‖ = ((i : ℕ) + 1 : ℝ) * ‖y‖ := by
      show ‖(((i : ℕ) + 1 : ℤ)) • y‖ = _
      rw [norm_smul, Int.norm_eq_abs]; push_cast; rw [abs_of_nonneg (by positivity)]
    have hiN : ((i : ℕ) + 1 : ℝ) ≤ N := by exact_mod_cast i.2
    have hs0 : s ≤ 1 / (N * ‖y‖ * 4) := hs
    have hs1 : s * (N * ‖y‖) ≤ 1 / 4 := by
      rw [le_div_iff₀ (by positivity)] at hs0
      linarith
    have hx : s * (((i : ℕ) + 1 : ℝ) * ‖y‖) ≤ 1 / 4 := by
      refine le_trans ?_ hs1
      have : ((i : ℕ) + 1 : ℝ) * ‖y‖ ≤ N * ‖y‖ := by gcongr
      exact mul_le_mul_of_nonneg_left this hs0'.le
    have hx0 : 0 ≤ s * (((i : ℕ) + 1 : ℝ) * ‖y‖) := by positivity
    have hsq : s ^ 2 * ‖(ι i).1‖ ^ 2 ≤ 1 / 16 := by
      rw [hk, ← mul_pow]
      nlinarith
    have hπ : π < 4 := Real.pi_lt_four
    have hexp : -π * s ^ 2 * ‖(ι i).1‖ ^ 2 ≥ -(1 / 2) := by
      have h0 : 0 ≤ s ^ 2 * ‖(ι i).1‖ ^ 2 := by positivity
      nlinarith
    calc (1 / 2 : ℝ) ≤ 1 + (-(1 / 2)) := by norm_num
      _ ≤ 1 + (-π * s ^ 2 * ‖(ι i).1‖ ^ 2) := by linarith
      _ ≤ Real.exp (-π * s ^ 2 * ‖(ι i).1‖ ^ 2) := by
        linarith [Real.add_one_le_exp (-π * s ^ 2 * ‖(ι i).1‖ ^ 2)]
  have hsum : ENNReal.ofReal ((N : ℝ) / 2) ≤
      ∑ i : Fin N, ENNReal.ofReal (Real.exp (-π * s ^ 2 * ‖(ι i).1‖ ^ 2)) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (Real.exp_pos _).le)]
    apply ENNReal.ofReal_le_ofReal
    calc (N : ℝ) / 2 = ∑ _i : Fin N, (1 / 2 : ℝ) := by simp [div_eq_mul_inv, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ => hterm i
  have hN2 : ε < (N : ℝ) / 2 := by
    have := Nat.le_ceil (2 * ε)
    rw [hN]; push_cast; linarith
  exact lt_of_lt_of_le (lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff'.2 ⟨hN2, by positivity⟩)
    hsum) hle |> fun h => h

/-- The smoothing parameter of a lattice of positive rank is positive. -/
lemma eta_pos {n d : ℕ} (b : Fin d → E n) (hb : LinearIndependent ℝ b) (hd : 1 ≤ d) (ε : ℝ) :
    ∃ s0 : ℝ, 0 < s0 ∧ ENNReal.ofReal s0 ≤ eta (lat b) ε := by
  obtain ⟨y, hy0, hy⟩ := exists_dual b hb hd
  obtain ⟨s0, hs0, h⟩ := dualG_large hy0 hy ε
  refine ⟨s0, hs0, le_sInf ?_⟩
  rintro t ⟨s, hs, rfl, hg⟩
  by_contra hlt
  push_neg at hlt
  have : s ≤ s0 := by
    by_contra h'; push_neg at h'
    exact absurd (ENNReal.ofReal_le_ofReal h'.le) (not_le.2 hlt)
  exact absurd hg (not_le.2 (h s hs this))

/-- **`InitOut`, concrete**: the input basis is an output with some finite factor. -/
lemma initOut {n d : ℕ} (b : Fin d → E n) (hb : LinearIndependent ℝ b) (ε : ℝ) :
    ∃ r0 : ℝ, 0 < r0 ∧ OutL (lat b) d ε r0 := by
  have hmem : ∀ i, b i ∈ lat b := fun i => Submodule.subset_span ⟨i, rfl⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨1, one_pos, b, hb, fun i => i.elim0⟩
  obtain ⟨s0, hs0, hle⟩ := eta_pos b hb hd ε
  by_cases htop : eta (lat b) ε = ⊤
  · exact ⟨1, one_pos, b, hb, fun i => ⟨hmem i, by rw [htop]; simp⟩⟩
  set t := (eta (lat b) ε).toReal with ht
  have hη : eta (lat b) ε = ENNReal.ofReal t := (ENNReal.ofReal_toReal htop).symm
  have htpos : 0 < t := by
    have h1 : ENNReal.ofReal s0 ≤ ENNReal.ofReal t := hη ▸ hle
    exact lt_of_lt_of_le hs0 ((ENNReal.ofReal_le_ofReal_iff (by
      by_contra h; push_neg at h
      rw [ENNReal.ofReal_of_nonpos h.le] at h1
      simp at h1; linarith [ENNReal.ofReal_pos.2 hs0])).1 h1)
  have hS : 0 ≤ ∑ i, ‖b i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  refine ⟨(∑ i, ‖b i‖ + 1) / t, by positivity, b, hb, fun i => ⟨hmem i, ?_⟩⟩
  rw [hη, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [div_mul_cancel₀ _ htpos.ne']
  have := Finset.single_le_sum (f := fun i => ‖b i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)
  linarith

/-- Lattice data: for every conductor `c` and rank `d` an independent family in a Euclidean space. -/
structure LatData where
  n : ℕ → ℕ → ℕ
  b : ∀ c d, Fin d → E (n c d)
  indep : ∀ c d, LinearIndependent ℝ (b c d)

/-- The output predicate of the lattice data. -/
def LatData.OutW (D : LatData) (c d : ℕ) (ε f : ℝ) : Prop := OutL (lat (D.b c d)) d ε f

/-- The world `W` with its output predicate replaced by the lattice one. -/
def LatData.world (D : LatData) (W : SWorld) : SWorld := { W with OutW := D.OutW }

/-- `OutMonoW` proved from the definition of the smoothing parameter. -/
theorem outMono (D : LatData) (W : SWorld) : (D.world W).OutMonoW := by
  intro c d ε₁ ε₂ f₁ f₂ hε hf h
  exact outL_mono _ d hε hf h

/-- `InitOut` proved from the definition. -/
theorem initOut' (D : LatData) (W : SWorld) : (D.world W).InitOut := by
  intro c d ε
  exact initOut (D.b c d) (D.indep c d) ε

/-- **Corollary 6 for module lattices**: only the world laws, Pinsker, the divergence formula and
the one-round step `Prop22` remain cited; monotonicity of the smoothing parameter and the
existence of an initial output are proved from the concrete definition. -/
theorem cor6Spec_lattice (D : LatData) (W : SWorld) {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce)
    (hW : (D.world W).WorldOK) (hP : (D.world W).PinskerAll) (hK : (D.world W).GaussKL)
    (h22 : (D.world W).Prop22 Ce) :
    ∃ C₆ : ℝ, 1 ≤ C₆ ∧ MlweD.Cor6Spec (D.world W).iface C₆ :=
  SWorld.cor6Spec_world hC1 hCe hW hP hK (outMono D W) (initOut' D W) h22

/-! ## Non-vacuity -/

/-- Integer lattices `ℤ^d` in `ℝ^d`. -/
noncomputable def D0 : LatData where
  n := fun _ d => d
  b := fun _ d i => EuclideanSpace.basisFun (Fin d) ℝ i
  indep := fun _ d => (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.linearIndependent

/-- A one-point world with no admissible solvers (so the one-round step holds vacuously). -/
noncomputable def W0 : SWorld := { MlweI.mkW (fun _ _ _ _ => True) with
  Adm := fun _ _ _ _ _ => False }

/-- All hypotheses of `cor6Spec_lattice` hold together for `ℤ^d`. -/
theorem lattice_world_content : ∃ Ce : ℝ, 0 < Ce ∧ (D0.world W0).WorldOK ∧
    (D0.world W0).PinskerAll ∧ (D0.world W0).GaussKL ∧ (D0.world W0).Prop22 Ce := by
  let O : ℕ → ℕ → ℝ → ℝ → Prop := fun _ _ _ _ => True
  refine ⟨1, one_pos, MlweI.mkW_worldOK O, MlweI.mkW_pinsker O, MlweI.mkW_gaussKL O, ?_⟩
  intro c P _ s _ ha
  exact ha.elim

/-- Factor zero is never achievable by independent vectors: the concrete output predicate can fail. -/
theorem outL_zero_false {n d : ℕ} (L : Submodule ℤ (E n)) (hd : 1 ≤ d) (ε : ℝ) :
    ¬ OutL L d ε 0 := by
  rintro ⟨v, hv, hn⟩
  have h0 := (hn ⟨0, hd⟩).2
  simp only [ENNReal.ofReal_zero, zero_mul, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h0
  have : v ⟨0, hd⟩ = 0 := norm_le_zero_iff.1 h0
  exact hv.ne_zero _ this

#print axioms eta_anti
#print axioms outMono
#print axioms initOut'
#print axioms eta_pos
#print axioms cor6Spec_lattice
#print axioms lattice_world_content
#print axioms outL_zero_false

end MlweJ
