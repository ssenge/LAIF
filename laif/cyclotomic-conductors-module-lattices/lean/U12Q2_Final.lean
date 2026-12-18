import Mathlib
import U12Q2_Defs
import U12Q2_Basic
import U12Q2_Lat
import U12Q2_Run
import U12Q2_Reach
import U12Q2_Main

/-!
# DilateReduce for module lattices: the main theorem, the adapter and non-vacuity
-/

open Finset InnerProductSpace Submodule

namespace U12Q2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Main theorem: Theorem 4.5 (a), (b), (c) for the abstract run of DilateReduce with module dilations, under
the named statements of the theory of lattices (`Fact21fDet`, `Fact21fMap`, `Fact21fDetMap`, `Lemma22`,
`Prop33`, `Prop33c`, `LinearImages`, `Lemma37b`), the module dilations with the numerical inputs (`ModDil`) and
the counting inequality (`CountIneq`). -/
theorem module_dilate_reduce_run (P : Par E) (Th : LatThy E)
    (n2 : 2 ≤ P.n) (dpos : 0 < P.d) (etapos : 0 < P.η)
    (b0 : IsBasis P.B0 P.r0) (r0n : P.r0 ≤ P.n) (g0 : GSle P.B0 P.r0 P.G0)
    (t0 : TStable P.T (lat P.B0 P.r0))
    (f21det : Fact21fDet Th) (f21map : Fact21fMap (E := E)) (f21dmap : Fact21fDetMap Th)
    (l22 : Lemma22 Th) (p33 : Prop33 Th) (p33c : Prop33c Th P.η) (li : LinearImages Th)
    (l37 : Lemma37b Th P.η) (dil : ModDil P Th) (cnt : CountIneq P.n) : RunProperties P Th :=
  run_properties ⟨n2, dpos, etapos, b0, r0n, g0, t0, f21det, f21map, f21dmap, l22, p33, p33c, li, l37, dil, cnt⟩

/-- The standing assumptions and the named statements of the theory of lattices (everything of `Hyps` except
the dilations). -/
structure LatFacts (P : Par E) (Th : LatThy E) : Prop where
  n2 : 2 ≤ P.n
  dpos : 0 < P.d
  etapos : 0 < P.η
  b0 : IsBasis P.B0 P.r0
  r0n : P.r0 ≤ P.n
  g0 : GSle P.B0 P.r0 P.G0
  t0 : TStable P.T (lat P.B0 P.r0)
  f21det : Fact21fDet Th
  f21map : Fact21fMap (E := E)
  f21dmap : Fact21fDetMap Th
  l22 : Lemma22 Th
  p33 : Prop33 Th
  p33c : Prop33c Th P.η
  li : LinearImages Th
  l37 : Lemma37b Th P.η
  cnt : CountIneq P.n

/-- The shape of the implication that replaces an abstract proposition `Reduce` (the dilate-and-reduce procedure
has the properties of its version for general lattices): the properties follow from the dilations (`dil`) and
the statements about smooth sublattices (`smooth`). -/
def ModuleDilateReduce (Reduce dil smooth : Prop) : Prop := dil → smooth → Reduce

/-- The implication is proved: `Reduce` is instantiated by the run properties `RunProperties`. -/
theorem moduleDilateReduce (P : Par E) (Th : LatThy E) :
    ModuleDilateReduce (RunProperties P Th) (ModDil P Th) (LatFacts P Th) :=
  fun hd hf => run_properties ⟨hf.n2, hf.dpos, hf.etapos, hf.b0, hf.r0n, hf.g0, hf.t0, hf.f21det, hf.f21map,
    hf.f21dmap, hf.l22, hf.p33, hf.p33c, hf.li, hf.l37, hd, hf.cnt⟩

/-! ## Non-vacuity -/

section NonVac

abbrev E0 := EuclideanSpace ℝ (Fin 0)

lemma E0_eq (x y : E0) : x = y := Subsingleton.elim x y

lemma isBasis_E0 {B : ℕ → E0} {r : ℕ} (h : IsBasis B r) : r = 0 := by
  by_contra hr
  have hmem : (0 : ℕ) ∈ Set.Iio r := Set.mem_Iio.2 (Nat.pos_of_ne_zero hr)
  exact h.ne_zero hmem (E0_eq _ _)

/-- Concrete data: `n = 2`, the zero-dimensional ambient space, the empty input lattice. -/
noncomputable def P0 : Par E0 where
  n := 2
  d := 1
  η := 1
  γ0 := 1
  T := LinearMap.id
  B0 := fun _ => 0
  r0 := 0
  G0 := 0
  Dil := fun _ => LinearEquiv.refl ℝ E0
  rnd := id

/-- Concrete lattice theory in the zero-dimensional space. -/
noncomputable def Th0 : LatThy E0 where
  det := fun _ => 1
  sm := fun _ X => X
  Smooth := fun _ _ => True
  smin := fun _ _ => 2

lemma rk_E0 (X : Submodule ℤ E0) : rk X = 0 := by
  unfold rk; exact Module.finrank_zero_of_subsingleton

lemma hyps0 : Hyps P0 Th0 where
  n2 := le_rfl
  dpos := by simp [P0]
  etapos := by simp [P0]
  b0 := by
    show LinearIndepOn ℝ _ (Set.Iio 0)
    simp [P0]
  r0n := by simp [P0]
  g0 := fun i hi => by simp [P0] at hi
  t0 := fun x hx => by
    show LinearMap.id x ∈ _
    rw [show x = 0 from E0_eq _ _]; simp
  f21det := fun B r h => by
    have := isBasis_E0 h; subst this; simp [Th0, detB]
  f21map := fun B r T μ h _ _ _ i hi => by
    have := isBasis_E0 h; omega
  f21dmap := fun Λ T μ _ _ _ _ => by simp [Th0, rk_E0]
  l22 := fun B r X1 X0 h _ _ _ _ => by
    have := isBasis_E0 h; subst this; simp [Th0]
  p33 := fun X hX s hs => by
    refine ⟨hX, trivial, ⟨le_rfl, fun x hx _ => hx⟩, fun Y hY _ => hY, fun s' _ => le_rfl, ?_⟩
    intro X' _ _ s' _ _
    exact Subsingleton.elim _ _
  p33c := fun X _ s _ w _ _ x _ => by
    rw [show w = 0 from E0_eq _ _]; simp
  li := fun _ _ _ _ _ _ _ _ _ _ _ => trivial
  l37 := fun X _ s _ => by
    refine ⟨fun i h1 h2 => by simp [Th0, rk_E0] at h1 h2; omega, ?_⟩
    simp [Th0, rk_E0]
  dil := fun a ha => absurd (E0_eq a 0) ha
  cnt := by
    unfold CountIneq hh P0
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have : 2 * Real.sqrt 2 ^ (2 + 1) * Real.sqrt ((2 : ℕ) : ℝ) = 8 := by
      push_cast
      calc 2 * Real.sqrt 2 ^ (2 + 1) * Real.sqrt 2 = 2 * (Real.sqrt 2 ^ 2) ^ 2 := by ring
        _ = 8 := by rw [h2]; norm_num
    show (2 * Real.sqrt 2 ^ (2 + 1) * Real.sqrt ((2 : ℕ) : ℝ)) ^ 2 ≤ (1.97 : ℝ) ^ (2 * 2 ^ 2)
    rw [this]; norm_num

/-- Non-vacuity: all hypotheses hold together for `n = 2`, and the run that starts at the empty lattice reaches
the state with status `zero` (with all answers vacuously correct), where `L(s) = {0}`. -/
theorem nonvacuous :
    Hyps P0 Th0 ∧ ∃ S : St E0, Reach P0 Th0 S ∧ S.st = Status.zero ∧ S.ok ∧ Ls P0 Th0 = ⊥ := by
  refine ⟨hyps0, ?_⟩
  let S1 : St E0 := { init P0 with pre := false, st := Status.zero }
  have hR : Reach P0 Th0 S1 := by
    refine Reach.step1 Reach.init ?_
    refine ⟨rfl, rfl, P0.B0, ?_, rfl, ?_, fun X h => h, 0, le_rfl, Or.inl rfl, fun i h1 h2 => by simp [init, P0] at h2,
      fun _ => ?_, fun h => by simp [init, P0] at h⟩
    · show LinearIndepOn ℝ _ (Set.Iio 0)
      simp [P0]
    · intro i j _ hj; simp [init, P0] at hj
    · simp [S1, init, P0]
  refine ⟨S1, hR, rfl, trivial, ?_⟩
  exact (run_properties hyps0 S1 hR).2.2 trivial |>.2.2.1 rfl

end NonVac

/-! ## The invariant fails without the dilation facts -/

/-- If a "dilation" shrinks vectors (here `y ↦ y/2` on `ℝ`, which has `‖y‖ ≤ ‖D y‖` violated), the product `A`
of dilations has `‖A^{-1} 1‖ = 2 > 1 = ‖1‖`, so the invariant `‖A^{-1}‖ ≤ 1` of part (a) fails. -/
theorem norm_inv_fails :
    ∃ D : ℝ ≃ₗ[ℝ] ℝ, ‖(1 : ℝ)‖ > ‖D 1‖ ∧ ‖D.symm (1 : ℝ)‖ = 2 ∧ ¬ ∀ y : ℝ, ‖D.symm y‖ ≤ ‖y‖ := by
  let D : ℝ ≃ₗ[ℝ] ℝ := (LinearEquiv.smulOfNeZero ℝ ℝ (2 : ℝ) (by norm_num)).symm
  have h1 : D 1 = 1 / 2 := by
    show ((LinearEquiv.smulOfNeZero ℝ ℝ (2 : ℝ) (by norm_num)).symm) 1 = 1 / 2
    rw [LinearEquiv.symm_apply_eq]; simp
  have h2 : D.symm 1 = 2 := by
    show (LinearEquiv.smulOfNeZero ℝ ℝ (2 : ℝ) (by norm_num)) 1 = 2
    simp
  refine ⟨D, ?_, ?_, ?_⟩
  · rw [h1]; norm_num [abs_of_pos]
  · rw [h2]; norm_num
  · intro h
    have := h 1
    rw [h2] at this; norm_num at this

end U12Q2
