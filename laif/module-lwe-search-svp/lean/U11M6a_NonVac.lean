import U11M6a_Exp
import U11G_NonVac

/-!
# A concrete experiment with `N = 2`, `n = 16`

The acceptance function is constant, the kernel lattice is zero, the slot projection is the
orthogonal projection onto the noise plane, and the rotation multiplies each pair of consecutive
coordinates of `V` and of `R^2` by the complex unit.
-/

noncomputable section

open Real MeasureTheory Set U11G U11H3
open scoped RealInnerProductSpace

namespace U11M6

/-- Signed coordinate permutation `v ↦ (s i * v (σ i))_i`. -/
def rotLin {k : ℕ} (σ : Fin k → Fin k) (s : Fin k → ℝ) :
    EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) where
  toFun v := WithLp.toLp 2 (fun i => s i * v (σ i))
  map_add' v w := by ext i; simp; ring
  map_smul' c v := by ext i; simp; ring

theorem rotLin_apply {k : ℕ} (σ : Fin k → Fin k) (s : Fin k → ℝ) (v : EuclideanSpace ℝ (Fin k))
    (i : Fin k) : rotLin σ s v i = s i * v (σ i) := rfl

/-- The partner of a coordinate in its pair. -/
def pairσ (k : ℕ) (hk : k % 2 = 0) (i : Fin k) : Fin k :=
  if h : i.val % 2 = 0 then ⟨i.val + 1, by omega⟩ else ⟨i.val - 1, by omega⟩

theorem pairσ_invol (k : ℕ) (hk : k % 2 = 0) : Function.Involutive (pairσ k hk) := by
  intro i
  unfold pairσ
  by_cases h : i.val % 2 = 0
  · have h2 : ¬ ((i.val + 1) % 2 = 0) := by omega
    simp [h, h2]
  · have h2 : (i.val - 1) % 2 = 0 := by omega
    ext
    simp [h, h2]
    omega

/-- The sign of a coordinate in its pair. -/
def pairSign {k : ℕ} (i : Fin k) : ℝ := if i.val % 2 = 0 then -1 else 1

theorem pairSign_sq {k : ℕ} (i : Fin k) : pairSign i * pairSign i = 1 := by
  unfold pairSign; split_ifs <;> norm_num

theorem pairSign_mul (k : ℕ) (hk : k % 2 = 0) (i : Fin k) :
    pairSign i * pairSign (pairσ k hk i) = -1 := by
  unfold pairSign pairσ
  by_cases h : i.val % 2 = 0
  · have h2 : ¬ ((i.val + 1) % 2 = 0) := by omega
    simp [h, h2]
  · have h2 : (i.val - 1) % 2 = 0 := by omega
    simp [h, h2]

/-- The pair rotation of `R^k`. -/
def rotK (k : ℕ) (hk : k % 2 = 0) : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
  rotLin (pairσ k hk) pairSign

theorem rotK_sq (k : ℕ) (hk : k % 2 = 0) (v : EuclideanSpace ℝ (Fin k)) :
    rotK k hk (rotK k hk v) = -v := by
  ext i
  simp only [rotK, rotLin_apply, pairσ_invol k hk i, PiLp.neg_apply]
  rw [← mul_assoc, pairSign_mul]; ring

theorem rotK_norm (k : ℕ) (hk : k % 2 = 0) (v : EuclideanSpace ℝ (Fin k)) :
    ‖rotK k hk v‖ = ‖v‖ := by
  have h : ‖rotK k hk v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have : ∀ i, ‖rotK k hk v i‖ ^ 2 = ‖v (pairσ k hk i)‖ ^ 2 := by
      intro i
      simp only [rotK, rotLin_apply, Real.norm_eq_abs, sq_abs]
      nlinarith [pairSign_sq i, sq_nonneg (v (pairσ k hk i))]
    simp_rw [this]
    exact (pairσ_invol k hk).bijective.sum_comp (fun i => ‖v i‖ ^ 2)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

theorem rotK_inner (k : ℕ) (hk : k % 2 = 0) (v w : EuclideanSpace ℝ (Fin k)) :
    ⟪rotK k hk v, rotK k hk w⟫ = ⟪v, w⟫ := by
  exact (LinearIsometry.mk (rotK k hk) (rotK_norm k hk)).inner_map_map v w

theorem hk16 : 16 % 2 = 0 := by norm_num
theorem hk2 : 2 % 2 = 0 := by norm_num

/-- The rotation of `E = V ⊕ R^2` (`n = 16`) acting by the pair rotation on both parts. -/
def Rex : ES 16 2 →ₗ[ℝ] ES 16 2 where
  toFun x := toES 16 2 (rotK 16 hk16 (ofES 16 2 x).1, rotK 2 hk2 (ofES 16 2 x).2)
  map_add' x y := by
    simp only [toES, ofES, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, map_add]
    rfl
  map_smul' c x := by
    simp only [toES, ofES, WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, map_smul]
    rfl

theorem Rex_toES (v : VS 16) (r : RN 2) :
    Rex (toES 16 2 (v, r)) = toES 16 2 (rotK 16 hk16 v, rotK 2 hk2 r) := rfl

theorem toES_surj (x : ES 16 2) : ∃ v r, x = toES 16 2 (v, r) := ⟨(ofES 16 2 x).1, (ofES 16 2 x).2, rfl⟩

theorem inner_toES (v w : VS 16) (r s : RN 2) :
    ⟪toES 16 2 (v, r), toES 16 2 (w, s)⟫ = ⟪v, w⟫ + ⟪r, s⟫ := by
  simp [toES, WithLp.prod_inner_apply]

theorem Rex_inner (a c : ES 16 2) : ⟪Rex a, Rex c⟫ = ⟪a, c⟫ := by
  obtain ⟨v, r, rfl⟩ := toES_surj a
  obtain ⟨w, s, rfl⟩ := toES_surj c
  rw [Rex_toES, Rex_toES, inner_toES, inner_toES, rotK_inner, rotK_inner]

theorem Rex_sq (a : ES 16 2) : Rex (Rex a) = -a := by
  obtain ⟨v, r, rfl⟩ := toES_surj a
  rw [Rex_toES, Rex_toES, rotK_sq, rotK_sq]
  rfl

theorem Rex_pow : Rex ^ 2 = -1 := by
  ext1 a
  simp [pow_two, Rex_sq]

/-- A point lies in the noise plane iff its `V`-part is zero. -/
theorem mem_plane_iff (x : ES 16 2) : x ∈ plane 16 2 ↔ (ofES 16 2 x).1 = 0 := by
  constructor
  · rintro ⟨r, rfl⟩
    simp [embR, ofES]
  · intro h
    refine ⟨(ofES 16 2 x).2, ?_⟩
    obtain ⟨v, r, rfl⟩ := toES_surj x
    have hv : v = 0 := h
    subst hv
    simp [embR, toES]
    rfl

theorem projE_noise_V (v : VS 16) : projE (toES 16 2 (v, 0)) = 0 := by
  unfold projE
  rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
  rintro u hu
  obtain ⟨w, r, rfl⟩ := toES_surj u
  have : w = 0 := (mem_plane_iff _).1 hu
  subst this
  rw [inner_toES]; simp

theorem projE_noise_R (r : RN 2) : ((ofES 16 2 (projE (toES 16 2 (0, r)))).1 : VS 16) = 0 := by
  have hm : toES 16 2 (0, r) ∈ plane 16 2 := (mem_plane_iff _).2 rfl
  unfold projE
  rw [Submodule.starProjection_eq_self_iff.2 hm]
  rfl

theorem Rex_plane (x : ES 16 2) (hx : x ∈ plane 16 2) : Rex x ∈ plane 16 2 := by
  obtain ⟨v, r, rfl⟩ := toES_surj x
  have : v = 0 := (mem_plane_iff _).1 hx
  subst this
  rw [Rex_toES, mem_plane_iff]
  show rotK 16 hk16 0 = 0
  simp

/-- The coordinate part generated by `e0 = (0, (1, 0))` is the noise plane. -/
theorem coordPart_eq_plane :
    U11V2.coordPart Rex (toES 16 2 (0, eEx)) = plane 16 2 := by
  apply le_antisymm
  · unfold U11V2.coordPart
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    induction k with
    | zero => exact (mem_plane_iff _).2 rfl
    | succ k ih =>
      have ih' : (⇑Rex)^[k] (toES 16 2 (0, eEx)) ∈ plane 16 2 := ih
      show (⇑Rex)^[k + 1] (toES 16 2 (0, eEx)) ∈ plane 16 2
      rw [Function.iterate_succ_apply']
      exact Rex_plane _ ih'
  · intro x hx
    obtain ⟨v, r, rfl⟩ := toES_surj x
    have : v = 0 := (mem_plane_iff _).1 hx
    subst this
    have h0 : toES 16 2 (0, eEx) ∈ U11V2.coordPart Rex (toES 16 2 (0, eEx)) :=
      Submodule.subset_span ⟨0, rfl⟩
    have h1 : Rex (toES 16 2 (0, eEx)) ∈ U11V2.coordPart Rex (toES 16 2 (0, eEx)) :=
      Submodule.subset_span ⟨1, rfl⟩
    have hp : ((0 : VS 16), r) = r 0 • ((0 : VS 16), eEx) + r 1 • ((0 : VS 16), rotK 2 hk2 eEx) := by
      refine Prod.ext (by simp) ?_
      ext i
      fin_cases i <;> simp [eEx, rotK, rotLin_apply, pairσ, pairSign]
    have key : toES 16 2 (0, r) = (r 0) • toES 16 2 (0, eEx) + (r 1) • Rex (toES 16 2 (0, eEx)) := by
      rw [Rex_toES, map_zero, hp]
      rfl
    rw [key]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)

/-- The standard basis of `V = R^16`. -/
def bEx : Fin 16 → VS 16 := fun i => EuclideanSpace.single i (1 : ℝ)

theorem bEx_li : LinearIndependent ℝ bEx := by
  have := (EuclideanSpace.basisFun (Fin 16) ℝ).toBasis.linearIndependent
  convert this using 1
  ext i : 1
  simp [bEx, EuclideanSpace.basisFun_apply]

theorem latPt_apply (z : Fin 16 → ℤ) (j : Fin 16) : latPt bEx z j = (z j : ℝ) := by
  simp [latPt, bEx, Pi.single_apply]

/-- The integer sign of a coordinate in its pair. -/
def signInt (j : Fin 16) : ℤ := if j.val % 2 = 0 then -1 else 1

theorem signInt_cast (j : Fin 16) : ((signInt j : ℤ) : ℝ) = pairSign j := by
  unfold signInt pairSign; split_ifs <;> simp

/-- The action of the rotation on the integer coordinates. -/
def rhoZ (z : Fin 16 → ℤ) : Fin 16 → ℤ := fun j => signInt j * z (pairσ 16 hk16 j)

theorem rhoZ_rhoZ (z : Fin 16 → ℤ) : rhoZ (rhoZ z) = -z := by
  funext j
  have h := pairSign_mul 16 hk16 j
  have h' : signInt j * signInt (pairσ 16 hk16 j) = -1 := by
    have : ((signInt j * signInt (pairσ 16 hk16 j) : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by
      push_cast; rw [signInt_cast, signInt_cast, h]
    exact_mod_cast this
  simp only [rhoZ, pairσ_invol 16 hk16 j, Pi.neg_apply]
  rw [← mul_assoc, h']; ring

theorem rhoZ_neg (z : Fin 16 → ℤ) : rhoZ (-z) = -rhoZ z := by
  funext j; simp [rhoZ]

/-- The rotation permutes the lattice points. -/
def rhoEquiv : (Fin 16 → ℤ) ≃ (Fin 16 → ℤ) where
  toFun := rhoZ
  invFun z := -rhoZ z
  left_inv z := by simp [rhoZ_rhoZ]
  right_inv z := by simp [rhoZ_neg, rhoZ_rhoZ]

theorem rotK_latPt (z : Fin 16 → ℤ) : rotK 16 hk16 (latPt bEx z) = latPt bEx (rhoZ z) := by
  ext j
  rw [latPt_apply]
  simp only [rotK, rotLin_apply, latPt_apply, rhoZ]
  push_cast
  rw [signInt_cast]

theorem cos_theta_ex : Real.cos (U11V2.theta 2 0) = 0 := by
  unfold U11V2.theta
  have : Real.pi * (2 * ((0 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ) = Real.pi / 2 := by norm_num
  rw [this, Real.cos_pi_div_two]

theorem slotSpace_ex (x : ES 16 2) : x ∈ U11V2.slotSpace Rex (Real.cos (U11V2.theta 2 0)) := by
  unfold U11V2.slotSpace
  rw [LinearMap.mem_ker, U11V2.slotOp_apply, cos_theta_ex, Rex_sq]
  simp

/-- A concrete experiment: constant acceptance, zero kernel lattice, slot projection onto the
noise plane. -/
def exExp : Exp 16 2 where
  m := 1
  b := bEx
  hb := bEx_li
  Φ0 := fun _ => 1
  Φ0_meas := measurable_const
  Φ0_bd := fun _ => ⟨by norm_num, le_rfl⟩
  Λ0 := ⊥
  Λ0_lat := ⟨1, one_pos, fun x hx hne => absurd ((Submodule.mem_bot ℤ).1 hx) hne⟩
  Λ0_le := fun x hx => by
    rw [(Submodule.mem_bot ℤ).1 hx]
    exact ⟨0, 0, by simp [latPt, toES]; rfl⟩
  Φ0_per := fun _ _ _ => rfl
  Ei := projE
  Pi := ContinuousLinearMap.id ℝ _
  e := eEx
  u0 := 0
  spanX := ⊤
  Smooth := True
  lnF0 := fun _ => 0
  Ei_sa := projE_sa
  Ei_idem := projE_idem
  Ei_tr := trE_projE
  Pi_sa := id_sa
  Pi_idem := by ext; simp
  Ei_e := projE_e0
  e_norm := eEx_norm
  Ei_noise := fun v => ⟨projE_noise_V v, projE_noise_R⟩
  R := Rex
  hR := Rex_inner
  hRN := Rex_pow
  P := LinearMap.id
  j := 0
  hj := by norm_num
  hP := ⟨fun x => slotSpace_ex x, fun _ _ => rfl, fun _ _ => rfl⟩
  hEi := by
    rw [Submodule.map_id, coordPart_eq_plane]
    exact ⟨fun x => Submodule.starProjection_apply_mem _ x,
      fun y hy => Submodule.starProjection_eq_self_iff.2 hy,
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp projE_sa⟩
  hRY := ⟨rhoEquiv, fun z => by
    rw [Rex_toES, rotK_latPt, map_zero]
    rfl⟩
  Φ0_rot := Filter.Eventually.of_forall fun _ => rfl
  ipm := 0
  σ0 := 1
  hσ0 := one_pos
  X := ⊥
  hX := fun _ _ => Submodule.mem_top
  hΛ := fun μ v hv => by
    rw [(Submodule.mem_bot ℤ).1 hv]
    exact ⟨0, Submodule.zero_mem _, by simp⟩

end U11M6
