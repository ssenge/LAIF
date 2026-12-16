import Mathlib
import Targets.Common
import Targets.Common2
import Units.T20_geom
import Units.T20_gram

/-!
# The first minimum dominates `ndmin`

For a nonzero vector `z` of an `R`-submodule `Λ ⊆ R^k` with `0 < ndmin Λ`, the norm of `z` is at
least `ndmin Λ`: the rank one submodule `R z` has `nd(R z) ≤ ‖z‖` by the arithmetic-geometric mean
inequality for its Gram matrix, and `ndmin Λ ≤ nd(R z)`.
-/

open scoped NumberField ComplexConjugate

namespace Targets

/-- The embedding `psi` as an additive map on `R^k`. -/
noncomputable def psiHom (c : ℕ) [NeZero c] (k : ℕ) :
    (Fin k → Rc c) →ₗ[ℤ] EuclideanSpace ℂ (Fin k × (Kc c →+* ℂ)) where
  toFun x := psi c (fun i => (x i : Kc c))
  map_add' x y := by
    ext p
    simp [psi, mul_add]
  map_smul' n x := by
    ext p
    simp [psi]
    ring

theorem psiHom_apply (c : ℕ) [NeZero c] {k : ℕ} (x : Fin k → Rc c) :
    psiHom c k x = psi c (fun i => (x i : Kc c)) := rfl

theorem norm_psi_mul (c : ℕ) [NeZero c] {k : ℕ} (u : Kc c) (hu : u ^ c = 1) (x : Fin k → Kc c) :
    ‖psi c (fun j => u * x j)‖ = ‖psi c x‖ := by
  have hn : ∀ σ : Kc c →+* ℂ, ‖σ u‖ = 1 := fun σ =>
    Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hu, map_one]) (NeZero.ne c)
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [psi, norm_mul, map_mul, hn, one_mul]


theorem ndSub_span_le (c : ℕ) [NeZero c] {k : ℕ} (z : Fin k → Rc c) (hz : z ≠ 0) :
    ndSub c (fun _ => 1) ((Submodule.span (Rc c) {z}).restrictScalars ℤ) ≤
      ‖psiHom c k z‖ := by
  classical
  set M : Submodule ℤ (Fin k → Rc c) := (Submodule.span (Rc c) {z}).restrictScalars ℤ with hM
  -- the multiplication-by-`z` equivalence
  have hinj : Function.Injective (fun a : Rc c => a • z) := by
    intro a a' h
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra hcon; exact hz (funext fun i => by_contra fun h => hcon ⟨i, h⟩)
    have := congrFun h i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact mul_right_cancel₀ hi this
  let e0 : Rc c →ₗ[ℤ] M :=
    { toFun := fun a => ⟨a • z, Submodule.smul_mem _ a (Submodule.subset_span rfl)⟩
      map_add' := fun a a' => by ext1; simp [add_smul]
      map_smul' := fun n a => by ext1; exact smul_assoc n a z }
  have he0 : Function.Bijective e0 := by
    refine ⟨fun a a' h => hinj (congrArg Subtype.val h), fun m => ?_⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 m.2
    exact ⟨a, Subtype.ext ha⟩
  let e : Rc c ≃ₗ[ℤ] M := LinearEquiv.ofBijective e0 he0
  let b0 : Module.Basis (Fin c.totient) ℤ M := (pbasis c).map e
  have hb0 : ∀ i, (b0 i : Fin k → Rc c) = pbasis c i • z := fun i => rfl
  have hfr : Module.finrank ℤ M = c.totient := by
    rw [Module.finrank_eq_card_basis b0]; simp
  unfold ndSub
  have hex : ∃ b : Module.Basis (Fin (Module.finrank ℤ M)) ℤ M, True := ⟨Module.finBasis ℤ M, trivial⟩
  rw [dif_pos hex]
  set F : M →ₗ[ℤ] EuclideanSpace ℂ (Fin k × (Kc c →+* ℂ)) := (psiHom c k).comp M.subtype with hF
  have hFb : ∀ m : M, F m = psi c (fun i => ((m : Fin k → Rc c) i : Kc c)) := fun m => rfl
  have key : ∀ (r : ℕ) (hr : r = c.totient) (b : Module.Basis (Fin r) ℤ M),
      (gramDetW c (fun _ => 1) (fun i j => (((b i : M) : Fin k → Rc c) j : Kc c))) ^ (1 / (2 * (r : ℝ))) ≤
        ‖psiHom c k z‖ := by
    intro r hr b
    subst hr
    have hgd : ∀ b' : Module.Basis (Fin c.totient) ℤ M,
        gramDetW c (fun _ => 1) (fun i j => (((b' i : M) : Fin k → Rc c) j : Kc c)) =
          (Matrix.of fun i j => (inner ℝ (F (b' i)) (F (b' j)) : ℝ)).det := by
      intro b'
      unfold gramDetW
      congr 1
      ext i j
      simp only [Matrix.of_apply, hipW_eq_inner, ← hFb]
      exact real_inner_comm _ _
    rw [hgd b, gram_det_basis_eq F b0 b]
    have hn : 0 < c.totient := Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne c))
    have hpsd : (Matrix.of fun i j => (inner ℝ (F (b0 i)) (F (b0 j)) : ℝ)).PosSemidef := by
      have := Matrix.posSemidef_gram ℝ (fun i => F (b0 i))
      exact this
    have hdet0 := hpsd.det_nonneg
    have hamgm := det_le_trace_pow hn _ hpsd
    have htr : (Matrix.of fun i j => (inner ℝ (F (b0 i)) (F (b0 j)) : ℝ)).trace =
        c.totient * ‖psiHom c k z‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, real_inner_self_eq_norm_sq]
      have : ∀ i, ‖F (b0 i)‖ = ‖psiHom c k z‖ := by
        intro i
        rw [hFb, psiHom_apply]
        have hb : ((b0 i : M) : Fin k → Rc c) = pbasis c i • z := rfl
        rw [hb]
        have hzeta : ((pbasis c i : Rc c) : Kc c) ^ c = 1 := by
          have : ∃ m : ℕ, ((pbasis c i : Rc c) : Kc c) = zc c ^ m := by
            refine ⟨i, ?_⟩
            simp [pbasis, zc]
            rfl
          obtain ⟨m, hm⟩ := this
          have h1 : zc c ^ c = 1 := (IsCyclotomicExtension.zeta_spec c ℚ (Kc c)).pow_eq_one
          rw [hm, ← pow_mul, mul_comm, pow_mul, h1, one_pow]
        have := norm_psi_mul c _ hzeta (fun j => (z j : Kc c))
        simpa [Pi.smul_apply] using this
      simp [this]
    rw [htr] at hamgm
    have hn' : (0 : ℝ) < c.totient := by exact_mod_cast hn
    have h2 : (c.totient * ‖psiHom c k z‖ ^ 2 / c.totient) = ‖psiHom c k z‖ ^ 2 := by
      field_simp
    rw [h2, ← pow_mul] at hamgm
    calc _ ≤ ((‖psiHom c k z‖ ^ (2 * c.totient) : ℝ)) ^ (1 / (2 * (c.totient : ℝ))) :=
          Real.rpow_le_rpow hdet0 hamgm (by positivity)
      _ = ‖psiHom c k z‖ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
          push_cast
          rw [mul_one_div_cancel (by positivity), Real.rpow_one]
  have := key (Module.finrank ℤ M) hfr (Classical.choose hex)
  exact this


theorem ndmin_le_norm (c : ℕ) [NeZero c] {k : ℕ} (Λ : Submodule (Rc c) (Fin k → Rc c))
    (hΛ : 0 < ndmin c (fun _ => 1) Λ) (z : Fin k → Rc c) (hzΛ : z ∈ Λ) (hz : z ≠ 0) :
    ndmin c (fun _ => 1) Λ ≤ ‖psiHom c k z‖ := by
  set S : Set ℝ := {t | ∃ X : Submodule (Rc c) (Fin k → Rc c), X ≤ Λ ∧ X ≠ ⊥ ∧
    t = ndSub c (fun _ => 1) (X.restrictScalars ℤ)} with hS
  have hne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have : ndmin c (fun _ => 1) Λ = 0 := by
      unfold ndmin; rw [← hS, h]; exact Real.sInf_empty
    linarith
  have hbdd : BddBelow S := by
    by_contra h
    have : ndmin c (fun _ => 1) Λ = 0 := by
      unfold ndmin; rw [← hS]; exact Real.sInf_of_not_bddBelow h
    linarith
  have hX : Submodule.span (Rc c) {z} ≤ Λ := (Submodule.span_singleton_le_iff_mem z Λ).2 hzΛ
  have hX0 : Submodule.span (Rc c) {z} ≠ ⊥ := by
    intro h; apply hz; simpa using (Submodule.span_singleton_eq_bot.1 h)
  have hmem : ndSub c (fun _ => 1) ((Submodule.span (Rc c) {z}).restrictScalars ℤ) ∈ S :=
    ⟨_, hX, hX0, rfl⟩
  exact (csInf_le hbdd hmem).trans (ndSub_span_le c z hz)

end Targets
