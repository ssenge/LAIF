import Mathlib
import CycA
import CycF
import U12L22_Setup

/-!
# Lemma 22: the determinant criterion

For a module lattice `M` of conductor `c` and rank `k`, a `Z`-basis `b` of `M` indexed by `Fin k × Fin (phi c)`
and `g in M^k`, the determinant of the matrix of coordinates of the vectors `zeta^j g_i` is prime to `q` exactly
when the images of the `g_i` generate `M/qM` as an `R_q`-module.
-/

open Polynomial

namespace U12L22

noncomputable section

variable {L : CycA.EucLat} {c k : ℕ}

/-- The square matrix of the coordinates (in the basis `b`) of the vectors `zeta^j g_i`,
`0 ≤ j < phi c`, `1 ≤ i ≤ k`; rows are indexed by `(i, j)`. -/
def Dmat (M : CycA.ModLat L c k) (b : Module.Basis (Fin k × Fin (Nat.totient c)) ℤ L.Λ)
    (g : Fin k → L.Λ) : Matrix (Fin k × Fin (Nat.totient c)) (Fin k × Fin (Nat.totient c)) ℤ :=
  Matrix.of fun r l => b.repr ((M.ζ ^ (r.2 : ℕ)) (g r.1)) l

/-- Regard an element of `M` as an element of the `R`-module. -/
abbrev toR (M : CycA.ModLat L c k) (x : L.Λ) : RMod M := x

lemma smul_def (M : CycA.ModLat L c k) (r : Rc c) (x : RMod M) :
    r • x = (actHom M r) (show L.Λ from x) := rfl

lemma actHom_mk (M : CycA.ModLat L c k) (p : ℤ[X]) :
    actHom M (AdjoinRoot.mk _ p) = Polynomial.aeval M.ζ p := rfl

instance (M : CycA.ModLat L c k) : IsScalarTower ℤ (Rc c) (RMod M) := inferInstance

/-- Every power `zeta^m` is an integral combination of `zeta^j`, `j < phi c`. -/
lemma aeval_mem_span [NeZero c] (M : CycA.ModLat L c k) (p : ℤ[X]) (x : L.Λ) :
    (Polynomial.aeval M.ζ p) x ∈
      Submodule.span ℤ (Set.range fun j : Fin (Nat.totient c) => (M.ζ ^ (j : ℕ)) x) := by
  have hmon : (cyclotomic c ℤ).Monic := cyclotomic.monic c ℤ
  have h1 : Polynomial.aeval M.ζ p = Polynomial.aeval M.ζ (p %ₘ cyclotomic c ℤ) := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div p (cyclotomic c ℤ)]
    simp [M.root]
  have hdeg : (p %ₘ cyclotomic c ℤ).natDegree < Nat.totient c := by
    have := Polynomial.natDegree_modByMonic_lt p hmon (by
      intro h
      have := natDegree_cyclotomic c ℤ
      rw [h, natDegree_one] at this
      have h2 := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne c))
      omega)
    simpa [natDegree_cyclotomic] using this
  rw [h1, Polynomial.aeval_eq_sum_range' hdeg]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  refine Submodule.sum_mem _ fun j hj => ?_
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, Finset.mem_range.mp hj⟩, rfl⟩)

/-- The `Z`-span of the vectors `zeta^j g_i` is the `R`-span of the `g_i`. -/
lemma span_R_eq [NeZero c] (M : CycA.ModLat L c k) (g : Fin k → L.Λ) :
    (Submodule.span (Rc c) (Set.range fun i => (toR M (g i)))).restrictScalars ℤ
      = Submodule.span ℤ (Set.range fun r : Fin k × Fin (Nat.totient c) =>
          (toR M ((M.ζ ^ (r.2 : ℕ)) (g r.1)))) := by
  apply le_antisymm
  · intro x hx
    rw [Submodule.restrictScalars_mem, Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨f, rfl⟩ := hx
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (f i)
    rw [← hp, smul_def, actHom_mk]
    have := aeval_mem_span M p (g i)
    refine Submodule.span_mono ?_ this
    rintro _ ⟨j, rfl⟩
    exact ⟨(i, j), rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    show _ ∈ (Submodule.span (Rc c) (Set.range fun i => (toR M (g i))))
    have : toR M ((M.ζ ^ (j : ℕ)) (g i)) = (AdjoinRoot.mk _ (Polynomial.X ^ (j : ℕ)) : Rc c) • (toR M (g i)) := by
      rw [smul_def, actHom_mk]; simp
    show toR M ((M.ζ ^ (j : ℕ)) (g i)) ∈ _
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

lemma natCast_smul_R (M : CycA.ModLat L c k) (q : ℕ) (y : RMod M) :
    ((q : Rc c) • y) = (q : ℤ) • y :=
  (Nat.cast_smul_eq_nsmul (Rc c) q y).trans (natCast_zsmul y q).symm

lemma mem_qsmul_iff (M : CycA.ModLat L c k) (q : ℕ) (x : RMod M) :
    x ∈ qIdeal c q • (⊤ : Submodule (Rc c) (RMod M)) ↔ ∃ y : RMod M, (q : ℤ) • y = x := by
  unfold qIdeal
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, -, rfl⟩
    exact ⟨y, (natCast_smul_R M q y).symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, trivial, natCast_smul_R M q y⟩

/-- The coordinates modulo `q`. -/
def coordMod {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ L.Λ) (q : ℕ) : L.Λ →ₗ[ℤ] (ι → ZMod q) :=
  LinearMap.pi fun l => (Int.castAddHom (ZMod q)).toIntLinearMap ∘ₗ b.coord l

lemma coordMod_apply {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ L.Λ) (q : ℕ) (x : L.Λ) (l : ι) :
    coordMod b q x l = ((b.repr x l : ℤ) : ZMod q) := rfl

lemma coordMod_surjective {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ L.Λ) (q : ℕ) :
    Function.Surjective (coordMod b q) := by
  intro f
  refine ⟨∑ l, ((f l).cast : ℤ) • b l, ?_⟩
  ext l
  simp [coordMod_apply, Finsupp.single_apply]

lemma coordMod_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ L.Λ) (q : ℕ)
    (x : L.Λ) : coordMod b q x = 0 ↔ ∃ y : L.Λ, (q : ℤ) • y = x := by
  constructor
  · intro h
    refine ⟨∑ l, (b.repr x l / q) • b l, ?_⟩
    apply b.ext_elem
    intro l
    have := congrFun h l
    rw [coordMod_apply, Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    simp [Finsupp.single_apply, Int.mul_ediv_cancel' this]
  · rintro ⟨y, rfl⟩
    ext l
    simp [coordMod_apply]

/-- The images of the `g_i` span `M/qM` over `R_q` iff `span_R(g) + qM = M`. -/
lemma span_Rq_eq_top_iff (M : CycA.ModLat L c k) (q : ℕ) (g : Fin k → L.Λ) :
    Submodule.span (Rq c q) (Set.range fun i => (Submodule.Quotient.mk (toR M (g i)) : MQ M q)) = ⊤ ↔
      Submodule.span (Rc c) (Set.range fun i => toR M (g i)) ⊔
        (qIdeal c q • (⊤ : Submodule (Rc c) (RMod M))) = ⊤ := by
  have h1 : (Submodule.span (Rq c q) (Set.range fun i => (Submodule.Quotient.mk (toR M (g i)) : MQ M q))).restrictScalars (Rc c)
      = Submodule.span (Rc c) (Set.range fun i => (Submodule.Quotient.mk (toR M (g i)) : MQ M q)) :=
    Submodule.restrictScalars_span _ _ Ideal.Quotient.mk_surjective _
  have h2 : Submodule.span (Rc c) (Set.range fun i => (Submodule.Quotient.mk (toR M (g i)) : MQ M q))
      = Submodule.map (Submodule.mkQ (qIdeal c q • (⊤ : Submodule (Rc c) (RMod M))))
          (Submodule.span (Rc c) (Set.range fun i => toR M (g i))) := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  rw [← Submodule.restrictScalars_eq_top_iff (S := Rc c) (R := Rq c q), h1, h2, Submodule.map_mkQ_eq_top, sup_comm]

/-- Over `Z`: the images of the vectors `v_r` span `(Z/q)^ι` iff `span_Z(v) + qM = M`. -/
lemma span_coordMod_eq_top_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ L.Λ)
    (q : ℕ) {κ : Type*} (v : κ → L.Λ) :
    Submodule.span (ZMod q) (Set.range fun r => coordMod b q (v r)) = ⊤ ↔
      Submodule.span ℤ (Set.range v) ⊔ LinearMap.ker (coordMod b q) = ⊤ := by
  have h1 : (Submodule.span (ZMod q) (Set.range fun r => coordMod b q (v r))).restrictScalars ℤ
      = Submodule.span ℤ (Set.range fun r => coordMod b q (v r)) :=
    Submodule.restrictScalars_span _ _ (ZMod.intCast_surjective) _
  have h2 : Submodule.span ℤ (Set.range fun r => coordMod b q (v r))
      = Submodule.map (coordMod b q) (Submodule.span ℤ (Set.range v)) := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  rw [← Submodule.restrictScalars_eq_top_iff (S := ℤ) (R := ZMod q), h1, h2,
    LinearMap.map_eq_top_iff (LinearMap.range_eq_top.mpr (coordMod_surjective b q))]

/-- **Determinant criterion.** The determinant of the coordinate matrix of the vectors `zeta^j g_i` is prime to
`q` iff `span_R(g) + qM = M`. -/
theorem isCoprime_det_iff_span [NeZero c] (M : CycA.ModLat L c k)
    (b : Module.Basis (Fin k × Fin (Nat.totient c)) ℤ L.Λ) (q : ℕ) [NeZero q] (g : Fin k → L.Λ) :
    IsCoprime (Dmat M b g).det (q : ℤ) ↔
      Submodule.span (Rc c) (Set.range fun i => toR M (g i)) ⊔
        (qIdeal c q • (⊤ : Submodule (Rc c) (RMod M))) = ⊤ := by
  rw [← Matrix.det_transpose, CycF.isCoprime_det_iff q (Matrix.transpose (Dmat M b g))]
  have h : (Set.range fun r : Fin k × Fin (Nat.totient c) => fun a : Fin k × Fin (Nat.totient c) =>
      (((Matrix.transpose (Dmat M b g)) a r : ℤ) : ZMod q)) =
      Set.range fun r : Fin k × Fin (Nat.totient c) => coordMod b q ((M.ζ ^ (r.2 : ℕ)) (g r.1)) := by
    congr 1
  rw [h, span_coordMod_eq_top_iff]
  have hker : (LinearMap.ker (coordMod b q)) =
      (qIdeal c q • (⊤ : Submodule (Rc c) (RMod M))).restrictScalars ℤ := by
    ext x
    rw [LinearMap.mem_ker]
    show _ ↔ toR M x ∈ (qIdeal c q • (⊤ : Submodule (Rc c) (RMod M)))
    rw [mem_qsmul_iff, coordMod_eq_zero_iff]
    rfl
  rw [hker, ← Submodule.restrictScalars_eq_top_iff (S := ℤ) (R := Rc c), Submodule.restrictScalars_sup,
    span_R_eq]
  rfl

end

end U12L22