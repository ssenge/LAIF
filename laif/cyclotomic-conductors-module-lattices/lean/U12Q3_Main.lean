import U12Q3_GS
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
/-! Step 1 of the reduction for module lattices: the remaining lattice `M ∩ S` is a module
lattice, primitive in `M`, contains all `T^j b_i`, the Gram-Schmidt norms along the sequence are
at most `‖b~_i‖ ≤ ‖b_i‖`, and the determinant of the quotient is bounded through the bound on
quotients of lattices by primitive sublattices. -/

namespace U12Q3

variable {n : ℕ}

/-- Gram determinant of a basis `B` of a lattice: `det (⟪B i, B j⟫)`. -/
noncomputable def gramDet {X : Submodule ℤ (E n)} {k : ℕ} (B : Module.Basis (Fin k) ℤ X) : ℝ :=
  Matrix.det (Matrix.of fun i j => inner ℝ (B i : E n) (B j : E n))

/-- Determinant of the lattice with basis `B`: the square root of the Gram determinant. -/
noncomputable def latDet {X : Submodule ℤ (E n)} {k : ℕ} (B : Module.Basis (Fin k) ℤ X) : ℝ :=
  Real.sqrt (gramDet B)

/-- `‖B~‖`: the largest Gram-Schmidt norm of the basis `B`. -/
noncomputable def maxGS {X : Submodule ℤ (E n)} {k : ℕ} (B : Module.Basis (Fin k) ℤ X) : ℝ :=
  ⨆ i : Fin k, gsB (fun i => (B i : E n)) i

/-- Lemma 2.2 of the lattice paper (bases of quotients), determinant part: let `B` be a basis of a
lattice `X` and `X1` a primitive sublattice. Then `det (X / X1) ≤ ‖B~‖^(rk X - rk X1)`, where
`det (X / X1) = det X / det X1`. The determinant of a lattice is computed from any of its bases. -/
def Lemma22Det (n : ℕ) : Prop :=
  ∀ (X X1 : Submodule ℤ (E n)), IsLat X → PrimitiveIn X X1 →
    ∀ (k k1 : ℕ) (B : Module.Basis (Fin k) ℤ X) (B1 : Module.Basis (Fin k1) ℤ X1),
      latDet B / latDet B1 ≤ maxGS B ^ (k - k1)

/-- Instance of `Lemma22Det` for the given bases. -/
def Lemma22DetAt {X X1 : Submodule ℤ (E n)} {k k1 : ℕ} (B : Module.Basis (Fin k) ℤ X)
    (B1 : Module.Basis (Fin k1) ℤ X1) : Prop :=
  latDet B / latDet B1 ≤ maxGS B ^ (k - k1)

/-- Step 1 of the module version of the reduction, without the determinant bound. -/
theorem step_one_core (T : E n →ₗᵢ[ℝ] E n) {c : ℕ} (hc : 0 < c)
    (hTc : ∀ x, T^[c] x = x) (M : Submodule ℤ (E n)) (hM : IsModLat T M)
    {r : ℕ} (b : Fin r → E n) (hb : ∀ i, b i ∈ M) :
    (S T c b).map T.toLinearMap = S T c b ∧
    IsModLat T (M ⊓ Sz T c b) ∧
    Module.finrank ℤ (M ⊓ Sz T c b : Submodule ℤ (E n)) =
      Module.finrank ℝ (Submodule.span ℝ ((M ⊓ Sz T c b : Submodule ℤ (E n)) : Set (E n))) ∧
    PrimitiveIn M (M ⊓ Sz T c b) ∧
    (∀ p : Fin r × Fin c, vec T c b p ∈ M ⊓ Sz T c b) ∧
    Submodule.span ℝ (vec T c b '' kept T c b) = S T c b ∧
    (∀ p : Fin r × Fin c, ‖vec T c b p‖ = ‖b p.1‖ ∧ gsSeq T c b p ≤ gsB b p.1 ∧
      gsB b p.1 ≤ ‖b p.1‖) :=
  ⟨S_invariant T hc hTc b, inter_modLat T hc hTc b M hM,
    lat_rank (inter_modLat T hc hTc b M hM).1, inter_primitive T hc hTc b M,
    vec_mem_inter T hc hTc b M hM hb, kept_span T b, fun p => ⟨norm_vec T b p,
    gsSeq_le_gsB T b p, gsB_le_norm b p.1⟩⟩

/-- Step 1 of the module version of the reduction. `T` is a linear isometry of `R^n` with
`T^c = 1`, `M` a module lattice and `b_1, ..., b_r ∈ M`, `r ≥ 1`. Let `S` be the span of all
`T^j b_i`. Then: `S` is `T`-invariant; `M ∩ S` is a module lattice (of rank the dimension of its
span), primitive in `M`, containing every `T^j b_i`; the vectors of the sequence not in the span
of their predecessors span `S`; the Gram-Schmidt norm of `T^j b_i` in the sequence is at most
`‖b~_i‖ ≤ ‖b_i‖ = ‖T^j b_i‖`; and for every basis `B` of `M` and every basis `B1` of `M ∩ S`,
`det (M / (M ∩ S)) ≤ ‖B~‖^(rk M - rk (M ∩ S))`. -/
theorem step_one_module (hL22 : Lemma22Det n) (T : E n →ₗᵢ[ℝ] E n) {c : ℕ} (hc : 0 < c)
    (hTc : ∀ x, T^[c] x = x) (M : Submodule ℤ (E n)) (hM : IsModLat T M)
    {r : ℕ} (hr : 1 ≤ r) (b : Fin r → E n) (hb : ∀ i, b i ∈ M) :
    ((S T c b).map T.toLinearMap = S T c b ∧
    IsModLat T (M ⊓ Sz T c b) ∧
    Module.finrank ℤ (M ⊓ Sz T c b : Submodule ℤ (E n)) =
      Module.finrank ℝ (Submodule.span ℝ ((M ⊓ Sz T c b : Submodule ℤ (E n)) : Set (E n))) ∧
    PrimitiveIn M (M ⊓ Sz T c b) ∧
    (∀ p : Fin r × Fin c, vec T c b p ∈ M ⊓ Sz T c b) ∧
    Submodule.span ℝ (vec T c b '' kept T c b) = S T c b ∧
    (∀ p : Fin r × Fin c, ‖vec T c b p‖ = ‖b p.1‖ ∧ gsSeq T c b p ≤ gsB b p.1 ∧
      gsB b p.1 ≤ ‖b p.1‖)) ∧
    (∀ (k k1 : ℕ) (B : Module.Basis (Fin k) ℤ M)
      (B1 : Module.Basis (Fin k1) ℤ (M ⊓ Sz T c b : Submodule ℤ (E n))),
      k = Module.finrank ℤ M ∧ k1 = Module.finrank ℤ (M ⊓ Sz T c b : Submodule ℤ (E n)) ∧
      latDet B / latDet B1 ≤ maxGS B ^ (k - k1)) := by
  refine ⟨step_one_core T hc hTc M hM b hb, ?_⟩
  intro k k1 B B1
  exact ⟨(Module.finrank_eq_card_basis B).trans (Fintype.card_fin k) |>.symm,
    (Module.finrank_eq_card_basis B1).trans (Fintype.card_fin k1) |>.symm,
    hL22 M _ hM.1 (inter_primitive T hc hTc b M) k k1 B B1⟩

end U12Q3
