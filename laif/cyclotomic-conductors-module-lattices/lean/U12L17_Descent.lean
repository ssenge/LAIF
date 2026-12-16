import Mathlib

/-!
# Lemma 17: descent of forms with a Z-basis (number fields)

`F' ⊂ F` number fields, `O = 𝓞 F`, `O' = 𝓞 F'`, `b_j` a `ℤ`-basis of `O` (a `ℚ`-basis of `F`),
`b*_j` the `Tr_{F/ℚ}`-dual basis, `d` an integer with `d b*_j ∈ O`. For a symmetric `O'`-bilinear form
`T'` on `M` with values in `O'` (`M` an `O`-module), the form
`T(x, y) = d² Σ_{j,l} T'(b_j x, b_l y) b*_j b*_l` is symmetric, `O`-bilinear with values in `O`.
-/

open NumberField

namespace U12L17

section Descent

variable {F' F : Type*} [Field F'] [Field F] [NumberField F'] [NumberField F] [Algebra F' F]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M : Type*} [AddCommGroup M] [Module (𝓞 F) M] [Module (𝓞 F') M] [IsScalarTower (𝓞 F') (𝓞 F) M]

/-- A `ℤ`-basis of `O_F`, recorded as a `ℚ`-basis `b` of `F` and elements `bO j` of `O_F` with
`bO j = b j` such that every element of `O_F` is an integer combination of the `bO j`. -/
structure ZBasis (F : Type*) [Field F] [NumberField F] (ι : Type*) [Fintype ι] where
  b : Module.Basis ι ℚ F
  bO : ι → 𝓞 F
  coe_bO : ∀ i, (bO i : F) = b i
  span : ∀ x : 𝓞 F, ∃ n : ι → ℤ, x = ∑ i, n i • bO i

variable (B : ZBasis F ι)

/-- The trace form of `F / ℚ` is nondegenerate. -/
lemma tr_nondeg : (Algebra.traceForm ℚ F).Nondegenerate := traceForm_nondegenerate ℚ F

/-- The dual basis for `Tr_{F/ℚ}`. -/
noncomputable def ZBasis.dual : Module.Basis ι ℚ F :=
  (Algebra.traceForm ℚ F).dualBasis (tr_nondeg) B.b

lemma ZBasis.tr_dual_b (j l : ι) :
    Algebra.trace ℚ F (B.dual j * B.b l) = if l = j then 1 else 0 := by
  have := LinearMap.BilinForm.apply_dualBasis_left (tr_nondeg (F := F)) B.b j l
  simpa [ZBasis.dual, Algebra.traceForm_apply] using this

lemma ZBasis.dual_repr (x : F) (j : ι) :
    B.dual.repr x j = Algebra.trace ℚ F (x * B.b j) := by
  have := LinearMap.BilinForm.dualBasis_repr_apply (tr_nondeg (F := F)) B.b x j
  simpa [ZBasis.dual, Algebra.traceForm_apply] using this

/-- Multiplication by `a ∈ O` in the basis `b` and in the dual basis: there are integers `m` with
`a b_j = Σ_k m_{jk} b_k` and `a b*_k = Σ_j m_{jk} b*_j`. -/
lemma ZBasis.mul_matrix (a : 𝓞 F) :
    ∃ m : ι → ι → ℤ, (∀ j, a * B.bO j = ∑ k, m j k • B.bO k) ∧ (∀ j, (a : F) * B.b j = ∑ k, (m j k : F) * B.b k) ∧
      (∀ k, (a : F) * B.dual k = ∑ j, (m j k : F) * B.dual j) := by
  choose n hn using fun j => B.span (a * B.bO j)
  have h1 : ∀ j, (a : F) * B.b j = ∑ k, (n j k : F) * B.b k := fun j => by
    have h := congrArg (fun z : 𝓞 F => (z : F)) (hn j)
    push_cast [B.coe_bO] at h
    rw [← B.coe_bO j]
    simpa [B.coe_bO, zsmul_eq_mul] using h
  refine ⟨n, hn, h1, fun k => ?_⟩
  apply B.dual.ext_elem
  intro j
  rw [B.dual_repr]
  have e1 : (a : F) * B.dual k * B.b j = B.dual k * ((a : F) * B.b j) := by ring
  rw [e1, h1 j, Finset.mul_sum, map_sum]
  have e2 : ∀ l, Algebra.trace ℚ F (B.dual k * ((n j l : F) * B.b l))
      = (n j l : ℚ) * (if l = k then 1 else 0) := fun l => by
    have : B.dual k * ((n j l : F) * B.b l) = (n j l : ℚ) • (B.dual k * B.b l) := by
      rw [Rat.smul_def]; simp; ring
    rw [this, map_smul, B.tr_dual_b]; simp
  simp only [e2]
  have e3 : ∀ c, ((n c k : ℤ) : F) * B.dual c = (n c k : ℚ) • B.dual c := fun c => by
    rw [Rat.smul_def]; simp
  simp only [e3, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  simp [Finsupp.single_apply, Finset.sum_ite_eq]


variable (T' : M →ₗ[𝓞 F'] M →ₗ[𝓞 F'] 𝓞 F')

/-- The value `T'(x, y) ∈ O'` viewed in `F`. -/
def tF (x y : M) : F := algebraMap F' F ((T' x y : 𝓞 F') : F')

lemma tF_add_left (x x' y : M) : tF (F := F) T' (x + x') y = tF (F := F) T' x y + tF (F := F) T' x' y := by
  simp [tF, map_add]

lemma tF_add_right (x y y' : M) : tF (F := F) T' x (y + y') = tF (F := F) T' x y + tF (F := F) T' x y' := by
  simp [tF, map_add]

lemma tF_zsmul_left (n : ℤ) (x y : M) : tF (F := F) T' (n • x) y = (n : F) * tF (F := F) T' x y := by
  simp [tF, map_zsmul, zsmul_eq_mul]

lemma tF_sum_left {κ : Type*} (s : Finset κ) (n : κ → ℤ) (u : κ → M) (y : M) :
    tF (F := F) T' (∑ k ∈ s, n k • u k) y = ∑ k ∈ s, (n k : F) * tF (F := F) T' (u k) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tF]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tF_add_left, ih, tF_zsmul_left]

/-- The descended form `T(x, y) = d² Σ_{j,l} T'(b_j x, b_l y) b*_j b*_l`, with values in `F`. -/
noncomputable def descT (d : F) (x y : M) : F :=
  d ^ 2 * ∑ j, ∑ l, (B.dual j * B.dual l) * tF T' (B.bO j • x) (B.bO l • y)

lemma descT_eq (d : F) (x y : M) : descT B T' d x y =
    d ^ 2 * ∑ l, B.dual l * ∑ j, B.dual j * tF T' (B.bO j • x) (B.bO l • y) := by
  unfold descT
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

lemma descT_symm (hsym : ∀ x y, T' x y = T' y x) (d : F) (x y : M) :
    descT B T' d x y = descT B T' d y x := by
  unfold descT
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm (B.dual l) (B.dual j)]
  simp [tF, hsym (B.bO l • x) (B.bO j • y)]

lemma descT_add_left (d : F) (x x' y : M) :
    descT B T' d (x + x') y = descT B T' d x y + descT B T' d x' y := by
  rw [descT_eq, descT_eq, descT_eq]
  simp only [smul_add, tF_add_left, mul_add, Finset.sum_add_distrib]

lemma descT_smul_left (d : F) (a : 𝓞 F) (x y : M) :
    descT B T' d (a • x) y = (a : F) * descT B T' d x y := by
  obtain ⟨n, hn, -, hdual⟩ := B.mul_matrix a
  have e : ∀ j, B.bO j • a • x = ∑ k, n j k • (B.bO k • x) := fun j => by
    rw [smul_smul, mul_comm, hn j, Finset.sum_smul]
    exact Finset.sum_congr rfl fun k _ => by rw [smul_assoc]
  have key : ∀ l, ∑ j, B.dual j * tF T' (B.bO j • a • x) (B.bO l • y)
      = (a : F) * ∑ k, B.dual k * tF T' (B.bO k • x) (B.bO l • y) := fun l => by
    simp only [e, tF_sum_left, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, hdual k, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [descT_eq, descT_eq]
  simp only [key]
  have h2 : ∀ l, B.dual l * (↑a * ∑ k, B.dual k * tF (F := F) T' (B.bO k • x) (B.bO l • y))
      = (a : F) * (B.dual l * ∑ k, B.dual k * tF (F := F) T' (B.bO k • x) (B.bO l • y)) := fun l => by ring
  simp only [h2, ← Finset.mul_sum]
  ring

lemma descT_add_right (hsym : ∀ x y, T' x y = T' y x) (d : F) (x y y' : M) :
    descT B T' d x (y + y') = descT B T' d x y + descT B T' d x y' := by
  rw [descT_symm B T' hsym, descT_add_left, descT_symm B T' hsym d y x, descT_symm B T' hsym d y' x]

lemma descT_smul_right (hsym : ∀ x y, T' x y = T' y x) (d : F) (a : 𝓞 F) (x y : M) :
    descT B T' d x (a • y) = (a : F) * descT B T' d x y := by
  rw [descT_symm B T' hsym, descT_smul_left, descT_symm B T' hsym d y x]

/-- Integrality: if `d b*_j ∈ O` for all `j`, then `T(x, y) ∈ O`. -/
lemma descT_mem (d : F) (hd : ∀ j, ∃ o : 𝓞 F, (o : F) = d * B.dual j) (x y : M) :
    ∃ o : 𝓞 F, (o : F) = descT B T' d x y := by
  choose od hod using hd
  refine ⟨∑ j, ∑ l, od j * od l * algebraMap (𝓞 F') (𝓞 F) (T' (B.bO j • x) (B.bO l • y)), ?_⟩
  unfold descT
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have e1 := hod j; have e2 := hod l
  have e3 : ((algebraMap (𝓞 F') (𝓞 F) (T' (B.bO j • x) (B.bO l • y)) : 𝓞 F) : F) = tF (F := F) T' (B.bO j • x) (B.bO l • y) := rfl
  refine Eq.trans (congrArg (fun z => (od j : F) * (od l : F) * z) e3) ?_
  erw [e1, e2]
  ring

/-- **Lemma 17 (descent of forms with a Z-basis), algebraic part.** Let `F' ⊂ F` be number fields,
`b_j` a `ℤ`-basis of `O = O_F`, `b*_j` the dual basis for `Tr_{F/ℚ}`, `d` an integer with
`d b*_j ∈ O`, `M` an `O`-module and `T'` a symmetric `O'`-bilinear form on `M` with values in `O'`.
Then `T(x, y) = d² Σ T'(b_j x, b_l y) b*_j b*_l` is symmetric, `O`-bilinear and has values in `O`. -/
theorem lemma17_algebraic (hsym : ∀ x y, T' x y = T' y x) (d : ℤ)
    (hd : ∀ j, ∃ o : 𝓞 F, (o : F) = (d : F) * B.dual j) :
    (∀ x y, descT B T' d x y = descT B T' d y x) ∧
    (∀ x x' y, descT B T' d (x + x') y = descT B T' d x y + descT B T' d x' y) ∧
    (∀ x y y', descT B T' d x (y + y') = descT B T' d x y + descT B T' d x y') ∧
    (∀ (a : 𝓞 F) x y, descT B T' d (a • x) y = (a : F) * descT B T' d x y) ∧
    (∀ (a : 𝓞 F) x y, descT B T' d x (a • y) = (a : F) * descT B T' d x y) ∧
    (∀ x y, ∃ o : 𝓞 F, (o : F) = descT B T' d x y) :=
  ⟨descT_symm B T' hsym _, descT_add_left B T' _, descT_add_right B T' hsym _,
    descT_smul_left B T' _, descT_smul_right B T' hsym _, descT_mem B T' _ hd⟩


end Descent

section Places
open Classical

variable {F : Type*} [Field F] [NumberField F] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (B : ZBasis F ι)

lemma card_emb_eq (B : ZBasis F ι) : Fintype.card (F →ₐ[ℚ] ℂ) = Fintype.card ι := by
  rw [AlgHom.card ℚ F ℂ, Module.finrank_eq_card_basis B.b]

/-- Duality at the places: for all embeddings `σ, τ : F → ℂ`,
`Σ_j σ(b*_j) τ(b_j) = δ_{στ}`. -/
theorem dual_at_places (σ τ : F →ₐ[ℚ] ℂ) :
    ∑ j, σ (B.dual j) * τ (B.b j) = if σ = τ then 1 else 0 := by
  classical
  let P : Matrix (F →ₐ[ℚ] ℂ) ι ℂ := Matrix.of fun σ j => σ (B.b j)
  let Q : Matrix ι (F →ₐ[ℚ] ℂ) ℂ := Matrix.of fun j σ => σ (B.dual j)
  have h1 : Q * P = 1 := by
    ext j l
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, P, Q]
    have h := trace_eq_sum_embeddings (K := ℚ) (L := F) ℂ (x := B.dual j * B.b l)
    rw [B.tr_dual_b] at h
    simp only [map_mul] at h
    by_cases hjl : j = l
    · subst hjl; simpa using h.symm
    · have : l ≠ j := Ne.symm hjl
      simpa [this, hjl] using h.symm
  have h2 : P * Q = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (card_emb_eq B).symm)).mp h1
  have := congrFun (congrFun h2 τ) σ
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, P, Q] at this
  by_cases h : σ = τ
  · subst h; simpa [mul_comm] using this
  · simpa [h, Ne.symm h, mul_comm] using this


/-- The embeddings of `F` above a fixed embedding `σ'` of the subfield `F'`. -/
def placesAbove (F' F : Type*) [Field F'] [Field F] [Algebra F' F] [Algebra ℚ F'] [Algebra ℚ F]
    (σ' : F' →ₐ[ℚ] ℂ) : Set (F →ₐ[ℚ] ℂ) :=
  {σ | ∀ x : F', σ (algebraMap F' F x) = σ' x}

section Local

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- `(Res M)_{v'} = ⊕_{w ∈ S} M_w`, as functions on the set `S` of places. -/
abbrev ResMod (S : Finset Ω) (V : Type*) := {w // w ∈ S} → V

/-- Multiplication by `b_j` on `(Res M)_{v'}`: the component at `w` is multiplied by `σ_w(b_j)`. -/
def actB (S : Finset Ω) (Bm : Ω → ι → ℂ) (j : ι) (x : ResMod S V) : ResMod S V :=
  fun w => Bm w.1 j • x w

/-- The vector with the single component `a` at `v`. -/
def extAt (S : Finset Ω) (v : {w // w ∈ S}) (a : V) : ResMod S V := Pi.single v a

/-- The place form `σ_v T(x, y) = d² Σ_{j,l} σ_v(b*_j) σ_v(b*_l) T'_{v'}(b_j x, b_l y)`. -/
def descPlace (S : Finset Ω) (Bm Bs : Ω → ι → ℂ) (d : ℂ)
    (T' : ResMod S V →ₗ[ℂ] ResMod S V →ₗ[ℂ] ℂ) (v : Ω) (x y : ResMod S V) : ℂ :=
  d ^ 2 * ∑ j, ∑ l, Bs v j * Bs v l * T' (actB S Bm j x) (actB S Bm l y)

lemma sum_actB (S : Finset Ω) (Bm Bs : Ω → ι → ℂ)
    (hd : ∀ v w, ∑ j, Bs v j * Bm w j = if v = w then 1 else 0) (v : {w // w ∈ S})
    (x : ResMod S V) : ∑ j, Bs v.1 j • actB S Bm j x = extAt S v (x v) := by
  funext w
  simp only [Finset.sum_apply, Pi.smul_apply, actB, smul_smul, extAt]
  rw [← Finset.sum_smul, hd v.1 w.1]
  by_cases h : v = w
  · subst h; simp
  · have : v.1 ≠ w.1 := fun e => h (Subtype.ext e)
    simp [this, Pi.single_apply, Ne.symm h]

/-- Lemma 17 at a place: `σ_v T(x, y) = d² T'_{v'}(x_v, y_v)`, given duality at the places. -/
theorem descPlace_eq (S : Finset Ω) (Bm Bs : Ω → ι → ℂ)
    (hd : ∀ v w, ∑ j, Bs v j * Bm w j = if v = w then 1 else 0) (d : ℂ)
    (T' : ResMod S V →ₗ[ℂ] ResMod S V →ₗ[ℂ] ℂ) (v : {w // w ∈ S}) (x y : ResMod S V) :
    descPlace S Bm Bs d T' v.1 x y = d ^ 2 * T' (extAt S v (x v)) (extAt S v (y v)) := by
  unfold descPlace
  congr 1
  rw [← sum_actB S Bm Bs hd v x, ← sum_actB S Bm Bs hd v y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- Sandwich bounds at a place: if `c1 h' ≤ Re T' ≤ c2 h'` on vectors supported at `v` and
`h'(a at v) = h_v(a)/r'`, then `(d² c1/r') h_v ≤ Re σ_v T ≤ (d² c2/r') h_v` for real `d`. -/
theorem descPlace_bounds (S : Finset Ω) (Bm Bs : Ω → ι → ℂ)
    (hd : ∀ v w, ∑ j, Bs v j * Bm w j = if v = w then 1 else 0) (d c1 c2 r' : ℝ)
    (T' : ResMod S V →ₗ[ℂ] ResMod S V →ₗ[ℂ] ℂ) (h' : ResMod S V → ℝ) (hv : V → ℝ)
    (hr : 0 < r') (v : {w // w ∈ S})
    (hh : ∀ a : V, h' (extAt S v a) = hv a / r')
    (hlo : ∀ a : V, c1 * h' (extAt S v a) ≤ (T' (extAt S v a) (extAt S v a)).re)
    (hhi : ∀ a : V, (T' (extAt S v a) (extAt S v a)).re ≤ c2 * h' (extAt S v a))
    (x : ResMod S V) :
    d ^ 2 * c1 / r' * hv (x v) ≤ (descPlace S Bm Bs (d : ℂ) T' v.1 x x).re ∧
      (descPlace S Bm Bs (d : ℂ) T' v.1 x x).re ≤ d ^ 2 * c2 / r' * hv (x v) := by
  rw [descPlace_eq S Bm Bs hd]
  have e : ((d : ℂ) ^ 2 * T' (extAt S v (x v)) (extAt S v (x v))).re
      = d ^ 2 * (T' (extAt S v (x v)) (extAt S v (x v))).re := by
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rw [e]
  have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
  have h1 := hlo (x v); have h2 := hhi (x v); rw [hh] at h1 h2
  constructor
  · calc d ^ 2 * c1 / r' * hv (x v) = d ^ 2 * (c1 * (hv (x v) / r')) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hd2
  · calc _ ≤ d ^ 2 * (c2 * (hv (x v) / r')) := mul_le_mul_of_nonneg_left h2 hd2
      _ = _ := by ring

end Local

/-- Duality at the places of `F`, in the form needed for `descPlace_eq`:
`Σ_j σ_v(b*_j) σ_w(b_j) = δ_{vw}` for all embeddings. -/
theorem dual_at_embeddings :
    ∀ v w : F →ₐ[ℚ] ℂ, ∑ j, v (B.dual j) * w (B.b j) = if v = w then 1 else 0 :=
  dual_at_places B

end Places

end U12L17
