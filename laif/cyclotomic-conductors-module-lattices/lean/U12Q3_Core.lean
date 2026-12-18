import Mathlib
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
/-! Module lattices and the span of the dilated vectors (step 1 of the module version of the
reduction): invariance, primitivity, and Gram-Schmidt norms along the sequence
`b_1, T b_1, ..., T^{c-1} b_1, b_2, ...`.

`T` is a linear isometry of `E = R^n` with `T^c = 1`. A lattice is a discrete `Z`-submodule. -/

namespace U12Q3

/-- The Euclidean space `R^n`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- `T` as an additive, `Z`-linear self map of `E n`. -/
noncomputable def Tz (T : E n →ₗᵢ[ℝ] E n) : E n →ₗ[ℤ] E n := (T.toLinearMap).restrictScalars ℤ

/-- A lattice: a discrete `Z`-submodule of `R^n`. -/
def IsLat (M : Submodule ℤ (E n)) : Prop := DiscreteTopology M

/-- A module lattice for the isometry `T`: a lattice with `T M = M`. -/
def IsModLat (T : E n →ₗᵢ[ℝ] E n) (M : Submodule ℤ (E n)) : Prop :=
  IsLat M ∧ M.map (Tz T) = M

/-- The `Z`-submodule `M` is primitive: it is the intersection of itself with its real span,
inside the ambient lattice `L`. -/
def PrimitiveIn (L M : Submodule ℤ (E n)) : Prop :=
  M ≤ L ∧ L ⊓ (Submodule.span ℝ (M : Set (E n))).restrictScalars ℤ = M

/-- The vector `T^j b_i`. -/
def vec (T : E n →ₗᵢ[ℝ] E n) {r : ℕ} (c : ℕ) (b : Fin r → E n) (p : Fin r × Fin c) : E n :=
  T^[p.2.val] (b p.1)

/-- The span `S` of all `T^j b_i`, `i < r`, `j < c`. -/
def S (T : E n →ₗᵢ[ℝ] E n) {r : ℕ} (c : ℕ) (b : Fin r → E n) : Submodule ℝ (E n) :=
  Submodule.span ℝ (Set.range (vec T c b))

/-- Span of the predecessors of `T^j b_i` in the sequence `b_1, T b_1, ..., T^{c-1} b_1, b_2, ...`. -/
def predSpan (T : E n →ₗᵢ[ℝ] E n) {r : ℕ} (c : ℕ) (b : Fin r → E n) (p : Fin r × Fin c) :
    Submodule ℝ (E n) :=
  Submodule.span ℝ {w | ∃ q : Fin r × Fin c, toLex q < toLex p ∧ w = vec T c b q}

/-- Gram-Schmidt norm of the `p`-th vector of the sequence: its distance to the span of its
predecessors. -/
noncomputable def gsSeq (T : E n →ₗᵢ[ℝ] E n) {r : ℕ} (c : ℕ) (b : Fin r → E n)
    (p : Fin r × Fin c) : ℝ :=
  Metric.infDist (vec T c b p) (predSpan T c b p)

/-- Gram-Schmidt norm `‖b~_i‖` of `b_i` in `b_1, ..., b_r`. -/
noncomputable def gsB {r : ℕ} (b : Fin r → E n) (i : Fin r) : ℝ :=
  Metric.infDist (b i) (Submodule.span ℝ {w | ∃ i' : Fin r, i' < i ∧ w = b i'})

/-- The vectors of the sequence that are not in the span of their predecessors. -/
def kept (T : E n →ₗᵢ[ℝ] E n) {r : ℕ} (c : ℕ) (b : Fin r → E n) : Set (Fin r × Fin c) :=
  {p | vec T c b p ∉ predSpan T c b p}

section
variable (T : E n →ₗᵢ[ℝ] E n) {c : ℕ} (hc : 0 < c) (hTc : ∀ x, T^[c] x = x)
include hc hTc

lemma iter_mod (k : ℕ) (x : E n) : T^[k] x = T^[k % c] x := by
  conv_lhs => rw [← Nat.mod_add_div k c, Function.iterate_add_apply,
    Function.iterate_mul]
  have : (T^[c])^[k / c] = id := by
    have h : T^[c] = id := funext hTc
    rw [h]; exact Function.iterate_id _
  rw [this]; rfl

omit hc hTc in
lemma norm_iter (k : ℕ) (x : E n) : ‖T^[k] x‖ = ‖x‖ := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, T.norm_map]

lemma iter_vec_mem {r : ℕ} (b : Fin r → E n) (i : Fin r) (k : ℕ) :
    T^[k] (b i) ∈ S T c b := by
  rw [iter_mod T hc hTc]
  exact Submodule.subset_span ⟨(i, ⟨k % c, Nat.mod_lt _ hc⟩), rfl⟩

lemma map_S_le {r : ℕ} (b : Fin r → E n) :
    (S T c b).map T.toLinearMap ≤ S T c b := by
  rw [S, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
  have := iter_vec_mem T hc hTc b p.1 (p.2.val + 1)
  simpa [S, vec, Function.iterate_succ_apply'] using this

lemma iter_S_le {r : ℕ} (b : Fin r → E n) (k : ℕ) (x : E n) (hx : x ∈ S T c b) :
    T^[k] x ∈ S T c b := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (map_S_le T hc hTc b ⟨x, hx, rfl⟩)

/-- (i) `S` is `T`-invariant, and `T` maps `S` onto itself. -/
theorem S_invariant {r : ℕ} (b : Fin r → E n) :
    (S T c b).map T.toLinearMap = S T c b := by
  refine le_antisymm (map_S_le T hc hTc b) ?_
  intro y hy
  refine ⟨T^[c - 1] y, iter_S_le T hc hTc b _ y hy, ?_⟩
  have : T (T^[c - 1] y) = y := by
    have h := Function.iterate_succ_apply' T (c - 1) y
    rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hc, hTc] at h
    exact h.symm
  exact this

omit hc hTc in
lemma isLat_mono {M N : Submodule ℤ (E n)} (h : N ≤ M) (hM : IsLat M) : IsLat N := by
  unfold IsLat at *
  exact DiscreteTopology.of_continuous_injective
    (f := Submodule.inclusion h) (Continuous.subtype_mk continuous_subtype_val _) (Submodule.inclusion_injective h)

omit hc hTc in
/-- A lattice has `Z`-rank equal to the real dimension of its span. -/
theorem lat_rank {M : Submodule ℤ (E n)} (hM : IsLat M) :
    Module.finrank ℤ M = Module.finrank ℝ (Submodule.span ℝ (M : Set (E n))) := by
  have h := Real.finrank_eq_int_finrank_of_discrete (E := E n) (s := (M : Set (E n)))
    (by rw [Submodule.span_eq]; exact hM)
  unfold Set.finrank at h
  rw [Submodule.span_eq] at h
  exact h.symm

/-- `S` as a `Z`-submodule. -/
abbrev Sz (c : ℕ) {r : ℕ} (b : Fin r → E n) : Submodule ℤ (E n) := (S T c b).restrictScalars ℤ

lemma Tz_iter_le {r : ℕ} (b : Fin r → E n) (M : Submodule ℤ (E n)) (hM : M.map (Tz T) = M)
    (k : ℕ) (x : E n) (hx : x ∈ M ⊓ Sz T c b) : T^[k] x ∈ M ⊓ Sz T c b := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    refine ⟨?_, ?_⟩
    · have : (Tz T) x ∈ M.map (Tz T) := ⟨x, hx.1, rfl⟩
      rw [hM] at this; exact this
    · exact map_S_le T hc hTc b ⟨x, hx.2, rfl⟩

/-- (i) `M ∩ S` is a module lattice: a lattice with `T (M ∩ S) = M ∩ S`. -/
theorem inter_modLat {r : ℕ} (b : Fin r → E n) (M : Submodule ℤ (E n)) (hM : IsModLat T M) :
    IsModLat T (M ⊓ Sz T c b) := by
  obtain ⟨hd, hM⟩ := hM
  refine ⟨?_, le_antisymm ?_ ?_⟩
  · exact isLat_mono (inf_le_left : M ⊓ Sz T c b ≤ M) hd
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · have : (Tz T) x ∈ M.map (Tz T) := ⟨x, hx.1, rfl⟩
      rw [hM] at this; exact this
    · exact map_S_le T hc hTc b ⟨x, hx.2, rfl⟩
  · intro y hy
    refine ⟨T^[c - 1] y, Tz_iter_le T hc hTc b M hM _ y hy, ?_⟩
    have h := Function.iterate_succ_apply' T (c - 1) y
    rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hc, hTc] at h
    exact h.symm

/-- (i) `M ∩ S` is primitive in `M`. -/
theorem inter_primitive {r : ℕ} (b : Fin r → E n) (M : Submodule ℤ (E n)) :
    PrimitiveIn M (M ⊓ Sz T c b) := by
  refine ⟨inf_le_left, le_antisymm ?_ ?_⟩
  · intro x hx
    refine ⟨hx.1, ?_⟩
    have : Submodule.span ℝ ((M ⊓ Sz T c b : Submodule ℤ (E n)) : Set (E n)) ≤ S T c b := by
      rw [Submodule.span_le]; exact fun y hy => hy.2
    exact this hx.2
  · intro x hx
    exact ⟨hx.1, Submodule.subset_span hx⟩

/-- (ii) `M ∩ S` contains every `T^j b_i` when `b_i ∈ M` and `T M = M`. -/
theorem vec_mem_inter {r : ℕ} (b : Fin r → E n) (M : Submodule ℤ (E n)) (hM : IsModLat T M)
    (hb : ∀ i, b i ∈ M) (p : Fin r × Fin c) : vec T c b p ∈ M ⊓ Sz T c b := by
  refine ⟨?_, Submodule.subset_span ⟨p, rfl⟩⟩
  have hmem : ∀ k, T^[k] (b p.1) ∈ M := by
    intro k
    induction k with
    | zero => exact hb _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have : (Tz T) (T^[k] (b p.1)) ∈ M.map (Tz T) := ⟨_, ih, rfl⟩
      rw [hM.2] at this; exact this
  exact hmem _

end

end U12Q3
