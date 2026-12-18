import U12Q3_Main
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
/-! Concrete instance: `n = 4`, `T` the rotation by 90 degrees in the planes `(x_0, x_1)` and
`(x_2, x_3)`, `c = 4`, `M = Z^4`, `b_1 = e_0`. Then `S = span (e_0, e_1)` and `M ∩ S = Z^2 x 0`. -/

namespace U12Q3

/-- The standard basis vector `e_i`. -/
noncomputable abbrev ev (i : Fin 4) : E 4 := EuclideanSpace.single i (1 : ℝ)

/-- The rotation by 90 degrees in the planes `(0,1)` and `(2,3)`. -/
noncomputable def Trot : E 4 →ₗᵢ[ℝ] E 4 where
  toFun x := !₂[-(x 1), x 0, -(x 3), x 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_four]
    congr 1
    simp [Real.norm_eq_abs, sq_abs]
    ring

lemma Trot_apply (x : E 4) : Trot x = !₂[-(x 1), x 0, -(x 3), x 2] := rfl

lemma Trot_four (x : E 4) : Trot^[4] x = x := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  ext i; fin_cases i <;> simp [Trot_apply]

/-- The lattice `Z^4`. -/
noncomputable def Zsub : Submodule ℤ (E 4) :=
  Submodule.span ℤ (Set.range (fun i : Fin 4 => ev i))

lemma ev_eq : (fun i : Fin 4 => ev i) = (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis := by
  funext i; simp [ev]

lemma mem_Zsub (x : E 4) : x ∈ Zsub ↔ ∀ i, ∃ z : ℤ, (z : ℝ) = x i := by
  unfold Zsub
  rw [ev_eq, Module.Basis.mem_span_iff_repr_mem]
  simp [Set.mem_range]

instance : DiscreteTopology Zsub := by
  unfold Zsub
  rw [ev_eq]
  infer_instance

lemma T_ev0 : Trot (ev 0) = ev 1 := by ext i; fin_cases i <;> simp [Trot_apply, ev]
lemma T_ev1 : Trot (ev 1) = -ev 0 := by ext i; fin_cases i <;> simp [Trot_apply, ev]
lemma T_ev2 : Trot (ev 2) = ev 3 := by ext i; fin_cases i <;> simp [Trot_apply, ev]
lemma T_ev3 : Trot (ev 3) = -ev 2 := by ext i; fin_cases i <;> simp [Trot_apply, ev]

lemma Zsub_modLat : IsModLat Trot Zsub := by
  refine ⟨(inferInstance : DiscreteTopology Zsub), le_antisymm ?_ ?_⟩
  · rw [Zsub, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    show Trot (ev i) ∈ Zsub
    have h : ∀ j, ev j ∈ Zsub := fun j => Submodule.subset_span ⟨j, rfl⟩
    fin_cases i
    · simpa [T_ev0] using h 1
    · simpa [T_ev1] using Submodule.neg_mem _ (h 0)
    · simpa [T_ev2] using h 3
    · simpa [T_ev3] using Submodule.neg_mem _ (h 2)
  · intro x hx
    have h : ∀ j, ev j ∈ Submodule.map (Tz Trot) Zsub := by
      intro j
      have hz : ∀ j, ev j ∈ Zsub := fun j => Submodule.subset_span ⟨j, rfl⟩
      fin_cases j
      · exact ⟨-ev 1, Submodule.neg_mem _ (hz 1), by simp [Tz, T_ev1]⟩
      · exact ⟨ev 0, hz 0, by simp [Tz, T_ev0]⟩
      · exact ⟨-ev 3, Submodule.neg_mem _ (hz 3), by simp [Tz, T_ev3]⟩
      · exact ⟨ev 2, hz 2, by simp [Tz, T_ev2]⟩
    have : Zsub ≤ Submodule.map (Tz Trot) Zsub := by
      rw [Zsub, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact h j
    exact this hx

/-- The single starting vector `b_1 = e_0`. -/
noncomputable def b1 : Fin 1 → E 4 := fun _ => ev 0

lemma b1_mem : ∀ i, b1 i ∈ Zsub := fun _ => Submodule.subset_span ⟨0, rfl⟩

/-- The subspace `x_2 = x_3 = 0`. -/
def kerSub : Submodule ℝ (E 4) where
  carrier := {x | x 2 = 0 ∧ x 3 = 0}
  add_mem' := by rintro x y ⟨h2, h3⟩ ⟨h2', h3'⟩; simp [h2, h3, h2', h3']
  zero_mem' := by simp
  smul_mem' := by rintro a x ⟨h2, h3⟩; simp [h2, h3]

lemma S_mem (x : E 4) : x ∈ S Trot 4 b1 ↔ x 2 = 0 ∧ x 3 = 0 := by
  have e0 : ev 0 ∈ S Trot 4 b1 := Submodule.subset_span ⟨(0, 0), by simp [vec, b1]⟩
  have e1 : ev 1 ∈ S Trot 4 b1 := Submodule.subset_span ⟨(0, 1), by simp [vec, b1, T_ev0]⟩
  constructor
  · intro hx
    have : S Trot 4 b1 ≤ kerSub := by
      rw [S, Submodule.span_le]
      rintro _ ⟨⟨i, j⟩, rfl⟩
      have hj : (j : Fin 4) = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
      show _ ∧ _
      simp only [vec, b1]
      rcases hj with h | h | h | h <;> simp [h, Trot_apply, ev]
    exact this hx
  · rintro ⟨h2, h3⟩
    have : x = x 0 • ev 0 + x 1 • ev 1 := by
      ext i; fin_cases i <;> simp [ev, h2, h3]
    rw [this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ e0) (Submodule.smul_mem _ _ e1)

lemma inner_ev (i j : Fin 4) : inner ℝ (ev i) (ev j) = if i = j then (1 : ℝ) else 0 := by
  simp [ev, EuclideanSpace.inner_single_left, PiLp.single_apply, eq_comm]

/-- Bases whose vectors are distinct standard basis vectors have determinant `1` and
`‖B~‖ ≥ 1`. -/
lemma orth_basis {X : Submodule ℤ (E 4)} {k : ℕ} (hk : 0 < k) (B : Module.Basis (Fin k) ℤ X)
    (f : Fin k → Fin 4) (hf : Function.Injective f) (hB : ∀ i, (B i : E 4) = ev (f i)) :
    latDet B = 1 ∧ 1 ≤ maxGS B := by
  constructor
  · have : Matrix.of (fun i j => inner ℝ (B i : E 4) (B j : E 4)) = 1 := by
      ext i j
      simp [hB, inner_ev, hf.eq_iff, Matrix.one_apply]
    simp [latDet, gramDet, this]
  · have h0 : ∀ i : Fin k, 1 ≤ gsB (fun i => (B i : E 4)) i := by
      intro i
      unfold gsB
      rw [Metric.le_infDist ⟨0, Submodule.zero_mem _⟩]
      intro w hw
      let K : Submodule ℝ (E 4) :=
        { carrier := {x | x (f i) = 0}
          add_mem' := by intro x y hx hy; simp_all
          zero_mem' := by simp
          smul_mem' := by intro a x hx; simp_all }
      have hsub : Submodule.span ℝ {w | ∃ i' : Fin k, i' < i ∧ w = (B i' : E 4)} ≤ K := by
        rw [Submodule.span_le]
        rintro _ ⟨i', hi', rfl⟩
        show (B i' : E 4) (f i) = 0
        rw [hB]
        have : f i' ≠ f i := fun h => (ne_of_lt hi') (hf h)
        simp [ev, PiLp.single_apply, this]
      have hw' : w (f i) = 0 := hsub hw
      rw [dist_eq_norm]
      calc (1 : ℝ) = ‖((B i : E 4) - w) (f i)‖ := by simp [hB, ev, hw']
        _ ≤ _ := PiLp.norm_apply_le _ _
    exact (h0 ⟨0, hk⟩).trans (le_ciSup (f := fun i : Fin k => gsB (fun i => (B i : E 4)) i)
      (Set.finite_range _).bddAbove ⟨0, hk⟩)

lemma hli4 : LinearIndependent ℤ (fun i : Fin 4 => ev i) := by
  rw [ev_eq]
  exact (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.linearIndependent.restrict_scalars' ℤ

/-- The two vectors `e_0, e_1`. -/
noncomputable def f2 : Fin 2 → E 4 := fun i => ev (Fin.castLE (by omega) i)

lemma hli2 : LinearIndependent ℤ f2 :=
  hli4.comp _ (Fin.castLE_injective _)

/-- `M ∩ S = Z^2 x 0`. -/
theorem inter_explicit : Submodule.span ℤ (Set.range f2) = Zsub ⊓ Sz Trot 4 b1 := by
  have e0 : ev 0 ∈ Submodule.span ℤ (Set.range f2) := Submodule.subset_span ⟨0, rfl⟩
  have e1 : ev 1 ∈ Submodule.span ℤ (Set.range f2) := Submodule.subset_span ⟨1, rfl⟩
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨Submodule.subset_span ⟨_, rfl⟩, ?_⟩
    show f2 i ∈ S Trot 4 b1
    rw [S_mem]
    fin_cases i <;> simp [f2, ev]
  · rintro x ⟨hx, hx'⟩
    have hS : x 2 = 0 ∧ x 3 = 0 := (S_mem x).1 hx'
    obtain ⟨z, hz⟩ := (mem_Zsub x).1 hx 0
    obtain ⟨z', hz'⟩ := (mem_Zsub x).1 hx 1
    have : x = z • ev 0 + z' • ev 1 := by
      ext i; fin_cases i <;> simp [ev, hS.1, hS.2, ← hz, ← hz']
    rw [this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ e0) (Submodule.smul_mem _ _ e1)

/-- A basis of `Z^4`. -/
noncomputable def B4 : Module.Basis (Fin 4) ℤ Zsub := Module.Basis.span hli4

/-- A basis of `M ∩ S`. -/
noncomputable def B2 : Module.Basis (Fin 2) ℤ (Zsub ⊓ Sz Trot 4 b1 : Submodule ℤ (E 4)) :=
  (Module.Basis.span hli2).map (LinearEquiv.ofEq _ _ inter_explicit)

lemma B4_apply (i : Fin 4) : (B4 i : E 4) = ev i := congrArg Subtype.val (Module.Basis.span_apply hli4 i)

lemma B2_apply (i : Fin 2) : (B2 i : E 4) = ev (Fin.castLE (by omega) i) := by simp [B2, f2]

/-- Lemma 2.2 holds for the bases `B4` of `M` and `B2` of `M ∩ S`. -/
theorem lemma22_at : Lemma22DetAt B4 B2 := by
  obtain ⟨h4, m4⟩ := orth_basis (by omega : 0 < 4) B4 id Function.injective_id B4_apply
  obtain ⟨h2, _⟩ := orth_basis (by omega : 0 < 2) B2 (Fin.castLE (by omega))
    (Fin.castLE_injective _) B2_apply
  unfold Lemma22DetAt
  rw [h4, h2]
  simpa using one_le_pow₀ (n := 4 - 2) m4

/-- All hypotheses hold together: `T` is an isometry with `T^4 = 1`, `Z^4` is a module lattice,
`e_0 ∈ Z^4`, and the determinant bound holds for the bases `B4`, `B2`; the conclusions of
step 1 hold, with `M ∩ S = Z^2 x 0`. -/
theorem nonvac_step_one :
    (∀ x, Trot^[4] x = x) ∧ IsModLat Trot Zsub ∧ (∀ i, b1 i ∈ Zsub) ∧ Lemma22DetAt B4 B2 ∧
    Submodule.span ℤ (Set.range f2) = Zsub ⊓ Sz Trot 4 b1 ∧
    ((S Trot 4 b1).map Trot.toLinearMap = S Trot 4 b1 ∧
    IsModLat Trot (Zsub ⊓ Sz Trot 4 b1) ∧
    PrimitiveIn Zsub (Zsub ⊓ Sz Trot 4 b1) ∧
    (∀ p : Fin 1 × Fin 4, vec Trot 4 b1 p ∈ Zsub ⊓ Sz Trot 4 b1) ∧
    Submodule.span ℝ (vec Trot 4 b1 '' kept Trot 4 b1) = S Trot 4 b1 ∧
    (∀ p : Fin 1 × Fin 4, ‖vec Trot 4 b1 p‖ = ‖b1 p.1‖ ∧ gsSeq Trot 4 b1 p ≤ gsB b1 p.1 ∧
      gsB b1 p.1 ≤ ‖b1 p.1‖)) := by
  have h := step_one_core Trot (by omega : 0 < 4) Trot_four Zsub Zsub_modLat b1 b1_mem
  obtain ⟨a1, a2, _, a4, a5, a6, a7⟩ := h
  exact ⟨Trot_four, Zsub_modLat, b1_mem, lemma22_at, inter_explicit, a1, a2, a4, a5, a6, a7⟩

/-- Failing case: the span of `b_1` alone is not `T`-invariant. -/
theorem not_invariant : ¬ (Submodule.span ℝ {ev 0}).map Trot.toLinearMap ≤ Submodule.span ℝ {ev 0} := by
  intro h
  have : Trot (ev 0) ∈ Submodule.span ℝ {ev 0} := h ⟨ev 0, Submodule.subset_span rfl, rfl⟩
  rw [T_ev0, Submodule.mem_span_singleton] at this
  obtain ⟨a, ha⟩ := this
  have := congrArg (fun x : E 4 => x 1) ha
  simp [ev] at this

/-- Failing case: without `T M = M`, the lattice `M ∩ S` need not be a module lattice. -/
theorem not_modLat_without_hyp :
    ¬ IsModLat Trot (Submodule.span ℤ {ev 0} ⊓ Sz Trot 4 b1) := by
  rintro ⟨_, h⟩
  have hm : ev 0 ∈ (Submodule.span ℤ {ev 0} ⊓ Sz Trot 4 b1 : Submodule ℤ (E 4)) :=
    ⟨Submodule.subset_span rfl, Submodule.subset_span ⟨(0, 0), by simp [vec, b1]⟩⟩
  have : (Tz Trot) (ev 0) ∈ Submodule.map (Tz Trot)
      (Submodule.span ℤ {ev 0} ⊓ Sz Trot 4 b1 : Submodule ℤ (E 4)) := ⟨_, hm, rfl⟩
  rw [h] at this
  have h1 : (Tz Trot) (ev 0) ∈ Submodule.span ℤ {ev 0} := this.1
  rw [Submodule.mem_span_singleton] at h1
  obtain ⟨a, ha⟩ := h1
  have := congrArg (fun x : E 4 => x 1) ha
  simp [Tz, T_ev0, ev] at this

end U12Q3
