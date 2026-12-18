import U11H3_Lat

/-!
# Slot geometry of the sample space

`V = ℝ^n` carries the lattice, `ℝ^N` carries the noise, and `E = V ⊕ ℝ^N`. The map
`p ↦ ip p` stands for `p ↦ ⟨p, ū⟩`, and `T` is its adjoint. In each noise coordinate the
operator `ip ∘ T` multiplies by the squared slot norm `m_j` of `ū`. The embedding is
`J p = (p, -ip p)`, so `J^T (y, t) = y - T t`, and the orthogonal complement of the range of
`J` is `{(T t, t)}`. For a noise vector `y ∈ ℝ^N`, the point `(0, y) + J p` has squared norm
`∑_j y_j² / (1 + m_j) + ‖J (p - T t)‖²` with `t_j = y_j / (1 + m_j)`.
-/

open scoped RealInnerProductSpace
open Real

namespace U11H3

/-- The space `V = ℝ^n`. -/
abbrev Vn (n : ℕ) := EuI (Fin n)
/-- The noise space `ℝ^N`. -/
abbrev Rn (N : ℕ) := EuI (Fin N)
/-- The space `E = V ⊕ ℝ^N`. -/
abbrev Esp (n N : ℕ) := EuI (Fin n ⊕ Fin N)

/-- The offset data: `ip p = ⟨p, ū⟩`, its adjoint `T`, and the squared slot norms `m_j` of `ū`
(`ip ∘ T` multiplies the `j`-th noise coordinate by `m_j ≥ 0`). -/
structure SlotData (n N : ℕ) where
  ip : Vn n →ₗ[ℝ] Rn N
  T : Rn N →ₗ[ℝ] Vn n
  m : Fin N → ℝ
  hadj : ∀ (p : Vn n) (t : Rn N), inner ℝ (ip p) t = inner ℝ p (T t)
  hslot : ∀ (t : Rn N) (i : Fin N), ip (T t) i = m i * t i
  hm : ∀ i, 0 ≤ m i

variable {n N : ℕ}

/-- The embedding `J p = (p, -ip p)` of `V` into `E`. -/
noncomputable def SlotData.J (D : SlotData n N) : Vn n →ₗ[ℝ] Esp n N where
  toFun p := WithLp.toLp 2 (Sum.elim (fun i => p i) (fun j => - D.ip p j))
  map_add' p q := by ext (i | j) <;> simp [add_comm]
  map_smul' c p := by ext (i | j) <;> simp

/-- The vector `(0, y)` of `E`. -/
noncomputable def yvec (n : ℕ) {N : ℕ} (y : Rn N) : Esp n N :=
  WithLp.toLp 2 (Sum.elim (fun _ => 0) (fun j => y j))

theorem norm_sq_Esp (v : Esp n N) :
    ‖v‖ ^ 2 = ∑ i, (v (Sum.inl i)) ^ 2 + ∑ j, (v (Sum.inr j)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  simp [sq_abs]

theorem norm_sq_Rn (v : Rn N) : ‖v‖ ^ 2 = ∑ j, (v j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [sq_abs]

theorem norm_sq_J (D : SlotData n N) (p : Vn n) :
    ‖D.J p‖ ^ 2 = ‖p‖ ^ 2 + ‖D.ip p‖ ^ 2 := by
  rw [norm_sq_Esp, norm_sq_Rn, norm_sq_Rn]
  simp [SlotData.J]

theorem norm_sq_J_add_yvec (D : SlotData n N) (p : Vn n) (y : Rn N) :
    ‖D.J p + yvec n y‖ ^ 2 = ‖p‖ ^ 2 + ‖y - D.ip p‖ ^ 2 := by
  rw [norm_sq_Esp, norm_sq_Rn, norm_sq_Rn]
  simp [SlotData.J, yvec, sub_eq_add_neg, add_comm]

/-- The coordinates `t_j = y_j / (1 + m_j)` of the component of `(0, y)` along the orthogonal
complement of the range of `J`. -/
noncomputable def SlotData.tvec (D : SlotData n N) (y : Rn N) : Rn N :=
  WithLp.toLp 2 (fun j => y j / (1 + D.m j))

/-- Pythagoras: the squared norm of `(0, y) + J p` splits into the slot part
`∑_j y_j² / (1 + m_j)` and the part `‖J (p - T t)‖²` in the range of `J`. -/
theorem norm_sq_factor (D : SlotData n N) (p : Vn n) (y : Rn N) :
    ‖D.J p + yvec n y‖ ^ 2 =
      ∑ j, y j ^ 2 / (1 + D.m j) + ‖D.J (p - D.T (D.tvec y))‖ ^ 2 := by
  set t := D.tvec y with ht
  set q := p - D.T t with hq
  have hpq : p = q + D.T t := by simp [hq]
  have hy : ∀ j, y j = (1 + D.m j) * t j := by
    intro j
    have : (1 + D.m j) ≠ 0 := by have := D.hm j; positivity
    simp [ht, SlotData.tvec]; field_simp
  have hyip : y - D.ip p = t - D.ip q := by
    ext j
    have h1 : D.ip p = D.ip q + D.ip (D.T t) := by rw [← map_add, ← hpq]
    rw [h1]
    simp [D.hslot, hy j]; ring
  rw [norm_sq_J_add_yvec, hyip, norm_sq_J]
  have e1 : ‖p‖ ^ 2 = ‖q‖ ^ 2 + 2 * inner ℝ q (D.T t) + ‖D.T t‖ ^ 2 := by
    rw [hpq]; simp [norm_add_sq_real]
  have e2 : ‖t - D.ip q‖ ^ 2 = ‖t‖ ^ 2 - 2 * inner ℝ t (D.ip q) + ‖D.ip q‖ ^ 2 := by
    rw [norm_sub_sq_real]
  have e3 : inner ℝ t (D.ip q) = inner ℝ q (D.T t) := by
    rw [real_inner_comm, D.hadj]
  have e4 : ‖D.T t‖ ^ 2 = ∑ j, D.m j * t j ^ 2 := by
    have := D.hadj (D.T t) t
    rw [real_inner_self_eq_norm_sq] at this
    rw [← this, EuclideanSpace.inner_eq_star_dotProduct]
    simp [D.hslot, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e5 : ∑ j, y j ^ 2 / (1 + D.m j) = ‖t‖ ^ 2 + ∑ j, D.m j * t j ^ 2 := by
    rw [norm_sq_Rn, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (1 + D.m j) ≠ 0 := by have := D.hm j; positivity
    rw [hy j]; field_simp
  rw [e1, e2, e3, e4, e5]
  ring

end U11H3
