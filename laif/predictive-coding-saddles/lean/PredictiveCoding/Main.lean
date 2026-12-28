import Mathlib

/-!
# The predictive coding energy of deep linear networks

Weights `W l`, activities `Z l` with `Z 0` the inputs and `Z L` the targets, errors
`err W Z l = Z (l + 1) - W l * Z l`, energy `½ ∑ l < L, |err W Z l|²`. The equilibrated energy is the
minimum over the hidden activities.

* `hidden_err_eq_zero`: at a critical point all hidden errors vanish, for every depth, all widths and all data.
* `critical_iff`: the critical points, in terms of the feedforward activities and the residual.
* `strict_of_left_kernel`: a critical point with a nonzero residual is a strict saddle if the activities of the last hidden
  layer do not have full row rank. The energy, and so the equilibrated energy, falls at least like `t ^ 2 / 2` along a line.
* `strict_of_card`: this holds at every critical point that does not fit the targets, if the last hidden layer has as many
  units as there are samples.
* `equilibrated_eq`, `nonstrict_saddle`, `local_min_not_global`: a network with one input, one hidden unit and one output,
  and two samples, for which the equilibrated energy has a saddle with a positive semidefinite Hessian, and
  local minima that are not global.
-/

noncomputable section

namespace PredictiveCoding

open Finset Matrix

variable {n : ℕ → ℕ} {ι : Type*} [Fintype ι]

/-- The weights: `W l` maps layer `l` to layer `l + 1`. -/
abbrev Weights (n : ℕ → ℕ) := ∀ l, Matrix (Fin (n (l + 1))) (Fin (n l)) ℝ

/-- The activities, one column per sample. -/
abbrev Acts (n : ℕ → ℕ) (ι : Type*) := ∀ l, Matrix (Fin (n l)) ι ℝ

/-- The prediction error of layer `l + 1`. -/
def err (W : Weights n) (Z : Acts n ι) (l : ℕ) : Matrix (Fin (n (l + 1))) ι ℝ := Z (l + 1) - W l * Z l

/-- The sum of the squared entries. -/
def sq {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

/-- The sum of the products of the entries. -/
def ip {α β : Type*} [Fintype α] [Fintype β] (A B : Matrix α β ℝ) : ℝ := ∑ i, ∑ j, A i j * B i j

/-- The energy of a network with `L` weight matrices. -/
def energy (L : ℕ) (W : Weights n) (Z : Acts n ι) : ℝ := 1 / 2 * ∑ l ∈ range L, sq (err W Z l)

/-- `(W, Z)` is a critical point of the energy for fixed inputs `Z 0` and targets `Z L`: the derivative vanishes in every
direction that changes the hidden activities, and in every direction that changes the weights. Since the energy is
strictly convex in the hidden activities, these are the critical points of the equilibrated energy. -/
structure Critical (L : ℕ) (W : Weights n) (Z : Acts n ι) : Prop where
  acts : ∀ U : Acts n ι, U 0 = 0 → U L = 0 → HasDerivAt (fun t : ℝ => energy L W (Z + t • U)) 0 0
  weights : ∀ V : Weights n, HasDerivAt (fun t : ℝ => energy L (W + t • V) Z) 0 0

section lemmas

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

theorem ip_self (A : Matrix α β ℝ) : ip A A = sq A := by
  simp only [ip, sq, pow_two]

theorem sq_eq_zero {A : Matrix α β ℝ} (h : sq A = 0) : A = 0 := by
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (A i j)).1 h
  ext i j
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (A i j)).1 (h1 i (mem_univ _)) j (mem_univ _)
  simpa using h2

theorem ip_eq_trace (A B : Matrix α β ℝ) : ip A B = trace (A * Bᵀ) := by
  simp [ip, trace, Matrix.mul_apply]

theorem ip_mul_right (A : Matrix α β ℝ) (D : Matrix α γ ℝ) (Z : Matrix γ β ℝ) :
    ip A (D * Z) = ip (A * Zᵀ) D := by
  rw [ip_eq_trace, ip_eq_trace, transpose_mul, Matrix.mul_assoc]

theorem ip_mul_left (A : Matrix α β ℝ) (W : Matrix α γ ℝ) (U : Matrix γ β ℝ) :
    ip A (W * U) = ip (Wᵀ * A) U := by
  rw [ip_eq_trace, ip_eq_trace, transpose_mul, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]

theorem ip_sub_left (A B C : Matrix α β ℝ) : ip (A - B) C = ip A C - ip B C := by
  simp [ip, sub_mul, Finset.sum_sub_distrib]

theorem ip_sub_right (A B C : Matrix α β ℝ) : ip A (B - C) = ip A B - ip A C := by
  simp [ip, mul_sub, Finset.sum_sub_distrib]

theorem ip_zero_right (A : Matrix α β ℝ) : ip A 0 = 0 := by simp [ip]

theorem ip_neg_right (A B : Matrix α β ℝ) : ip A (-B) = -ip A B := by
  simp [ip, Finset.sum_neg_distrib]

theorem hasDerivAt_sq (A B : Matrix α β ℝ) :
    HasDerivAt (fun t : ℝ => sq (A + t • B)) (2 * ip A B) 0 := by
  have h : ∀ i j, HasDerivAt (fun t : ℝ => (A i j + t * B i j) ^ 2) (2 * (A i j * B i j)) 0 := by
    intro i j
    have h1 : HasDerivAt (fun t : ℝ => A i j + t * B i j) (B i j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (B i j)).const_add (A i j)
    have h2 := h1.pow 2
    convert h2 using 1
    simp
    ring
  have h3 := HasDerivAt.fun_sum (u := univ) fun i _ => HasDerivAt.fun_sum (u := univ) fun j _ => h i j
  simp only [sq, ip, Finset.mul_sum, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact h3

end lemmas

theorem hasDerivAt_acts (L : ℕ) (W : Weights n) (Z U : Acts n ι) :
    HasDerivAt (fun t : ℝ => energy L W (Z + t • U))
      (∑ l ∈ range L, ip (err W Z l) (U (l + 1) - W l * U l)) 0 := by
  have h1 : ∀ l (t : ℝ), err W (Z + t • U) l = err W Z l + t • (U (l + 1) - W l * U l) := by
    intro l t
    simp only [err, Pi.add_apply, Pi.smul_apply, Matrix.mul_add, Matrix.mul_smul, smul_sub]
    abel
  have h2 := (HasDerivAt.fun_sum (u := range L) fun l _ =>
    hasDerivAt_sq (err W Z l) (U (l + 1) - W l * U l)).const_mul (1 / 2 : ℝ)
  simp only [energy, h1]
  convert h2 using 1
  rw [← Finset.mul_sum]
  ring

theorem hasDerivAt_weights (L : ℕ) (W V : Weights n) (Z : Acts n ι) :
    HasDerivAt (fun t : ℝ => energy L (W + t • V) Z)
      (∑ l ∈ range L, ip (err W Z l) (-(V l * Z l))) 0 := by
  have h1 : ∀ l (t : ℝ), err (W + t • V) Z l = err W Z l + t • (-(V l * Z l)) := by
    intro l t
    simp only [err, Pi.add_apply, Pi.smul_apply, Matrix.add_mul, Matrix.smul_mul, smul_neg]
    abel
  have h2 := (HasDerivAt.fun_sum (u := range L) fun l _ =>
    hasDerivAt_sq (err W Z l) (-(V l * Z l))).const_mul (1 / 2 : ℝ)
  simp only [energy, h1]
  convert h2 using 1
  rw [← Finset.mul_sum]
  ring

/-- The weight equations. -/
theorem Critical.err_mul_transpose {L : ℕ} {W : Weights n} {Z : Acts n ι} (h : Critical L W Z) {l : ℕ}
    (hl : l < L) : err W Z l * (Z l)ᵀ = 0 := by
  classical
  let V : Weights n := Pi.single l (err W Z l * (Z l)ᵀ)
  have h1 := (hasDerivAt_weights L W V Z).unique (h.weights V)
  rw [Finset.sum_eq_single l] at h1
  · rw [ip_neg_right, ip_mul_right, show V l = _ from Pi.single_eq_same _ _, ip_self, neg_eq_zero] at h1
    exact sq_eq_zero h1
  · intro k _ hk
    rw [show V k = 0 from Pi.single_eq_of_ne hk _, Matrix.zero_mul, neg_zero, ip_zero_right]
  · intro h2
    exact absurd (mem_range.2 hl) h2

/-- The equilibrium equations: each hidden error is the error of the next layer, sent back through the weights. -/
theorem Critical.err_eq {L : ℕ} {W : Weights n} {Z : Acts n ι} (h : Critical L W Z) {l : ℕ}
    (hl : l + 1 < L) : err W Z l = (W (l + 1))ᵀ * err W Z (l + 1) := by
  classical
  let D := err W Z l - (W (l + 1))ᵀ * err W Z (l + 1)
  let U : Acts n ι := Pi.single (l + 1) D
  have hU : ∀ k, k ≠ l + 1 → U k = 0 := fun k hk => Pi.single_eq_of_ne hk _
  have hU' : U (l + 1) = D := Pi.single_eq_same _ _
  have h1 := (hasDerivAt_acts L W Z U).unique (h.acts U (hU 0 (by omega)) (hU L (by omega)))
  have h2 : ∑ k ∈ range L, ip (err W Z k) (U (k + 1) - W k * U k) =
      ip (err W Z l) D - ip (err W Z (l + 1)) (W (l + 1) * D) := by
    rw [← Finset.sum_subset (s₁ := {l, l + 1})]
    · rw [Finset.sum_pair (by omega), hU', hU l (by omega), hU (l + 1 + 1) (by omega), Matrix.mul_zero, sub_zero,
        zero_sub, ip_neg_right]
      ring
    · intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rw [mem_range]
      omega
    · intro k _ hk
      simp only [mem_insert, mem_singleton, not_or] at hk
      rw [hU k hk.2, hU (k + 1) (by omega), Matrix.mul_zero, sub_zero, ip_zero_right]
  rw [h2, ip_mul_left, ← ip_sub_left, ip_self] at h1
  exact sub_eq_zero.1 (sq_eq_zero h1)

/-- **All hidden errors vanish at a critical point**, for every depth, all widths and all data. -/
theorem hidden_err_eq_zero {L : ℕ} {W : Weights n} {Z : Acts n ι} (h : Critical L W Z) {l : ℕ}
    (hl : l + 1 < L) : err W Z l = 0 := by
  have h1 : err W Z l * (Z (l + 1))ᵀ = 0 := by
    rw [h.err_eq hl, Matrix.mul_assoc, h.err_mul_transpose hl, Matrix.mul_zero]
  have h2 : Z (l + 1) = err W Z l + W l * Z l := by simp [err]
  rw [h2, transpose_add, transpose_mul, Matrix.mul_add, ← Matrix.mul_assoc,
    h.err_mul_transpose (by omega : l < L), Matrix.zero_mul, add_zero] at h1
  refine sq_eq_zero ?_
  rw [← ip_self, ip_eq_trace, h1, trace_zero]

/-- **The critical points.** With `L + 1` weight matrices, `(W, Z)` is critical if and only if the hidden activities
are the feedforward ones, `R (Z L)ᵀ = 0` and `(W L)ᵀ R = 0` for the residual `R = Z (L + 1) - W L * Z L`. -/
theorem critical_iff {L : ℕ} {W : Weights n} {Z : Acts n ι} (hL : 0 < L) :
    Critical (L + 1) W Z ↔ (∀ l < L, Z (l + 1) = W l * Z l) ∧ err W Z L * (Z L)ᵀ = 0 ∧
      (W L)ᵀ * err W Z L = 0 := by
  constructor
  · intro h
    refine ⟨fun l hl => sub_eq_zero.1 (hidden_err_eq_zero h (by omega)), h.err_mul_transpose (by omega), ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
    rw [← h.err_eq (by omega), hidden_err_eq_zero h (by omega)]
  · rintro ⟨h1, h2, h3⟩
    have h0 : ∀ l < L, err W Z l = 0 := fun l hl => sub_eq_zero.2 (h1 l hl)
    have hz : ∀ l (B : Matrix (Fin (n (l + 1))) ι ℝ), l < L → ip (err W Z l) B = 0 := fun l B hl => by
      rw [h0 l hl]
      simp [ip]
    constructor
    · intro U _ hU
      have h4 := hasDerivAt_acts (L + 1) W Z U
      rw [Finset.sum_range_succ, Finset.sum_eq_zero fun l hl => hz l _ (mem_range.1 hl), hU, zero_sub, ip_neg_right,
        ip_mul_left, h3] at h4
      simpa [ip] using h4
    · intro V
      have h4 := hasDerivAt_weights (L + 1) W V Z
      rw [Finset.sum_range_succ, Finset.sum_eq_zero fun l hl => hz l _ (mem_range.1 hl), ip_neg_right,
        ip_mul_right, h2] at h4
      simpa [ip] using h4

/-- Critical points with any residual exist: all weights and all hidden activities `0`. The residual is then the target
matrix `Z (L + 1)`. -/
theorem critical_zero {L : ℕ} (hL : 0 < L) {Z : Acts n ι} (hZ : ∀ l, 0 < l → l ≤ L → Z l = 0) :
    Critical (L + 1) (0 : Weights n) Z ∧ err (0 : Weights n) Z L = Z (L + 1) := by
  refine ⟨(critical_iff hL).2 ⟨fun l hl => ?_, ?_, ?_⟩, ?_⟩
  · rw [hZ (l + 1) (by omega) (by omega)]
    simp
  · rw [hZ L hL le_rfl]
    simp
  · simp
  · simp [err]

/-! ### Strict saddles -/

theorem sq_expand {α β : Type*} [Fintype α] [Fintype β] (R P Q : Matrix α β ℝ) (t : ℝ) :
    sq (R - t • P - t ^ 2 • Q) =
      sq R + t ^ 2 * sq P + t ^ 4 * sq Q - 2 * t * ip R P - 2 * t ^ 2 * ip R Q + 2 * t ^ 3 * ip P Q := by
  simp only [sq, ip, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem sq_smul {α β : Type*} [Fintype α] [Fintype β] (t : ℝ) (A : Matrix α β ℝ) : sq (t • A) = t ^ 2 * sq A := by
  simp only [sq, Finset.mul_sum, Matrix.smul_apply, smul_eq_mul, mul_pow]

theorem sq_nonneg' {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℝ) : 0 ≤ sq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Strict saddles.** Let `(W, Z)` be critical with a nonzero residual, and let a nonzero vector `v` be orthogonal to
all activity vectors of the last hidden layer. Then the energy falls at least like `t ^ 2 / 2` along a line that
keeps the inputs and the targets. The equilibrated energy at `W + t • V` is at most this energy, and at `W` it is equal to
the energy, so its Hessian has a negative eigenvalue. -/
theorem strict_of_left_kernel {L : ℕ} (hL : 0 < L) {W : Weights n} {Z : Acts n ι} (h : Critical (L + 1) W Z)
    {v : Fin (n L) → ℝ} (hv : v ≠ 0) (hvZ : v ᵥ* Z L = 0) (hR : err W Z L ≠ 0) :
    ∃ (V : Weights n) (U : Acts n ι), U 0 = 0 ∧ U (L + 1) = 0 ∧
      ∀ᶠ t : ℝ in nhds 0, energy (L + 1) (W + t • V) (Z + t • U) ≤ energy (L + 1) W Z - 1 / 2 * t ^ 2 := by
  classical
  obtain ⟨-, -, hWR⟩ := (critical_iff hL).1 h
  have h0 : ∀ l < L, err W Z l = 0 := fun l hl => hidden_err_eq_zero h (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  set R := err W Z (k + 1) with hRdef
  obtain ⟨i, hi⟩ : ∃ i, R i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hR (funext hcon)
  -- the directions
  let D : Matrix (Fin (n (k + 1))) ι ℝ := vecMulVec v (R i)
  let G : Matrix (Fin (n (k + 1 + 1))) (Fin (n (k + 1))) ℝ := vecMulVec (Pi.single i 1) v
  have hGZ : G * Z (k + 1) = 0 := by
    rw [vecMulVec_mul, hvZ]
    ext a b
    simp [vecMulVec_apply]
  have hb : 0 < ip R (G * D) := by
    have h1 : ip R (G * D) = (v ⬝ᵥ v) * (R i ⬝ᵥ R i) := by
      have h2 : ∀ a b, (G * D) a b = (Pi.single i 1 : Fin (n (k + 1 + 1)) → ℝ) a * ((v ⬝ᵥ v) * R i b) := by
        intro a b
        simp only [Matrix.mul_apply, G, D, vecMulVec_apply, dotProduct, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        ring
      simp only [ip, h2]
      rw [Finset.sum_eq_single i]
      · simp only [Pi.single_eq_same, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        ring
      · intro a _ ha
        simp [Pi.single_eq_of_ne ha]
      · intro ha
        exact absurd (mem_univ i) ha
    rw [h1]
    refine mul_pos ?_ ?_
    · exact lt_of_le_of_ne (Finset.sum_nonneg fun a _ => mul_self_nonneg _)
        fun h3 => hv (dotProduct_self_eq_zero.1 h3.symm)
    · exact lt_of_le_of_ne (Finset.sum_nonneg fun a _ => mul_self_nonneg _)
        fun h3 => hi (dotProduct_self_eq_zero.1 h3.symm)
  let A := sq D + sq (W (k + 1) * D)
  let s := (A + 2) / (2 * ip R (G * D))
  let Q := s • (G * D)
  have hQ : 2 * ip R Q = A + 2 := by
    have : ip R Q = s * ip R (G * D) := by
      simp only [ip, Q, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [this]
    simp only [s]
    field_simp
  let V : Weights n := Pi.single (k + 1) (s • G)
  let U : Acts n ι := Pi.single (k + 1) D
  have hU : ∀ l, l ≠ k + 1 → U l = 0 := fun l hl => Pi.single_eq_of_ne hl _
  have hU' : U (k + 1) = D := Pi.single_eq_same _ _
  have hV : ∀ l, l ≠ k + 1 → V l = 0 := fun l hl => Pi.single_eq_of_ne hl _
  have hV' : V (k + 1) = s • G := Pi.single_eq_same _ _
  refine ⟨V, U, hU 0 (by omega), hU _ (by omega), ?_⟩
  -- the energy on the line
  have e1 : ∀ (t : ℝ), ∀ l < k, err (W + t • V) (Z + t • U) l = 0 := fun t l hl => by
    have := h0 l (by omega)
    simp only [err, Pi.add_apply, Pi.smul_apply, hU l (by omega), hU (l + 1) (by omega), hV l (by omega),
      smul_zero, add_zero] at this ⊢
    exact this
  have e2 : ∀ t : ℝ, err (W + t • V) (Z + t • U) k = t • D := fun t => by
    have := h0 k (by omega)
    simp only [err, Pi.add_apply, Pi.smul_apply, hU k (by omega), hU', hV k (by omega),
      smul_zero, add_zero] at this ⊢
    rw [add_sub_right_comm, this, zero_add]
  have e3 : ∀ t : ℝ, err (W + t • V) (Z + t • U) (k + 1) = R - t • (W (k + 1) * D) - t ^ 2 • Q := fun t => by
    simp only [hRdef, err, Pi.add_apply, Pi.smul_apply, hU (k + 1 + 1) (by omega), hU', hV', smul_zero, add_zero,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hGZ, Q, smul_smul, pow_two]
    ext a b
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hE : ∀ t : ℝ, energy (k + 1 + 1) (W + t • V) (Z + t • U) = 1 / 2 * (t ^ 2 * sq D +
      (sq R + t ^ 2 * sq (W (k + 1) * D) + t ^ 4 * sq Q - 2 * t ^ 2 * ip R Q +
        2 * t ^ 3 * ip (W (k + 1) * D) Q)) := fun t => by
    have h4 : ip R (W (k + 1) * D) = 0 := by
      rw [ip_mul_left, hWR]
      simp [ip]
    rw [energy, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero fun l hl => by
      rw [e1 t l (mem_range.1 hl)]
      simp [sq], e2, e3, sq_expand, sq_smul, h4]
    ring
  have hE0 : energy (k + 1 + 1) W Z = 1 / 2 * sq R := by
    rw [energy, Finset.sum_range_succ, Finset.sum_eq_zero fun l hl => by
      rw [h0 l (mem_range.1 hl)]
      simp [sq], zero_add]
  have hsmall : ∀ᶠ t : ℝ in nhds 0, 2 * t * ip (W (k + 1) * D) Q + t ^ 2 * sq Q < 1 := by
    have hc : Continuous fun t : ℝ => 2 * t * ip (W (k + 1) * D) Q + t ^ 2 * sq Q := by fun_prop
    have := hc.tendsto 0
    simp only [mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at this
    exact this.eventually (gt_mem_nhds one_pos)
  filter_upwards [hsmall] with t ht
  rw [hE, hE0]
  have h5 := mul_le_mul_of_nonneg_left ht.le (sq_nonneg t)
  have h6 : t ^ 2 * (2 * ip R Q) = t ^ 2 * (sq D + sq (W (k + 1) * D) + 2) := by rw [hQ]
  nlinarith

/-- If the last hidden layer has as many units as there are samples, every critical point that does not fit the targets is a
strict saddle, for every depth, all other widths, all inputs and all targets. -/
theorem strict_of_card {L : ℕ} (hL : 0 < L) {W : Weights n} {Z : Acts n (Fin (n L))} (h : Critical (L + 1) W Z)
    (hR : err W Z L ≠ 0) : ∃ (V : Weights n) (U : Acts n (Fin (n L))), U 0 = 0 ∧ U (L + 1) = 0 ∧
      ∀ᶠ t : ℝ in nhds 0, energy (L + 1) (W + t • V) (Z + t • U) ≤ energy (L + 1) W Z - 1 / 2 * t ^ 2 := by
  have hdet : (Z L).det = 0 := by
    by_contra hdet
    have h1 := h.err_mul_transpose (l := L) (by omega)
    have h2 : IsUnit (Z L)ᵀ.det := by
      rw [det_transpose]
      exact isUnit_iff_ne_zero.2 hdet
    apply hR
    calc err W Z L = err W Z L * (Z L)ᵀ * ((Z L)ᵀ)⁻¹ := (Matrix.mul_nonsing_inv_cancel_right _ _ h2).symm
      _ = 0 := by rw [h1, Matrix.zero_mul]
  obtain ⟨v, hv, hvZ⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  exact strict_of_left_kernel hL h hv hvZ hR

/-! ### One unit per layer, two samples -/

/-- The energy for one input, one hidden unit, one output and the samples `(1, 0)` and `(0, 1)`: inputs `X = (1, 0)`,
targets `Y = (0, 1)`, weights `a`, `b`, hidden activities `z₁`, `z₂`. -/
def energy₁ (a b z₁ z₂ : ℝ) : ℝ :=
  1 / 2 * ((z₁ - a * 1) ^ 2 + (z₂ - a * 0) ^ 2 + ((0 - b * z₁) ^ 2 + (1 - b * z₂) ^ 2))

/-- `energy₁` is the general energy for this network. -/
theorem energy_eq_energy₁ (a b z₁ z₂ : ℝ) :
    energy (n := fun _ => 1) (ι := Fin 2) 2 (fun l => if l = 0 then !![a] else !![b])
      (fun l => if l = 0 then !![1, 0] else if l = 1 then !![z₁, z₂] else !![0, 1]) = energy₁ a b z₁ z₂ := by
  simp [energy, sq, err, energy₁, Finset.sum_range_succ, Fin.sum_univ_succ]

/-- The equilibrated energy. -/
def F (w : ℝ × ℝ) : ℝ := 1 / 2 * ((1 + w.1 ^ 2 * w.2 ^ 2) / (1 + w.2 ^ 2))

/-- `F` is the minimum of the energy over the hidden activities. -/
theorem equilibrated_eq (a b : ℝ) :
    IsLeast (Set.range fun z : ℝ × ℝ => energy₁ a b z.1 z.2) (F (a, b)) := by
  have hb : 0 < 1 + b ^ 2 := by positivity
  have key : ∀ z₁ z₂, energy₁ a b z₁ z₂ = F (a, b) +
      1 / 2 * (1 + b ^ 2) * ((z₁ - a / (1 + b ^ 2)) ^ 2 + (z₂ - b / (1 + b ^ 2)) ^ 2) := by
    intro z₁ z₂
    simp only [energy₁, F]
    field_simp
    ring
  constructor
  · exact ⟨(a / (1 + b ^ 2), b / (1 + b ^ 2)), by simp [key]⟩
  · rintro _ ⟨z, rfl⟩
    dsimp only
    rw [key]
    have : 0 ≤ 1 / 2 * (1 + b ^ 2) * ((z.1 - a / (1 + b ^ 2)) ^ 2 + (z.2 - b / (1 + b ^ 2)) ^ 2) := by positivity
    linarith

theorem F_eq (a b : ℝ) : F (a, b) = 1 / 2 + 1 / 2 * (b ^ 2 * (a ^ 2 - 1) / (1 + b ^ 2)) := by
  have hb : 0 < 1 + b ^ 2 := by positivity
  simp only [F]
  field_simp
  ring

/-- **A local minimum that is not global**: every point `(m, 0)` with `m > 1`. -/
theorem local_min_not_global {m : ℝ} (hm : 1 < m) : IsLocalMin F (m, 0) ∧ F (0, 1) < F (m, 0) := by
  constructor
  · have h : ∀ᶠ w : ℝ × ℝ in nhds (m, 0), 1 < w.1 :=
      continuous_fst.continuousAt.eventually (lt_mem_nhds hm)
    filter_upwards [h] with w hw
    obtain ⟨a, b⟩ := w
    rw [F_eq, F_eq]
    have h1 : 0 ≤ b ^ 2 * (a ^ 2 - 1) / (1 + b ^ 2) :=
      div_nonneg (mul_nonneg (sq_nonneg b) (by dsimp only at hw; nlinarith)) (by positivity)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div, mul_zero, add_zero]
    linarith
  · norm_num [F]

/-- Along every line through `(1, 0)` the first and the second derivative of `F` at this point are `0`. -/
theorem derivs_at_one (u v : ℝ) :
    HasDerivAt (fun t : ℝ => F (1 + t * u, t * v)) 0 0 ∧
      HasDerivAt (deriv fun t : ℝ => F (1 + t * u, t * v)) 0 0 := by
  let p : ℝ → ℝ := fun t => 1 / 2 * (v ^ 2 * (2 * u + t * u ^ 2))
  let q : ℝ → ℝ := fun t => 1 + (t * v) ^ 2
  have hq : ∀ t, q t ≠ 0 := fun t => by positivity
  have h0 : (fun t : ℝ => F (1 + t * u, t * v)) = fun t => 1 / 2 + t ^ 3 * (p t / q t) := by
    funext t
    have := hq t
    rw [F_eq]
    simp only [p, q] at this ⊢
    field_simp
    ring
  have hdp : Differentiable ℝ p := by fun_prop
  have hdq : Differentiable ℝ q := by fun_prop
  have hd : Differentiable ℝ fun t => p t / q t := fun t => (hdp t).div (hdq t) (hq t)
  have hc : ContDiff ℝ 2 fun t => p t / q t := by
    refine ContDiff.div ?_ ?_ hq <;> fun_prop
  have h1 : ∀ t, HasDerivAt (fun t : ℝ => 1 / 2 + t ^ 3 * (p t / q t))
      (3 * t ^ 2 * (p t / q t) + t ^ 3 * deriv (fun t => p t / q t) t) t := fun t => by
    have := ((hasDerivAt_pow 3 t).mul (hd t).hasDerivAt).const_add (1 / 2)
    simpa using this
  rw [h0]
  refine ⟨by simpa using h1 0, ?_⟩
  rw [funext fun t => (h1 t).deriv]
  have hd' : Differentiable ℝ (deriv fun t => p t / q t) :=
    (hc.iterate_deriv' 1 1).differentiable one_ne_zero
  have h2 := (((hasDerivAt_pow 2 (0 : ℝ)).const_mul 3).mul (hd 0).hasDerivAt).add
    ((hasDerivAt_pow 3 (0 : ℝ)).mul (hd' 0).hasDerivAt)
  refine HasDerivAt.congr_deriv (show HasDerivAt
    (fun t : ℝ => 3 * t ^ 2 * (p t / q t) + t ^ 3 * deriv (fun t => p t / q t) t) _ 0 from h2) ?_
  simp

/-- **A saddle that is not strict**: at `(1, 0)` all first and second derivatives along lines vanish, but the point is no
local minimum. -/
theorem nonstrict_saddle :
    (∀ u v : ℝ, HasDerivAt (fun t : ℝ => F (1 + t * u, t * v)) 0 0 ∧
      HasDerivAt (deriv fun t : ℝ => F (1 + t * u, t * v)) 0 0) ∧ ¬ IsLocalMin F (1, 0) := by
  refine ⟨derivs_at_one, fun h => ?_⟩
  have hc : Filter.Tendsto (fun t : ℝ => ((1 - t, t) : ℝ × ℝ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1, 0)) := by
    have : Continuous fun t : ℝ => ((1 - t, t) : ℝ × ℝ) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), F (1, 0) ≤ F (1 - t, t) := hc.eventually h
  have h2 : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t < 1 :=
    nhdsWithin_le_nhds (gt_mem_nhds one_pos)
  obtain ⟨t, h3, h4, h5⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
  have h5' : 0 < t := h5
  rw [F_eq, F_eq] at h3
  have h6 : t ^ 2 * ((1 - t) ^ 2 - 1) / (1 + t ^ 2) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by nlinarith)) (by positivity)
  norm_num at h3
  linarith

end PredictiveCoding
