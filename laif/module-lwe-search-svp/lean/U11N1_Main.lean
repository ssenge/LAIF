import Mathlib
import MlweJ
import U11M3_Dg
import U11N1_Iface

/-!
# Nearest-plane map for a lattice basis

Defines the nearest-plane map `np b : En n → En n` for a basis `b : Fin d → En n` by backward
rounding along the orthogonalized basis `b~_i = InnerProductSpace.gramSchmidt ℝ b i`, proves
`np_spec : I_NP b (np b)` for every linearly independent basis `b`, deduces the uniform-radius
corollary `np_babai`, and verifies concrete two-dimensional evaluations together with a
one-dimensional boundary case showing that the strict half-norm inequality cannot be weakened.
-/

open Finset

namespace U11N1

/-! ### Orthogonalization inner-product identities -/

/-- The inner product of a basis vector `b i` with its orthogonalized vector `b~ i` equals
`‖b~ i‖ ^ 2`. -/
lemma inner_basis_gramSchmidt {n d : ℕ} (b : Fin d → En n) (i : Fin d) :
    inner ℝ (b i) (InnerProductSpace.gramSchmidt ℝ b i) =
      ‖InnerProductSpace.gramSchmidt ℝ b i‖ ^ 2 := by
  rw [real_inner_comm]
  have hdef := InnerProductSpace.gramSchmidt_def'' ℝ b i
  rw [hdef, inner_add_right, real_inner_self_eq_norm_sq, inner_sum]
  rw [Finset.sum_eq_zero (fun k hk => by
    rw [inner_smul_right,
      InnerProductSpace.gramSchmidt_orthogonal ℝ b (Finset.mem_Iio.mp hk).ne', mul_zero]),
    add_zero]

/-- For `i < j`, `b i` is orthogonal to the orthogonalized vector `b~ j`. -/
lemma inner_basis_gramSchmidt_of_lt {n d : ℕ} (b : Fin d → En n) {i j : Fin d} (hij : i < j) :
    inner ℝ (b i) (InnerProductSpace.gramSchmidt ℝ b j) = 0 := by
  rw [real_inner_comm]
  exact InnerProductSpace.gramSchmidt_inv_triangular ℝ b hij

/-- Each orthogonalized vector of a linearly independent family has positive norm. -/
lemma gramSchmidt_norm_pos {n d : ℕ} (b : Fin d → En n) (hb : LinearIndependent ℝ b) (i : Fin d) :
    0 < ‖InnerProductSpace.gramSchmidt ℝ b i‖ :=
  norm_pos_iff.mpr (InnerProductSpace.gramSchmidt_ne_zero i hb)

/-! ### Nearest-plane map -/

/-- One backward rounding step along the `i`-th basis vector using its orthogonalized vector. -/
noncomputable def npStep {n d : ℕ} (b : Fin d → En n) (i : Fin d) (v : En n) : En n :=
  let g := InnerProductSpace.gramSchmidt ℝ b i
  let c : ℤ := ⌊inner ℝ v g / ‖g‖ ^ 2 + 1 / 2⌋
  v - c • b i

/-- Remainder after `m` backward rounding steps from index `d - 1` down to `d - m`. -/
noncomputable def npRem {n d : ℕ} (b : Fin d → En n) (t : En n) : (m : ℕ) → m ≤ d → En n
  | 0, _ => t
  | m + 1, hm => npStep b ⟨d - (m + 1), by omega⟩ (npRem b t m (by omega))

/-- The nearest-plane map associated with a basis `b : Fin d → En n`:
starting from `t_d = t`, iteratively sets
`c_i = ⌊⟨t_{i+1}, b~_i⟩ / ‖b~_i‖² + 1/2⌋` and `t_i = t_{i+1} - c_i b_i` for `i = d - 1` down to
`0`, and returns `t - t_0`. -/
noncomputable def np {n d : ℕ} (b : Fin d → En n) (t : En n) : En n :=
  t - npRem b t d le_rfl

lemma npStep_sub_mem {n d : ℕ} (b : Fin d → En n) (i : Fin d) (v : En n) :
    v - npStep b i v ∈ MlweJ.lat b := by
  unfold npStep
  dsimp only
  rw [sub_sub_cancel]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

lemma npStep_coord_self {n d : ℕ} (b : Fin d → En n) (hb : LinearIndependent ℝ b)
    (i : Fin d) (v : En n) :
    -(1 / 2 : ℝ) ≤
        inner ℝ (npStep b i v) (InnerProductSpace.gramSchmidt ℝ b i) /
          ‖InnerProductSpace.gramSchmidt ℝ b i‖ ^ 2 ∧
    inner ℝ (npStep b i v) (InnerProductSpace.gramSchmidt ℝ b i) /
        ‖InnerProductSpace.gramSchmidt ℝ b i‖ ^ 2 < 1 / 2 := by
  unfold npStep
  dsimp only
  set g := InnerProductSpace.gramSchmidt ℝ b i
  set x := inner ℝ v g / ‖g‖ ^ 2
  set c : ℤ := ⌊x + 1 / 2⌋
  have hg : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (gramSchmidt_norm_pos b hb i).ne'
  have hbg : inner ℝ (b i) g = ‖g‖ ^ 2 := inner_basis_gramSchmidt b i
  have hinner : inner ℝ (v - c • b i) g / ‖g‖ ^ 2 = x - (c : ℝ) := by
    rw [inner_sub_left, ← Int.cast_smul_eq_zsmul ℝ c (b i), real_inner_smul_left,
      hbg, sub_div, mul_div_cancel_right₀ _ hg]
  rw [hinner]
  have hle : (c : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
  have hlt : x + 1 / 2 < (c : ℝ) + 1 := Int.lt_floor_add_one (x + 1 / 2)
  constructor <;> linarith

lemma npStep_inner_of_lt {n d : ℕ} (b : Fin d → En n) {i j : Fin d} (hij : i < j) (v : En n) :
    inner ℝ (npStep b i v) (InnerProductSpace.gramSchmidt ℝ b j) =
      inner ℝ v (InnerProductSpace.gramSchmidt ℝ b j) := by
  unfold npStep
  dsimp only
  rw [inner_sub_left, ← Int.cast_smul_eq_zsmul ℝ _ (b i), real_inner_smul_left,
    inner_basis_gramSchmidt_of_lt b hij, mul_zero, sub_zero]

lemma npStep_eq_self_of_small {n d : ℕ} (b : Fin d → En n) (hb : LinearIndependent ℝ b)
    (i : Fin d) {v : En n} (hv : ‖v‖ < (1 / 2) * ‖InnerProductSpace.gramSchmidt ℝ b i‖) :
    npStep b i v = v := by
  unfold npStep
  dsimp only
  set g := InnerProductSpace.gramSchmidt ℝ b i
  have hgn : 0 < ‖g‖ := gramSchmidt_norm_pos b hb i
  have hgn2 : 0 < ‖g‖ ^ 2 := sq_pos_of_pos hgn
  have hcs : |inner ℝ v g| ≤ ‖v‖ * ‖g‖ := abs_real_inner_le_norm v g
  have hlt : |inner ℝ v g| < (1 / 2) * ‖g‖ ^ 2 := by
    calc |inner ℝ v g| ≤ ‖v‖ * ‖g‖ := hcs
      _ < ((1 / 2) * ‖g‖) * ‖g‖ := mul_lt_mul_of_pos_right hv hgn
      _ = (1 / 2) * ‖g‖ ^ 2 := by ring
  have hdiv : |inner ℝ v g / ‖g‖ ^ 2| < 1 / 2 := by
    rw [abs_div, abs_of_pos hgn2, div_lt_iff₀ hgn2]
    exact hlt
  have habs := abs_lt.mp hdiv
  have hc : (⌊inner ℝ v g / ‖g‖ ^ 2 + 1 / 2⌋ : ℤ) = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  rw [hc, zero_smul, sub_zero]

lemma npRem_sub_mem {n d : ℕ} (b : Fin d → En n) (t : En n) :
    ∀ (m : ℕ) (hm : m ≤ d), t - npRem b t m hm ∈ MlweJ.lat b
  | 0, _ => by
    simp [npRem]
  | m + 1, hm => by
    have ih := npRem_sub_mem b t m (by omega)
    have hstep := npStep_sub_mem b ⟨d - (m + 1), by omega⟩ (npRem b t m (by omega))
    have heq : t - npRem b t (m + 1) hm =
        (t - npRem b t m (by omega)) +
          (npRem b t m (by omega) - npStep b ⟨d - (m + 1), by omega⟩ (npRem b t m (by omega))) := by
      simp only [npRem]
      abel
    rw [heq]
    exact Submodule.add_mem _ ih hstep

/-- The image of `np b` lies in the lattice `MlweJ.lat b`. -/
lemma np_mem {n d : ℕ} (b : Fin d → En n) (t : En n) : np b t ∈ MlweJ.lat b :=
  npRem_sub_mem b t d le_rfl

lemma npRem_coords {n d : ℕ} (b : Fin d → En n) (hb : LinearIndependent ℝ b) (t : En n) :
    ∀ (m : ℕ) (hm : m ≤ d) (j : Fin d), d - m ≤ j.val →
      -(1 / 2 : ℝ) ≤
          inner ℝ (npRem b t m hm) (InnerProductSpace.gramSchmidt ℝ b j) /
            ‖InnerProductSpace.gramSchmidt ℝ b j‖ ^ 2 ∧
      inner ℝ (npRem b t m hm) (InnerProductSpace.gramSchmidt ℝ b j) /
          ‖InnerProductSpace.gramSchmidt ℝ b j‖ ^ 2 < 1 / 2
  | 0, _, j, hj => by
    have := j.isLt
    omega
  | m + 1, hm, j, hj => by
    simp only [npRem]
    by_cases hji : j = ⟨d - (m + 1), by omega⟩
    · rw [hji]
      exact npStep_coord_self b hb ⟨d - (m + 1), by omega⟩ (npRem b t m (by omega))
    · have hne : j.val ≠ d - (m + 1) := fun h => hji (Fin.ext h)
      have hij_val : d - (m + 1) < j.val := by omega
      have hij : (⟨d - (m + 1), by omega⟩ : Fin d) < j := Fin.lt_def.mpr hij_val
      rw [npStep_inner_of_lt b hij]
      exact npRem_coords b hb t m (by omega) j (by omega)

/-- The remainder `t - np b t` has every orthogonalization coordinate in `[-1/2, 1/2)`. -/
lemma np_rem_coords {n d : ℕ} (b : Fin d → En n) (hb : LinearIndependent ℝ b)
    (t : En n) (j : Fin d) :
    -(1 / 2 : ℝ) ≤
        inner ℝ (t - np b t) (InnerProductSpace.gramSchmidt ℝ b j) /
          ‖InnerProductSpace.gramSchmidt ℝ b j‖ ^ 2 ∧
    inner ℝ (t - np b t) (InnerProductSpace.gramSchmidt ℝ b j) /
        ‖InnerProductSpace.gramSchmidt ℝ b j‖ ^ 2 < 1 / 2 := by
  have hrem : t - np b t = npRem b t d le_rfl := by
    unfold np
    exact sub_sub_cancel t _
  rw [hrem]
  exact npRem_coords b hb t d le_rfl j (by omega)

/-! ### Uniqueness, equivariance, and vanishing -/

/-- A lattice vector whose orthogonalization coordinates all lie in `(-1, 1)` is `0`. -/
theorem gs_coords_unique {n d : ℕ} (b : Fin d → En n) (hb : LinearIndependent ℝ b)
    {w : En n} (hw : w ∈ MlweJ.lat b)
    (hcoord : ∀ j : Fin d,
      |inner ℝ w (InnerProductSpace.gramSchmidt ℝ b j) /
        ‖InnerProductSpace.gramSchmidt ℝ b j‖ ^ 2| < 1) :
    w = 0 := by
  obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hw
  have hzero : ∀ (m : ℕ), m ≤ d → ∀ j : Fin d, d - m ≤ j.val → z j = 0 := by
    intro m
    induction m with
    | zero =>
      intro _ j hj
      have := j.isLt
      omega
    | succ m ih =>
      intro hm j hj
      by_cases hjm : d - m ≤ j.val
      · exact ih (by omega) j hjm
      · have hjval : j.val = d - (m + 1) := by omega
        have hinner : inner ℝ w (InnerProductSpace.gramSchmidt ℝ b j) =
            (z j : ℝ) * ‖InnerProductSpace.gramSchmidt ℝ b j‖ ^ 2 := by
          rw [← hz, sum_inner]
          rw [Finset.sum_eq_single j]
          · rw [← Int.cast_smul_eq_zsmul ℝ (z j) (b j), real_inner_smul_left,
              inner_basis_gramSchmidt b j]
          · intro i _ hij
            rcases lt_or_gt_of_ne hij with hilt | hjlt
            · rw [← Int.cast_smul_eq_zsmul ℝ (z i) (b i), real_inner_smul_left,
                inner_basis_gramSchmidt_of_lt b hilt, mul_zero]
            · have hi_ge : d - m ≤ i.val := by
                have : j.val < i.val := Fin.lt_def.mp hjlt
                omega
              have hzi : z i = 0 := ih (by omega) i hi_ge
              rw [hzi, zero_smul, inner_zero_left]
          · intro hjmem
            exact absurd (Finset.mem_univ j) hjmem
        have hgne : ‖InnerProductSpace.gramSchmidt ℝ b j‖ ^ 2 ≠ 0 :=
          pow_ne_zero 2 (gramSchmidt_norm_pos b hb j).ne'
        have hcj := hcoord j
        rw [hinner, mul_div_cancel_right₀ _ hgne, abs_lt] at hcj
        have h1 : (-1 : ℤ) < z j := by exact_mod_cast hcj.1
        have h2 : z j < (1 : ℤ) := by exact_mod_cast hcj.2
        omega
  rw [← hz]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [hzero d le_rfl j (by omega), zero_smul]

/-- Translation equivariance of `np b` under shifts by lattice vectors. -/
lemma np_add_lat {n d : ℕ} (b : Fin d → En n) (hb : LinearIndependent ℝ b)
    (t x : En n) (hx : x ∈ MlweJ.lat b) :
    np b (t + x) = np b t + x := by
  have hw_eq : ((t + x) - np b (t + x)) - (t - np b t) = x + np b t - np b (t + x) := by
    abel
  have hw_mem : ((t + x) - np b (t + x)) - (t - np b t) ∈ MlweJ.lat b := by
    rw [hw_eq]
    exact Submodule.sub_mem _ (Submodule.add_mem _ hx (np_mem b t)) (np_mem b (t + x))
  have hw_coord : ∀ j : Fin d,
      |inner ℝ (((t + x) - np b (t + x)) - (t - np b t))
          (InnerProductSpace.gramSchmidt ℝ b j) /
        ‖InnerProductSpace.gramSchmidt ℝ b j‖ ^ 2| < 1 := by
    intro j
    have hu := np_rem_coords b hb (t + x) j
    have hv := np_rem_coords b hb t j
    rw [inner_sub_left, sub_div, abs_lt]
    constructor <;> linarith
  have hw0 := gs_coords_unique b hb hw_mem hw_coord
  rw [hw_eq] at hw0
  have h1 : x + np b t = np b (t + x) := sub_eq_zero.mp hw0
  rw [← h1, add_comm]

lemma npRem_eq_self_of_small {n d : ℕ} (b : Fin d → En n) (hb : LinearIndependent ℝ b)
    {t : En n} (ht : ∀ i : Fin d, ‖t‖ < (1 / 2) * ‖InnerProductSpace.gramSchmidt ℝ b i‖) :
    ∀ (m : ℕ) (hm : m ≤ d), npRem b t m hm = t
  | 0, _ => rfl
  | m + 1, hm => by
    simp only [npRem]
    rw [npRem_eq_self_of_small b hb ht m (by omega)]
    exact npStep_eq_self_of_small b hb ⟨d - (m + 1), by omega⟩ (ht _)

/-- If `‖t‖ < (1 / 2) * ‖b~_i‖` for every `i`, then `np b t = 0`. -/
lemma np_zero_of_small {n d : ℕ} (b : Fin d → En n) (hb : LinearIndependent ℝ b)
    {t : En n} (ht : ∀ i : Fin d, ‖t‖ < (1 / 2) * ‖InnerProductSpace.gramSchmidt ℝ b i‖) :
    np b t = 0 := by
  unfold np
  rw [npRem_eq_self_of_small b hb ht d le_rfl, sub_self]

/-- Main specification of the nearest-plane map `np b` for a linearly independent basis `b`:
range in `MlweJ.lat b`, translation equivariance by lattice vectors, and exact recovery of
any lattice vector `x` when `‖t - x‖ < (1 / 2) * ‖b~_i‖` for all `i`. -/
theorem np_spec {n d : ℕ} (b : Fin d → En n) (hb : LinearIndependent ℝ b) :
    I_NP b (np b) := by
  refine ⟨np_mem b, np_add_lat b hb, fun x hx t ht => ?_⟩
  have h0 : np b (t - x) = 0 := np_zero_of_small b hb ht
  have htr := np_add_lat b hb (t - x) x hx
  rw [sub_add_cancel, h0, zero_add] at htr
  exact htr

/-! ### Uniform-radius corollary -/

lemma univ_fin_nonempty {d : ℕ} (hd : 1 ≤ d) : (Finset.univ : Finset (Fin d)).Nonempty :=
  ⟨⟨0, hd⟩, Finset.mem_univ _⟩

/-- Minimum norm of the orthogonalized basis vectors, for `d ≥ 1`. -/
noncomputable def minGSNorm {n d : ℕ} (b : Fin d → En n) (hd : 1 ≤ d) : ℝ :=
  Finset.univ.inf' (univ_fin_nonempty hd) (fun i => ‖InnerProductSpace.gramSchmidt ℝ b i‖)

lemma minGSNorm_pos {n d : ℕ} (b : Fin d → En n) (hb : LinearIndependent ℝ b) (hd : 1 ≤ d) :
    0 < minGSNorm b hd := by
  unfold minGSNorm
  rw [Finset.lt_inf'_iff]
  intro i _
  exact gramSchmidt_norm_pos b hb i

lemma minGSNorm_le {n d : ℕ} (b : Fin d → En n) (hd : 1 ≤ d) (i : Fin d) :
    minGSNorm b hd ≤ ‖InnerProductSpace.gramSchmidt ℝ b i‖ :=
  Finset.inf'_le (fun i => ‖InnerProductSpace.gramSchmidt ℝ b i‖) (Finset.mem_univ i)

/-- Nearest-plane recovery under the uniform radius `1 / (2 B)` with `B = 1 / min_i ‖b~_i‖`. -/
theorem np_babai {n d : ℕ} (b : Fin d → En n) (hb : LinearIndependent ℝ b) (hd : 1 ≤ d)
    {x t : En n} (hx : x ∈ MlweJ.lat b)
    (ht : ‖t - x‖ < 1 / (2 * (1 / minGSNorm b hd))) :
    np b t = x := by
  have hm : 0 < minGSNorm b hd := minGSNorm_pos b hb hd
  have hrad : 1 / (2 * (1 / minGSNorm b hd)) = (1 / 2) * minGSNorm b hd := by
    rw [div_eq_iff (by positivity)]
    have hne : minGSNorm b hd ≠ 0 := hm.ne'
    calc (1 : ℝ) = (1 / 2) * 2 * (minGSNorm b hd * (1 / minGSNorm b hd)) := by
          rw [mul_one_div_cancel hne]; norm_num
      _ = (1 / 2) * minGSNorm b hd * (2 * (1 / minGSNorm b hd)) := by ring
  rw [hrad] at ht
  refine (np_spec b hb).2.2 x hx t (fun i => ?_)
  have hle := minGSNorm_le b hd i
  linarith

/-! ### Concrete evaluations and boundary case -/

/-- Concrete vector `(a, b) ∈ En 2`. -/
noncomputable def vec2 (a b : ℝ) : En 2 := WithLp.toLp 2 ![a, b]

/-- Concrete vector `(a) ∈ En 1`. -/
noncomputable def vec1 (a : ℝ) : En 1 := WithLp.toLp 2 ![a]

lemma vec2_0 (a b : ℝ) : vec2 a b 0 = a := by simp [vec2, PiLp.toLp_apply]
lemma vec2_1 (a b : ℝ) : vec2 a b 1 = b := by simp [vec2, PiLp.toLp_apply]
lemma vec1_0 (a : ℝ) : vec1 a 0 = a := by simp [vec1, PiLp.toLp_apply]

lemma inner_vec2 (a b c d : ℝ) : inner ℝ (vec2 a b) (vec2 c d) = a * c + b * d := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [vec2_0, vec2_1]
  ring

lemma norm_sq_vec2 (a b : ℝ) : ‖vec2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec2]
  ring

lemma vec2_sub (a b c d : ℝ) : vec2 a b - vec2 c d = vec2 (a - c) (b - d) := by
  ext i
  fin_cases i
  · change vec2 a b 0 - vec2 c d 0 = vec2 (a - c) (b - d) 0
    simp [vec2_0]
  · change vec2 a b 1 - vec2 c d 1 = vec2 (a - c) (b - d) 1
    simp [vec2_1]

lemma vec2_add (a b c d : ℝ) : vec2 a b + vec2 c d = vec2 (a + c) (b + d) := by
  ext i
  fin_cases i
  · change vec2 a b 0 + vec2 c d 0 = vec2 (a + c) (b + d) 0
    simp [vec2_0]
  · change vec2 a b 1 + vec2 c d 1 = vec2 (a + c) (b + d) 1
    simp [vec2_1]

lemma vec2_smul (r a b : ℝ) : r • vec2 a b = vec2 (r * a) (r * b) := by
  ext i
  fin_cases i
  · simp only [PiLp.smul_apply, smul_eq_mul]
    change r * vec2 a b 0 = vec2 (r * a) (r * b) 0
    simp [vec2_0]
  · simp only [PiLp.smul_apply, smul_eq_mul]
    change r * vec2 a b 1 = vec2 (r * a) (r * b) 1
    simp [vec2_1]

lemma vec2_zsmul (k : ℤ) (a b : ℝ) : k • vec2 a b = vec2 ((k : ℝ) * a) ((k : ℝ) * b) := by
  rw [← Int.cast_smul_eq_zsmul ℝ k (vec2 a b), vec2_smul]

lemma inner_vec1 (a b : ℝ) : inner ℝ (vec1 a) (vec1 b) = a * b := by
  rw [PiLp.inner_apply, Fin.sum_univ_one]
  simp [vec1_0]
  ring

lemma norm_sq_vec1 (a : ℝ) : ‖vec1 a‖ ^ 2 = a ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec1]
  ring

lemma norm_vec1 (a : ℝ) (ha : 0 ≤ a) : ‖vec1 a‖ = a := by
  rw [← Real.sqrt_sq (norm_nonneg (vec1 a)), norm_sq_vec1, Real.sqrt_sq ha]

lemma npRem_one {n : ℕ} (b : Fin 1 → En n) (t : En n) :
    npRem b t 1 le_rfl = npStep b 0 t := rfl

lemma npRem_two {n : ℕ} (b : Fin 2 → En n) (t : En n) :
    npRem b t 2 le_rfl = npStep b 0 (npStep b 1 t) := rfl

/-- Concrete two-dimensional basis `((2, 0), (1, 1))` in `ℝ²`. -/
noncomputable def exBasis2 : Fin 2 → En 2 := ![vec2 2 0, vec2 1 1]

lemma exBasis2_0 : exBasis2 0 = vec2 2 0 := by simp [exBasis2]
lemma exBasis2_1 : exBasis2 1 = vec2 1 1 := by simp [exBasis2]

lemma exBasis2_indep : LinearIndependent ℝ exBasis2 := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 : (∑ j : Fin 2, c j • exBasis2 j) 0 = 0 := by rw [hc]; rfl
  have h1 : (∑ j : Fin 2, c j • exBasis2 j) 1 = 0 := by rw [hc]; rfl
  rw [Fin.sum_univ_two, exBasis2_0, exBasis2_1] at h0 h1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_0, vec2_1] at h0 h1
  intro i
  fin_cases i
  · change c 0 = 0; linarith
  · change c 1 = 0; linarith

lemma exBasis2_gs0 : InnerProductSpace.gramSchmidt ℝ exBasis2 0 = vec2 2 0 := by
  rw [InnerProductSpace.gramSchmidt_def]
  have hIio : Finset.Iio (0 : Fin 2) = ∅ := by ext i; simp
  rw [hIio, Finset.sum_empty, sub_zero, exBasis2_0]

lemma exBasis2_gs1 : InnerProductSpace.gramSchmidt ℝ exBasis2 1 = vec2 0 1 := by
  have hdef : vec2 1 1 = InnerProductSpace.gramSchmidt ℝ exBasis2 1 +
      (inner ℝ (vec2 2 0) (vec2 1 1) / ‖vec2 2 0‖ ^ 2) • vec2 2 0 := by
    have h := InnerProductSpace.gramSchmidt_def'' ℝ exBasis2 1
    have hIio : Finset.Iio (1 : Fin 2) = {0} := by ext i; fin_cases i <;> simp
    rw [hIio, Finset.sum_singleton, exBasis2_gs0, exBasis2_1] at h
    exact h
  rw [inner_vec2, norm_sq_vec2] at hdef
  have hcoeff : ((2 * 1 + 0 * 1 : ℝ) / (2 ^ 2 + 0 ^ 2)) = 1 / 2 := by norm_num
  rw [hcoeff, vec2_smul] at hdef
  have hsub : InnerProductSpace.gramSchmidt ℝ exBasis2 1 =
      vec2 1 1 - vec2 (1 / 2 * 2) (1 / 2 * 0) :=
    eq_sub_of_add_eq hdef.symm
  rw [hsub, vec2_sub]
  have h1 : (1 : ℝ) - 1 / 2 * 2 = 0 := by norm_num
  have h2 : (1 : ℝ) - 1 / 2 * 0 = 1 := by norm_num
  rw [h1, h2]

lemma exBasis2_minGSNorm : minGSNorm exBasis2 (by decide) = 1 := by
  have h0 : ‖InnerProductSpace.gramSchmidt ℝ exBasis2 0‖ = 2 := by
    rw [exBasis2_gs0, ← Real.sqrt_sq (norm_nonneg _), norm_sq_vec2,
      show (2 : ℝ) ^ 2 + 0 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : ‖InnerProductSpace.gramSchmidt ℝ exBasis2 1‖ = 1 := by
    rw [exBasis2_gs1, ← Real.sqrt_sq (norm_nonneg _), norm_sq_vec2,
      show (0 : ℝ) ^ 2 + 1 ^ 2 = 1 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  apply le_antisymm
  · have hle := minGSNorm_le exBasis2 (by decide) 1
    rwa [h1] at hle
  · unfold minGSNorm
    rw [Finset.le_inf'_iff]
    intro i _
    fin_cases i
    · change 1 ≤ ‖InnerProductSpace.gramSchmidt ℝ exBasis2 0‖
      rw [h0]; norm_num
    · change 1 ≤ ‖InnerProductSpace.gramSchmidt ℝ exBasis2 1‖
      rw [h1]

lemma exBasis2_vec31_mem : vec2 3 1 ∈ MlweJ.lat exBasis2 := by
  have heq : vec2 3 1 = (1 : ℤ) • exBasis2 0 + (1 : ℤ) • exBasis2 1 := by
    rw [exBasis2_0, exBasis2_1, vec2_zsmul, vec2_zsmul, vec2_add]
    have h1 : (1 : ℝ) * 2 + 1 * 1 = 3 := by norm_num
    have h2 : (1 : ℝ) * 0 + 1 * 1 = 1 := by norm_num
    simp only [Int.cast_one, h1, h2]
  rw [heq]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-- Concrete evaluation of `np_babai` on `exBasis2 = ((2, 0), (1, 1))`: `vec2 3 1` lies in the
lattice at Euclidean distance `< 1 / 2` from `vec2 3.1 0.9`, yielding
`np exBasis2 (vec2 3.1 0.9) = vec2 3 1`. -/
theorem np_babai_nonvac :
    np exBasis2 (vec2 3.1 0.9) = vec2 3 1 := by
  refine np_babai exBasis2 exBasis2_indep (by decide) exBasis2_vec31_mem ?_
  rw [exBasis2_minGSNorm, vec2_sub]
  have hrad : (1 : ℝ) / (2 * (1 / 1)) = 1 / 2 := by norm_num
  rw [hrad]
  have hsq : ‖vec2 (3.1 - 3) (0.9 - 1)‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by
    rw [norm_sq_vec2]
    norm_num
  exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

lemma np_example_zero : np exBasis2 (vec2 0.9 0.4) = 0 := by
  unfold np
  rw [npRem_two]
  have hstep1 : npStep exBasis2 1 (vec2 0.9 0.4) = vec2 0.9 0.4 := by
    unfold npStep
    dsimp only
    rw [exBasis2_gs1, inner_vec2, norm_sq_vec2]
    have hc1 : (⌊(0.9 * 0 + 0.4 * 1 : ℝ) / (0 ^ 2 + 1 ^ 2) + 1 / 2⌋ : ℤ) = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hc1, zero_smul, sub_zero]
  rw [hstep1]
  have hstep0 : npStep exBasis2 0 (vec2 0.9 0.4) = vec2 0.9 0.4 := by
    unfold npStep
    dsimp only
    rw [exBasis2_gs0, inner_vec2, norm_sq_vec2]
    have hc0 : (⌊(0.9 * 2 + 0.4 * 0 : ℝ) / (2 ^ 2 + 0 ^ 2) + 1 / 2⌋ : ℤ) = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hc0, zero_smul, sub_zero]
  rw [hstep0, sub_self]

/-- Concrete two-dimensional instance `b = ((2, 0), (1, 1))` with orthogonalization
`((2, 0), (0, 1))`: `b` is linearly independent, `np b` satisfies `I_NP b`,
`np b (3.1, 0.9) = (3, 1)`, and `np b (0.9, 0.4) = 0`. -/
theorem np_example :
    LinearIndependent ℝ exBasis2 ∧
    I_NP exBasis2 (np exBasis2) ∧
    np exBasis2 (vec2 3.1 0.9) = vec2 3 1 ∧
    np exBasis2 (vec2 0.9 0.4) = 0 :=
  ⟨exBasis2_indep, np_spec exBasis2 exBasis2_indep, np_babai_nonvac, np_example_zero⟩

/-- Concrete one-dimensional basis `((1))` in `ℝ¹`. -/
noncomputable def exBasis1 : Fin 1 → En 1 := ![vec1 1]

lemma exBasis1_0 : exBasis1 0 = vec1 1 := by simp [exBasis1]

lemma exBasis1_indep : LinearIndependent ℝ exBasis1 := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 : (∑ j : Fin 1, c j • exBasis1 j) 0 = 0 := by rw [hc]; rfl
  rw [Fin.sum_univ_one, exBasis1_0] at h0
  simp only [PiLp.smul_apply, smul_eq_mul, vec1_0, mul_one] at h0
  intro i
  fin_cases i
  exact h0

lemma exBasis1_gs0 : InnerProductSpace.gramSchmidt ℝ exBasis1 0 = vec1 1 := by
  rw [InnerProductSpace.gramSchmidt_def]
  have hIio : Finset.Iio (0 : Fin 1) = ∅ := by ext i; simp
  rw [hIio, Finset.sum_empty, sub_zero, exBasis1_0]

/-- Boundary case for the vanishing radius: for `d = 1`, `b = ((1))`, and `t = (1/2)`,
`‖t‖ = (1/2) * ‖b~_i‖` for all `i`, while `np b t = (1) ≠ 0`, so the strict inequality in
the vanishing clause cannot be weakened to `≤`. -/
theorem np_not_zero_at_half :
    LinearIndependent ℝ exBasis1 ∧
    (∀ i, ‖vec1 (1 / 2)‖ = (1 / 2) * ‖InnerProductSpace.gramSchmidt ℝ exBasis1 i‖) ∧
    np exBasis1 (vec1 (1 / 2)) = vec1 1 ∧
    np exBasis1 (vec1 (1 / 2)) ≠ 0 := by
  have hnp : np exBasis1 (vec1 (1 / 2)) = vec1 1 := by
    unfold np
    rw [npRem_one]
    unfold npStep
    dsimp only
    rw [exBasis1_gs0, inner_vec1, norm_sq_vec1]
    have hc : (⌊((1 / 2 : ℝ) * 1) / 1 ^ 2 + 1 / 2⌋ : ℤ) = 1 :=
      Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hc, one_smul, exBasis1_0, sub_sub_cancel]
  refine ⟨exBasis1_indep, ?_, hnp, ?_⟩
  · intro i
    fin_cases i
    change ‖vec1 (1 / 2)‖ = (1 / 2) * ‖InnerProductSpace.gramSchmidt ℝ exBasis1 0‖
    rw [exBasis1_gs0, norm_vec1 (1 / 2) (by norm_num), norm_vec1 1 (by norm_num)]
    ring
  · rw [hnp]
    intro h0
    have hval := congrArg (fun v : En 1 => v 0) h0
    simp only [vec1_0, PiLp.zero_apply] at hval
    norm_num at hval

end U11N1
