import Mathlib
import CycA
import U12A1_Defs
import U12L19_Norm
import U12L19_RdLat
import U12A6_Hyp
import U12A6_Emb
import U12A6_Dec
import U12A6_Cor
import U12A6_Glue4

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# Non-vacuity and failing cases for `decode1_correct` and `decode_4dvd`

Concrete instances and counterexamples showing that every main theorem is non-vacuous and that
key hypotheses are necessary:
* `decode1_nonvac`: `c = 3`, `M = R = ℤ[ζ_3]` (`k = 1`), `t = 0`, `ϱ = 2/5` (`r = 4/25`):
  explicit canonical chain `0 < (0 × R) < X` of `X = R ⊕ R(0, 1)`, direct proofs of
  `IsCanonChain X C3`, `Cor112aAt/bAt/cAt/pAt`, `L105ImgAt/IdxAt/AddAt`, `2 ϱ / ν_3 < ndmin R`,
  and `decode1 CF ... = DecOut.list {0}` for any oracle `CF` from `CanonExists` and `CanonUnique`.
* `decode1_fail_radius`: `c = 3`, `M = ℤ[ζ_3]`, `t = 0`, `ϱ = 1`: `2 ϱ / ν_3 ≥ ndmin R` and
  seven points `0, ±1, ±ζ_3, ±ζ_3^2` lie within distance `1`, so no list equal to the ball has
  card at most `1`.
* `decode1_fail_irrational`: `ϱ = √2` has rational square `2`, whereas `ϱ = 2^(1/4)` does not
  have rational square (by irrationality of `√2`).
* `decode4_nonvac`: `Thm1114aSpecAt` instance on `ℤ[i] = ℤ[y]/(y^2 + 1)` (`c = 4`, `k = 1`,
  `ndmin = 1`) at `t = 0`, `ϱ = 1/3`, `J = 1`, together with restriction of `CycA.mod12`
  (`c = 12 = 2^2 * 3`, `k = 1`).
* `decode4_fail_radius`: on `ℤ[i]` at `t = 0`, `ϱ = 1`, `J = 1`, `v_1 * ϱ ≥ ndmin` and five
  points `(0, 0), (±1, 0), (0, ±1)` lie within distance `1`.
-/

open CycA U12A1 Polynomial Algebra NumberField Matrix

namespace U12A6

/-! ### Explicit arithmetic of `ℚ(ζ_3)` and `ℤ[ζ_3]` -/

section Cyclo3

abbrev K3 : Type := CyclotomicField 3 ℚ
abbrev R3 : Type := 𝓞 K3

instance : NeZero (3 : ℕ) := ⟨by norm_num⟩
instance : IsCyclotomicExtension {3} ℚ K3 := CyclotomicField.isCyclotomicExtension 3 ℚ

noncomputable def z3 : K3 := IsCyclotomicExtension.zeta 3 ℚ K3
noncomputable def hz3 : IsPrimitiveRoot z3 3 := IsCyclotomicExtension.zeta_spec 3 ℚ K3
noncomputable def z3R : R3 := zetaR 3 K3

lemma totient_three : Nat.totient 3 = 2 := by decide

lemma z3_sq_add : z3 ^ 2 + z3 + 1 = 0 := by
  have hr := hz3.isRoot_cyclotomic (by norm_num : 0 < 3)
  rw [Polynomial.cyclotomic_three] at hr
  simpa [Polynomial.IsRoot] using hr

lemma form3_one_one : U12L19.form 3 K3 1 1 = 1 := form_one_one 3 K3

lemma form3_z3_z3 : U12L19.form 3 K3 z3 z3 = 1 := by
  have h := form_mul_root 3 K3 hz3.pow_eq_one 1 1
  simpa [form3_one_one] using h

lemma form3_z3_one : U12L19.form 3 K3 z3 1 = -1 / 2 := by
  have hsum : U12L19.form 3 K3 (z3 ^ 2 + z3 + 1) 1 = 0 := by
    rw [z3_sq_add]; simp [U12L19.form]
  rw [form_add_left, form_add_left, form3_one_one] at hsum
  have hsq : U12L19.form 3 K3 (z3 ^ 2) 1 = U12L19.form 3 K3 z3 1 := by
    have h1 := form_mul_root 3 K3 hz3.pow_eq_one (z3 ^ 2) 1
    have hcube : z3 * z3 ^ 2 = 1 := by
      have : z3 * z3 ^ 2 = z3 ^ 3 := by ring
      rw [this, hz3.pow_eq_one]
    rw [hcube, mul_one, U12L19.form_symm] at h1
    exact h1.symm
  rw [hsq] at hsum
  linarith

lemma form3_one_z3 : U12L19.form 3 K3 1 z3 = -1 / 2 := by
  rw [U12L19.form_symm, form3_z3_one]

/-- Integral power basis `{1, ζ_3}` of `R3 = 𝓞 (CyclotomicField 3 ℚ)` indexed by `Fin 2`. -/
noncomputable def bR3 : Module.Basis (Fin 2) ℤ R3 :=
  hz3.integralPowerBasis.basis.reindex
    (finCongr (by rw [IsPrimitiveRoot.integralPowerBasis_dim]; exact totient_three))

lemma bR3_zero_coe : ((bR3 0 : R3) : K3) = 1 := by
  simp [bR3, PowerBasis.coe_basis]

lemma bR3_one_coe : ((bR3 1 : R3) : K3) = z3 := by
  have h1 : bR3 1 = hz3.integralPowerBasis.gen := by
    simp [bR3, PowerBasis.coe_basis]
  rw [h1, IsPrimitiveRoot.integralPowerBasis_gen]
  rfl

lemma bR3_zero_eq : bR3 0 = 1 := Subtype.ext bR3_zero_coe
lemma bR3_one_eq : bR3 1 = z3R := Subtype.ext bR3_one_coe

lemma R3_coe_repr (x : R3) :
    (x : K3) = (bR3.repr x 0 : ℤ) • (1 : K3) + (bR3.repr x 1 : ℤ) • z3 := by
  have h := congrArg (algebraMap R3 K3) (bR3.sum_repr x)
  rw [Fin.sum_univ_two] at h
  simp only [map_add, map_zsmul] at h
  change (bR3.repr x 0 : ℤ) • ((bR3 0 : R3) : K3) + (bR3.repr x 1 : ℤ) • ((bR3 1 : R3) : K3) =
    (x : K3) at h
  rw [bR3_zero_coe, bR3_one_coe] at h
  exact h.symm

lemma form3_R3_self (x : R3) :
    U12L19.form 3 K3 (x : K3) (x : K3) =
      (bR3.repr x 0 : ℚ) ^ 2 - (bR3.repr x 0 : ℚ) * (bR3.repr x 1 : ℚ) +
        (bR3.repr x 1 : ℚ) ^ 2 := by
  rw [R3_coe_repr x]
  rw [form_add_left, form_add_right, form_add_right]
  simp only [form_zsmul_left', form_zsmul_right', form3_one_one, form3_z3_z3, form3_z3_one,
    form3_one_z3]
  ring

/-- Every nonzero element of `ℤ[ζ_3]` has squared norm at least `1`. -/
theorem form3_R3_ge_one (x : R3) (hx : x ≠ 0) :
    (1 : ℚ) ≤ U12L19.form 3 K3 (x : K3) (x : K3) := by
  rw [form3_R3_self]
  set a : ℤ := bR3.repr x 0
  set b : ℤ := bR3.repr x 1
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push_neg at h
    have ha : bR3.repr x 0 = 0 := h.1
    have hb : bR3.repr x 1 = 0 := h.2
    apply hx
    rw [← bR3.sum_repr x, Fin.sum_univ_two, ha, hb]
    simp
  have hint : (1 : ℤ) ≤ a ^ 2 - a * b + b ^ 2 := by
    have hpos : (0 : ℤ) < a ^ 2 - a * b + b ^ 2 := by
      rcases hab with ha | hb
      · nlinarith [sq_nonneg (2 * b - a), sq_pos_of_ne_zero ha]
      · nlinarith [sq_nonneg (2 * a - b), sq_pos_of_ne_zero hb]
    omega
  exact_mod_cast hint

/-- Exact fourth power of `ν_3`: `ν_3^4 = 3/4`. -/
theorem nu3_pow_four : (CycC.nu 3) ^ 4 = 3 / 4 := by
  have h := detSq_ringLat_top 3 K3 1 one_pos
  rw [totient_three] at h
  have hdet : detSq (ringLat 3 K3 1 one_pos) ⊤ = 3 / 4 := by
    let bTop : Module.Basis (Fin 2) ℤ (⊤ : Submodule ℤ (ringLat 3 K3 1 one_pos).Λ) :=
      bR3.map (Submodule.topEquiv (R := ℤ) (M := R3)).symm
    rw [detSq_eq (ringLat 3 K3 1 one_pos) ⊤ bTop, Matrix.det_fin_two]
    have h00 : (ringLat 3 K3 1 one_pos).B (bTop 0) (bTop 0) = 1 := by
      change 1 * U12L19.form 3 K3 ((bR3 0 : R3) : K3) ((bR3 0 : R3) : K3) = 1
      rw [bR3_zero_coe, form3_one_one, mul_one]
    have h11 : (ringLat 3 K3 1 one_pos).B (bTop 1) (bTop 1) = 1 := by
      change 1 * U12L19.form 3 K3 ((bR3 1 : R3) : K3) ((bR3 1 : R3) : K3) = 1
      rw [bR3_one_coe, form3_z3_z3, mul_one]
    have h01 : (ringLat 3 K3 1 one_pos).B (bTop 0) (bTop 1) = -1 / 2 := by
      change 1 * U12L19.form 3 K3 ((bR3 0 : R3) : K3) ((bR3 1 : R3) : K3) = -1 / 2
      rw [bR3_zero_coe, bR3_one_coe, form3_one_z3, one_mul]
    have h10 : (ringLat 3 K3 1 one_pos).B (bTop 1) (bTop 0) = -1 / 2 := by
      change 1 * U12L19.form 3 K3 ((bR3 1 : R3) : K3) ((bR3 0 : R3) : K3) = -1 / 2
      rw [bR3_one_coe, bR3_zero_coe, form3_z3_one, one_mul]
    simp only [Matrix.of_apply, h00, h11, h01, h10]
    push_cast
    norm_num
  rw [hdet] at h
  push_cast at h
  norm_num at h
  linarith

lemma nu3_pos : 0 < CycC.nu 3 := nu_pos_uncond 3

lemma nu3_lt_one : CycC.nu 3 < 1 := by
  by_contra h
  push_neg at h
  have h1 : (1 : ℝ) ≤ (CycC.nu 3) ^ 4 := one_le_pow₀ h
  linarith [nu3_pow_four]

lemma nu3_le_one : CycC.nu 3 ≤ 1 := nu3_lt_one.le

/-- Helper: `detSq L W = L.B u u` for a rank-1 sublattice `W` with basis vector `u`. -/
lemma detSq_of_rk_one (L : EucLat) (W : Submodule ℤ L.Λ) (hW : rkL L W = 1) :
    ∃ u : W, u ≠ 0 ∧ detSq L W = ((L.B u.1 u.1 : ℚ) : ℝ) := by
  let b := (Module.finBasis ℤ W).reindex (finCongr hW)
  refine ⟨b 0, b.ne_zero 0, ?_⟩
  rw [detSq_eq L W b, Matrix.det_fin_one]
  simp only [Matrix.of_apply]
  exact abs_of_nonneg (Rat.cast_nonneg.mpr (B_self_nonneg L (b 0).1))

/-- Concrete rank-1 module lattice `M3 = R3` (`k = 1`, `wt = 1`). -/
noncomputable abbrev M3 : Submodule R3 (Fin 1 → R3) := ⊤
def wt3 : Fin 1 → ℚ := fun _ => 1
lemma hwt3 : ∀ i : Fin 1, (0 : ℚ) < wt3 i := fun _ => one_pos
lemma hr3 : (0 : ℚ) < 4 / 25 := by norm_num

noncomputable abbrev L3 : EucLat := subLat 3 K3 1 M3 wt3 hwt3
noncomputable abbrev X3 : EucLat := embLat 3 K3 1 M3 wt3 hwt3 0 (4 / 25) hr3
noncomputable abbrev P3 : EucLat := ringLat 3 K3 (4 / 25) hr3

/-- Integral basis of `P3.Λ` (retyped copy of `bR3` so `P3.Λ` matches at implicit transparency). -/
noncomputable def bP3 : Module.Basis (Fin 2) ℤ P3.Λ := bR3

lemma M3_finrank : Module.finrank ℤ ↥M3 = 1 * Nat.totient 3 := by
  have e : ↥M3 ≃ₗ[ℤ] R3 :=
    (Submodule.topEquiv (R := R3) (M := Fin 1 → R3)).restrictScalars ℤ |>.trans
      (LinearEquiv.funUnique (Fin 1) ℤ R3)
  rw [LinearEquiv.finrank_eq e, NumberField.RingOfIntegers.rank,
    IsCyclotomicExtension.Rat.finrank 3 K3, one_mul]

/-- `L3` is isometric to `ringLat 3 K3 1 one_pos`. -/
noncomputable def L3EquivRing : L3.Λ ≃ₗ[ℤ] (ringLat 3 K3 1 one_pos).Λ :=
  (Submodule.topEquiv (R := R3) (M := Fin 1 → R3)).restrictScalars ℤ |>.trans
    (LinearEquiv.funUnique (Fin 1) ℤ R3)

lemma L3EquivRing_isom (x y : L3.Λ) :
    (ringLat 3 K3 1 one_pos).B (L3EquivRing x) (L3EquivRing y) = L3.B x y := by
  change 1 * U12L19.form 3 K3 (x.1 0 : K3) (y.1 0 : K3) =
    ∑ i : Fin 1, (1 : ℚ) * U12L19.form 3 K3 (x.1 i : K3) (y.1 i : K3)
  simp

lemma detSq_L3_top : detSq L3 ⊤ = 3 / 4 := by
  have h1 := detSq_map_isom L3EquivRing.toLinearMap L3EquivRing_isom ⊤
  rw [Submodule.map_top, LinearMap.range_eq_top.mpr L3EquivRing.surjective] at h1
  rw [← h1, detSq_ringLat_top 3 K3 1 one_pos, totient_three]
  rw [show 2 * 2 = 4 by norm_num, nu3_pow_four]
  push_cast
  norm_num

lemma rkL_L3_top : rkL L3 ⊤ = 2 := by
  rw [rkL_top]; exact M3_finrank.trans (by rw [totient_three])

lemma nd_L3_top : nd L3 ⊤ = CycC.nu 3 := by
  have h1 := nd_map_isom L3EquivRing.toLinearMap L3EquivRing_isom ⊤
  rw [Submodule.map_top, LinearMap.range_eq_top.mpr L3EquivRing.surjective] at h1
  rw [← h1, nd_ringLat_top 3 K3 1 one_pos, Rat.cast_one, Real.sqrt_one, one_mul]

/-- `ndmin L3 = ν_3` (direct proof of semistability of `ℤ[ζ_3]`). -/
theorem ndmin_L3 : ndmin L3 = CycC.nu 3 := by
  have htop_ne : (⊤ : Submodule ℤ L3.Λ) ≠ ⊥ := by
    intro hbot
    have h0 := rkL_L3_top
    rw [hbot, rkL_bot] at h0
    norm_num at h0
  apply le_antisymm
  · rw [← nd_L3_top]
    exact ndmin_le_nd L3 ⊤ htop_ne
  · haveI : Nonempty {W : Submodule ℤ L3.Λ // W ≠ ⊥} := ⟨⟨⊤, htop_ne⟩⟩
    apply le_ciInf
    rintro ⟨W, hWne⟩
    have hpos : 0 < rkL L3 W := rkL_pos_of_ne_bot L3 W hWne
    have hle : rkL L3 W ≤ 2 := by
      rw [← rkL_L3_top, rkL_top]
      exact Submodule.finrank_le W
    have hcases : rkL L3 W = 1 ∨ rkL L3 W = 2 := by omega
    rcases hcases with h1 | h2
    · obtain ⟨u, hu_ne, hdet⟩ := detSq_of_rk_one L3 W h1
      have hge1 : (1 : ℝ) ≤ detSq L3 W := by
        rw [hdet]
        have hx0 : u.1.1 0 ≠ 0 := by
          intro h0
          apply hu_ne
          apply Subtype.ext; apply Subtype.ext; funext i
          rw [Fin.eq_zero i]; exact h0
        have hB : L3.B u.1 u.1 = U12L19.form 3 K3 (u.1.1 0 : K3) (u.1.1 0 : K3) := by
          change ∑ i : Fin 1, (1 : ℚ) * U12L19.form 3 K3 (u.1.1 i : K3) (u.1.1 i : K3) = _
          simp
        rw [hB]
        exact_mod_cast form3_R3_ge_one (u.1.1 0) hx0
      have hnd_ge : 1 ≤ nd L3 W := by
        rw [nd, h1]
        exact Real.one_le_rpow hge1 (by positivity)
      exact nu3_le_one.trans hnd_ge
    · have hdet_le : detSq L3 ⊤ ≤ detSq L3 W := l105Idx_proved L3 W ⊤ le_top (by rw [h2, rkL_L3_top])
      rw [← nd_L3_top, nd, nd, h2, rkL_L3_top]
      exact Real.rpow_le_rpow (detSq_pos L3 ⊤).le hdet_le (by positivity)

/-- Numeric radius condition for `ϱ = 2/5`: `2 * (2/5) / ν_3 < ν_3 = ndmin L3`. -/
theorem radius_lt_ndmin_L3 : 2 * (2 / 5 : ℝ) / CycC.nu 3 < ndmin L3 := by
  rw [ndmin_L3, div_lt_iff₀ nu3_pos]
  have hsq : (2 * (2 / 5 : ℝ)) ^ 2 < (CycC.nu 3 * CycC.nu 3) ^ 2 := by
    have h4 : (CycC.nu 3 * CycC.nu 3) ^ 2 = (CycC.nu 3) ^ 4 := by ring
    rw [h4, nu3_pow_four]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg nu3_pos.le nu3_pos.le) hsq

/-! ### Explicit canonical chain of `X3 = R3 ⊕ (2/5) R3` -/

/-- `P3 = ringLat 3 K3 (4/25)` embeds isometrically onto `X3Right`. -/
noncomputable def P3ToX3 : P3.Λ →ₗ[ℤ] X3.Λ :=
  (embEquiv K3 1 M3 0).toLinearMap.comp (LinearMap.inr ℤ ↥M3 R3)

/-- The right factor `0 × R3` inside `X3`. -/
noncomputable def X3Right : Submodule ℤ X3.Λ :=
  LinearMap.range P3ToX3

/-- The left factor `R3 × 0` inside `X3`. -/
noncomputable def X3Left : Submodule ℤ X3.Λ :=
  LinearMap.range (embIncl 3 K3 1 M3 wt3 hwt3 0 (4 / 25) hr3)

lemma mem_X3Right_iff (v : X3.Λ) : v ∈ X3Right ↔ v.1.1 = 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    change (embEquiv K3 1 M3 0 (0, a)).1.1 = 0
    rw [embEquiv_apply]
    ext i
    simp
  · intro hv
    refine ⟨zProj 3 K3 1 M3 wt3 hwt3 0 (4 / 25) hr3 v, ?_⟩
    apply Subtype.ext
    change (embEquiv K3 1 M3 0 (0, zProj 3 K3 1 M3 wt3 hwt3 0 (4 / 25) hr3 v)).1 = v.1
    rw [embEquiv_apply]
    apply Prod.ext
    · ext i
      change (((0 : ↥M3).1 i : R3) : K3) +
          ((zProj 3 K3 1 M3 wt3 hwt3 0 (4 / 25) hr3 v : R3) : K3) * 0 = v.1.1 i
      have h0 : (((0 : ↥M3).1 i : R3) : K3) = 0 := map_zero (algebraMap R3 K3)
      rw [h0, mul_zero, add_zero]
      exact (congr_fun hv i).symm
    · exact zProj_coe 3 K3 1 M3 wt3 hwt3 0 (4 / 25) hr3 v

lemma mem_X3Left_iff (v : X3.Λ) : v ∈ X3Left ↔ v.1.2 = 0 := by
  rw [X3Left, range_embIncl, LinearMap.mem_ker]
  constructor
  · intro h; rw [← zProj_coe 3 K3 1 M3 wt3 hwt3 0 (4 / 25) hr3 v, h]; rfl
  · intro h
    have hz : ((zProj 3 K3 1 M3 wt3 hwt3 0 (4 / 25) hr3 v : 𝓞 K3) : K3) = ((0 : 𝓞 K3) : K3) := by
      rw [zProj_coe, h]; rfl
    exact Subtype.ext hz

lemma X3_disj : X3Left ⊓ X3Right = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rcases Submodule.mem_inf.mp hv with ⟨hL, hR⟩
  rw [mem_X3Left_iff] at hL
  rw [mem_X3Right_iff] at hR
  apply Subtype.ext
  exact Prod.ext hR hL

lemma X3_orth : ∀ a ∈ X3Left, ∀ b ∈ X3Right, X3.B a b = 0 := by
  intro a ha b hb
  rw [mem_X3Left_iff] at ha
  rw [mem_X3Right_iff] at hb
  change (∑ i : Fin 1, wt3 i * U12L19.form 3 K3 (a.1.1 i) (b.1.1 i)) +
      (4 / 25 : ℚ) * U12L19.form 3 K3 a.1.2 b.1.2 = 0
  rw [ha, hb]
  simp [U12L19.form]

lemma X3_sup_eq_top : X3Left ⊔ X3Right = ⊤ := by
  rw [_root_.eq_top_iff]
  intro v _
  let v' : ↥(embSub K3 1 M3 0) := v
  set p := (embEquiv K3 1 M3 0).symm v'
  have hv' : v' = embEquiv K3 1 M3 0 (p.1, 0) + embEquiv K3 1 M3 0 (0, p.2) := by
    rw [← map_add]
    have : (p.1, (0 : R3)) + ((0 : ↥M3), p.2) = p := Prod.ext (add_zero _) (zero_add _)
    rw [this, LinearEquiv.apply_symm_apply]
  have hv : v = embIncl 3 K3 1 M3 wt3 hwt3 0 (4 / 25) hr3 p.1 + P3ToX3 p.2 := hv'
  rw [hv]
  exact Submodule.add_mem_sup ⟨p.1, rfl⟩ ⟨p.2, rfl⟩

lemma P3ToX3_isom (a b : P3.Λ) : X3.B (P3ToX3 a) (P3ToX3 b) = P3.B a b := by
  let a' : R3 := a
  let b' : R3 := b
  change (∑ i : Fin 1, (1 : ℚ) * U12L19.form 3 K3 ((embEquiv K3 1 M3 0 (0, a')).1.1 i)
        ((embEquiv K3 1 M3 0 (0, b')).1.1 i)) +
      (4 / 25 : ℚ) * U12L19.form 3 K3 (embEquiv K3 1 M3 0 (0, a')).1.2 (embEquiv K3 1 M3 0 (0, b')).1.2 =
    (4 / 25 : ℚ) * U12L19.form 3 K3 (a' : K3) (b' : K3)
  rw [embEquiv_apply, embEquiv_apply]
  have h0 : ∀ i : Fin 1, (((0 : ↥M3).1 i : R3) : K3) = 0 := fun _ => map_zero (algebraMap R3 K3)
  simp only [h0, mul_zero, add_zero]
  have hf0 : U12L19.form 3 K3 0 0 = 0 := by simp [U12L19.form]
  simp [hf0]

lemma detSq_X3Right : detSq X3 X3Right = (4 / 25 : ℝ) ^ 2 * (3 / 4) := by
  have h := detSq_map_isom P3ToX3 P3ToX3_isom ⊤
  rw [Submodule.map_top] at h
  change detSq X3 X3Right = detSq P3 ⊤ at h
  rw [h, detSq_ringLat_top 3 K3 (4 / 25) hr3, totient_three, show 2 * 2 = 4 by norm_num, nu3_pow_four]
  push_cast
  norm_num

lemma rkL_X3Right : rkL X3 X3Right = 2 := by
  have h := rkL_map_isom P3ToX3 P3ToX3_isom ⊤
  rw [Submodule.map_top] at h
  change rkL X3 X3Right = rkL P3 ⊤ at h
  rw [h, rkL_ringLat_top 3 K3 (4 / 25) hr3, totient_three]

lemma nd_X3Right : nd X3 X3Right = (2 / 5 : ℝ) * CycC.nu 3 := by
  have h := nd_map_isom P3ToX3 P3ToX3_isom ⊤
  rw [Submodule.map_top] at h
  change nd X3 X3Right = nd P3 ⊤ at h
  rw [h, nd_ringLat_top 3 K3 (4 / 25) hr3]
  have hsq : Real.sqrt ((4 / 25 : ℚ) : ℝ) = 2 / 5 := by
    rw [show ((4 / 25 : ℚ) : ℝ) = (2 / 5 : ℝ) ^ 2 by push_cast; norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsq]

lemma detSq_X3Left : detSq X3 X3Left = 3 / 4 := by
  have h := detSq_map_isom (embIncl 3 K3 1 M3 wt3 hwt3 0 (4 / 25) hr3)
    (embIncl_isom 3 K3 1 M3 wt3 hwt3 0 (4 / 25) hr3) ⊤
  rw [Submodule.map_top] at h
  change detSq X3 X3Left = detSq L3 ⊤ at h
  rw [h, detSq_L3_top]

lemma rkL_X3Left : rkL X3 X3Left = 2 := by
  have h := rkL_map_isom (embIncl 3 K3 1 M3 wt3 hwt3 0 (4 / 25) hr3)
    (embIncl_isom 3 K3 1 M3 wt3 hwt3 0 (4 / 25) hr3) ⊤
  rw [Submodule.map_top] at h
  change rkL X3 X3Left = rkL L3 ⊤ at h
  rw [h, rkL_L3_top]

lemma detSq_X3_top : detSq X3 ⊤ = detSq X3 X3Left * detSq X3 X3Right := by
  rw [← X3_sup_eq_top]
  exact (detSq_sup_of_orth X3 X3Left X3Right X3_disj X3_orth).1

lemma rkL_X3_top : rkL X3 ⊤ = 4 := by
  rw [← X3_sup_eq_top, (detSq_sup_of_orth X3 X3Left X3Right X3_disj X3_orth).2,
    rkL_X3Left, rkL_X3Right]

lemma ndQ_X3Right_top : ndQ X3 X3Right ⊤ = CycC.nu 3 := by
  rw [ndQ, detSq_X3_top, mul_div_cancel_right₀ _ (detSq_pos X3 X3Right).ne',
    detSq_X3Left, rkL_X3_top, rkL_X3Right]
  have h4 : (3 / 4 : ℝ) = (CycC.nu 3) ^ 4 := nu3_pow_four.symm
  rw [h4, ← Real.rpow_natCast, ← Real.rpow_mul nu3_pos.le]
  have hexp : ((4 : ℕ) : ℝ) * (1 / (2 * (((4 : ℕ) : ℝ) - ((2 : ℕ) : ℝ)))) = 1 := by norm_num
  rw [hexp, Real.rpow_one]

/-- Explicit canonical chain `0 < (0 × R3) < X3` of `X3`. -/
noncomputable def C3 : Chain X3 where
  s := 2
  X := fun i => if i = 0 then ⊥ else if i = 1 then X3Right else ⊤

lemma isPrim_X3Right : IsPrim X3Right := by
  intro v ⟨n, hn, hnv⟩
  rw [mem_X3Right_iff] at hnv ⊢
  ext i
  have hi : (n : ℕ) • v.1.1 i = 0 := congr_fun hnv i
  rw [nsmul_eq_mul] at hi
  exact (mul_eq_zero.mp hi).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

lemma isPrim_bot (L : EucLat) : IsPrim (⊥ : Submodule ℤ L.Λ) := by
  intro x ⟨n, hn, hnx⟩
  have hzn : (n : ℤ) • x = 0 := by simpa [natCast_zsmul] using hnx
  haveI : Module.IsTorsionFree ℤ L.Λ := inferInstance
  exact (smul_eq_zero.mp hzn).resolve_left (Int.natCast_ne_zero.mpr hn.ne')

lemma semistable_bot_X3Right : SemistableQ X3 ⊥ X3Right := by
  intro U hbotU hUR
  rw [ndQ_bot, ndQ_bot, nd_X3Right]
  have hU_ne : U ≠ ⊥ := hbotU.ne'
  have hpos : 0 < rkL X3 U := rkL_pos_of_ne_bot X3 U hU_ne
  have hle : rkL X3 U ≤ 2 := by
    have : Module.Finite ℤ ↥X3Right := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian X3Right)
    rw [← rkL_X3Right]; exact Submodule.finrank_mono hUR
  have hcases : rkL X3 U = 1 ∨ rkL X3 U = 2 := by omega
  rcases hcases with h1 | h2
  · obtain ⟨u, hu_ne, hdet⟩ := detSq_of_rk_one X3 U h1
    have huR : u.1 ∈ X3Right := hUR u.2
    rw [mem_X3Right_iff] at huR
    have ha_ne : zProj 3 K3 1 M3 wt3 hwt3 0 (4 / 25) hr3 u.1 ≠ 0 := by
      intro h0
      apply hu_ne
      apply Subtype.ext; apply Subtype.ext
      refine Prod.ext huR ?_
      rw [← zProj_coe 3 K3 1 M3 wt3 hwt3 0 (4 / 25) hr3 u.1, h0]; rfl
    have hge : (4 / 25 : ℝ) ≤ detSq X3 U := by
      rw [hdet]
      have hB : X3.B u.1 u.1 =
          (4 / 25 : ℚ) * U12L19.form 3 K3
            (zProj 3 K3 1 M3 wt3 hwt3 0 (4 / 25) hr3 u.1 : K3)
            (zProj 3 K3 1 M3 wt3 hwt3 0 (4 / 25) hr3 u.1 : K3) := by
        change wtNormSq 3 K3 wt3 u.1.1.1 + (4 / 25 : ℚ) * U12L19.form 3 K3 u.1.1.2 u.1.1.2 = _
        rw [huR, zProj_coe]
        simp [wtNormSq, U12L19.form]
      rw [hB]
      have h1q := form3_R3_ge_one _ ha_ne
      have hq : (4 / 25 : ℚ) ≤ (4 / 25 : ℚ) * U12L19.form 3 K3
          (zProj 3 K3 1 M3 wt3 hwt3 0 (4 / 25) hr3 u.1 : K3)
          (zProj 3 K3 1 M3 wt3 hwt3 0 (4 / 25) hr3 u.1 : K3) := by nlinarith
      rw [show (4 / 25 : ℝ) = ((4 / 25 : ℚ) : ℝ) by push_cast; norm_num]
      exact Rat.cast_le.mpr hq
    have hnd_ge : (2 / 5 : ℝ) ≤ nd X3 U := by
      rw [nd, h1, Nat.cast_one]
      have hsq : (2 / 5 : ℝ) = ((4 / 25 : ℝ)) ^ (1 / (2 * (1 : ℝ))) := by
        rw [show (4 / 25 : ℝ) = (2 / 5 : ℝ) ^ 2 by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]
        have hexp : ((2 : ℕ) : ℝ) * (1 / (2 * (1 : ℝ))) = 1 := by norm_num
        rw [hexp, Real.rpow_one]
      rw [hsq]
      exact Real.rpow_le_rpow (by norm_num) hge (by positivity)
    nlinarith [nu3_le_one]
  · have hdet_le : detSq X3 X3Right ≤ detSq X3 U :=
      l105Idx_proved X3 U X3Right hUR (by rw [h2, rkL_X3Right])
    rw [← nd_X3Right, nd, nd, h2, rkL_X3Right]
    exact Real.rpow_le_rpow (detSq_pos X3 X3Right).le hdet_le (by positivity)

lemma semistable_X3Right_top : SemistableQ X3 X3Right ⊤ := by
  intro U hRU _
  rw [ndQ_X3Right_top]
  haveI : Module.Finite ℤ ↥U := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian U)
  haveI : Module.Free ℤ ↥U := Module.free_of_finite_type_torsion_free'
  have hle4 : rkL X3 U ≤ 4 := by
    rw [← rkL_X3_top, rkL_top]; exact Submodule.finrank_le U
  -- Decompose `U = (U ⊓ X3Left) ⊔ X3Right` orthogonally.
  have hU_eq : U = (U ⊓ X3Left) ⊔ X3Right := by
    apply le_antisymm
    · intro v hvU
      have hv_top : v ∈ X3Left ⊔ X3Right := by rw [X3_sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hv_top with ⟨a, haL, b, hbR, rfl⟩
      have hbU : b ∈ U := hRU.le hbR
      have haU : a ∈ U := by
        have := U.sub_mem hvU hbU
        simpa using this
      exact Submodule.add_mem_sup ⟨haU, haL⟩ hbR
    · exact sup_le inf_le_left hRU.le
  have hdisj : (U ⊓ X3Left) ⊓ X3Right = ⊥ := by
    rw [eq_bot_iff]
    intro v ⟨⟨_, hvL⟩, hvR⟩
    have : v ∈ X3Left ⊓ X3Right := ⟨hvL, hvR⟩
    rwa [X3_disj] at this
  have horth : ∀ a ∈ U ⊓ X3Left, ∀ b ∈ X3Right, X3.B a b = 0 :=
    fun a ha b hb => X3_orth a ha.2 b hb
  have hUL_ne : U ⊓ X3Left ≠ ⊥ := by
    intro hbot
    rw [hbot, bot_sup_eq] at hU_eq
    exact hRU.ne' hU_eq
  have hUL_pos : 0 < rkL X3 (U ⊓ X3Left) := rkL_pos_of_ne_bot X3 (U ⊓ X3Left) hUL_ne
  have hsplit := detSq_sup_of_orth X3 (U ⊓ X3Left) X3Right hdisj horth
  rw [← hU_eq, rkL_X3Right] at hsplit
  have hcases : rkL X3 (U ⊓ X3Left) = 1 ∨ rkL X3 (U ⊓ X3Left) = 2 := by omega
  rcases hcases with h1 | h2
  · obtain ⟨u, hu_ne, hdet⟩ := detSq_of_rk_one X3 (U ⊓ X3Left) h1
    rcases u.2.2 with ⟨x, hx⟩
    have hx0 : x.1 0 ≠ 0 := by
      intro h0
      apply hu_ne
      apply Subtype.ext
      rw [← hx]
      have hxzero : x = 0 := by
        apply Subtype.ext; funext i; rw [Fin.eq_zero i]; exact h0
      simp [hxzero]
    have hge1 : (1 : ℝ) ≤ detSq X3 (U ⊓ X3Left) := by
      rw [hdet, ← hx, embIncl_isom]
      have hB : L3.B x x = U12L19.form 3 K3 (x.1 0 : K3) (x.1 0 : K3) := by
        change ∑ i : Fin 1, (1 : ℚ) * U12L19.form 3 K3 (x.1 i : K3) (x.1 i : K3) = _
        simp
      rw [hB]
      exact_mod_cast form3_R3_ge_one (x.1 0) hx0
    rw [ndQ, hsplit.1, mul_div_cancel_right₀ _ (detSq_pos X3 X3Right).ne', hsplit.2, h1, rkL_X3Right]
    have hexp : 0 ≤ (1 : ℝ) / (2 * (((1 + 2 : ℕ) : ℝ) - ((2 : ℕ) : ℝ))) := by norm_num
    exact nu3_le_one.trans (Real.one_le_rpow hge1 hexp)
  · have hrkU : rkL X3 U = 4 := by rw [hsplit.2, h2]
    have hdet_le : detSq X3 ⊤ ≤ detSq X3 U := l105Idx_proved X3 U ⊤ le_top (by rw [hrkU, rkL_X3_top])
    rw [← ndQ_X3Right_top, ndQ, ndQ, hrkU, rkL_X3_top, rkL_X3Right]
    apply Real.rpow_le_rpow (div_nonneg (detSq_pos X3 ⊤).le (detSq_pos X3 X3Right).le)
    · exact div_le_div_of_nonneg_right hdet_le (detSq_pos X3 X3Right).le
    · norm_num

/-- Direct proof that `C3 = (0 < X3Right < ⊤)` is a canonical chain of `X3`. -/
theorem isCanonChain_C3 : IsCanonChain X3 C3 := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro i hi
    change i < 2 at hi
    have hi2 : i = 0 ∨ i = 1 := by omega
    rcases hi2 with rfl | rfl
    · refine ⟨?_, isPrim_bot X3, semistable_bot_X3Right⟩
      change (⊥ : Submodule ℤ X3.Λ) < X3Right
      rw [bot_lt_iff_ne_bot]
      intro hbot
      have h2 := rkL_X3Right
      rw [hbot, rkL_bot] at h2
      norm_num at h2
    · refine ⟨?_, isPrim_X3Right, semistable_X3Right_top⟩
      change X3Right < ⊤
      rw [lt_top_iff_ne_top]
      intro htop
      have h2 := rkL_X3Right
      rw [htop, rkL_X3_top] at h2
      norm_num at h2
  · intro i hi
    change i + 2 ≤ 2 at hi
    have hi0 : i = 0 := by omega
    subst hi0
    change ndQ X3 ⊥ X3Right < ndQ X3 X3Right ⊤
    rw [ndQ_bot, nd_X3Right, ndQ_X3Right_top]
    nlinarith [nu3_pos]

/-- `Xle X3 C3 (√2 * 2/5) = X3Right`. -/
theorem Xle_C3_eq : Xle X3 C3 (Real.sqrt 2 * (2 / 5 : ℝ)) = X3Right := by
  have h1 : ndQ X3 (C3.X 0) (C3.X 1) ≤ Real.sqrt 2 * (2 / 5 : ℝ) := by
    change ndQ X3 ⊥ X3Right ≤ Real.sqrt 2 * (2 / 5 : ℝ)
    rw [ndQ_bot, nd_X3Right]
    have hsq : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    nlinarith [nu3_le_one]
  have h2 : Real.sqrt 2 * (2 / 5 : ℝ) < ndQ X3 (C3.X 1) (C3.X 2) := by
    change Real.sqrt 2 * (2 / 5 : ℝ) < ndQ X3 X3Right ⊤
    rw [ndQ_X3Right_top]
    have h4 : (Real.sqrt 2 * (2 / 5 : ℝ)) ^ 4 < (CycC.nu 3) ^ 4 := by
      have hsq : (Real.sqrt 2 * (2 / 5 : ℝ)) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 * (2 / 5 : ℝ) ^ 4 := by ring
      rw [hsq, Real.sq_sqrt (by norm_num), nu3_pow_four]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 4 nu3_pos.le h4
  have hge1 : 1 ≤ XleIdx X3 C3 (Real.sqrt 2 * (2 / 5 : ℝ)) :=
    le_XleIdx X3 C3 _ (by change 1 ≤ 2; omega : 1 ≤ C3.s) (Or.inr h1)
  have hle2 : XleIdx X3 C3 (Real.sqrt 2 * (2 / 5 : ℝ)) ≤ 2 := XleIdx_le X3 C3 _
  have hne2 : XleIdx X3 C3 (Real.sqrt 2 * (2 / 5 : ℝ)) ≠ 2 := by
    intro heq
    have hspec := XleIdx_spec X3 C3 (Real.sqrt 2 * (2 / 5 : ℝ))
    rw [heq] at hspec
    rcases hspec with h0 | hle
    · norm_num at h0
    · linarith
  have hidx : XleIdx X3 C3 (Real.sqrt 2 * (2 / 5 : ℝ)) = 1 := by omega
  unfold Xle
  rw [hidx]
  rfl

/-- Direct proofs of the pointwise fragments `Cor112aAt/bAt/cAt/pAt` at `X3, C3, √2 * 2/5`. -/
theorem cor112_at_X3 :
    Cor112aAt X3 C3 (Real.sqrt 2 * (2 / 5 : ℝ)) ∧
    Cor112bAt X3 C3 (Real.sqrt 2 * (2 / 5 : ℝ)) ∧
    Cor112cAt X3 C3 (Real.sqrt 2 * (2 / 5 : ℝ)) ∧
    Cor112pAt X3 C3 (Real.sqrt 2 * (2 / 5 : ℝ)) := by
  have hF : Xle X3 C3 (Real.sqrt 2 * (2 / 5 : ℝ)) = X3Right := Xle_C3_eq
  have hnorm_mem : ∀ v : X3.Λ, ((X3.B v v : ℚ) : ℝ) < 1 → v ∈ X3Right := by
    intro v hv
    rw [mem_X3Right_iff]
    let v' : ↥(embSub K3 1 M3 0) := v
    set p := (embEquiv K3 1 M3 0).symm v'
    have hv_eq : v' = embEquiv K3 1 M3 0 p := ((embEquiv K3 1 M3 0).apply_symm_apply v').symm
    have hv1 : v'.1.1 = fun i => (p.1.1 i : K3) := by
      rw [hv_eq, embEquiv_apply]; ext i; simp
    by_contra hne
    have hp0 : p.1.1 0 ≠ 0 := by
      intro h0
      apply hne
      change v'.1.1 = 0
      rw [hv1]; funext i; rw [Fin.eq_zero i, h0]; simp
    have hB_ge : (1 : ℚ) ≤ X3.B v v := by
      change (1 : ℚ) ≤ (∑ i : Fin 1, (1 : ℚ) * U12L19.form 3 K3 (v'.1.1 i) (v'.1.1 i)) +
        (4 / 25 : ℚ) * U12L19.form 3 K3 v'.1.2 v'.1.2
      rw [hv1, Fin.sum_univ_one, one_mul]
      have h1 := form3_R3_ge_one (p.1.1 0) hp0
      have h2 := mul_nonneg hr3.le (form_self_nonneg 3 K3 v'.1.2)
      linarith
    have hBr : (1 : ℝ) ≤ ((X3.B v v : ℚ) : ℝ) := by
      rw [← Rat.cast_one]; exact Rat.cast_le.mpr hB_ge
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Cor112aAt
    intro v hv
    rw [hF]
    apply hnorm_mem v
    have hlam2 : (Real.sqrt 2 * (2 / 5 : ℝ)) ^ 2 = 8 / 25 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith
  · -- Cor112bAt
    rw [Cor112bAt, hF, detSq_X3Right, rkL_X3Right]
    have hlam4 : (Real.sqrt 2 * (2 / 5 : ℝ)) ^ (2 * 2) = 64 / 625 := by
      have : (Real.sqrt 2 * (2 / 5 : ℝ)) ^ (2 * 2) = ((Real.sqrt 2) ^ 2) ^ 2 * (2 / 5 : ℝ) ^ 4 := by ring
      rw [this, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hlam4]
    norm_num
  · -- Cor112cAt
    intro g hg
    rw [hF]
    have hmap_le : ∀ (h : X3.Λ ≃ₗ[ℤ] X3.Λ), (∀ x y, X3.B (h x) (h y) = X3.B x y) →
        X3Right.map h.toLinearMap ≤ X3Right := by
      intro h hh
      rintro _ ⟨v, hv, rfl⟩
      rcases hv with ⟨a, rfl⟩
      have ha_eq : a = (bP3.repr a 0) • bP3 0 + (bP3.repr a 1) • bP3 1 := by
        have hsum := (bP3.sum_repr a).symm
        rw [Fin.sum_univ_two] at hsum
        exact hsum
      have hgen : ∀ j : Fin 2, h (P3ToX3 (bP3 j)) ∈ X3Right := by
        intro j
        apply hnorm_mem
        rw [hh, P3ToX3_isom]
        have hBj : P3.B (bP3 j) (bP3 j) = 4 / 25 := by
          fin_cases j
          · change (4 / 25 : ℚ) * U12L19.form 3 K3 ((bR3 0 : R3) : K3) ((bR3 0 : R3) : K3) = 4 / 25
            rw [bR3_zero_coe, form3_one_one, mul_one]
          · change (4 / 25 : ℚ) * U12L19.form 3 K3 ((bR3 1 : R3) : K3) ((bR3 1 : R3) : K3) = 4 / 25
            rw [bR3_one_coe, form3_z3_z3, mul_one]
        rw [hBj]; push_cast; norm_num
      have hpa : h (P3ToX3 a) =
          (bP3.repr a 0) • h (P3ToX3 (bP3 0)) + (bP3.repr a 1) • h (P3ToX3 (bP3 1)) := by
        conv_lhs => rw [ha_eq]
        simp only [map_add, map_zsmul]
      change h (P3ToX3 a) ∈ X3Right
      rw [hpa]
      exact X3Right.add_mem (X3Right.smul_mem _ (hgen 0)) (X3Right.smul_mem _ (hgen 1))
    apply le_antisymm (hmap_le g hg)
    intro v hv
    have hgsymm_iso : ∀ x y, X3.B (g.symm x) (g.symm y) = X3.B x y := fun x y => by
      have := hg (g.symm x) (g.symm y)
      simpa using this.symm
    have hmem : g.symm v ∈ X3Right := hmap_le g.symm hgsymm_iso ⟨v, hv, rfl⟩
    exact ⟨g.symm v, hmem, g.apply_symm_apply v⟩
  · -- Cor112pAt
    rw [Cor112pAt, hF]
    exact isPrim_X3Right

/-- Elementary 2x2 determinant monotonicity for rank-2 lattices, proving `L105ImgAt` for
`subEuc X3 X3Right → P3`. -/
theorem l105Img_at_X3Right : L105ImgAt (subEuc X3 X3Right) P3 := by
  intro f hf
  let L := subEuc X3 X3Right
  have hrkL : rkL L ⊤ = 2 := by rw [rkL_subEuc_top, rkL_X3Right]
  have hrk_sum := finrank_ker_add_finrank_range f
  rw [hrkL] at hrk_sum
  change rkL L (LinearMap.ker f) + rkL P3 (LinearMap.range f) = 2 at hrk_sum
  have hcases : rkL L (LinearMap.ker f) = 0 ∨ rkL L (LinearMap.ker f) = 1 ∨
      rkL L (LinearMap.ker f) = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · -- ker f = ⊥, f injective, rank 2
    have hker_bot : LinearMap.ker f = ⊥ := by
      by_contra hne
      have hpos : 0 < rkL L (LinearMap.ker f) := rkL_pos_of_ne_bot L (LinearMap.ker f) hne
      omega
    rw [hker_bot, detSq_bot, div_one]
    have hf_inj : Function.Injective f := LinearMap.ker_eq_bot.mp hker_bot
    let b0 : Module.Basis (Fin 2) ℤ L.Λ :=
      (Module.finBasis ℤ L.Λ).reindex (finCongr (by rw [← rkL_top, hrkL]))
    let bTop : Module.Basis (Fin 2) ℤ (⊤ : Submodule ℤ L.Λ) := b0.map Submodule.topEquiv.symm
    let eR : L.Λ ≃ₗ[ℤ] ↥(LinearMap.range f) := LinearEquiv.ofInjective f hf_inj
    let bR : Module.Basis (Fin 2) ℤ (LinearMap.range f) := b0.map eR
    rw [detSq_eq L ⊤ bTop, detSq_eq P3 (LinearMap.range f) bR, Matrix.det_fin_two, Matrix.det_fin_two]
    set a11 : ℚ := P3.B (f (b0 0)) (f (b0 0))
    set a12 : ℚ := P3.B (f (b0 0)) (f (b0 1))
    set a22 : ℚ := P3.B (f (b0 1)) (f (b0 1))
    set b11 : ℚ := L.B (b0 0) (b0 0)
    set b12 : ℚ := L.B (b0 0) (b0 1)
    set b22 : ℚ := L.B (b0 1) (b0 1)
    have hsymA : P3.B (f (b0 1)) (f (b0 0)) = a12 := P3.symm _ _
    have hsymB : L.B (b0 1) (b0 0) = b12 := L.symm _ _
    have ha11 : 0 < a11 := P3.pos _ (fun hz => b0.ne_zero 0 (hf_inj (by simpa using hz)))
    have hposA : 0 < a11 * a22 - a12 ^ 2 := by
      have hli : LinearIndependent ℤ (fun i => f (b0 i)) := b0.linearIndependent.map' f hker_bot
      have hpd := (gramMat_posDef P3 _ hli).det_pos
      rw [Matrix.det_fin_two] at hpd
      simpa [gramMat, a11, a12, a22, hsymA, sq] using hpd
    have hposB : 0 < b11 * b22 - b12 ^ 2 := by
      have hpd := (gramMat_posDef L _ b0.linearIndependent).det_pos
      rw [Matrix.det_fin_two] at hpd
      simpa [gramMat, b11, b12, b22, hsymB, sq] using hpd
    set c11 : ℚ := b11 - a11
    set c12 : ℚ := b12 - a12
    set c22 : ℚ := b22 - a22
    have hquad : ∀ m n : ℤ, 0 ≤ (m : ℚ) ^ 2 * c11 + 2 * (m : ℚ) * (n : ℚ) * c12 + (n : ℚ) ^ 2 * c22 := by
      intro m n
      have hmn := hf (m • b0 0 + n • b0 1)
      have hL_eval : L.B (m • b0 0 + n • b0 1) (m • b0 0 + n • b0 1) =
          (m : ℚ) ^ 2 * b11 + 2 * (m : ℚ) * (n : ℚ) * b12 + (n : ℚ) ^ 2 * b22 := by
        simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, zsmul_eq_mul,
          b11, b12, b22, hsymB]
        ring
      have hP_eval : P3.B (f (m • b0 0 + n • b0 1)) (f (m • b0 0 + n • b0 1)) =
          (m : ℚ) ^ 2 * a11 + 2 * (m : ℚ) * (n : ℚ) * a12 + (n : ℚ) ^ 2 * a22 := by
        simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, zsmul_eq_mul,
          a11, a12, a22, hsymA]
        ring
      rw [hL_eval, hP_eval] at hmn
      dsimp only [c11, c12, c22]
      linarith
    have hc11 : 0 ≤ c11 := by simpa using hquad 1 0
    have hc22 : 0 ≤ c22 := by simpa using hquad 0 1
    have hdetC : 0 ≤ c11 * c22 - c12 ^ 2 := by
      by_cases hc0 : c11 = 0
      · have hc12_0 : c12 = 0 := by
          by_contra hne
          have h1 : ∀ m : ℤ, 0 ≤ 2 * (m : ℚ) * c12 + c22 := fun m => by
            simpa [hc0] using hquad m 1
          obtain ⟨k, hk⟩ := exists_nat_gt (|c22| / (2 * |c12|) + 1)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hk1 := h1 (k : ℤ)
            push_cast at hk1
            have habs : |c12| = -c12 := abs_of_neg hlt
            have hle : |c22| < 2 * (k : ℚ) * (-c12) := by
              rw [← habs]; have hpos2 : 0 < 2 * |c12| := by positivity
              have hlt' := (div_lt_iff₀ hpos2).mp (by linarith : |c22| / (2 * |c12|) < k)
              linarith [show 2 * (k : ℚ) * |c12| = (k : ℚ) * (2 * |c12|) by ring]
            have hneg : 2 * (k : ℚ) * (-c12) = -(2 * (k : ℚ) * c12) := by ring
            linarith [le_abs_self c22, neg_le_abs c22]
          · have hk1 := h1 (-(k : ℤ))
            have habs : |c12| = c12 := abs_of_pos hgt
            have hle : |c22| < 2 * (k : ℚ) * c12 := by
              rw [← habs]; have hpos2 : 0 < 2 * |c12| := by positivity
              have hlt' := (div_lt_iff₀ hpos2).mp (by linarith : |c22| / (2 * |c12|) < k)
              linarith [show 2 * (k : ℚ) * |c12| = (k : ℚ) * (2 * |c12|) by ring]
            push_cast at hk1
            have hneg : 2 * (-(k : ℚ)) * c12 = -(2 * (k : ℚ) * c12) := by ring
            linarith [le_abs_self c22, neg_le_abs c22]
        simp [hc0, hc12_0]
      · have hc11_pos : 0 < c11 := lt_of_le_of_ne hc11 (Ne.symm hc0)
        set q0 : ℚ := c12 / c11
        have hq := hquad (-q0.num) (q0.den : ℤ)
        have hden_pos : (0 : ℚ) < q0.den := Nat.cast_pos.mpr q0.den_pos
        have hnum : ((q0.num : ℤ) : ℚ) = (q0.den : ℚ) * (c12 / c11) := by
          have := congrArg (fun x : ℚ => x * (q0.den : ℚ)) q0.num_div_den
          rw [div_mul_cancel₀ _ hden_pos.ne'] at this
          rw [mul_comm]; exact this
        push_cast at hq
        rw [hnum] at hq
        have hsimpl : (-((q0.den : ℚ) * (c12 / c11))) ^ 2 * c11 +
            2 * (-((q0.den : ℚ) * (c12 / c11))) * (q0.den : ℚ) * c12 + (q0.den : ℚ) ^ 2 * c22 =
            (q0.den : ℚ) ^ 2 * (c11 * c22 - c12 ^ 2) / c11 := by
          field_simp [hc11_pos.ne']; ring
        have hq' : 0 ≤ (q0.den : ℚ) ^ 2 * (c11 * c22 - c12 ^ 2) / c11 := by
          rwa [hsimpl] at hq
        have hmul : 0 ≤ (q0.den : ℚ) ^ 2 * (c11 * c22 - c12 ^ 2) := by
          have h := mul_nonneg hq' hc11_pos.le
          rwa [div_mul_cancel₀ _ hc11_pos.ne'] at h
        exact nonneg_of_mul_nonneg_right hmul (sq_pos_of_pos hden_pos)
    have hcross : 0 ≤ a11 * c22 + a22 * c11 - 2 * a12 * c12 := by
      by_cases hc0 : c11 = 0
      · have hc12_0 : c12 = 0 := by nlinarith [hdetC, sq_nonneg c12]
        rw [hc0, hc12_0]; nlinarith
      · have hc11_pos : 0 < c11 := lt_of_le_of_ne hc11 (Ne.symm hc0)
        have hmul : 0 ≤ a11 * c11 * (a11 * c22 + a22 * c11 - 2 * a12 * c12) := by
          have hid : a11 * c11 * (a11 * c22 + a22 * c11 - 2 * a12 * c12) =
              (a11 * c12 - a12 * c11) ^ 2 + a11 ^ 2 * (c11 * c22 - c12 ^ 2) +
              c11 ^ 2 * (a11 * a22 - a12 ^ 2) := by ring
          rw [hid]
          have h1 := sq_nonneg (a11 * c12 - a12 * c11)
          have h2 := mul_nonneg (sq_nonneg a11) hdetC
          have h3 := mul_nonneg (sq_nonneg c11) hposA.le
          linarith
        exact nonneg_of_mul_nonneg_right hmul (mul_pos ha11 hc11_pos)
    have hdet_q : a11 * a22 - a12 ^ 2 ≤ b11 * b22 - b12 ^ 2 := by
      have hb11 : b11 = a11 + c11 := by dsimp [c11]; ring
      have hb12 : b12 = a12 + c12 := by dsimp [c12]; ring
      have hb22 : b22 = a22 + c22 := by dsimp [c22]; ring
      rw [hb11, hb12, hb22]
      nlinarith
    have hbR : ∀ i, (bR i : P3.Λ) = f (b0 i) := fun i => by
      simp only [bR, eR, Module.Basis.map_apply, LinearEquiv.ofInjective_apply]
    have hbTop : ∀ i, (bTop i : L.Λ) = b0 i := fun i => by
      simp [bTop]
    have hLHS : |((P3.B (bR 0) (bR 0) : ℚ) : ℝ) * ((P3.B (bR 1) (bR 1) : ℚ) : ℝ) -
        ((P3.B (bR 0) (bR 1) : ℚ) : ℝ) * ((P3.B (bR 1) (bR 0) : ℚ) : ℝ)| =
        ((a11 * a22 - a12 ^ 2 : ℚ) : ℝ) := by
      have heq : ((P3.B (bR 0) (bR 0) : ℚ) : ℝ) * ((P3.B (bR 1) (bR 1) : ℚ) : ℝ) -
          ((P3.B (bR 0) (bR 1) : ℚ) : ℝ) * ((P3.B (bR 1) (bR 0) : ℚ) : ℝ) =
          ((a11 * a22 - a12 ^ 2 : ℚ) : ℝ) := by
        simp only [hbR, a11, a12, a22, hsymA, sq]
        push_cast; ring
      rw [heq, abs_of_pos (Rat.cast_pos.mpr hposA)]
    have hRHS : |((L.B (bTop 0) (bTop 0) : ℚ) : ℝ) * ((L.B (bTop 1) (bTop 1) : ℚ) : ℝ) -
        ((L.B (bTop 0) (bTop 1) : ℚ) : ℝ) * ((L.B (bTop 1) (bTop 0) : ℚ) : ℝ)| =
        ((b11 * b22 - b12 ^ 2 : ℚ) : ℝ) := by
      have heq : ((L.B (bTop 0) (bTop 0) : ℚ) : ℝ) * ((L.B (bTop 1) (bTop 1) : ℚ) : ℝ) -
          ((L.B (bTop 0) (bTop 1) : ℚ) : ℝ) * ((L.B (bTop 1) (bTop 0) : ℚ) : ℝ) =
          ((b11 * b22 - b12 ^ 2 : ℚ) : ℝ) := by
        simp only [hbTop, b11, b12, b22, hsymB, sq]
        push_cast; ring
      rw [heq, abs_of_pos (Rat.cast_pos.mpr hposB)]
    simp only [Matrix.of_apply]
    rw [hLHS, hRHS]
    exact Rat.cast_le.mpr hdet_q
  · -- rk(ker f) = 1, rk(range f) = 1
    have hrkR : rkL P3 (LinearMap.range f) = 1 := by omega
    let bK := (Module.finBasis ℤ (LinearMap.ker f)).reindex (finCongr h1)
    let bR := (Module.finBasis ℤ (LinearMap.range f)).reindex (finCongr hrkR)
    set u : L.Λ := (bK 0).1
    have hu_ker : f u = 0 := (bK 0).2
    have hu_ne : u ≠ 0 := fun h => bK.ne_zero 0 (Subtype.ext h)
    obtain ⟨v, hv⟩ : ∃ v : L.Λ, f v = (bR 0).1 := (bR 0).2
    have hfv_ne : f v ≠ 0 := by rw [hv]; exact fun h => bR.ne_zero 0 (Subtype.ext h)
    -- `{u, v}` is a `ℤ`-basis of `L.Λ`.
    have hli : LinearIndependent ℤ ![u, v] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_two] at hg
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      have hf0 : g 1 = 0 ∨ f v = 0 := by
        have := congrArg f hg
        simp [hu_ker] at this
        exact this
      have hg1 : g 1 = 0 := hf0.resolve_right hfv_ne
      rw [hg1, zero_smul, add_zero] at hg
      have : Module.IsTorsionFree ℤ L.Λ := inferInstance
      have hg0 : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right hu_ne
      intro i; fin_cases i <;> assumption
    have hspan : ⊤ ≤ Submodule.span ℤ (Set.range ![u, v]) := by
      intro x _
      have hfx : f x ∈ LinearMap.range f := ⟨x, rfl⟩
      have hfx_eq : (⟨f x, hfx⟩ : LinearMap.range f) = (bR.repr ⟨f x, hfx⟩ 0) • bR 0 := by
        have := bR.sum_repr ⟨f x, hfx⟩
        rw [Fin.sum_univ_one] at this
        exact this.symm
      set m := bR.repr ⟨f x, hfx⟩ 0
      have hdiff_ker : x - m • v ∈ LinearMap.ker f := by
        rw [LinearMap.mem_ker, map_sub, map_zsmul, hv]
        have hval : f x = m • (bR 0).1 := congrArg Subtype.val hfx_eq
        rw [hval, sub_self]
      have hdiff_eq : (⟨x - m • v, hdiff_ker⟩ : LinearMap.ker f) =
          (bK.repr ⟨x - m • v, hdiff_ker⟩ 0) • bK 0 := by
        have := bK.sum_repr ⟨x - m • v, hdiff_ker⟩
        rw [Fin.sum_univ_one] at this
        exact this.symm
      set l := bK.repr ⟨x - m • v, hdiff_ker⟩ 0
      have hx_eq : x = l • u + m • v := by
        have hval : x - m • v = l • u := congrArg Subtype.val hdiff_eq
        calc x = (x - m • v) + m • v := by abel
          _ = l • u + m • v := by rw [hval]
      rw [hx_eq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    let bUV : Module.Basis (Fin 2) ℤ L.Λ := Module.Basis.mk hli hspan
    let bTop : Module.Basis (Fin 2) ℤ (⊤ : Submodule ℤ L.Λ) := bUV.map Submodule.topEquiv.symm
    have hdetK : detSq L (LinearMap.ker f) = ((L.B u u : ℚ) : ℝ) := by
      rw [detSq_eq L (LinearMap.ker f) bK, Matrix.det_fin_one]
      simp only [Matrix.of_apply]
      exact abs_of_pos (Rat.cast_pos.mpr (L.pos u hu_ne))
    have hdetR : detSq P3 (LinearMap.range f) = ((P3.B (f v) (f v) : ℚ) : ℝ) := by
      rw [detSq_eq P3 (LinearMap.range f) bR, Matrix.det_fin_one]
      simp only [Matrix.of_apply, ← hv]
      exact abs_of_pos (Rat.cast_pos.mpr (P3.pos (f v) hfv_ne))
    have hdetTop : detSq L ⊤ = ((L.B u u * L.B v v - L.B u v ^ 2 : ℚ) : ℝ) := by
      rw [detSq_eq L ⊤ bTop, Matrix.det_fin_two]
      have hpos : 0 < L.B u u * L.B v v - L.B u v ^ 2 := by
        have hpd := (gramMat_posDef L _ bUV.linearIndependent).det_pos
        rw [Matrix.det_fin_two] at hpd
        have hb0 : bUV 0 = u := by simp [bUV]
        have hb1 : bUV 1 = v := by simp [bUV]
        simpa [gramMat, hb0, hb1, L.symm v u, sq] using hpd
      have hb0 : (bTop 0 : L.Λ) = u := by simp [bTop, bUV]
      have hb1 : (bTop 1 : L.Λ) = v := by simp [bTop, bUV]
      simp only [Matrix.of_apply, hb0, hb1, L.symm v u]
      have heq : ((L.B u u : ℚ) : ℝ) * ((L.B v v : ℚ) : ℝ) -
          ((L.B u v : ℚ) : ℝ) * ((L.B u v : ℚ) : ℝ) =
          ((L.B u u * L.B v v - L.B u v ^ 2 : ℚ) : ℝ) := by push_cast; ring
      rw [heq, abs_of_pos (Rat.cast_pos.mpr hpos)]
    rw [hdetK, hdetR, hdetTop, le_div_iff₀ (Rat.cast_pos.mpr (L.pos u hu_ne))]
    have hu_pos : 0 < L.B u u := L.pos u hu_ne
    set q0 : ℚ := L.B u v / L.B u u
    have hden_pos : (0 : ℚ) < q0.den := Nat.cast_pos.mpr q0.den_pos
    have hnum : ((q0.num : ℤ) : ℚ) = (q0.den : ℚ) * (L.B u v / L.B u u) := by
      have := congrArg (fun x : ℚ => x * (q0.den : ℚ)) q0.num_div_den
      rw [div_mul_cancel₀ _ hden_pos.ne'] at this
      rw [mul_comm]; exact this
    set w : L.Λ := (q0.den : ℤ) • v - q0.num • u
    have hfw : f w = (q0.den : ℤ) • f v := by simp [w, hu_ker]
    have hcontr := hf w
    rw [hfw] at hcontr
    have hLHS : P3.B ((q0.den : ℤ) • f v) ((q0.den : ℤ) • f v) = (q0.den : ℚ) ^ 2 * P3.B (f v) (f v) := by
      simp [zsmul_eq_mul]; push_cast; ring
    have hRHS : L.B w w = (q0.den : ℚ) ^ 2 * (L.B u u * L.B v v - L.B u v ^ 2) / L.B u u := by
      have hev : L.B w w = (q0.den : ℚ) ^ 2 * L.B v v - 2 * (q0.den : ℚ) * (q0.num : ℚ) * L.B u v +
          (q0.num : ℚ) ^ 2 * L.B u u := by
        simp only [w, map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, zsmul_eq_mul,
          L.symm v u]
        push_cast; ring
      rw [hev, hnum]
      field_simp [hu_pos.ne']
      ring
    rw [hLHS, hRHS] at hcontr
    have hq_ineq : P3.B (f v) (f v) * L.B u u ≤ L.B u u * L.B v v - L.B u v ^ 2 := by
      have h1' := mul_le_mul_of_nonneg_right hcontr hu_pos.le
      rw [div_mul_cancel₀ _ hu_pos.ne'] at h1'
      have h2' : (q0.den : ℚ) ^ 2 * (P3.B (f v) (f v) * L.B u u) ≤
          (q0.den : ℚ) ^ 2 * (L.B u u * L.B v v - L.B u v ^ 2) := by
        linarith [show (q0.den : ℚ) ^ 2 * (P3.B (f v) (f v) * L.B u u) =
          (q0.den : ℚ) ^ 2 * P3.B (f v) (f v) * L.B u u by ring]
      exact le_of_mul_le_mul_left h2' (sq_pos_of_pos hden_pos)
    rw [← Rat.cast_mul]
    exact Rat.cast_le.mpr hq_ineq
  · -- rk(ker f) = 2, range f = ⊥, f = 0, ker f = ⊤
    have hrkR : rkL P3 (LinearMap.range f) = 0 := by omega
    have hR_bot : LinearMap.range f = ⊥ := by
      by_contra hne
      have hpos : 0 < rkL P3 (LinearMap.range f) := rkL_pos_of_ne_bot P3 (LinearMap.range f) hne
      omega
    have hker_top : LinearMap.ker f = ⊤ := by
      rw [_root_.eq_top_iff]
      intro x _
      have : f x ∈ LinearMap.range f := ⟨x, rfl⟩
      rw [hR_bot] at this
      exact this
    rw [hR_bot, hker_top, detSq_bot, div_self (detSq_pos L ⊤).ne']

/-- **Non-vacuity of `decode1_correct`**: at `c = 3`, `M = R3 = ℤ[ζ_3]` (`k = 1`), `t = 0`,
`ϱ = 2/5` (`r = 4/25`), every pointwise hypothesis holds (proved directly without global
`Cor112`/`Lemma105`), `2 ϱ / ν_3 < ndmin L3`, and for any canonical-filtration oracle `CF`
obtained from `CanonExists` and `CanonUnique`, `decode1` returns `DecOut.list {0}`. -/
theorem decode1_nonvac (hEx : CanonExists) (hUniq : CanonUnique) :
    ∃ CF : FiltOracle, IsCanonFilt CF ∧
      Cor112aAt X3 (CF X3) (Real.sqrt 2 * (2 / 5 : ℝ)) ∧
      Cor112bAt X3 (CF X3) (Real.sqrt 2 * (2 / 5 : ℝ)) ∧
      Cor112cAt X3 (CF X3) (Real.sqrt 2 * (2 / 5 : ℝ)) ∧
      Cor112pAt X3 (CF X3) (Real.sqrt 2 * (2 / 5 : ℝ)) ∧
      L105ImgAt (subEuc X3 (Xle X3 (CF X3) (Real.sqrt 2 * (2 / 5 : ℝ)))) P3 ∧
      L105IdxAt P3 ∧
      L105AddAt (subEuc X3 (Xle X3 (CF X3) (Real.sqrt 2 * (2 / 5 : ℝ)))) P3 ∧
      CycC.nu 3 ≤ 1 ∧
      2 * (2 / 5 : ℝ) / CycC.nu 3 < ndmin L3 ∧
      decode1 CF 3 K3 M3 wt3 hwt3 0 (2 / 5 : ℝ) (4 / 25) hr3 = DecOut.list {0} := by
  let CF : FiltOracle := fun L => (hEx L).choose
  have hCF : IsCanonFilt CF := fun L => (hEx L).choose_spec
  have huniqX3 := hUniq X3 (CF X3) C3 (hCF X3) isCanonChain_C3
  have hXle_eq : Xle X3 (CF X3) (Real.sqrt 2 * (2 / 5 : ℝ)) =
      Xle X3 C3 (Real.sqrt 2 * (2 / 5 : ℝ)) := by
    have hidx_eq : XleIdx X3 (CF X3) (Real.sqrt 2 * (2 / 5 : ℝ)) =
        XleIdx X3 C3 (Real.sqrt 2 * (2 / 5 : ℝ)) := by
      apply le_antisymm
      · apply le_XleIdx X3 C3
        · rw [← huniqX3.1]; exact XleIdx_le X3 (CF X3) _
        · have hsp := XleIdx_spec X3 (CF X3) (Real.sqrt 2 * (2 / 5 : ℝ))
          rcases hsp with h0 | hle
          · exact Or.inl h0
          · right
            have hi := XleIdx_le X3 (CF X3) (Real.sqrt 2 * (2 / 5 : ℝ))
            have h1 := huniqX3.2 (XleIdx X3 (CF X3) (Real.sqrt 2 * (2 / 5 : ℝ)) - 1) (by omega)
            have h2 := huniqX3.2 (XleIdx X3 (CF X3) (Real.sqrt 2 * (2 / 5 : ℝ))) hi
            rwa [← h1, ← h2]
      · apply le_XleIdx X3 (CF X3)
        · rw [huniqX3.1]; exact XleIdx_le X3 C3 _
        · have hsp := XleIdx_spec X3 C3 (Real.sqrt 2 * (2 / 5 : ℝ))
          rcases hsp with h0 | hle
          · exact Or.inl h0
          · right
            have hi := XleIdx_le X3 C3 (Real.sqrt 2 * (2 / 5 : ℝ))
            have h1 := huniqX3.2 (XleIdx X3 C3 (Real.sqrt 2 * (2 / 5 : ℝ)) - 1)
              (by rw [huniqX3.1]; omega)
            have h2 := huniqX3.2 (XleIdx X3 C3 (Real.sqrt 2 * (2 / 5 : ℝ)))
              (by rw [huniqX3.1]; exact hi)
            rwa [h1, h2]
    unfold Xle
    rw [hidx_eq]
    exact huniqX3.2 _ (by rw [huniqX3.1]; exact XleIdx_le X3 C3 _)
  have hF_eq : Xle X3 (CF X3) (Real.sqrt 2 * (2 / 5 : ℝ)) = X3Right := hXle_eq.trans Xle_C3_eq
  have h112 := cor112_at_X3
  have ha : Cor112aAt X3 (CF X3) (Real.sqrt 2 * (2 / 5 : ℝ)) := by
    intro v hv; rw [hXle_eq]; exact h112.1 v hv
  have hb : Cor112bAt X3 (CF X3) (Real.sqrt 2 * (2 / 5 : ℝ)) := by
    unfold Cor112bAt; rw [hXle_eq]; exact h112.2.1
  have hc : Cor112cAt X3 (CF X3) (Real.sqrt 2 * (2 / 5 : ℝ)) := by
    intro g hg; rw [hXle_eq]; exact h112.2.2.1 g hg
  have hp : Cor112pAt X3 (CF X3) (Real.sqrt 2 * (2 / 5 : ℝ)) := by
    unfold Cor112pAt; rw [hXle_eq]; exact h112.2.2.2
  have himg : L105ImgAt (subEuc X3 (Xle X3 (CF X3) (Real.sqrt 2 * (2 / 5 : ℝ)))) P3 := by
    rw [hF_eq]; exact l105Img_at_X3Right
  have hcor := decode1_correct_at CF 3 K3 M3 wt3 hwt3 0 (2 / 5 : ℝ) (4 / 25) hr3
    ha hb hc hp himg (l105Idx_proved P3) (l105Add_proved _ P3)
    (by norm_num) (by push_cast; norm_num) nu3_le_one
  obtain ⟨L, hL, _⟩ := hcor.2.2 radius_lt_ndmin_L3
  have hL_set := hcor.1 L hL
  have hL_eq : L = {0} := by
    ext x
    rw [← Finset.mem_coe, hL_set, Set.mem_setOf_eq, Finset.mem_singleton]
    rw [wtNorm_le_iff 3 K3 wt3 hwt3 _ (by norm_num : (0 : ℝ) ≤ 2 / 5)]
    constructor
    · intro hx
      by_contra hne
      have hx0 : x.1 0 ≠ 0 := by
        intro h0; apply hne; apply Subtype.ext; funext i; rw [Fin.eq_zero i]; exact h0
      have hge1 : (1 : ℚ) ≤ wtNormSq 3 K3 wt3 (fun i => (0 : Fin 1 → K3) i - (x.1 i : K3)) := by
        unfold wtNormSq wt3
        rw [Fin.sum_univ_one]
        simp only [Pi.zero_apply, zero_sub, one_mul]
        have hneg : U12L19.form 3 K3 (-(x.1 0 : K3)) (-(x.1 0 : K3)) =
            U12L19.form 3 K3 (x.1 0 : K3) (x.1 0 : K3) := by
          simp [U12L19.form]
        rw [hneg]
        exact form3_R3_ge_one (x.1 0) hx0
      have hge1r : (1 : ℝ) ≤ ((wtNormSq 3 K3 wt3 (fun i => (0 : Fin 1 → K3) i - (x.1 i : K3)) : ℚ) : ℝ) := by
        rw [← Rat.cast_one]; exact Rat.cast_le.mpr hge1
      have h25 : (2 / 5 : ℝ) ^ 2 = 4 / 25 := by norm_num
      linarith
    · rintro rfl
      have h0 : wtNormSq 3 K3 wt3 (fun i => (0 : Fin 1 → K3) i - ((0 : ↥M3).1 i : K3)) = 0 := by
        simp [wtNormSq, U12L19.form]
      rw [h0]
      norm_num
  rw [hL_eq] at hL
  exact ⟨CF, hCF, ha, hb, hc, hp, himg, l105Idx_proved P3, l105Add_proved _ P3,
    nu3_le_one, radius_lt_ndmin_L3, hL⟩

/-! ### Failing cases for `decode1_correct` -/

/-- Failing case 1: for `M = ℤ[ζ_3]`, `t = 0`, `ϱ = 1`, we have `¬ (2 * 1 / ν_3 < ndmin L3)` and
seven distinct points `0, ±1, ±ζ_3, ±ζ_3^2` lie within distance `1` of `0`, so no list equal to
the ball of radius `1` can have cardinality at most `1`. -/
theorem decode1_fail_radius :
    ¬ (2 * (1 : ℝ) / CycC.nu 3 < ndmin L3) ∧
    ∃ S : Finset ↥M3, S.card = 7 ∧
      (∀ x ∈ S, wtNorm 3 K3 wt3 (fun i => (0 : Fin 1 → K3) i - (x.1 i : K3)) ≤ 1) ∧
      (∀ L : Finset ↥M3,
        (L : Set ↥M3) = {x : ↥M3 | wtNorm 3 K3 wt3 (fun i => (0 : Fin 1 → K3) i - (x.1 i : K3)) ≤ 1} →
        ¬ L.card ≤ 1) := by
  have hnotlt : ¬ (2 * (1 : ℝ) / CycC.nu 3 < ndmin L3) := by
    rw [ndmin_L3, not_lt, le_div_iff₀ nu3_pos]
    nlinarith [nu3_le_one, nu3_pos]
  let mkPt : R3 → ↥M3 := fun a => ⟨fun _ => a, trivial⟩
  let pts : Fin 7 → ↥M3 := fun j =>
    match j.1 with
    | 0 => mkPt 0
    | 1 => mkPt 1
    | 2 => mkPt (-1)
    | 3 => mkPt z3R
    | 4 => mkPt (-z3R)
    | 5 => mkPt (z3R ^ 2)
    | _ => mkPt (-(z3R ^ 2))
  let coords : Fin 7 → ℤ × ℤ := fun j =>
    match j.1 with
    | 0 => (0, 0)
    | 1 => (1, 0)
    | 2 => (-1, 0)
    | 3 => (0, 1)
    | 4 => (0, -1)
    | 5 => (-1, -1)
    | _ => (1, 1)
  have hrepr : ∀ j : Fin 7, (bR3.repr ((pts j).1 0) 0, bR3.repr ((pts j).1 0) 1) = coords j := by
    have hzsq : z3R ^ 2 = -1 - z3R := by
      apply Subtype.ext
      change algebraMap R3 K3 (z3R ^ 2) = algebraMap R3 K3 (-1 - z3R)
      rw [map_pow, map_sub, map_neg, map_one]
      change z3 ^ 2 = -(1 : K3) - z3
      linear_combination z3_sq_add
    have h0 : bR3.repr (1 : R3) = Finsupp.single 0 1 := by
      rw [← bR3_zero_eq, Module.Basis.repr_self]
    have h1 : bR3.repr z3R = Finsupp.single 1 1 := by
      rw [← bR3_one_eq, Module.Basis.repr_self]
    intro j
    fin_cases j <;>
      simp [pts, coords, mkPt, hzsq, h0, h1, map_neg, map_sub, Finsupp.single_apply]
  have hinj : Function.Injective pts := by
    intro i j hij
    have h := congrArg (fun x : ↥M3 => (bR3.repr (x.1 0) 0, bR3.repr (x.1 0) 1)) hij
    rw [hrepr i, hrepr j] at h
    fin_cases i <;> fin_cases j <;> simp_all [coords]
  have hq_int : ∀ j : Fin 7,
      (coords j).1 ^ 2 - (coords j).1 * (coords j).2 + (coords j).2 ^ 2 ≤ (1 : ℤ) := by
    intro j; fin_cases j <;> (dsimp only [coords]; decide)
  classical
  let S : Finset ↥M3 := Finset.univ.image pts
  have hScard : S.card = 7 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hSball : ∀ x ∈ S, wtNorm 3 K3 wt3 (fun i => (0 : Fin 1 → K3) i - (x.1 i : K3)) ≤ 1 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    rw [wtNorm_le_iff 3 K3 wt3 hwt3 _ zero_le_one]
    have hnorm : wtNormSq 3 K3 wt3 (fun i => (0 : Fin 1 → K3) i - ((pts j).1 i : K3)) =
        U12L19.form 3 K3 (((pts j).1 0 : R3) : K3) (((pts j).1 0 : R3) : K3) := by
      unfold wtNormSq wt3
      rw [Fin.sum_univ_one]
      simp [U12L19.form]
    rw [hnorm, form3_R3_self]
    have hj := hrepr j
    have ha : bR3.repr ((pts j).1 0) 0 = (coords j).1 := congrArg Prod.fst hj
    have hb : bR3.repr ((pts j).1 0) 1 = (coords j).2 := congrArg Prod.snd hj
    rw [ha, hb]
    have hq : ((coords j).1 : ℚ) ^ 2 - ((coords j).1 : ℚ) * ((coords j).2 : ℚ) +
        ((coords j).2 : ℚ) ^ 2 ≤ 1 := by exact_mod_cast hq_int j
    have hr : ((((coords j).1 : ℚ) ^ 2 - ((coords j).1 : ℚ) * ((coords j).2 : ℚ) +
        ((coords j).2 : ℚ) ^ 2 : ℚ) : ℝ) ≤ 1 := by
      rw [← Rat.cast_one]; exact Rat.cast_le.mpr hq
    linarith
  refine ⟨hnotlt, S, hScard, hSball, ?_⟩
  intro L hL hcard
  have hsub : S ⊆ L := by
    intro x hx
    have : x ∈ (L : Set ↥M3) := by rw [hL]; exact hSball x hx
    exact Finset.mem_coe.mp this
  have h7 : 7 ≤ L.card := by rw [← hScard]; exact Finset.card_le_card hsub
  omega

/-- Failing case 2: the rational-square hypothesis `∃ r : ℚ, ϱ ^ 2 = r` is satisfied by
`ϱ = √2` (`r = 2`), but fails for `ϱ = 2^(1/4)`. -/
theorem decode1_fail_irrational :
    (∃ r : ℚ, (Real.sqrt 2) ^ 2 = (r : ℝ)) ∧
    ¬ (∃ r : ℚ, ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = (r : ℝ)) := by
  refine ⟨⟨2, by rw [Real.sq_sqrt (by norm_num)]; norm_num⟩, ?_⟩
  rintro ⟨r, hr⟩
  have hsq : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.sqrt_eq_rpow]
    congr 1
    norm_num
  rw [hsq] at hr
  exact irrational_sqrt_two ⟨r, hr.symm⟩

/-! ### Non-vacuity and failing case for `decode_4dvd` / `Thm1114aSpec` -/

/-- The standard square lattice `ℤ[i] = ℤ[y]/(y^2 + 1)` as a `EucLat`. -/
def Z2std : EucLat where
  Λ := Fin 2 → ℤ
  B := LinearMap.mk₂ ℤ
    (fun x y => (x 0 : ℚ) * (y 0 : ℚ) + (x 1 : ℚ) * (y 1 : ℚ))
    (fun x₁ x₂ y => by simp; ring)
    (fun m x y => by simp; ring)
    (fun x y₁ y₂ => by simp; ring)
    (fun m x y => by simp; ring)
  symm := fun x y => by simp [mul_comm]
  pos := fun x hx => by
    simp only [LinearMap.mk₂_apply]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push_neg at h; apply hx; ext i; fin_cases i <;> [exact h.1; exact h.2]
    have hpos : (0 : ℤ) < x 0 * x 0 + x 1 * x 1 := by
      rcases hne with h0 | h1
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1)]
      · nlinarith [sq_nonneg (x 0), sq_pos_of_ne_zero h1]
    exact_mod_cast hpos
  free := inferInstance
  fin := inferInstance

/-- Multiplication by `i` on `ℤ[i]`: `(x_0, x_1) ↦ (-x_1, x_0)`. -/
def mulI : Module.End ℤ Z2std.Λ where
  toFun x := ![-x 1, x 0]
  map_add' x y := by
    let x' : Fin 2 → ℤ := x
    let y' : Fin 2 → ℤ := y
    change (![-(x' + y') 1, (x' + y') 0] : Fin 2 → ℤ) = ![-x' 1, x' 0] + ![-y' 1, y' 0]
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' m x := by
    let x' : Fin 2 → ℤ := x
    change (![-(m • x') 1, (m • x') 0] : Fin 2 → ℤ) = m • ![-x' 1, x' 0]
    ext i
    fin_cases i <;> simp

/-- `ℤ[i]` as a module lattice of conductor `2^2 = 4` and rank `1`. -/
noncomputable def modZi : ModLat Z2std (2 ^ 2) 1 where
  ζ := mulI
  iso := fun x y => by
    change ((-x 1 : ℤ) : ℚ) * ((-y 1 : ℤ) : ℚ) + (x 0 : ℚ) * (y 0 : ℚ) =
      (x 0 : ℚ) * (y 0 : ℚ) + (x 1 : ℚ) * (y 1 : ℚ)
    push_cast; ring
  root := by
    have hc : cyclotomic (2 ^ 2) ℤ = X ^ 2 + 1 := by
      simpa using CycA.cyclotomic_two_pow 1
    rw [hc]
    apply LinearMap.ext
    intro x
    simp only [map_add, map_pow, aeval_X, map_one, LinearMap.add_apply, LinearMap.zero_apply,
      Module.End.one_apply]
    rw [pow_two, Module.End.mul_apply]
    let x' : Fin 2 → ℤ := x
    change (![-(![-x' 1, x' 0] 1), ![-x' 1, x' 0] 0] : Fin 2 → ℤ) + x' = 0
    funext i
    fin_cases i <;> simp
  rank := by
    show Module.finrank ℤ (Fin 2 → ℤ) = 1 * Nat.totient (2 ^ 2)
    rw [Module.finrank_fintype_fun_eq_card]
    decide

lemma detSq_Z2std_top : detSq Z2std ⊤ = 1 := by
  let b : Module.Basis (Fin 2) ℤ (⊤ : Submodule ℤ Z2std.Λ) :=
    (Pi.basisFun ℤ (Fin 2)).map (Submodule.topEquiv (R := ℤ) (M := Fin 2 → ℤ)).symm
  rw [detSq_eq Z2std ⊤ b, Matrix.det_fin_two]
  have h00 : Z2std.B (b 0) (b 0) = 1 := by
    change ((Pi.basisFun ℤ (Fin 2) 0 0 : ℤ) : ℚ) * ((Pi.basisFun ℤ (Fin 2) 0 0 : ℤ) : ℚ) +
      ((Pi.basisFun ℤ (Fin 2) 0 1 : ℤ) : ℚ) * ((Pi.basisFun ℤ (Fin 2) 0 1 : ℤ) : ℚ) = 1
    simp [Pi.basisFun_apply]
  have h11 : Z2std.B (b 1) (b 1) = 1 := by
    change ((Pi.basisFun ℤ (Fin 2) 1 0 : ℤ) : ℚ) * ((Pi.basisFun ℤ (Fin 2) 1 0 : ℤ) : ℚ) +
      ((Pi.basisFun ℤ (Fin 2) 1 1 : ℤ) : ℚ) * ((Pi.basisFun ℤ (Fin 2) 1 1 : ℤ) : ℚ) = 1
    simp [Pi.basisFun_apply]
  have h01 : Z2std.B (b 0) (b 1) = 0 := by
    change ((Pi.basisFun ℤ (Fin 2) 0 0 : ℤ) : ℚ) * ((Pi.basisFun ℤ (Fin 2) 1 0 : ℤ) : ℚ) +
      ((Pi.basisFun ℤ (Fin 2) 0 1 : ℤ) : ℚ) * ((Pi.basisFun ℤ (Fin 2) 1 1 : ℤ) : ℚ) = 0
    simp [Pi.basisFun_apply]
  have h10 : Z2std.B (b 1) (b 0) = 0 := by
    rw [Z2std.symm, h01]
  simp only [Matrix.of_apply, h00, h11, h01, h10]
  push_cast
  norm_num

lemma rkL_Z2std_top : rkL Z2std ⊤ = 2 := by
  rw [rkL_top]; show Module.finrank ℤ (Fin 2 → ℤ) = 2
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

lemma ndmin_Z2std : ndmin Z2std = 1 := by
  have htop_ne : (⊤ : Submodule ℤ Z2std.Λ) ≠ ⊥ := by
    intro hbot; have := rkL_Z2std_top; rw [hbot, rkL_bot] at this; norm_num at this
  apply le_antisymm
  · have hnd : nd Z2std ⊤ = 1 := by rw [nd, detSq_Z2std_top, Real.one_rpow]
    rw [← hnd]
    exact ndmin_le_nd Z2std ⊤ htop_ne
  · haveI : Nonempty {W : Submodule ℤ Z2std.Λ // W ≠ ⊥} := ⟨⟨⊤, htop_ne⟩⟩
    apply le_ciInf
    rintro ⟨W, hWne⟩
    have hpos : 0 < rkL Z2std W := rkL_pos_of_ne_bot Z2std W hWne
    have hle : rkL Z2std W ≤ 2 := by
      rw [← rkL_Z2std_top, rkL_top]; exact Submodule.finrank_le W
    have hcases : rkL Z2std W = 1 ∨ rkL Z2std W = 2 := by omega
    rcases hcases with h1 | h2
    · obtain ⟨u, hu_ne, hdet⟩ := detSq_of_rk_one Z2std W h1
      have hge1 : (1 : ℝ) ≤ detSq Z2std W := by
        rw [hdet]
        have hne : u.1 0 ≠ 0 ∨ u.1 1 ≠ 0 := by
          by_contra h; push_neg at h; apply hu_ne
          apply Subtype.ext; funext i; fin_cases i <;> [exact h.1; exact h.2]
        have hint : (1 : ℤ) ≤ u.1 0 * u.1 0 + u.1 1 * u.1 1 := by
          rcases hne with h0 | h1'
          · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (u.1 1)]
          · nlinarith [sq_nonneg (u.1 0), sq_pos_of_ne_zero h1']
        have hq : (1 : ℚ) ≤ (u.1 0 : ℚ) * (u.1 0 : ℚ) + (u.1 1 : ℚ) * (u.1 1 : ℚ) := by
          exact_mod_cast hint
        change (1 : ℝ) ≤ (((u.1 0 : ℚ) * (u.1 0 : ℚ) + (u.1 1 : ℚ) * (u.1 1 : ℚ) : ℚ) : ℝ)
        rw [← Rat.cast_one]
        exact Rat.cast_le.mpr hq
      rw [nd, h1]; exact Real.one_le_rpow hge1 (by positivity)
    · have hdet_le : detSq Z2std ⊤ ≤ detSq Z2std W :=
        l105Idx_proved Z2std W ⊤ le_top (by rw [h2, rkL_Z2std_top])
      rw [detSq_Z2std_top] at hdet_le
      rw [nd, h2]; exact Real.one_le_rpow hdet_le (by positivity)

/-- Trivial decoder returning `DecOut.list {0}`. -/
def trivDec : Pow2Decoder := fun _ _ _ _ _ _ _ _ _ _ _ _ => DecOut.list {0}

/-- **Non-vacuity of `Thm1114aSpec` and `decode_4dvd`**:
(1) `trivDec` satisfies `Thm1114aSpecAt` on `ℤ[i] = ℤ[y]/(y^2 + 1)` (`c = 4`, `k = 1`) at
`t = 0`, `ϱ = 1/3`, `J = 1` (where `v_1 * ϱ = 2/3 < 1 = ndmin ℤ[i]`), returning `{0}`;
(2) `modRestrict4` restricts `CycA.mod12` (`c = 12 = 2^2 * 3`, `k = 1`) to a module lattice of
conductor `2^2`, ring degree `2`, and rank `1 * φ(3) = 2`. -/
theorem decode4_nonvac :
    Thm1114aSpecAt Z2std 2 1 le_rfl modZi (RatTarget.zero Z2std)
      (1 / 3 : ℝ) (1 / 9 : ℚ) (by norm_num) (by push_cast; norm_num) 1 le_rfl
      (trivDec Z2std 2 1 le_rfl modZi (RatTarget.zero Z2std)
        (1 / 3 : ℝ) (1 / 9 : ℚ) (by norm_num) (by push_cast; norm_num) 1 le_rfl) ∧
    vJ 1 * (1 / 3 : ℝ) < ndmin Z2std ∧
    Module.finrank ℤ CycA.euc12.Λ = (1 * Nat.totient 3) * 2 ^ (2 - 1) := by
  have hvlt : vJ 1 * (1 / 3 : ℝ) < ndmin Z2std := by
    rw [vJ_one, ndmin_Z2std]; norm_num
  have hspec : Thm1114aSpecAt Z2std 2 1 le_rfl modZi (RatTarget.zero Z2std)
      (1 / 3 : ℝ) (1 / 9 : ℚ) (by norm_num) (by push_cast; norm_num) 1 le_rfl (DecOut.list {0}) := by
    refine ⟨?_, ?_, ?_⟩
    · intro S hS
      injection hS with hEq
      subst hEq
      ext x
      simp only [Finset.coe_singleton, Set.mem_singleton_iff, Set.mem_setOf_eq, distSq_zero]
      constructor
      · rintro rfl
        have h0 : Z2std.B 0 0 = 0 := by simp
        rw [h0]
        norm_num
      · intro hx
        by_contra hne
        have h1 : (1 : ℤ) ≤ x 0 * x 0 + x 1 * x 1 := by
          have h01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
            by_contra h; push_neg at h; apply hne; funext i; fin_cases i <;> [exact h.1; exact h.2]
          rcases h01 with h0 | h1'
          · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1)]
          · nlinarith [sq_nonneg (x 0), sq_pos_of_ne_zero h1']
        have h1r : (1 : ℝ) ≤ ((Z2std.B x x : ℚ) : ℝ) := by
          have hq : (1 : ℚ) ≤ (x 0 : ℚ) * (x 0 : ℚ) + (x 1 : ℚ) * (x 1 : ℚ) := by
            exact_mod_cast h1
          change (1 : ℝ) ≤ (((x 0 : ℚ) * (x 0 : ℚ) + (x 1 : ℚ) * (x 1 : ℚ) : ℚ) : ℝ)
          rw [← Rat.cast_one]
          exact Rat.cast_le.mpr hq
        norm_num at hx
        linarith
    · intro W hW; cases hW
    · intro _
      exact ⟨{0}, rfl, by rw [Finset.card_singleton, Nat.cast_one, Nat.sub_self, pow_zero]⟩
  exact ⟨hspec, hvlt, modRestrict4_finrank 2 3 1 le_rfl ⟨1, rfl⟩ CycA.mod12⟩

/-- Failing case for `decode_4dvd` / `Thm1114aSpec`: on `ℤ[i]` at `t = 0`, `ϱ = 1`, `J = 1`,
`v_1 * ϱ = 2 ≥ 1 = ndmin ℤ[i]` and five points `(0, 0), (±1, 0), (0, ±1)` lie within distance `1`,
so no list equal to the ball has cardinality at most `(1 + 2/v_1)^0 = 1`. -/
theorem decode4_fail_radius :
    ¬ (vJ 1 * (1 : ℝ) < ndmin Z2std) ∧
    ∃ S : Finset Z2std.Λ, S.card = 5 ∧
      (∀ x ∈ S, distSq Z2std (RatTarget.zero Z2std) x ≤ (1 : ℝ) ^ 2) ∧
      (∀ L : Finset Z2std.Λ,
        (L : Set Z2std.Λ) = {x : Z2std.Λ | distSq Z2std (RatTarget.zero Z2std) x ≤ (1 : ℝ) ^ 2} →
        ¬ (L.card : ℝ) ≤ (1 + 2 / vJ 1) ^ (1 - 1)) := by
  have hnotlt : ¬ (vJ 1 * (1 : ℝ) < ndmin Z2std) := by
    rw [vJ_one, ndmin_Z2std]; norm_num
  let coords : Fin 5 → ℤ × ℤ := fun j =>
    match j.1 with
    | 0 => (0, 0)
    | 1 => (1, 0)
    | 2 => (-1, 0)
    | 3 => (0, 1)
    | _ => (0, -1)
  let pts : Fin 5 → Z2std.Λ := fun j i => if i = 0 then (coords j).1 else (coords j).2
  have hpts : ∀ j : Fin 5, (pts j 0, pts j 1) = coords j := by
    intro j; simp [pts]
  have hcoords_inj : Function.Injective coords := by
    intro i j hij
    revert hij
    fin_cases i <;> fin_cases j <;> (dsimp only [coords]; decide)
  have hinj : Function.Injective pts := by
    intro i j hij
    apply hcoords_inj
    rw [← hpts i, ← hpts j, hij]
  have hq_int : ∀ j : Fin 5, (coords j).1 ^ 2 + (coords j).2 ^ 2 ≤ (1 : ℤ) := by
    intro j; fin_cases j <;> (dsimp only [coords]; decide)
  classical
  let S : Finset Z2std.Λ := Finset.univ.image pts
  have hScard : S.card = 5 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hSball : ∀ x ∈ S, distSq Z2std (RatTarget.zero Z2std) x ≤ (1 : ℝ) ^ 2 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    rw [distSq_zero]
    have hj0 : pts j 0 = (coords j).1 := congrArg Prod.fst (hpts j)
    have hj1 : pts j 1 = (coords j).2 := congrArg Prod.snd (hpts j)
    have hB : Z2std.B (pts j) (pts j) = ((coords j).1 : ℚ) ^ 2 + ((coords j).2 : ℚ) ^ 2 := by
      change (pts j 0 : ℚ) * (pts j 0 : ℚ) + (pts j 1 : ℚ) * (pts j 1 : ℚ) = _
      rw [hj0, hj1]; ring
    have hB_le : Z2std.B (pts j) (pts j) ≤ 1 := by
      rw [hB]; exact_mod_cast hq_int j
    have hBr : ((Z2std.B (pts j) (pts j) : ℚ) : ℝ) ≤ 1 := by
      rw [← Rat.cast_one]; exact Rat.cast_le.mpr hB_le
    linarith
  refine ⟨hnotlt, S, hScard, hSball, ?_⟩
  intro L hL hcard
  have hsub : S ⊆ L := by
    intro x hx
    have : x ∈ (L : Set Z2std.Λ) := by rw [hL]; exact hSball x hx
    exact Finset.mem_coe.mp this
  have h5 : 5 ≤ L.card := by rw [← hScard]; exact Finset.card_le_card hsub
  have h5r : (5 : ℝ) ≤ (L.card : ℝ) := by exact_mod_cast h5
  rw [Nat.sub_self, pow_zero] at hcard
  linarith

end Cyclo3

end U12A6
