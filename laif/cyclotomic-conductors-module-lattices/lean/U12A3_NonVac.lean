import Mathlib
import CycA
import U12A1_Defs
import U12A3_Hyp
import U12A3_Sub
import U12A3_Rank
import U12A3_Stable
import U12A3_Main

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# Non-vacuity of the main statements

Concrete module lattices on `ℤ × ℤ`:

* the standard lattice `Z2std` with `ζ` the rotation by a quarter turn, conductor `4`, rank `1`;
* the lattice with Gram matrix `diag(1, 4)` and `ζ = -1`, conductor `2`, rank `2` (not
  semistable, so `k = 1` cannot be dropped from `semistable_rank1`);
* the hexagonal lattice with `ζ` of order `3` (an invariant-free sublattice of rank `1` shows that
  `rank_dvd` needs `ζ W ⊆ W`);
* the zero lattice with `c = 0` (shows that `1 ≤ c` cannot be dropped).
-/

open CycA Polynomial

namespace U12A3
open U12A1

/-! ### Binary integral forms -/

/-- The symmetric bilinear form `α x₁ y₁ + β (x₁ y₂ + x₂ y₁) + γ x₂ y₂` on `ℤ × ℤ`. -/
noncomputable def form2 (α β γ : ℚ) : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ →ₗ[ℤ] ℚ :=
  LinearMap.mk₂ ℤ (fun x y => α * x.1 * y.1 + β * (x.1 * y.2 + x.2 * y.1) + γ * x.2 * y.2)
    (fun x x' y => by simp; ring) (fun c x y => by simp; ring)
    (fun x y y' => by simp; ring) (fun c x y => by simp; ring)

theorem form2_apply (α β γ : ℚ) (x y : ℤ × ℤ) :
    form2 α β γ x y = α * x.1 * y.1 + β * (x.1 * y.2 + x.2 * y.1) + γ * x.2 * y.2 := by
  simp [form2]

/-- The Euclidean lattice `ℤ × ℤ` with the form `form2 α β γ`. -/
noncomputable def lat2 (α β γ : ℚ)
    (hpos : ∀ x : ℤ × ℤ, x ≠ 0 → 0 < α * x.1 * x.1 + β * (x.1 * x.2 + x.2 * x.1) + γ * x.2 * x.2) :
    EucLat where
  Λ := ℤ × ℤ
  B := form2 α β γ
  symm := fun x y => by simp only [form2_apply]; ring
  pos := fun x hx => by rw [form2_apply]; exact hpos x hx
  free := inferInstance
  fin := inferInstance

theorem lat2_B (α β γ : ℚ) (h) (x y : ℤ × ℤ) :
    (lat2 α β γ h).B x y = α * x.1 * y.1 + β * (x.1 * y.2 + x.2 * y.1) + γ * x.2 * y.2 :=
  form2_apply α β γ x y

theorem finrank_lat2 (α β γ : ℚ) (h) : Module.finrank ℤ (lat2 α β γ h).Λ = 2 := by
  change Module.finrank ℤ (ℤ × ℤ) = 2
  simp

/-- Integral lattices have squared covolume at least one. -/
theorem one_le_detSq_of_integral (L : EucLat) (hint : ∀ x y, ∃ n : ℤ, L.B x y = n)
    (W : Submodule ℤ L.Λ) : 1 ≤ detSq L W := by
  choose G hG using hint
  let b := Module.finBasis ℤ W
  let Gm : Matrix (Fin (Module.finrank ℤ W)) (Fin (Module.finrank ℤ W)) ℤ :=
    Matrix.of fun i j => G (b i) (b j)
  have hm : (Matrix.of fun i j => ((L.B (b i) (b j) : ℚ) : ℝ)) =
      (Int.castRingHom ℝ).mapMatrix Gm := by
    ext i j
    simp [Gm, hG]
  have hd : detSq L W = |((Gm.det : ℤ) : ℝ)| := by
    rw [detSq, hm, ← RingHom.map_det]; rfl
  have hpos := detSq_pos L W
  rw [hd] at hpos ⊢
  have hne : Gm.det ≠ 0 := by
    intro h; rw [h] at hpos; simp at hpos
  have : (1 : ℤ) ≤ |Gm.det| := Int.one_le_abs hne
  have h2 : ((1 : ℤ) : ℝ) ≤ ((|Gm.det| : ℤ) : ℝ) := by exact_mod_cast this
  simpa using h2

/-- A primitive proper sublattice has strictly smaller rank. -/
theorem prim_lt_rank {L : EucLat} (W V : Submodule ℤ L.Λ) (hp : IsPrim W) (hlt : W < V) :
    rkL L W < rkL L V := by
  have hle : rkL L W ≤ rkL L V := rkL_mono hlt.le
  by_contra hcon
  have heq : rkL L W = rkL L V := le_antisymm hle (not_lt.1 hcon)
  let W' : Submodule ℤ (subEuc L V).Λ := W.comap V.subtype
  have hp' : IsPrim W' := by
    intro x ⟨n, hn, hx⟩
    have h2 : V.subtype (n • x) ∈ W := hx
    exact hp x.1 ⟨n, hn, h2⟩
  have hr : rkL (subEuc L V) W' = rkL (subEuc L V) ⊤ := by
    rw [rkL_subEuc]
    have : rkL (subEuc L V) W' = rkL L W := by
      simp only [rkL]
      exact (LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hlt.le))
    rw [this, heq]
  have htop := eq_top_of_prim W' hp' hr
  refine absurd hlt (not_lt_of_ge ?_)
  intro v hv
  have h1 : (⟨v, hv⟩ : V) ∈ W' := by rw [htop]; trivial
  have h2 : V.subtype ⟨v, hv⟩ ∈ W := h1
  simpa using h2

/-! ### The standard lattice `ℤ²` -/

theorem pos_std (x : ℤ × ℤ) (hx : x ≠ 0) :
    0 < (1 : ℚ) * x.1 * x.1 + 0 * (x.1 * x.2 + x.2 * x.1) + 1 * x.2 * x.2 := by
  have : (x.1 : ℚ) ≠ 0 ∨ (x.2 : ℚ) ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (Prod.ext (by exact_mod_cast h.1) (by exact_mod_cast h.2))
  rcases this with h | h
  · nlinarith [mul_self_pos.2 h, mul_self_nonneg (x.2 : ℚ)]
  · nlinarith [mul_self_pos.2 h, mul_self_nonneg (x.1 : ℚ)]

/-- The standard Euclidean lattice `ℤ²`. -/
noncomputable def Z2std : EucLat := lat2 1 0 1 pos_std

theorem Z2std_B (x y : Z2std.Λ) :
    Z2std.B x y = (x.1 : ℚ) * y.1 + (x.2 : ℚ) * y.2 := by
  exact (form2_apply 1 0 1 x y).trans (by ring)

theorem Z2std_integral (x y : Z2std.Λ) : ∃ n : ℤ, Z2std.B x y = n :=
  ⟨x.1 * y.1 + x.2 * y.2, (Z2std_B x y).trans (by push_cast; ring)⟩

theorem finrank_Z2std : Module.finrank ℤ Z2std.Λ = 2 := finrank_lat2 1 0 1 pos_std

theorem rkL_Z2std_top : rkL Z2std ⊤ = 2 := by rw [rkL_top, finrank_Z2std]

theorem detSq_Z2std_top : detSq Z2std ⊤ = 1 := by
  let b : Module.Basis (Fin 2) ℤ (⊤ : Submodule ℤ Z2std.Λ) :=
    (Module.Basis.finTwoProd ℤ).map (Submodule.topEquiv (R := ℤ) (M := ℤ × ℤ)).symm
  have b0 : ((b 0 : (⊤ : Submodule ℤ Z2std.Λ)) : Z2std.Λ) = ((1, 0) : ℤ × ℤ) := by
    show (Module.Basis.finTwoProd ℤ 0 : ℤ × ℤ) = _
    simp
  have b1 : ((b 1 : (⊤ : Submodule ℤ Z2std.Λ)) : Z2std.Λ) = ((0, 1) : ℤ × ℤ) := by
    show (Module.Basis.finTwoProd ℤ 1 : ℤ × ℤ) = _
    simp
  rw [detSq_eq Z2std ⊤ b, Matrix.det_fin_two]
  simp only [Matrix.of_apply, b0, b1, Z2std_B]
  norm_num

theorem nd_Z2std_top : nd Z2std ⊤ = 1 := by
  rw [nd, detSq_Z2std_top, Real.one_rpow]

/-- Every nonzero sublattice of `ℤ²` has normalized determinant at least one. -/
theorem one_le_nd_Z2std (W : Submodule ℤ Z2std.Λ) : 1 ≤ nd Z2std W :=
  Real.one_le_rpow (one_le_detSq_of_integral Z2std Z2std_integral W) (by positivity)

theorem ndmin_Z2std : ndmin Z2std = 1 := by
  apply le_antisymm
  · have hT : (⊤ : Submodule ℤ Z2std.Λ) ≠ ⊥ := by
      intro h
      have := rkL_Z2std_top
      rw [h, rkL_bot] at this
      omega
    have := ndmin_le_nd Z2std ⊤ hT
    rwa [nd_Z2std_top] at this
  · haveI : Nonempty {W : Submodule ℤ Z2std.Λ // W ≠ ⊥} := ⟨⟨⊤, by
      intro h
      have := rkL_Z2std_top
      rw [h, rkL_bot] at this
      omega⟩⟩
    exact le_ciInf fun W => one_le_nd_Z2std W.1

/-- Every canonical chain of `ℤ²` is `⊥ < ⊤`. -/
theorem Z2std_chain (C : Chain Z2std) (hC : IsCanonChain Z2std C) : C.s = 1 ∧ C.X 1 = ⊤ := by
  obtain ⟨h0, hs, hmid, hinc⟩ := hC
  have hne : (⊥ : Submodule ℤ Z2std.Λ) ≠ ⊤ := by
    intro h
    have := rkL_Z2std_top
    rw [← h, rkL_bot] at this
    omega
  have key : ∀ i ≤ C.s, i ≤ rkL Z2std (C.X i) := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ i ih =>
      intro hi
      obtain ⟨hlt, hp, -⟩ := hmid i (by omega)
      have := prim_lt_rank _ _ hp hlt
      have := ih (by omega)
      omega
  have hs2 : C.s ≤ 2 := by
    have := key C.s le_rfl
    rw [hs, rkL_Z2std_top] at this
    exact this
  have hs0 : C.s ≠ 0 := by
    intro h
    apply hne
    rw [← h0, ← hs, h]
  have hs2' : C.s = 1 ∨ C.s = 2 := by omega
  rcases hs2' with h | h
  · refine ⟨h, ?_⟩
    rw [← hs, h]
  · exfalso
    obtain ⟨hlt', hp, -⟩ := hmid 0 (by omega)
    obtain ⟨hlt1', hp1, -⟩ := hmid 1 (by omega)
    have hlt : C.X 0 < C.X 1 := hlt'
    have hlt1 : C.X 1 < C.X 2 := hlt1'
    have hX2 : C.X 2 = ⊤ := by rw [← hs, h]
    have hr1 : rkL Z2std (C.X 1) = 1 := by
      have a := prim_lt_rank _ _ hp1 hlt1
      have b := prim_lt_rank _ _ hp hlt
      rw [hX2, rkL_Z2std_top] at a
      rw [h0, rkL_bot] at b
      omega
    have hi := hinc 0 (by omega)
    rw [h0, ndQ_bot] at hi
    simp only [zero_add] at hi
    rw [hX2] at hi
    have hd := one_le_detSq_of_integral Z2std Z2std_integral (C.X 1)
    have e1 : 1 ≤ nd Z2std (C.X 1) := one_le_nd_Z2std _
    have e2 : ndQ Z2std (C.X 1) ⊤ ≤ 1 := by
      rw [ndQ, detSq_Z2std_top, rkL_Z2std_top, hr1]
      apply Real.rpow_le_one (by positivity)
      · rw [div_le_one (by linarith)]; exact hd
      · norm_num
    linarith

theorem isPrim_bot (L : EucLat) : IsPrim (⊥ : Submodule ℤ L.Λ) := by
  rintro x ⟨n, hn, hx⟩
  rw [Submodule.mem_bot] at hx ⊢
  rw [← natCast_zsmul] at hx
  rcases smul_eq_zero.1 hx with h | h
  · exact absurd (by exact_mod_cast h) hn.ne'
  · exact h

/-- The two-term chain `⊥ < ⊤` (with an arbitrary term `Y` beyond the last). -/
def twoChain (L : EucLat) (Y : Submodule ℤ L.Λ) : Chain L where
  s := 1
  X := fun i => if i = 0 then ⊥ else if i = 1 then ⊤ else Y

theorem Z2std_bot_ne_top : (⊥ : Submodule ℤ Z2std.Λ) ≠ ⊤ := by
  intro h
  have := rkL_Z2std_top
  rw [← h, rkL_bot] at this
  omega

theorem twoChain_canon (Y : Submodule ℤ Z2std.Λ) : IsCanonChain Z2std (twoChain Z2std Y) := by
  refine ⟨by simp [twoChain], by simp [twoChain], ?_, ?_⟩
  · intro i hi
    have hi0 : i = 0 := by simpa [twoChain] using hi
    subst hi0
    refine ⟨by simpa [twoChain] using lt_of_le_of_ne bot_le Z2std_bot_ne_top, ?_, ?_⟩
    · simpa [twoChain] using isPrim_bot Z2std
    · intro U hU _
      have e : (twoChain Z2std Y).X (0 + 1) = ⊤ := by simp [twoChain]
      have e0 : (twoChain Z2std Y).X 0 = ⊥ := by simp [twoChain]
      show ndQ Z2std ((twoChain Z2std Y).X 0) ((twoChain Z2std Y).X (0 + 1)) ≤
        ndQ Z2std ((twoChain Z2std Y).X 0) U
      rw [e, e0, ndQ_bot, ndQ_bot, nd_Z2std_top]
      exact one_le_nd_Z2std U
  · intro i hi
    simp [twoChain] at hi

theorem Z2std_exists : CanonExistsAt Z2std := ⟨_, twoChain_canon ⊥⟩

theorem Z2std_isoLe : CanonIsoLeAt Z2std := by
  intro C hC g _ i hi
  obtain ⟨hs1, hX1⟩ := Z2std_chain C hC
  have hX0 := hC.1
  rw [hs1] at hi
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with h | h
  · subst h; rw [hX0]; exact Submodule.map_bot _
  · subst h; rw [hX1, Submodule.map_top]
    exact LinearMap.range_eq_top.2 g.surjective

theorem Z2std_first : CanonFirstAt Z2std := by
  intro C hC hs
  obtain ⟨hs1, hX1⟩ := Z2std_chain C hC
  rw [hX1, ndQ_bot, nd_Z2std_top, ndmin_Z2std]

/-- Quarter-turn rotation of `ℤ²`. -/
def rotEquiv : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ) where
  toFun x := (-x.2, x.1)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' c x := by ext <;> simp
  invFun x := (x.2, -x.1)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp

/-- Quarter-turn rotation as an automorphism of `Z2std.Λ`. -/
def rotZ : Z2std.Λ ≃ₗ[ℤ] Z2std.Λ := rotEquiv

theorem rotZ_apply (x : Z2std.Λ) : rotZ x = ((-x.2, x.1) : ℤ × ℤ) := rfl

/-- The literal fragment `CanonIsoAt` fails for `ℤ²`: a chain whose term beyond the last is
not rotation-stable is canonical. -/
theorem not_canonIsoAt_Z2std : ¬ CanonIsoAt Z2std := by
  intro h
  let e : Z2std.Λ := ((1, 0) : ℤ × ℤ)
  let Y : Submodule ℤ Z2std.Λ := Submodule.span ℤ {e}
  have hiso : ∀ x y : Z2std.Λ, Z2std.B (rotZ x) (rotZ y) = Z2std.B x y := by
    intro x y
    rw [Z2std_B, Z2std_B, rotZ_apply, rotZ_apply]
    simp only [Int.cast_neg]
    ring
  have := h (twoChain Z2std Y) (twoChain_canon Y) rotZ hiso 2
  have hmem : (rotZ e) ∈ (twoChain Z2std Y).X 2 := by
    rw [← this]
    exact ⟨e, Submodule.subset_span rfl, rfl⟩
  have hX2 : (twoChain Z2std Y).X 2 = Y := by simp [twoChain]
  rw [hX2] at hmem
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hmem
  have h2 : (a • e).2 = (rotZ e).2 := congrArg (fun p : Z2std.Λ => p.2) ha
  have h3 : (rotZ e).2 = 1 := rfl
  have h4 : (a • e).2 = 0 := by
    show a • (0 : ℤ) = 0
    simp
  rw [h3, h4] at h2
  exact absurd h2 (by norm_num)

theorem not_canonIso : ¬ CanonIso := fun h => not_canonIsoAt_Z2std (h Z2std)

/-! ### Gaussian lower bound for `ℤ²` -/

theorem summable_gauss (a : ℝ) (ha : 0 < a) :
    Summable (fun n : ℤ => Real.exp (-Real.pi * a * (n : ℝ) ^ 2)) := by
  have := summable_pow_mul_jacobiTheta₂_term_bound 0 ha 0
  refine this.congr (fun n => ?_)
  simp only [pow_zero, one_mul, mul_zero, zero_mul, sub_zero]
  congr 1; ring

theorem theta_ge (s : ℝ) (hs : 0 < s) :
    s ≤ ∑' n : ℤ, Real.exp (-Real.pi / s ^ 2 * (n : ℝ) ^ 2) := by
  have h := Real.tsum_exp_neg_mul_int_sq (a := s ^ 2) (by positivity)
  have hsq : ((s ^ 2 : ℝ) ^ (1 / 2 : ℝ)) = s := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hs.le]
  rw [hsq] at h
  have hS : 1 ≤ ∑' n : ℤ, Real.exp (-Real.pi * s ^ 2 * (n : ℝ) ^ 2) := by
    have := (summable_gauss (s ^ 2) (by positivity)).le_tsum 0
      (fun j _ => (Real.exp_pos _).le)
    simpa using this
  have h2 : (∑' n : ℤ, Real.exp (-Real.pi / s ^ 2 * (n : ℝ) ^ 2)) =
      s * ∑' n : ℤ, Real.exp (-Real.pi * s ^ 2 * (n : ℝ) ^ 2) := by
    rw [h]; field_simp
  rw [h2]
  nlinarith

theorem rho_Z2std (s : ℝ) :
    rho Z2std s ⊤ = (∑' a : ℤ, ENNReal.ofReal (Real.exp (-Real.pi / s ^ 2 * (a : ℝ) ^ 2))) *
      (∑' b : ℤ, ENNReal.ofReal (Real.exp (-Real.pi / s ^ 2 * (b : ℝ) ^ 2))) := by
  set g : ℤ → ENNReal := fun a => ENNReal.ofReal (Real.exp (-Real.pi / s ^ 2 * (a : ℝ) ^ 2))
    with hg
  have h1 : rho Z2std s ⊤ = ∑' x : ℤ × ℤ, (g x.1 * g x.2) := by
    rw [rho, Set.top_eq_univ]
    rw [tsum_univ (fun x : Z2std.Λ =>
      ENNReal.ofReal (Real.exp (-Real.pi * (Z2std.B x x : ℝ) / s ^ 2)))]
    refine tsum_congr fun x => ?_
    rw [hg]
    simp only
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    rw [Z2std_B]
    push_cast
    field_simp
    ring
  rw [h1, ENNReal.tsum_prod (f := fun a b => g a * g b)]
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun a => ?_
  rw [ENNReal.tsum_mul_left]

theorem Z2std_poisson : PoissonLowerAt Z2std := by
  intro s hs
  rw [rho_Z2std, rkL_Z2std_top, detSq_Z2std_top, Real.sqrt_one, div_one]
  have hsum := summable_gauss (1 / s ^ 2) (by positivity)
  have hsum' : Summable (fun n : ℤ => Real.exp (-Real.pi / s ^ 2 * (n : ℝ) ^ 2)) :=
    hsum.congr (fun n => by congr 1; ring)
  have hT := ENNReal.ofReal_tsum_of_nonneg (fun n : ℤ => (Real.exp_pos _).le) hsum'
  rw [← hT, ← ENNReal.ofReal_mul (tsum_nonneg fun n => (Real.exp_pos _).le)]
  apply ENNReal.ofReal_le_ofReal
  have := theta_ge s hs
  nlinarith

/-! ### The module lattice `ℤ[i] = ℤ²`, `c = 4`, `k = 1` -/

theorem rotZ_iso (x y : Z2std.Λ) : Z2std.B (rotZ x) (rotZ y) = Z2std.B x y := by
  rw [Z2std_B, Z2std_B, rotZ_apply, rotZ_apply]
  simp only [Int.cast_neg]
  ring

theorem cyclotomic_four_eq : cyclotomic 4 ℤ = X ^ 2 + 1 := by
  simpa using CycA.cyclotomic_two_pow 1

/-- `ℤ²` with the quarter turn: a module lattice of conductor `4` and rank `1`. -/
noncomputable def Z2M : ModLat Z2std 4 1 where
  ζ := (rotZ : Z2std.Λ →ₗ[ℤ] Z2std.Λ)
  iso := rotZ_iso
  root := by
    rw [cyclotomic_four_eq]
    apply LinearMap.ext
    intro x
    simp only [map_add, map_pow, aeval_X, map_one, LinearMap.add_apply,
      Module.End.one_apply, LinearMap.zero_apply]
    rw [pow_two, Module.End.mul_apply]
    apply Prod.ext
    · show -x.1 + x.1 = 0
      ring
    · show -x.2 + x.2 = 0
      ring
  rank := by
    rw [finrank_Z2std]
    have : Nat.totient 4 = 2 := by decide
    rw [this]

theorem totient_four : Nat.totient 4 = 2 := by decide

/-- Instance of the fragments for `ℤ²`, pointwise. -/
theorem instance_holds_Z2std :
    CanonIsoLeAt Z2std ∧ CanonFirstAt Z2std ∧ CanonExistsAt Z2std ∧ PoissonLowerAt Z2std :=
  ⟨Z2std_isoLe, Z2std_first, Z2std_exists, Z2std_poisson⟩

/-- `semistable_rank1` evaluated at `ℤ[i]`: `ndmin = nd = 1`. -/
theorem semistable_rank1_Z2std : ndmin Z2std = nd Z2std ⊤ ∧ nd Z2std ⊤ = 1 :=
  ⟨semistable_rank1_at Z2std_isoLe Z2std_first Z2std_exists Z2M (by norm_num), nd_Z2std_top⟩

/-- `exists_stable_min` evaluated at `ℤ[i]`. -/
theorem exists_stable_min_Z2std :
    ∃ W : Submodule ℤ Z2std.Λ, W ≠ ⊥ ∧ W.map Z2M.ζ = W ∧ nd Z2std W = ndmin Z2std ∧
      Nat.totient 4 ∣ rkL Z2std W :=
  exists_stable_min_at Z2std_isoLe Z2std_first Z2std_exists Z2M Z2std_bot_ne_top

/-- `lemma124` evaluated at `ℤ[i]` and `λ = nd = 1`. -/
theorem lemma124_Z2std :
    ENNReal.ofReal ((nd Z2std ⊤ / ndmin Z2std) ^ Nat.totient 4) ≤ rho Z2std (nd Z2std ⊤) ⊤ ∧
      nd Z2std ⊤ = 1 ∧ ndmin Z2std = 1 := by
  refine ⟨?_, nd_Z2std_top, ndmin_Z2std⟩
  refine lemma124_core ⊤ (fun h => Z2std_bot_ne_top h.symm) ?_ ?_ (poissonLowerSub_top Z2std_poisson)
  · rw [nd_Z2std_top, ndmin_Z2std]
  · rw [rkL_Z2std_top, totient_four]

/-! ### Failing case: `k = 2` is not semistable -/

/-- A line `ℤ v` has rank one and squared covolume `|B(v, v)|`. -/
theorem line_rk_detSq (L : EucLat) (v : L.Λ) (hv : v ≠ 0) :
    rkL L (Submodule.span ℤ {v}) = 1 ∧ detSq L (Submodule.span ℤ {v}) = |((L.B v v : ℚ) : ℝ)| := by
  have hset : (Submodule.span ℤ {v} : Submodule ℤ L.Λ) =
      Submodule.span ℤ (Set.range fun _ : Fin 1 => v) := by simp
  have li : LinearIndependent ℤ (fun _ : Fin 1 => v) := by
    rw [linearIndependent_unique_iff]; exact hv
  let b := Module.Basis.span li
  rw [hset]
  refine ⟨?_, ?_⟩
  · simp only [rkL]
    rw [Module.finrank_eq_card_basis b]; simp
  · rw [detSq_eq L _ b, Matrix.det_unique]
    simp [b, Module.Basis.span_apply]

theorem pos_diag (x : ℤ × ℤ) (hx : x ≠ 0) :
    0 < (1 : ℚ) * x.1 * x.1 + 0 * (x.1 * x.2 + x.2 * x.1) + 4 * x.2 * x.2 := by
  have : (x.1 : ℚ) ≠ 0 ∨ (x.2 : ℚ) ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (Prod.ext (by exact_mod_cast h.1) (by exact_mod_cast h.2))
  rcases this with h | h
  · nlinarith [mul_self_pos.2 h, mul_self_nonneg (x.2 : ℚ)]
  · nlinarith [mul_self_pos.2 h, mul_self_nonneg (x.1 : ℚ)]

/-- The lattice `ℤ e₁ + ℤ e₂` with norms `1` and `4`. -/
noncomputable def L14 : EucLat := lat2 1 0 4 pos_diag

theorem L14_B (x y : L14.Λ) : L14.B x y = (x.1 : ℚ) * y.1 + 4 * ((x.2 : ℚ) * y.2) := by
  exact (form2_apply 1 0 4 x y).trans (by ring)

theorem finrank_L14 : Module.finrank ℤ L14.Λ = 2 := finrank_lat2 1 0 4 pos_diag

theorem rkL_L14_top : rkL L14 ⊤ = 2 := by rw [rkL_top, finrank_L14]

theorem detSq_L14_top : detSq L14 ⊤ = 4 := by
  let b : Module.Basis (Fin 2) ℤ (⊤ : Submodule ℤ L14.Λ) :=
    (Module.Basis.finTwoProd ℤ).map (Submodule.topEquiv (R := ℤ) (M := ℤ × ℤ)).symm
  have b0 : ((b 0 : (⊤ : Submodule ℤ L14.Λ)) : L14.Λ) = ((1, 0) : ℤ × ℤ) := by
    show (Module.Basis.finTwoProd ℤ 0 : ℤ × ℤ) = _
    simp
  have b1 : ((b 1 : (⊤ : Submodule ℤ L14.Λ)) : L14.Λ) = ((0, 1) : ℤ × ℤ) := by
    show (Module.Basis.finTwoProd ℤ 1 : ℤ × ℤ) = _
    simp
  rw [detSq_eq L14 ⊤ b, Matrix.det_fin_two]
  simp only [Matrix.of_apply, b0, b1, L14_B]
  norm_num

/-- `ℤ e₁ + ℤ e₂` with `ζ = -1`: conductor `2`, rank `2`. -/
noncomputable def M14 : ModLat L14 2 2 where
  ζ := -LinearMap.id
  iso := fun x y => by simp
  root := by
    rw [cyclotomic_two]
    apply LinearMap.ext
    intro x
    simp
  rank := by
    rw [finrank_L14]
    have : Nat.totient 2 = 1 := by decide
    rw [this]

/-- The first basis vector of `L14`. -/
noncomputable def e14 : L14.Λ := ((1, 0) : ℤ × ℤ)

theorem e14_ne : e14 ≠ 0 := by
  intro h
  have : (1 : ℤ) = 0 := congrArg Prod.fst h
  exact one_ne_zero this

theorem L14_B_e14 : L14.B e14 e14 = 1 := by
  refine (L14_B e14 e14).trans ?_
  simp [e14]

/-- The module lattice `M14` of rank `k = 2` is not semistable, so the hypothesis `k = 1` of
`semistable_rank1` cannot be dropped. -/
theorem not_semistable_k2 : ndmin L14 < nd L14 ⊤ := by
  obtain ⟨hr, hd⟩ := line_rk_detSq L14 e14 e14_ne
  have hW : (Submodule.span ℤ {e14} : Submodule ℤ L14.Λ) ≠ ⊥ := by
    intro h
    rw [h, rkL_bot] at hr
    omega
  have hnd : nd L14 (Submodule.span ℤ {e14}) = 1 := by
    rw [nd, hr, hd, L14_B_e14]; simp
  have h1 := ndmin_le_nd L14 _ hW
  rw [hnd] at h1
  have h2 : 1 < nd L14 ⊤ := by
    rw [nd, detSq_L14_top, rkL_L14_top]
    exact Real.one_lt_rpow (by norm_num) (by norm_num)
  linarith

/-! ### Failing case: `rank_dvd` needs `ζ W ⊆ W` -/

theorem pos_hex (x : ℤ × ℤ) (hx : x ≠ 0) :
    0 < (1 : ℚ) * x.1 * x.1 + (-1 / 2) * (x.1 * x.2 + x.2 * x.1) + 1 * x.2 * x.2 := by
  have : (x.1 : ℚ) ≠ 0 ∨ (x.2 : ℚ) ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (Prod.ext (by exact_mod_cast h.1) (by exact_mod_cast h.2))
  rcases this with h | h
  · nlinarith [sq_nonneg ((x.1 : ℚ) - x.2), mul_self_pos.2 h, mul_self_nonneg (x.2 : ℚ)]
  · nlinarith [sq_nonneg ((x.1 : ℚ) - x.2), mul_self_pos.2 h, mul_self_nonneg (x.1 : ℚ)]

/-- The hexagonal lattice with Gram matrix `[[1, -1/2], [-1/2, 1]]`. -/
noncomputable def Hex : EucLat := lat2 1 (-1 / 2) 1 pos_hex

theorem Hex_B (x y : Hex.Λ) :
    Hex.B x y = (x.1 : ℚ) * y.1 + (-1 / 2) * ((x.1 : ℚ) * y.2 + (x.2 : ℚ) * y.1) +
      (x.2 : ℚ) * y.2 :=
  (form2_apply 1 (-1 / 2) 1 x y).trans (by ring)

theorem finrank_Hex : Module.finrank ℤ Hex.Λ = 2 := finrank_lat2 1 (-1 / 2) 1 pos_hex

/-- Rotation of order `3` of the hexagonal lattice: `e₁ ↦ e₂`, `e₂ ↦ -e₁ - e₂`. -/
noncomputable def hexζ : Hex.Λ →ₗ[ℤ] Hex.Λ :=
  LinearMap.prod (-LinearMap.snd ℤ ℤ ℤ) (LinearMap.fst ℤ ℤ ℤ - LinearMap.snd ℤ ℤ ℤ)

theorem hexζ_fst (x : Hex.Λ) : (hexζ x).1 = -x.2 := rfl
theorem hexζ_snd (x : Hex.Λ) : (hexζ x).2 = x.1 - x.2 := rfl

/-- The hexagonal lattice as a module lattice of conductor `3` and rank `1`. -/
noncomputable def Mhex : ModLat Hex 3 1 where
  ζ := hexζ
  iso := fun x y => by
    rw [Hex_B, Hex_B, hexζ_fst, hexζ_fst, hexζ_snd, hexζ_snd]
    push_cast
    ring
  root := by
    rw [cyclotomic_three]
    apply LinearMap.ext
    intro x
    simp only [map_add, map_pow, aeval_X, map_one, LinearMap.add_apply,
      Module.End.one_apply, LinearMap.zero_apply]
    rw [pow_two, Module.End.mul_apply]
    apply Prod.ext
    · show (-(x.1 - x.2)) + (-x.2) + x.1 = 0
      ring
    · show (-x.2 - (x.1 - x.2)) + (x.1 - x.2) + x.2 = 0
      ring
  rank := by
    rw [finrank_Hex]
    have : Nat.totient 3 = 2 := by decide
    rw [this]

/-- The first basis vector of the hexagonal lattice. -/
noncomputable def eHex : Hex.Λ := ((1, 0) : ℤ × ℤ)

theorem eHex_ne : eHex ≠ 0 := by
  intro h
  have : (1 : ℤ) = 0 := congrArg Prod.fst h
  exact one_ne_zero this

/-- Without `ζ W ⊆ W` the conclusion of `rank_dvd` fails: the line `ℤ e₁` in the hexagonal
lattice is not `ζ`-stable and has rank `1`, not divisible by `φ(3) = 2`. -/
theorem rank_dvd_needs_stable :
    ¬ ((Submodule.span ℤ {eHex} : Submodule ℤ Hex.Λ).map Mhex.ζ ≤ Submodule.span ℤ {eHex}) ∧
      ¬ Nat.totient 3 ∣ rkL Hex (Submodule.span ℤ {eHex}) := by
  obtain ⟨hr, -⟩ := line_rk_detSq Hex eHex eHex_ne
  refine ⟨?_, ?_⟩
  · intro hle
    have hmem : Mhex.ζ eHex ∈ (Submodule.span ℤ {eHex} : Submodule ℤ Hex.Λ).map Mhex.ζ :=
      ⟨eHex, Submodule.subset_span rfl, rfl⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hle hmem)
    have h2 : (a • eHex).2 = (Mhex.ζ eHex).2 := congrArg (fun p : Hex.Λ => p.2) ha
    have h3 : (Mhex.ζ eHex).2 = 1 := rfl
    have h4 : (a • eHex).2 = 0 := by
      show a • (0 : ℤ) = 0
      simp
    rw [h3, h4] at h2
    exact absurd h2 (by norm_num)
  · rw [hr]
    have : Nat.totient 3 = 2 := by decide
    rw [this]
    decide

/-! ### Failing case: `1 ≤ c` is needed in `semistable_rank1` -/

/-- The zero lattice. -/
def L0 : EucLat where
  Λ := PUnit
  B := 0
  symm := fun _ _ => rfl
  pos := fun x hx => absurd (Subsingleton.elim x 0) hx
  free := inferInstance
  fin := inferInstance

instance : Subsingleton L0.Λ := inferInstanceAs (Subsingleton PUnit)

theorem L0_sub (W V : Submodule ℤ L0.Λ) : W = V := by
  ext x
  rw [Subsingleton.elim x 0]
  exact ⟨fun _ => V.zero_mem, fun _ => W.zero_mem⟩

/-- The zero lattice with `ζ = 1` is a module lattice of conductor `0` and rank `1`. -/
noncomputable def M0 : ModLat L0 0 1 where
  ζ := 1
  iso := fun _ _ => rfl
  root := LinearMap.ext fun x => Subsingleton.elim _ _
  rank := by
    have : Module.finrank ℤ L0.Λ = 0 := Module.finrank_zero_of_subsingleton
    rw [this]; simp

theorem L0_bot_eq_top : (⊥ : Submodule ℤ L0.Λ) = ⊤ := L0_sub _ _

theorem L0_isoLe : CanonIsoLeAt L0 := by
  intro C hC g _ i hi
  exact L0_sub _ _

theorem L0_first : CanonFirstAt L0 := by
  intro C hC hs
  obtain ⟨-, -, hmid, -⟩ := hC
  obtain ⟨hlt, -, -⟩ := hmid 0 hs
  exact absurd (L0_sub _ _) hlt.ne

theorem L0_exists : CanonExistsAt L0 :=
  ⟨⟨0, fun _ => ⊥⟩, rfl, L0_bot_eq_top, fun i hi => absurd hi (Nat.not_lt_zero _),
    fun i hi => by simp at hi⟩

/-- For `c = 0`, `k = 1` the conclusion of `semistable_rank1` fails although the fragments
hold at the lattice: `ndmin = 0` (empty infimum) and `nd = 1`. -/
theorem semistable_rank1_false_c0 :
    CanonIsoLeAt L0 ∧ CanonFirstAt L0 ∧ CanonExistsAt L0 ∧ ndmin L0 ≠ nd L0 ⊤ := by
  refine ⟨L0_isoLe, L0_first, L0_exists, ?_⟩
  have : IsEmpty {W : Submodule ℤ L0.Λ // W ≠ ⊥} :=
    ⟨fun W => W.2 (Subsingleton.elim _ _)⟩
  have h1 : ndmin L0 = 0 := by
    rw [ndmin]; exact Real.iInf_of_isEmpty _
  have h2 : nd L0 ⊤ = 1 := by
    rw [← L0_bot_eq_top, nd, detSq_bot, Real.one_rpow]
  rw [h1, h2]; norm_num

end U12A3
