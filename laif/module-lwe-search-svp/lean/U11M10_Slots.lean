import Mathlib

/-!
# Slot angles of a cyclotomic conductor

For a conductor `c ≥ 3` and `a` coprime to `c` the slot angle is `θ a = 2 π a / c`.
The cosines separate the classes of units modulo `±1`, the sines are nonzero, and the
cyclotomic polynomial factors over `ℝ` into the quadratics `X² - 2 cos θ_a X + 1`.
-/

open Polynomial

namespace U11M10

/-- The slot angle `θ_a = 2 π a / c`. -/
noncomputable def theta (c a : ℕ) : ℝ := 2 * Real.pi * (a : ℝ) / c

/-- Representatives of the units modulo `c` up to sign: `a` coprime to `c` with `2 a < c`. -/
def S (c : ℕ) : Finset ℕ := (Finset.range c).filter fun a => 2 * a < c ∧ Nat.Coprime a c

/-- The units of `ℤ/c` as representatives in `[0, c)`. -/
def T (c : ℕ) : Finset ℕ := (Finset.range c).filter fun a => Nat.Coprime a c

lemma mem_S {c a : ℕ} : a ∈ S c ↔ 2 * a < c ∧ Nat.Coprime a c := by
  simp only [S, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h1, h2⟩

lemma mem_T {c a : ℕ} : a ∈ T c ↔ a < c ∧ Nat.Coprime a c := by
  simp [T]

lemma sin_theta_ne_zero {c a : ℕ} (hc : 3 ≤ c) (ha : Nat.Coprime a c) :
    Real.sin (theta c a) ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
  have hc0 : (c : ℝ) ≠ 0 := by positivity
  have h2 : (2 * a : ℝ) = n * c := by
    unfold theta at hn
    field_simp at hn
    nlinarith [Real.pi_pos]
  have h3 : (2 * (a : ℤ)) = n * c := by exact_mod_cast h2
  have h4 : (c : ℤ) ∣ 2 * (a : ℤ) := ⟨n, by rw [h3]; ring⟩
  have h5 : c ∣ 2 * a := by exact_mod_cast h4
  have h6 : c ∣ 2 := (Nat.Coprime.symm ha).dvd_of_dvd_mul_right h5
  have := Nat.le_of_dvd (by norm_num) h6
  omega

lemma cos_theta_eq_iff {c a b : ℕ} (hc : 0 < c) :
    Real.cos (theta c a) = Real.cos (theta c b) ↔
      (a ≡ b [MOD c] ∨ a + b ≡ 0 [MOD c]) := by
  have hc0 : (c : ℝ) ≠ 0 := by positivity
  rw [Real.cos_eq_cos_iff]
  constructor
  · rintro ⟨k, hk | hk⟩
    · left
      have h : (b : ℝ) = k * c + a := by
        unfold theta at hk
        field_simp at hk
        nlinarith [Real.pi_pos]
      have h' : (b : ℤ) = k * c + a := by exact_mod_cast h
      rw [Nat.modEq_iff_dvd]
      exact ⟨k, by linarith⟩
    · right
      have h : (b : ℝ) = k * c - a := by
        unfold theta at hk
        field_simp at hk
        nlinarith [Real.pi_pos]
      have h' : (b : ℤ) = k * c - a := by exact_mod_cast h
      rw [Nat.modEq_zero_iff_dvd]
      refine Int.natCast_dvd_natCast.1 ⟨k, ?_⟩
      push_cast
      linarith
  · rintro (h | h)
    · rw [Nat.modEq_iff_dvd] at h
      obtain ⟨k, hk⟩ := h
      refine ⟨k, Or.inl ?_⟩
      have : (b : ℝ) = a + c * k := by exact_mod_cast (by linarith : (b : ℤ) = a + c * k)
      unfold theta
      rw [this]
      field_simp
      ring
    · rw [Nat.modEq_zero_iff_dvd] at h
      obtain ⟨k, hk⟩ := h
      refine ⟨k, Or.inr ?_⟩
      have : ((a : ℝ) + b) = c * k := by exact_mod_cast hk
      have hb : (b : ℝ) = c * k - a := by linarith
      unfold theta
      rw [hb]
      field_simp
      push_cast
      ring

/-- Distinct slots: cosines agree exactly for equal or opposite residues, and sines never vanish. -/
theorem slot_distinct {c : ℕ} (hc : 3 ≤ c) {a b : ℕ} (ha : Nat.Coprime a c) (_hb : Nat.Coprime b c) :
    (Real.cos (theta c a) = Real.cos (theta c b) ↔ (a ≡ b [MOD c] ∨ a + b ≡ 0 [MOD c])) ∧
      Real.sin (theta c a) ≠ 0 :=
  ⟨cos_theta_eq_iff (by omega), sin_theta_ne_zero hc ha⟩


/-! ### Splitting the units into `S` and its mirror -/

lemma T_eq_union {c : ℕ} (hc : 3 ≤ c) : T c = S c ∪ (S c).image (fun a => c - a) := by
  ext a
  simp only [mem_T, Finset.mem_union, Finset.mem_image, mem_S]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases h : 2 * a < c
    · exact Or.inl ⟨h, h2⟩
    · right
      refine ⟨c - a, ⟨?_, ?_⟩, by omega⟩
      · have : a ≠ c / 2 := by
          intro hh
          have hd : a ∣ c := ⟨2, by omega⟩
          have := Nat.Coprime.eq_one_of_dvd h2 hd
          omega
        omega
      · exact (Nat.coprime_self_sub_left h1.le).2 h2
  · rintro (⟨h1, h2⟩ | ⟨b, ⟨h1, h2⟩, rfl⟩)
    · exact ⟨by omega, h2⟩
    · have hb0 : b ≠ 0 := by
        rintro rfl
        have := Nat.coprime_zero_left c |>.1 h2
        omega
      exact ⟨by omega, (Nat.coprime_self_sub_left (by omega)).2 h2⟩

lemma disjoint_S {c : ℕ} : Disjoint (S c) ((S c).image (fun a => c - a)) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 hb
  rw [mem_S] at ha hb'
  omega

lemma image_inj {c : ℕ} : Set.InjOn (fun a => c - a) (S c : Set ℕ) := by
  intro a ha b hb h
  have ha' := mem_S.1 ha
  have hb' := mem_S.1 hb
  simp only at h
  omega

/-- `S` has `φ(c) / 2` elements. -/
theorem card_S {c : ℕ} (hc : 3 ≤ c) : (S c).card = Nat.totient c / 2 := by
  have h1 : (T c).card = Nat.totient c := by
    rw [Nat.totient_eq_card_coprime]
    have : T c = (Finset.range c).filter (fun a => c.Coprime a) := by
      ext a; simp [T, Nat.coprime_comm]
    rw [this]
  rw [T_eq_union hc, Finset.card_union_of_disjoint disjoint_S,
    Finset.card_image_of_injOn image_inj] at h1
  omega

/-! ### Factorisation -/

lemma cplx_pow {c : ℕ} (a : ℕ) :
    (Complex.exp (2 * Real.pi * Complex.I / c)) ^ a =
      (Real.cos (theta c a) : ℂ) + (Real.sin (theta c a) : ℂ) * Complex.I := by
  rw [← Complex.exp_nat_mul]
  have : (a : ℂ) * (2 * Real.pi * Complex.I / c) = ((theta c a : ℝ) : ℂ) * Complex.I := by
    unfold theta; push_cast; ring
  rw [this, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- The cyclotomic polynomial over `ℝ` is the product of the real quadratics `X² - 2 cos θ_a X + 1`
over the representatives `a ∈ S`. -/
theorem cyclotomic_real_factor {c : ℕ} (hc : 3 ≤ c) :
    Polynomial.cyclotomic c ℝ =
      ∏ a ∈ S c, (X ^ 2 - C (2 * Real.cos (theta c a)) * X + 1) := by
  have hc0 : 0 < c := by omega
  have : NeZero c := ⟨by omega⟩
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / c) with hζ
  have hprim : IsPrimitiveRoot ζ c := Complex.isPrimitiveRoot_exp c (by omega)
  apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
  rw [Polynomial.map_cyclotomic,
    cyclotomic_eq_prod_X_sub_primitiveRoots hprim]
  have hpr : primitiveRoots c ℂ = (T c).image (fun a => ζ ^ a) := by
    ext μ
    rw [mem_primitiveRoots hc0, Finset.mem_image]
    constructor
    · intro h
      obtain ⟨a, ha, rfl⟩ := hprim.eq_pow_of_pow_eq_one h.pow_eq_one
      refine ⟨a, mem_T.2 ⟨ha, ?_⟩, rfl⟩
      exact (hprim.pow_iff_coprime hc0 a).1 h
    · rintro ⟨a, ha, rfl⟩
      exact (hprim.pow_iff_coprime hc0 a).2 (mem_T.1 ha).2
  rw [hpr, Finset.prod_image (fun a ha b hb h =>
      hprim.pow_inj (mem_T.1 ha).1 (mem_T.1 hb).1 h)]
  rw [T_eq_union hc, Finset.prod_union disjoint_S,
    Finset.prod_image image_inj, ← Finset.prod_mul_distrib, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun a ha => ?_
  have ha' := mem_S.1 ha
  have hu : ζ ^ (c - a) * ζ ^ a = 1 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
    exact hprim.pow_eq_one
  have e2 : ζ ^ (c - a) = (Real.cos (theta c a) : ℂ) - (Real.sin (theta c a) : ℂ) * Complex.I := by
    rw [cplx_pow (c := c) a] at hu
    have hn : ((Real.cos (theta c a) : ℂ) + (Real.sin (theta c a) : ℂ) * Complex.I) *
        ((Real.cos (theta c a) : ℂ) - (Real.sin (theta c a) : ℂ) * Complex.I) = 1 := by
      have := Real.cos_sq_add_sin_sq (theta c a)
      have h' : ((Real.cos (theta c a) : ℂ))^2 + (Real.sin (theta c a) : ℂ)^2 = 1 := by
        exact_mod_cast this
      linear_combination h' - ((Real.sin (theta c a) : ℂ))^2 * Complex.I_sq
    have hne : ((Real.cos (theta c a) : ℂ) + (Real.sin (theta c a) : ℂ) * Complex.I) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hn; exact zero_ne_one hn
    exact mul_right_cancel₀ hne (hu.trans (by rw [mul_comm]; exact hn.symm))
  rw [e2, cplx_pow]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one, Polynomial.map_C]
  have h1 : (algebraMap ℝ ℂ) (2 * Real.cos (theta c a)) = 2 * (Real.cos (theta c a) : ℂ) := by
    simp
  rw [h1]
  have h2 : (C (2 * (Real.cos (theta c a) : ℂ)) : ℂ[X]) =
      C ((Real.cos (theta c a) : ℂ) + (Real.sin (theta c a) : ℂ) * Complex.I) +
      C ((Real.cos (theta c a) : ℂ) - (Real.sin (theta c a) : ℂ) * Complex.I) := by
    rw [← C_add]; congr 1; ring
  have h3 : (C ((Real.cos (theta c a) : ℂ) + (Real.sin (theta c a) : ℂ) * Complex.I) *
      C ((Real.cos (theta c a) : ℂ) - (Real.sin (theta c a) : ℂ) * Complex.I) : ℂ[X]) = 1 := by
    rw [← C_mul]
    have := Real.cos_sq_add_sin_sq (theta c a)
    have h' : ((Real.cos (theta c a) : ℂ))^2 + (Real.sin (theta c a) : ℂ)^2 = 1 := by
      exact_mod_cast this
    rw [show ((Real.cos (theta c a) : ℂ) + (Real.sin (theta c a) : ℂ) * Complex.I) *
        ((Real.cos (theta c a) : ℂ) - (Real.sin (theta c a) : ℂ) * Complex.I) = 1 by
      linear_combination h' - ((Real.sin (theta c a) : ℂ))^2 * Complex.I_sq]
    simp
  rw [h2]
  linear_combination h3

end U11M10
