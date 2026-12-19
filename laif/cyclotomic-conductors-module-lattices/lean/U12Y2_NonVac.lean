import Mathlib
import CycA
import CycC
import U12A1_Defs
import U12L19_Norm
import U12XT11_NTRU
import U12Y2_Hyp
import U12Y2_Sub
import U12Y2_L115
import U12Y2_Rank2
import U12Y2_Ring
import U12Y2_Ntru
import U12Y2_NtruGram
import U12Y2_T11a
import U12Y2_T11c
import U12Y2_Wt
import U12Y2_Prod

/-!
# Non-vacuity of the oracle forms of Theorem 11(b),(c) at conductor 3
-/

open CycA U12A1 Polynomial U12L19 Matrix

namespace U12Y2

/-- The cyclotomic field of conductor three. -/
abbrev K3 := CyclotomicField 3 ℚ

instance : IsCyclotomicExtension {3} ℚ K3 := CyclotomicField.isCyclotomicExtension 3 ℚ

/-- A primitive third root of unity. -/
noncomputable def z3 : K3 := IsCyclotomicExtension.zeta 3 ℚ K3

theorem hz3 : IsPrimitiveRoot z3 3 := IsCyclotomicExtension.zeta_spec 3 ℚ K3

/-- The key `h = ζ` of the NTRU lattice. -/
noncomputable def hN : ↥(Rd 3 3 z3) := xiR z3 3 3

/-- The vector `z = (1, h)` of `M_h`. -/
noncomputable def zN : (ntruLat hz3 3 hN).Λ :=
  ⟨((1 : ↥(Rd 3 3 z3)), hN), by
    refine (mem_ntruSub hz3 3 hN _).2 ⟨0, ?_⟩
    show hN - 1 * hN = 3 • (0 : ↥(Rd 3 3 z3))
    simp⟩

theorem cK_one : cK hz3 ((1 : ↥(Rd 3 3 z3)) : (REuc hz3).Λ) = 1 := rfl

theorem cK_hN : cK hz3 (hN : (REuc hz3).Λ) = z3 := by
  show (hN : K3) = z3
  simp [hN, xiR]

theorem uN : uOf hz3 (zv hz3 3 hN zN) = 2 := by
  show cK hz3 ((1 : ↥(Rd 3 3 z3)) : (REuc hz3).Λ) * cj 3 K3 (cK hz3 ((1 : ↥(Rd 3 3 z3)) : (REuc hz3).Λ)) +
    cK hz3 (hN : (REuc hz3).Λ) * cj 3 K3 (cK hz3 (hN : (REuc hz3).Λ)) = 2
  rw [cK_one, cK_hN, cj_root 3 K3 (hz3.pow_eq_one)]
  have : z3 ≠ 0 := hz3.ne_zero (by norm_num)
  rw [map_one]
  field_simp
  norm_num

theorem normN : ((Algebra.norm ℚ (uOf hz3 (zv hz3 3 hN zN)) : ℚ) : ℝ) = 4 := by
  rw [uN]
  have : (2 : K3) = algebraMap ℚ K3 2 := by simp
  rw [this, Algebra.norm_algebraMap]
  have hf : Module.finrank ℚ K3 = 2 := by
    rw [IsCyclotomicExtension.finrank K3 (cyclotomic.irreducible_rat (by norm_num : 0 < 3))]
    rw [Nat.totient_prime Nat.prime_three]
  rw [hf]; norm_num

theorem nu3_pos : 0 < CycC.nu 3 := by rw [← nd_REuc hz3]; exact nd_pos _ _

/-- Non-vacuity of Theorem 11(c): conductor three, `q = 3`, `h = ζ`, `z = (1, h)`, `u = 2`,
`Nm(u)^(1/2) = 2 < 3`: `nd(R z) = ν_3 2^(1/2) < ν_3 3^(1/2) = nd(M_h)` and the oracle output
contains `z`. -/
theorem nonvac_11c (hU : CanonUnique) (h112 : Cor112aSemi) (h105 : L105Idx)
    {CF : FiltOracle} (hCF : IsCanonFilt CF) (hν : CycC.nu 3 ≤ 1) :
    nd (ntruLat hz3 3 hN) (Rz (ntruMod hz3 (by norm_num) hN) zN) =
        CycC.nu 3 * (2 : ℝ) ^ (1 / (2 : ℝ)) ∧
      nd (ntruLat hz3 3 hN) ⊤ = CycC.nu 3 * (3 : ℝ) ^ (1 / (2 : ℝ)) ∧
      nd (ntruLat hz3 3 hN) (Rz (ntruMod hz3 (by norm_num) hN) zN) <
        nd (ntruLat hz3 3 hN) ⊤ ∧
      ∃ Lx, rank2Out CF (ntruLat hz3 3 hN) = some Lx ∧ zN ∈ Lx := by
  have hφ : Nat.totient 3 = 2 := Nat.totient_prime Nat.prime_three
  have hzN : zN ≠ 0 := by
    intro h0
    have : (zv hz3 3 hN zN).1 = 0 := by rw [show zv hz3 3 hN zN = 0 from by rw [h0]; rfl]; rfl
    exact one_ne_zero (show (1 : ↥(Rd 3 3 z3)) = 0 from this)
  have h4 : ((4 : ℝ)) = 2 ^ (2 : ℝ) := by norm_num
  have hcond : ((Algebra.norm ℚ (uOf hz3 (zv hz3 3 hN zN)) : ℚ) : ℝ) ^ (1 / (Nat.totient 3 : ℝ)) <
      ((3 : ℕ) : ℝ) := by
    rw [normN, hφ, h4, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hnd := nd_Rz_ntru hz3 (by norm_num : 0 < 3) hN hzN
  have key := theorem11c hz3 hU h112 h105 hCF (by norm_num : 0 < 3) hN zN hzN (Or.inl hcond)
  obtain ⟨k1, _, k3, Lx, hLx, _, hzL, _⟩ := key
  refine ⟨?_, k1, k3, Lx, hLx, hzL⟩
  rw [hnd, normN, hφ, h4, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- The vector `(2, 0)` of the NTRU lattice with `q = 2`. -/
noncomputable def zF : (ntruLat hz3 2 hN).Λ :=
  ⟨((2 : ↥(Rd 3 3 z3)), (0 : ↥(Rd 3 3 z3))), by
    refine (mem_ntruSub hz3 2 hN _).2 ⟨-hN, ?_⟩
    show (0 : ↥(Rd 3 3 z3)) - 2 * hN = 2 • (-hN)
    rw [nsmul_eq_mul]; push_cast; ring⟩

theorem uF : uOf hz3 (zv hz3 2 hN zF) = 4 := by
  show cK hz3 ((2 : ↥(Rd 3 3 z3)) : (REuc hz3).Λ) *
      cj 3 K3 (cK hz3 ((2 : ↥(Rd 3 3 z3)) : (REuc hz3).Λ)) +
    cK hz3 ((0 : ↥(Rd 3 3 z3)) : (REuc hz3).Λ) *
      cj 3 K3 (cK hz3 ((0 : ↥(Rd 3 3 z3)) : (REuc hz3).Λ)) = 4
  have h2 : cK hz3 ((2 : ↥(Rd 3 3 z3)) : (REuc hz3).Λ) = 2 := rfl
  have h0 : cK hz3 ((0 : ↥(Rd 3 3 z3)) : (REuc hz3).Λ) = 0 := rfl
  rw [h2, h0, map_zero, mul_zero, add_zero, map_ofNat]
  norm_num

theorem normF : ((Algebra.norm ℚ (uOf hz3 (zv hz3 2 hN zF)) : ℚ) : ℝ) = 16 := by
  rw [uF]
  have : (4 : K3) = algebraMap ℚ K3 4 := by simp
  rw [this, Algebra.norm_algebraMap]
  have hf : Module.finrank ℚ K3 = 2 := by
    rw [IsCyclotomicExtension.finrank K3 (cyclotomic.irreducible_rat (by norm_num : 0 < 3))]
    rw [Nat.totient_prime Nat.prime_three]
  rw [hf]; norm_num

/-- Failing case of Theorem 11(c): for `z = (q, 0)` with `q = 2` the norm hypothesis fails and
`R z` is strictly sparser than `M_h`: `nd(R z) = 2 ν_3 > ν_3 2^(1/2) = nd(M_h)`. -/
theorem failing_11c :
    ¬ ((((Algebra.norm ℚ (uOf hz3 (zv hz3 2 hN zF)) : ℚ) : ℝ)) ^ (1 / (Nat.totient 3 : ℝ)) <
        ((2 : ℕ) : ℝ)) ∧
    nd (ntruLat hz3 2 hN) ⊤ < nd (ntruLat hz3 2 hN) (Rz (ntruMod hz3 (by norm_num) hN) zF) := by
  have hφ : Nat.totient 3 = 2 := Nat.totient_prime Nat.prime_three
  have hzF : zF ≠ 0 := by
    intro h0
    have : (zv hz3 2 hN zF).1 = 0 := by rw [show zv hz3 2 hN zF = 0 from by rw [h0]; rfl]; rfl
    exact two_ne_zero (show (2 : ↥(Rd 3 3 z3)) = 0 from this)
  have h16 : ((16 : ℝ)) = 2 ^ (4 : ℝ) := by norm_num
  have e1 : (16 : ℝ) ^ (1 / (2 : ℝ)) = 4 := by
    rw [h16, ← Real.rpow_mul (by norm_num)]; norm_num
  have e2 : (16 : ℝ) ^ (1 / (2 * (2 : ℝ))) = 2 := by
    rw [h16, ← Real.rpow_mul (by norm_num)]; norm_num
  refine ⟨?_, ?_⟩
  · rw [normF, hφ]; push_cast; rw [e1]; norm_num
  · rw [nd_Rz_ntru hz3 (by norm_num : 0 < 2) hN hzF, nd_ntruLat hz3 (by norm_num : 0 < 2) hN,
      normF, hφ]
    push_cast
    rw [e2]
    have hs : (2 : ℝ) ^ (1 / (2 : ℝ)) < 2 := by
      calc (2 : ℝ) ^ (1 / (2 : ℝ)) < (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    exact mul_lt_mul_of_pos_left hs nu3_pos

section Weighted

/-- The weighted orthogonal sum `R ⊕ R` with weights `(1, 4)`. -/
noncomputable abbrev Mw : EucLat := prodEuc (REuc hz3) (scEuc (REuc hz3) 4 (by norm_num))

/-- The `R`-module structure of the weighted sum. -/
noncomputable abbrev MwM : ModLat Mw 3 2 :=
  prodMod (RMod hz3) (scMod (RMod hz3) 4 (by norm_num))

/-- The first summand. -/
noncomputable def W1 : Submodule ℤ Mw.Λ := LinearMap.range (LinearMap.inl ℤ (REuc hz3).Λ (REuc hz3).Λ)

/-- The second summand. -/
noncomputable def W2 : Submodule ℤ Mw.Λ := LinearMap.range (LinearMap.inr ℤ (REuc hz3).Λ (REuc hz3).Λ)

theorem nsmul_R (n : ℕ) (hn : 0 < n) (y : ↥(Rd 3 3 z3)) (h : n • y = 0) : y = 0 := by
  have h1 : ((n • y : ↥(Rd 3 3 z3)) : K3) = 0 := by rw [h]; rfl
  have h2 : (n : K3) * (y : K3) = 0 := by
    have : ((n • y : ↥(Rd 3 3 z3)) : K3) = n • (y : K3) := rfl
    rw [this, nsmul_eq_mul] at h1; exact h1
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd h3 (by exact_mod_cast hn.ne')
  · exact Subtype.ext h3

theorem mem_W1 (p : Mw.Λ) : p ∈ W1 ↔ p.2 = 0 := by
  constructor
  · rintro ⟨a, rfl⟩; rfl
  · intro h; exact ⟨p.1, Prod.ext rfl h.symm⟩

theorem mem_W2 (p : Mw.Λ) : p ∈ W2 ↔ p.1 = 0 := by
  constructor
  · rintro ⟨a, rfl⟩; rfl
  · intro h; exact ⟨p.2, Prod.ext h.symm rfl⟩

theorem phi3 : Nat.totient 3 = 2 := Nat.totient_prime Nat.prime_three

theorem rk_R : rkL (REuc hz3) ⊤ = 2 := by
  rw [rkL_top]; exact (finrank_R hz3).trans phi3

theorem line_W1 : Line MwM W1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [mem_W1] at hx ⊢
    show (RMod hz3).ζ x.1 |> fun _ => (scMod (RMod hz3) 4 (by norm_num)).ζ x.2 = 0
    rw [show x.2 = 0 from hx]; simp
  · rintro x ⟨n, hn, h⟩
    rw [mem_W1] at h ⊢
    have : n • x.2 = 0 := h
    exact nsmul_R n hn _ this
  · have := (detSq_range_scaled (REuc hz3) Mw (LinearMap.inl ℤ _ _) LinearMap.inl_injective 1
      (fun x y => by
        show (REuc hz3).B x y + (scEuc (REuc hz3) 4 (by norm_num)).B 0 0 = 1 * (REuc hz3).B x y
        simp)).1
    rw [rk_R] at this
    exact this.trans phi3.symm

theorem line_W2 : Line MwM W2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [mem_W2] at hx ⊢
    show (RMod hz3).ζ x.1 = 0
    rw [show x.1 = 0 from hx]; simp
  · rintro x ⟨n, hn, h⟩
    rw [mem_W2] at h ⊢
    have : n • x.1 = 0 := h
    exact nsmul_R n hn _ this
  · have := (detSq_range_scaled (REuc hz3) Mw (LinearMap.inr ℤ _ _) LinearMap.inr_injective 4
      (fun x y => by
        show (REuc hz3).B 0 0 + (scEuc (REuc hz3) 4 (by norm_num)).B x y = 4 * (REuc hz3).B x y
        simp [scEuc_B])).1
    rw [rk_R] at this
    exact this.trans phi3.symm

theorem detSq_R3 : detSq (REuc hz3) ⊤ = CycC.nu 3 ^ 4 := by
  have := detSq_REuc hz3
  rw [phi3] at this; simpa using this

theorem pw (x : ℝ) (hx : 0 ≤ x) (m : ℕ) (hm : 0 < m) : (x ^ m) ^ (1 / (m : ℝ)) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  have : (m : ℝ) * (1 / (m : ℝ)) = 1 := by field_simp
  rw [this, Real.rpow_one]

theorem nd_W1 : nd Mw W1 = CycC.nu 3 := by
  obtain ⟨h1, h2⟩ := detSq_range_scaled (REuc hz3) Mw (LinearMap.inl ℤ _ _) LinearMap.inl_injective 1
    (fun x y => by
      show (REuc hz3).B x y + (scEuc (REuc hz3) 4 (by norm_num)).B 0 0 = 1 * (REuc hz3).B x y
      simp)
  have e : W1 = LinearMap.range (LinearMap.inl ℤ (REuc hz3).Λ (REuc hz3).Λ) := rfl
  unfold nd; rw [e, h1, h2, rk_R, detSq_R3]
  have := pw (CycC.nu 3) nu3_pos.le 4 (by norm_num)
  simp only [Rat.cast_one, one_pow, one_mul]
  convert this using 2
  norm_num

theorem nd_W2 : nd Mw W2 = 2 * CycC.nu 3 := by
  obtain ⟨h1, h2⟩ := detSq_range_scaled (REuc hz3) Mw (LinearMap.inr ℤ _ _) LinearMap.inr_injective 4
    (fun x y => by
      show (REuc hz3).B 0 0 + (scEuc (REuc hz3) 4 (by norm_num)).B x y = 4 * (REuc hz3).B x y
      simp [scEuc_B])
  have e : W2 = LinearMap.range (LinearMap.inr ℤ (REuc hz3).Λ (REuc hz3).Λ) := rfl
  unfold nd; rw [e, h1, h2, rk_R, detSq_R3]
  have := pw (2 * CycC.nu 3) (by have := nu3_pos; positivity) 4 (by norm_num)
  have h16 : ((4 : ℚ) : ℝ) ^ 2 * CycC.nu 3 ^ 4 = (2 * CycC.nu 3) ^ 4 := by push_cast; ring
  rw [h16]
  convert this using 2
  norm_num

theorem nd_Mw : nd Mw ⊤ = Real.sqrt 2 * CycC.nu 3 := by
  have hscale := (detSq_range_scaled (REuc hz3) (scEuc (REuc hz3) 4 (by norm_num))
    LinearMap.id Function.injective_id 4 (fun x y => by
      show (4 : ℚ) * (REuc hz3).B x y = 4 * (REuc hz3).B x y; rfl))
  rw [LinearMap.range_id, rk_R] at hscale
  have hrk : rkL Mw ⊤ = 4 := by rw [rkL_prod, rkL_top, rkL_top]; 
                                have := rk_R; rw [rkL_top] at this; 
                                show _ + Module.finrank ℤ (REuc hz3).Λ = 4
                                omega
  have hs := nu3_pos
  unfold nd
  rw [hrk, detSq_prod, hscale.2, detSq_R3]
  have h8 : (Real.sqrt 2 * CycC.nu 3) ^ 8 = CycC.nu 3 ^ 4 * (((4 : ℚ) : ℝ) ^ 2 * CycC.nu 3 ^ 4) := by
    have : Real.sqrt 2 ^ 8 = 16 := by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc Real.sqrt 2 ^ 8 = (Real.sqrt 2 ^ 2) ^ 4 := by ring
        _ = 16 := by rw [h2]; norm_num
    rw [mul_pow, this]; push_cast; ring
  rw [← h8]
  have := pw (Real.sqrt 2 * CycC.nu 3) (by positivity) 8 (by norm_num)
  convert this using 2
  norm_num

theorem nd_lt_Mw : nd Mw W1 < nd Mw ⊤ := by
  rw [nd_W1, nd_Mw]
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  nlinarith [nu3_pos]

theorem nd_W2_ge : nd Mw ⊤ < nd Mw W2 := by
  rw [nd_W2, nd_Mw]
  have h1 : Real.sqrt 2 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  nlinarith [nu3_pos]

/-- Non-vacuity of Theorem 11(b): the lattice `R ⊕ R` with weights `(1, 4)` is not semistable,
the oracle returns the first summand, which is a line of density `ν_3 < nd M = 2^(1/2) ν_3`. The
second summand has density `2 ν_3 > nd M`, is a line, and differs from the output: the uniqueness
clause needs the hypothesis `nd W < nd M`. -/
theorem nonvac_11b (hU : CanonUnique) (h112 : Cor112aSemi) (h105 : L105Idx)
    {CF : FiltOracle} (hCF : IsCanonFilt CF) :
    rank2Out CF Mw = some W1 ∧ ¬ SemistableQ Mw ⊥ ⊤ ∧ Line MwM W1 ∧ nd Mw W1 < nd Mw ⊤ ∧
      (Line MwM W2 ∧ ¬ nd Mw W2 < nd Mw ⊤ ∧ W2 ≠ W1) := by
  obtain ⟨hb1, hb2, hb3⟩ := theorem11b hU h112 h105 hCF MwM (by norm_num : 0 < 3)
  have hsome : rank2Out CF Mw = some W1 := by
    cases hr : rank2Out CF Mw with
    | none =>
      have hsem := hb1.1 hr
      have := hb2 hsem W1 line_W1
      linarith [nd_lt_Mw]
    | some Lx =>
      have := (hb3 Lx hr).2.2.1 W1 line_W1 nd_lt_Mw
      rw [this]
  refine ⟨hsome, ?_, line_W1, nd_lt_Mw, line_W2, not_lt.2 nd_W2_ge.le, ?_⟩
  · intro hsem
    have := hb1.2 hsem
    rw [hsome] at this
    exact absurd this (by simp)
  · intro h
    have hm : (((0 : ↥(Rd 3 3 z3)), (1 : ↥(Rd 3 3 z3))) : Mw.Λ) ∈ W2 := (mem_W2 _).2 rfl
    rw [h, mem_W1] at hm
    exact one_ne_zero (show (1 : ↥(Rd 3 3 z3)) = 0 from hm)

end Weighted

end U12Y2
