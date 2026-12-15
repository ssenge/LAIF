import Mathlib
namespace MultiFactor

open Finset

set_option linter.unusedSectionVars false

/-- The primes `p ≤ X` that do not divide `N`. -/
def primesUpTo (N X : ℕ) : Finset ℕ := (range (X + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ N)

/-- Average of a real function over a finite set. -/
noncomputable def avgR {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ℝ := (s.card : ℝ)⁻¹ * ∑ i ∈ s, f i

/-- Average of a complex function over a finite set. -/
noncomputable def avgC {ι : Type*} (s : Finset ι) (f : ι → ℂ) : ℂ := (s.card : ℂ)⁻¹ * ∑ i ∈ s, f i

/-- The product of the character sums `∑_{|h| ≤ H} χ^h(b_i)`. -/
noncomputable def Fchar {N : ℕ} (χ : DirichletCharacter ℂ N) (H d : ℕ) (b : Fin d → ℕ) : ℂ :=
  ∏ i, ∑ h ∈ Icc (-(H : ℤ)) H, (χ (b i : ZMod N)) ^ h

variable {N : ℕ} [NeZero N]

/-- For a unit, the group power of a character is the power of its value. -/
lemma zpow_apply_unit (χ : DirichletCharacter ℂ N) (k : ℤ) (a : ZMod N) (ha : IsUnit a) :
    (χ ^ k) a = (χ a) ^ k := by
  have h : ∀ n : ℕ, (χ ^ n) a = (χ a) ^ n := fun n => by
    simpa using MulChar.pow_apply_coe χ n ha.unit
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast, zpow_natCast]
    exact h n
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, MulChar.inv_apply_eq_inv', h n]

omit [NeZero N] in
lemma coprime_isUnit {X : ℕ} {p : ℕ} (hp : p ∈ primesUpTo N X) : IsUnit (p : ZMod N) := by
  simp only [primesUpTo, mem_filter] at hp
  rw [ZMod.isUnit_iff_coprime]
  exact (Nat.Prime.coprime_iff_not_dvd hp.2.1).mpr hp.2.2

/-- average of a product over independent uniform samples -/
lemma avg_prod {P : Finset ℕ} (f : ℕ → ℝ) (d : ℕ) :
    avgR (Fintype.piFinset fun _ : Fin d => P) (fun b => ∏ i, f (b i)) = (avgR P f) ^ d := by
  unfold avgR
  rw [← Finset.prod_univ_sum (fun _ : Fin d => P) (fun _ j => f j)]
  simp [Fintype.card_piFinset, mul_pow, Finset.prod_const, inv_pow]


lemma norm_chi_eq_one (χ : DirichletCharacter ℂ N) {a : ZMod N} (ha : IsUnit a) : ‖χ a‖ = 1 := by
  simpa using DirichletCharacter.unit_norm_eq_one χ ha.unit

/-- `|∑_{|h| ≤ H} w^h|² = ∑∑ w^{h-h'}` for `|w| = 1`. -/
lemma sq_norm_sum_zpow (w : ℂ) (hw : ‖w‖ = 1) (H : ℕ) :
    ((‖∑ h ∈ Icc (-(H : ℤ)) H, w ^ h‖ ^ 2 : ℝ) : ℂ) =
      ∑ h ∈ Icc (-(H : ℤ)) H, ∑ h' ∈ Icc (-(H : ℤ)) H, w ^ (h - h') := by
  have hw0 : w ≠ 0 := by intro h; rw [h] at hw; simp at hw
  have hc : (starRingEnd ℂ) w = w⁻¹ := by
    have : w * (starRingEnd ℂ) w = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; simp
    exact eq_inv_of_mul_eq_one_right this
  set z := ∑ h ∈ Icc (-(H : ℤ)) H, w ^ h with hz
  have h1 : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : (starRingEnd ℂ) z = ∑ h' ∈ Icc (-(H : ℤ)) H, (w⁻¹) ^ h' := by
    rw [hz, map_sum]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [map_zpow₀, hc]
  rw [h1, h2, hz, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
  rw [inv_zpow', zpow_sub₀ hw0, div_eq_mul_inv, zpow_neg]


/-- The first moment of `χ^k` over the sample set. -/
noncomputable def mom (χ : DirichletCharacter ℂ N) (P : Finset ℕ) (k : ℤ) : ℂ :=
  avgC P (fun p => (χ (p : ZMod N)) ^ k)

lemma avg_G_le (χ : DirichletCharacter ℂ N) (P : Finset ℕ) (hP : P.Nonempty)
    (hunit : ∀ p ∈ P, IsUnit (p : ZMod N)) (H : ℕ) :
    avgR P (fun p => ‖∑ h ∈ Icc (-(H : ℤ)) H, (χ (p : ZMod N)) ^ h‖ ^ 2) ≤
      (2 * H + 1) * ∑ k ∈ Icc (-(2 * H : ℤ)) (2 * H), ‖mom χ P k‖ := by
  set G : ℕ → ℝ := fun p => ‖∑ h ∈ Icc (-(H : ℤ)) H, (χ (p : ZMod N)) ^ h‖ ^ 2 with hG
  have hGnn : ∀ p, 0 ≤ G p := fun p => by positivity
  have e1 : ∑ p ∈ P, ((G p : ℝ) : ℂ) = ∑ h ∈ Icc (-(H : ℤ)) H, ∑ h' ∈ Icc (-(H : ℤ)) H,
      ∑ p ∈ P, (χ (p : ZMod N)) ^ (h - h') := by
    rw [Finset.sum_congr rfl (fun p hp => sq_norm_sum_zpow _ (norm_chi_eq_one χ (hunit p hp)) H)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_comm]
  have hcast : ((avgR P G : ℝ) : ℂ) = ∑ h ∈ Icc (-(H : ℤ)) H, ∑ h' ∈ Icc (-(H : ℤ)) H,
      mom χ P (h - h') := by
    have : ((avgR P G : ℝ) : ℂ) = (P.card : ℂ)⁻¹ * ∑ p ∈ P, ((G p : ℝ) : ℂ) := by
      simp [avgR]
    rw [this, e1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rfl
  have hnn : 0 ≤ avgR P G := mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => hGnn p)
  have hnorm : avgR P G = ‖((avgR P G : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
  have hinner : ∀ h ∈ Icc (-(H : ℤ)) H, ∑ h' ∈ Icc (-(H : ℤ)) H, ‖mom χ P (h - h')‖ ≤
      ∑ k ∈ Icc (-(2 * H : ℤ)) (2 * H), ‖mom χ P k‖ := by
    intro h hh
    rw [mem_Icc] at hh
    rw [← Finset.sum_image (f := fun k => ‖mom χ P k‖) (g := fun h' => h - h')
      (fun x _ y _ hxy => by simpa using hxy)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      simp only [mem_image, mem_Icc] at hk ⊢
      obtain ⟨h', hh', rfl⟩ := hk
      omega
    · intros; positivity
  have hcard : (Icc (-(H : ℤ)) H).card = 2 * H + 1 := by
    rw [Int.card_Icc]; omega
  calc avgR P G = ‖((avgR P G : ℝ) : ℂ)‖ := hnorm
    _ = ‖∑ h ∈ Icc (-(H : ℤ)) H, ∑ h' ∈ Icc (-(H : ℤ)) H, mom χ P (h - h')‖ := by rw [hcast]
    _ ≤ ∑ h ∈ Icc (-(H : ℤ)) H, ∑ h' ∈ Icc (-(H : ℤ)) H, ‖mom χ P (h - h')‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => norm_sum_le _ _)
    _ ≤ ∑ h ∈ Icc (-(H : ℤ)) H, ∑ k ∈ Icc (-(2 * H : ℤ)) (2 * H), ‖mom χ P k‖ :=
        Finset.sum_le_sum hinner
    _ = (2 * H + 1) * ∑ k ∈ Icc (-(2 * H : ℤ)) (2 * H), ‖mom χ P k‖ := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring

/-- The number of `k` with `|k| ≤ 2H` and `χ^k` principal is at most `4H/ord χ + 1`. -/
lemma card_principal_le (χ : DirichletCharacter ℂ N) (H : ℕ) :
    (((Icc (-(2 * H : ℤ)) (2 * H)).filter (fun k => χ ^ k = 1)).card : ℝ) ≤
      4 * H / (orderOf χ : ℝ) + 1 := by
  set o := orderOf χ with ho
  have hopos : 0 < o := MulChar.orderOf_pos χ
  set q := 2 * H / o with hq
  have hsub : (Icc (-(2 * H : ℤ)) (2 * H)).filter (fun k => χ ^ k = 1) ⊆
      (Icc (-(q : ℤ)) q).image (fun j => (o : ℤ) * j) := by
    intro k hk
    simp only [mem_filter, mem_Icc] at hk
    obtain ⟨⟨hk1, hk2⟩, hk3⟩ := hk
    have hdvd : (o : ℤ) ∣ k := (orderOf_dvd_iff_zpow_eq_one).mpr hk3
    obtain ⟨j, rfl⟩ := hdvd
    rw [mem_image]
    refine ⟨j, ?_, rfl⟩
    have hoz : (0 : ℤ) < o := by exact_mod_cast hopos
    have hqz : (q : ℤ) = (2 * H : ℤ) / o := by
      rw [hq]; push_cast; rfl
    rw [mem_Icc, hqz]
    constructor
    · have : -j ≤ (2 * H : ℤ) / o := by
        rw [Int.le_ediv_iff_mul_le hoz]; nlinarith
      linarith
    · rw [Int.le_ediv_iff_mul_le hoz]; nlinarith
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  have hcard2 : ((Icc (-(q : ℤ)) q).card : ℝ) = 2 * q + 1 := by
    rw [Int.card_Icc]; 
    have : ((q : ℤ) + 1 - -(q : ℤ)).toNat = 2 * q + 1 := by omega
    rw [this]; push_cast; ring
  have hq' : (q : ℝ) ≤ 2 * H / o := by
    have := Nat.cast_div_le (α := ℝ) (m := 2 * H) (n := o)
    simpa [hq] using this
  calc (((Icc (-(2 * H : ℤ)) (2 * H)).filter (fun k => χ ^ k = 1)).card : ℝ)
      ≤ ((Icc (-(q : ℤ)) q).card : ℝ) := by exact_mod_cast hcard
    _ = 2 * q + 1 := hcard2
    _ ≤ 4 * H / o + 1 := by
        have : (2 : ℝ) * (2 * H / o) = 4 * H / o := by ring
        linarith

/-- the first moment of any `χ^k` has norm at most `1` -/
lemma norm_mom_le_one (χ : DirichletCharacter ℂ N) (P : Finset ℕ)
    (hunit : ∀ p ∈ P, IsUnit (p : ZMod N)) (k : ℤ) : ‖mom χ P k‖ ≤ 1 := by
  unfold mom avgC
  rw [norm_mul, norm_inv]
  rcases P.eq_empty_or_nonempty with rfl | hne
  · simp
  have hc : (0 : ℝ) < P.card := by exact_mod_cast hne.card_pos
  have h1 : ‖∑ p ∈ P, (χ (p : ZMod N)) ^ k‖ ≤ P.card := by
    calc ‖∑ p ∈ P, (χ (p : ZMod N)) ^ k‖ ≤ ∑ p ∈ P, ‖(χ (p : ZMod N)) ^ k‖ := norm_sum_le _ _
      _ = ∑ p ∈ P, (1 : ℝ) := Finset.sum_congr rfl fun p hp => by
          rw [norm_zpow, norm_chi_eq_one χ (hunit p hp), one_zpow]
      _ = P.card := by simp
  have : ‖(P.card : ℂ)‖ = P.card := by simp
  rw [this]
  calc (P.card : ℝ)⁻¹ * ‖∑ p ∈ P, (χ (p : ZMod N)) ^ k‖ ≤ (P.card : ℝ)⁻¹ * P.card :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1 := inv_mul_cancel₀ hc.ne'

/-- the sum of first moments over `|k| ≤ 2H` -/
lemma sum_mom_le (χ : DirichletCharacter ℂ N) (P : Finset ℕ)
    (hunit : ∀ p ∈ P, IsUnit (p : ZMod N)) (ε : ℝ)
    (hchar : ∀ ψ : DirichletCharacter ℂ N, ψ ≠ 1 → ‖avgC P (fun p => ψ (p : ZMod N))‖ ≤ ε)
    (hε : 0 ≤ ε) (H : ℕ) :
    ∑ k ∈ Icc (-(2 * H : ℤ)) (2 * H), ‖mom χ P k‖ ≤
      4 * H / (orderOf χ : ℝ) + 1 + (4 * H + 1) * ε := by
  have hpt : ∀ k : ℤ, ‖mom χ P k‖ ≤ if χ ^ k = 1 then 1 else ε := by
    intro k
    split_ifs with h
    · exact norm_mom_le_one χ P hunit k
    · have : mom χ P k = avgC P (fun p => (χ ^ k) (p : ZMod N)) := by
        unfold mom avgC
        congr 1
        refine Finset.sum_congr rfl fun p hp => ?_
        exact (zpow_apply_unit χ k p (hunit p hp)).symm
      rw [this]; exact hchar _ h
  calc ∑ k ∈ Icc (-(2 * H : ℤ)) (2 * H), ‖mom χ P k‖
      ≤ ∑ k ∈ Icc (-(2 * H : ℤ)) (2 * H), (if χ ^ k = 1 then (1 : ℝ) else ε) :=
        Finset.sum_le_sum fun k _ => hpt k
    _ = (((Icc (-(2 * H : ℤ)) (2 * H)).filter (fun k => χ ^ k = 1)).card : ℝ) +
        (((Icc (-(2 * H : ℤ)) (2 * H)).filter (fun k => ¬ χ ^ k = 1)).card : ℝ) * ε := by
        rw [Finset.sum_ite]; simp
    _ ≤ (4 * H / (orderOf χ : ℝ) + 1) + (4 * H + 1) * ε := by
        have h1 := card_principal_le χ H
        have h2 : (((Icc (-(2 * H : ℤ)) (2 * H)).filter (fun k => ¬ χ ^ k = 1)).card : ℝ) ≤
            4 * H + 1 := by
          have := Finset.card_filter_le (Icc (-(2 * H : ℤ)) (2 * H)) (fun k => ¬ χ ^ k = 1)
          have h3 : ((Icc (-(2 * H : ℤ)) (2 * H)).card : ℝ) = 4 * H + 1 := by
            rw [Int.card_Icc]
            have : ((2 * (H : ℤ)) + 1 - -(2 * (H : ℤ))).toNat = 4 * H + 1 := by omega
            rw [this]; push_cast; ring
          calc _ ≤ ((Icc (-(2 * H : ℤ)) (2 * H)).card : ℝ) := by exact_mod_cast this
            _ = _ := h3
        nlinarith

/-- Lemma 1, step 2: second moment of `F_{χ,H}` over `d` independent uniform primes `≤ X` not
dividing `N`, when every non-principal character has first moment at most `e^{-10 d}` and `χ`
has order at least `e^{10 d}`, `H ≥ e^{10 d}`. -/
theorem second_moment_bound (X d H : ℕ) (hP : (primesUpTo N X).Nonempty)
    (hH : Real.exp (10 * d) ≤ H) (χ : DirichletCharacter ℂ N)
    (hord : Real.exp (10 * d) ≤ (orderOf χ : ℝ))
    (hchar : ∀ ψ : DirichletCharacter ℂ N, ψ ≠ 1 →
      ‖avgC (primesUpTo N X) (fun p => ψ (p : ZMod N))‖ ≤ Real.exp (-10 * d)) :
    avgR (Fintype.piFinset fun _ : Fin d => primesUpTo N X)
        (fun b => ‖Fchar χ H d b‖ ^ 2) ≤
      30 ^ d * Real.exp (-10 * (d : ℝ) ^ 2) * (H : ℝ) ^ (2 * d) := by
  set P := primesUpTo N X with hPdef
  have hunit : ∀ p ∈ P, IsUnit (p : ZMod N) := fun p hp => coprime_isUnit hp
  set u := Real.exp (-10 * (d : ℝ)) with hu
  have hu0 : 0 < u := Real.exp_pos _
  have hexp : Real.exp (10 * d) * u = 1 := by
    rw [hu, ← Real.exp_add]; simp
  have hu1 : u ≤ 1 := by
    rw [hu]; exact Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) d])
  have hH1 : (1 : ℝ) ≤ H * u := by
    calc (1 : ℝ) = Real.exp (10 * d) * u := hexp.symm
      _ ≤ H * u := mul_le_mul_of_nonneg_right hH hu0.le
  have hHpos : (1 : ℝ) ≤ H := by nlinarith
  set G : ℕ → ℝ := fun p => ‖∑ h ∈ Icc (-(H : ℤ)) H, (χ (p : ZMod N)) ^ h‖ ^ 2 with hG
  have hF : ∀ b : Fin d → ℕ, ‖Fchar χ H d b‖ ^ 2 = ∏ i, G (b i) := by
    intro b
    unfold Fchar
    rw [norm_prod, ← Finset.prod_pow]
  simp_rw [hF]
  rw [avg_prod G d]
  have hGP : avgR P G ≤ (2 * H + 1) * ∑ k ∈ Icc (-(2 * H : ℤ)) (2 * H), ‖mom χ P k‖ :=
    avg_G_le χ P hP hunit H
  have hS := sum_mom_le χ P hunit u hchar hu0.le H
  have hord1 : 4 * (H : ℝ) / (orderOf χ : ℝ) ≤ 4 * H * u := by
    have hopos : (0 : ℝ) < orderOf χ := lt_of_lt_of_le (Real.exp_pos _) hord
    rw [div_le_iff₀ hopos]
    have : (1 : ℝ) ≤ orderOf χ * u := by
      calc (1 : ℝ) = Real.exp (10 * d) * u := hexp.symm
        _ ≤ orderOf χ * u := mul_le_mul_of_nonneg_right hord hu0.le
    nlinarith
  have hS2 : ∑ k ∈ Icc (-(2 * H : ℤ)) (2 * H), ‖mom χ P k‖ ≤ 10 * H * u := by
    nlinarith
  have hGP2 : avgR P G ≤ 30 * H ^ 2 * u := by
    have h3 : (2 * (H : ℝ) + 1) ≤ 3 * H := by linarith
    have hpos : (0 : ℝ) ≤ 10 * H * u := by positivity
    calc avgR P G ≤ (2 * H + 1) * ∑ k ∈ Icc (-(2 * H : ℤ)) (2 * H), ‖mom χ P k‖ := hGP
      _ ≤ (3 * H) * (10 * H * u) :=
        mul_le_mul h3 hS2 (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
      _ = 30 * H ^ 2 * u := by ring
  have hnn : 0 ≤ avgR P G := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun p _ => by simp only [hG]; positivity)
  calc (avgR P G) ^ d ≤ (30 * (H : ℝ) ^ 2 * u) ^ d := pow_le_pow_left₀ hnn hGP2 d
    _ = 30 ^ d * Real.exp (-10 * (d : ℝ) ^ 2) * (H : ℝ) ^ (2 * d) := by
      rw [mul_pow, mul_pow, ← pow_mul, hu, ← Real.exp_nat_mul]
      have : (d : ℝ) * (-10 * (d : ℝ)) = -10 * (d : ℝ) ^ 2 := by ring
      rw [this]; ring

end MultiFactor
