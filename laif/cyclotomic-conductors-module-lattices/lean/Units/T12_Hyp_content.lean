import Mathlib
import Targets.LatDefs

/-!
# Unit T12_Hyp_content: the cited results used as hypotheses are satisfiable

Mathematics.  Each named hypothesis of `Targets.LatDefs` (`DiscrCyc`, `RingIntCyc`, `RingIntReal`, `CanFiltExists`,
`Thm107`, `SlopeIneq`) is about statements that hold in the smallest cases; this unit records an instance of each (so
that none of the main theorems is vacuous because of an unsatisfiable hypothesis), together with the failing
case of the definitions of slope and canonical filtration.  The hypotheses themselves are results of other papers
or classical ([1, Section 10], [1, Theorem 10.7], [1, Lemma 10.6], [5, Prop. 2.7, Thm. 4.2, Prop. 2.16]) and are not
proved here.
-/

open Targets NumberField

namespace Targets

/-- `DiscrCyc` at `c = 3`: `|Δ| = 3 = 3^2 / 3^(2/2)`. -/
theorem discrCyc_instance :
    |(NumberField.discr (CyclotomicField 3 ℚ) : ℝ)| =
      (3 : ℝ) ^ Nat.totient 3 / ∏ p ∈ (3 : ℕ).primeFactors, (p : ℝ) ^ (Nat.totient 3 / (p - 1)) := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : NeZero (3:ℕ) := ⟨by norm_num⟩
  have hc : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) := by
    have h0 : @IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) _ _ (CyclotomicField.algebra 3 ℚ) :=
      inferInstance
    convert h0
    exact Subsingleton.elim _ _
  have h := IsCyclotomicExtension.Rat.discr_prime 3 (CyclotomicField 3 ℚ)
  rw [h]
  have ht : Nat.totient 3 = 2 := by decide
  have hp : (3 : ℕ).primeFactors = {3} := Nat.Prime.primeFactors (by norm_num)
  rw [ht, hp]
  norm_num

/-- `RingIntReal` at `d = 1`. -/
theorem ringIntReal_instance : ∀ x : Eplus 1, IsIntegral ℤ x → x ∈ Algebra.adjoin ℤ {thetaE 1} := by
  intro x hx
  have hz : zetaC 1 = 1 := by simp [zetaC]
  have hmem : (x : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ) := by
    have h2 : zetaC 1 + (zetaC 1)⁻¹ = ((2 : ℚ) : ℂ) := by rw [hz]; norm_num
    have : Eplus 1 = ⊥ := by
      unfold Eplus
      rw [IntermediateField.adjoin_simple_eq_bot_iff]
      rw [h2]; exact IntermediateField.algebraMap_mem _ _
    exact this.le x.2
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hmem
  have hint : IsIntegral ℤ (q : ℚ) := by
    have h1 : IsIntegral ℤ (x : ℂ) := by
      exact hx.map (Eplus 1).val.toIntAlgHom
    rw [← hq] at h1
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ ℂ) (algebraMap ℚ ℂ).injective).mp h1
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have : x = (n : Eplus 1) := by
    apply Subtype.ext
    rw [← hq]; simp [← hn]
  rw [this]
  exact intCast_mem _ n


section EuclidHelp

theorem isOStable_rat {V : Type*} [AddCommGroup V] [Module ℚ V] (M : Submodule ℤ V) :
    IsOStable ℚ M := by
  intro a x hx
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp a.2
  have : (a : ℚ) • x = y • x := by
    have h2 : ((a : 𝓞 ℚ) : ℚ) = (y : ℚ) :=
      calc ((a : 𝓞 ℚ) : ℚ) = algebraMap ℤ ℚ y := hy.symm
        _ = y := by simp
    rw [h2, Int.cast_smul_eq_zsmul ℚ]
  rw [this]
  exact M.smul_mem y hx

variable {N : ℕ}

theorem euclid_sum (G : Matrix (Fin N) (Fin N) ℝ) (x y : Fin N → ℚ) :
    ∑ σ : ℚ →+* ℝ, (euclid G).h σ ((euclid G).ι σ x) ((euclid G).ι σ y) =
      ∑ i, ∑ j, (x i : ℝ) * G i j * (y j : ℝ) := by
  rw [Finset.sum_eq_single (Rat.castHom ℝ)]
  · show Matrix.toLinearMap₂' ℝ G (fun i => ((x i : ℚ) : ℝ)) (fun i => ((y i : ℚ) : ℝ)) = _
    rw [Matrix.toLinearMap₂'_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [smul_eq_mul]; ring
  · intro σ _ hσ; exact absurd (Subsingleton.elim _ _) hσ
  · intro h; exact absurd (Finset.mem_univ _) h

theorem gramDet_euclid (G : Matrix (Fin N) (Fin N) ℝ) {n : ℕ} (b : Fin n → Fin N → ℚ) :
    (euclid G).gramDet b =
      Matrix.det (Matrix.of fun i j : Fin n => ∑ k, ∑ l, (b i k : ℝ) * G k l * (b j l : ℝ)) := by
  simp only [Herm.gramDet, euclid_sum]

theorem gramDet_sq (G : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → Fin N → ℚ) :
    (euclid G).gramDet b = (Matrix.of fun i k => (b i k : ℝ)).det ^ 2 * G.det := by
  rw [gramDet_euclid]
  have : (Matrix.of fun i j : Fin N => ∑ k, ∑ l, (b i k : ℝ) * G k l * (b j l : ℝ)) =
      (Matrix.of fun i k => (b i k : ℝ)) * G * (Matrix.of fun i k => (b i k : ℝ)).transpose := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [this, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

theorem rk_basis {n : ℕ} {T : Submodule ℤ (Fin N → ℚ)} {b : Fin n → Fin N → ℚ}
    (h : IsZBasisOf T b) : rk ℚ T = n := by
  have hli : LinearIndependent ℚ b := (LinearIndependent.iff_fractionRing ℤ ℚ).mp h.1
  unfold rk
  rw [← h.2, Submodule.span_span_of_tower ℤ ℚ, finrank_span_eq_card hli]
  simp

theorem deg_euclid_cases (G : Matrix (Fin N) (Fin N) ℝ) (T : Submodule ℤ (Fin N → ℚ))
    (h : ∃ (n : ℕ) (b : Fin n → Fin N → ℚ), IsZBasisOf T b) :
    ∃ (n : ℕ) (b : Fin n → Fin N → ℚ), IsZBasisOf T b ∧
      (euclid G).deg T = -(1 / 2) * Real.log |(euclid G).gramDet b| := by
  refine ⟨_, _, h.choose_spec.choose_spec, ?_⟩
  unfold Herm.deg
  rw [dif_pos h]
  simp [NumberField.discr_rat]

theorem deg_euclid_nobasis (G : Matrix (Fin N) (Fin N) ℝ) (T : Submodule ℤ (Fin N → ℚ))
    (h : ¬ ∃ (n : ℕ) (b : Fin n → Fin N → ℚ), IsZBasisOf T b) : (euclid G).deg T = 0 := by
  unfold Herm.deg
  rw [dif_neg h]

theorem intLat_coord {x : Fin N → ℚ} (hx : x ∈ intLat N) : ∃ z : Fin N → ℤ, ∀ i, x i = z i := by
  unfold intLat at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨Pi.single i 1, fun j => ?_⟩
    by_cases h : j = i <;> simp [h, Pi.single_apply]
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, fun i => by simp [ha, hb]⟩
  | smul c x _ hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨c • a, fun i => by simp [ha]⟩

theorem rk_le (T : Submodule ℤ (Fin N → ℚ)) : rk ℚ T ≤ N := by
  unfold rk
  calc _ ≤ Module.finrank ℚ (Fin N → ℚ) := Submodule.finrank_le _
    _ = N := by simp

theorem rk_bot : rk ℚ (⊥ : Submodule ℤ (Fin N → ℚ)) = 0 := by simp [rk]

theorem eq_bot_of_rk_zero {T : Submodule ℤ (Fin N → ℚ)} (h : rk ℚ T = 0) : T = ⊥ := by
  unfold rk at h
  have h0 := Submodule.finrank_eq_zero.mp h
  rw [eq_bot_iff]
  intro x hx
  have : x ∈ Submodule.span ℚ (T : Set (Fin N → ℚ)) := Submodule.subset_span hx
  rw [h0] at this
  simpa using this

theorem rk_intLat : rk ℚ (intLat N) = N := by
  unfold rk intLat
  rw [Submodule.span_span_of_tower ℤ ℚ]
  have : Submodule.span ℚ (Set.range fun i : Fin N => Pi.single i (1 : ℚ)) = ⊤ := by
    have := (Pi.basisFun ℚ (Fin N)).span_eq
    convert this using 2
    ext i : 1
    simp [Pi.basisFun_apply]
  rw [this]
  simp

theorem basis_int {n : ℕ} {T : Submodule ℤ (Fin N → ℚ)} {b : Fin n → Fin N → ℚ}
    (hT : T ≤ intLat N) (hb : IsZBasisOf T b) :
    ∃ z : Matrix (Fin n) (Fin N) ℤ, ∀ i k, b i k = z i k := by
  have : ∀ i, ∃ z : Fin N → ℤ, ∀ k, b i k = z k := fun i =>
    intLat_coord (hT (by rw [← hb.2]; exact Submodule.subset_span ⟨i, rfl⟩))
  choose z hz using this
  exact ⟨Matrix.of z, hz⟩

theorem det_of_basis {T : Submodule ℤ (Fin N → ℚ)} {b : Fin N → Fin N → ℚ}
    (hT : T ≤ intLat N) (hb : IsZBasisOf T b) :
    ∃ z : Matrix (Fin N) (Fin N) ℤ, (∀ i k, b i k = z i k) ∧ z.det ≠ 0 ∧
      (Matrix.of fun i k => (b i k : ℝ)).det = (z.det : ℝ) := by
  obtain ⟨z, hz⟩ := basis_int hT hb
  refine ⟨z, hz, ?_, ?_⟩
  · have hli : LinearIndependent ℚ b := (LinearIndependent.iff_fractionRing ℤ ℚ).mp hb.1
    have hu : IsUnit (Matrix.of b) := Matrix.linearIndependent_rows_iff_isUnit.mp hli
    have hd := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
    have : (Matrix.of b : Matrix (Fin N) (Fin N) ℚ) = z.map (Int.cast : ℤ → ℚ) := by
      ext i k; simp [hz]
    rw [this] at hd
    intro h0
    apply hd
    have := (Int.castRingHom ℚ).map_det z
    have e : (z.map (Int.cast : ℤ → ℚ)).det = (z.det : ℚ) := this.symm
    rw [e, h0]; simp
  · have : (Matrix.of fun i k => (b i k : ℝ)) = z.map (Int.cast : ℤ → ℝ) := by
      ext i k; simp [hz]
    rw [this]
    have := (Int.castRingHom ℝ).map_det z
    rw [RingHom.mapMatrix_apply] at this
    exact this.symm

theorem deg_full_le (G : Matrix (Fin N) (Fin N) ℝ) (hG : G.det = 1) (T : Submodule ℤ (Fin N → ℚ))
    (hT : T ≤ intLat N) (hrk : rk ℚ T = N) : (euclid G).deg T ≤ 0 := by
  by_cases h : ∃ (n : ℕ) (b : Fin n → Fin N → ℚ), IsZBasisOf T b
  · obtain ⟨n, b, hb, hd⟩ := deg_euclid_cases G T h
    have hn : n = N := by rw [← rk_basis hb]; exact hrk
    subst hn
    obtain ⟨z, -, hzn, hzr⟩ := det_of_basis hT hb
    rw [hd, gramDet_sq, hzr, hG, mul_one]
    have h1 : (1 : ℝ) ≤ |(z.det : ℝ)| := by
      have := Int.one_le_abs hzn
      exact_mod_cast this
    have h2 : 0 ≤ Real.log |(z.det : ℝ) ^ 2| := by
      apply Real.log_nonneg
      rw [abs_pow]
      nlinarith
    linarith
  · rw [deg_euclid_nobasis G T h]

theorem deg_full_zero (G : Matrix (Fin N) (Fin N) ℝ) (hG : G.det = 1) :
    (euclid G).deg (intLat N) = 0 := by
  by_cases h : ∃ (n : ℕ) (b : Fin n → Fin N → ℚ), IsZBasisOf (intLat N) b
  · obtain ⟨n, b, hb, hd⟩ := deg_euclid_cases G (intLat N) h
    have hn : n = N := by rw [← rk_basis hb]; exact rk_intLat
    subst hn
    obtain ⟨z, hz, hzn, hzr⟩ := det_of_basis le_rfl hb
    have hu : z.det = 1 ∨ z.det = -1 := by
      have hc : ∀ i : Fin n, ∃ c : Fin n → ℤ, ∑ j, c j • b j = Pi.single i 1 := fun i => by
        have : (Pi.single i (1 : ℚ) : Fin n → ℚ) ∈ Submodule.span ℤ (Set.range b) := by
          rw [hb.2]; exact Submodule.subset_span ⟨i, rfl⟩
        exact (Submodule.mem_span_range_iff_exists_fun ℤ).mp this
      choose c hc using hc
      have hmul : (Matrix.of c) * z = 1 := by
        ext i k
        have := congrFun (hc i) k
        simp only [Finset.sum_apply, Pi.smul_apply] at this
        simp only [zsmul_eq_mul] at this
        rw [Matrix.mul_apply]
        have h3 : ((∑ j, c i j * z j k : ℤ) : ℚ) = ((1 : Matrix (Fin n) (Fin n) ℤ) i k : ℚ) := by
          push_cast
          simp only [hz] at this
          rw [Matrix.one_apply]
          by_cases hik : i = k
          · subst hik; simpa using this
          · simpa [hik, Pi.single_apply, Ne.symm hik] using this
        exact_mod_cast h3
      have := congrArg Matrix.det hmul
      rw [Matrix.det_mul, Matrix.det_one] at this
      exact Int.eq_one_or_neg_one_of_mul_eq_one' this |>.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)
    rw [hd, gramDet_sq, hzr, hG, mul_one]
    rcases hu with h | h <;> simp [h]
  · exact deg_euclid_nobasis G _ h

theorem deg_bot (G : Matrix (Fin N) (Fin N) ℝ) : (euclid G).deg (⊥ : Submodule ℤ (Fin N → ℚ)) = 0 := by
  by_cases h : ∃ (n : ℕ) (b : Fin n → Fin N → ℚ), IsZBasisOf (⊥ : Submodule ℤ (Fin N → ℚ)) b
  · obtain ⟨n, b, hb, hd⟩ := deg_euclid_cases G ⊥ h
    have hn : n = 0 := by rw [← rk_basis hb]; exact rk_bot
    subst hn
    rw [hd, gramDet_euclid]
    simp
  · exact deg_euclid_nobasis G _ h

end EuclidHelp

section Inst3
open Matrix

/-- `CanFiltExists`: a canonical filtration for `Z` with the Gram matrix `(1)`, and the slope inequality at `f = id`. -/
theorem canFilt_instance :
    (euclid (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsCanFilt (intLat 1) (fun i => if i = 0 then ⊥ else intLat 1) 1 ∧
    (euclid (1 : Matrix (Fin 1) (Fin 1) ℝ)).slope (intLat 1) ≤
      (euclid (1 : Matrix (Fin 1) (Fin 1) ℝ)).muMax (intLat 1) +
        (1 / (Module.finrank ℚ ℚ : ℝ)) * ∑ σ : ℚ →+* ℝ, Real.log 1 := by
  have hG : (1 : Matrix (Fin 1) (Fin 1) ℝ).det = 1 := by simp
  have hM0 := deg_full_zero (1 : Matrix (Fin 1) (Fin 1) ℝ) hG
  have hrk : rk ℚ (intLat 1) = 1 := rk_intLat
  have hT1 : ∀ T : Submodule ℤ (Fin 1 → ℚ), 0 < rk ℚ T → rk ℚ T = 1 := fun T h =>
    le_antisymm (rk_le T) h
  constructor
  · refine ⟨by simp, by simp, ?_⟩
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [if_true, one_ne_zero, if_false, Nat.zero_add, zero_add]
    refine ⟨isOStable_rat _, ⟨le_rfl, fun x hx _ => hx⟩, bot_le, by rw [rk_bot, hrk]; norm_num, ?_, ?_⟩
    · intro T _ _ hTM hlt
      rw [rk_bot] at hlt
      have h1 := hT1 T hlt
      unfold Herm.relSlope
      rw [deg_bot, rk_bot, hrk, h1, hM0]
      have := deg_full_le (1 : Matrix (Fin 1) (Fin 1) ℝ) hG T hTM h1
      simp only [sub_zero, Nat.cast_one, div_one]
      linarith
    · intro T _ _ hTM _ _
      exact hTM
  · have hbdd : BddAbove {μ | ∃ S : Submodule ℤ (Fin 1 → ℚ), IsOStable ℚ S ∧ S ≤ intLat 1 ∧ 0 < rk ℚ S ∧
        μ = (euclid (1 : Matrix (Fin 1) (Fin 1) ℝ)).slope S} := by
      refine ⟨0, ?_⟩
      rintro μ ⟨S, _, hS, hpos, rfl⟩
      have h1 := hT1 S hpos
      have := deg_full_le (1 : Matrix (Fin 1) (Fin 1) ℝ) hG S hS h1
      unfold Herm.slope
      rw [h1]
      simp only [Nat.cast_one, div_one]
      exact this
    have hmem : (euclid (1 : Matrix (Fin 1) (Fin 1) ℝ)).slope (intLat 1) ∈
        {μ | ∃ S : Submodule ℤ (Fin 1 → ℚ), IsOStable ℚ S ∧ S ≤ intLat 1 ∧ 0 < rk ℚ S ∧
        μ = (euclid (1 : Matrix (Fin 1) (Fin 1) ℝ)).slope S} :=
      ⟨intLat 1, isOStable_rat _, le_rfl, by rw [hrk]; norm_num, rfl⟩
    have := le_csSup hbdd hmem
    unfold Herm.muMax
    simpa using this

end Inst3

section Inst4

/-- The first coordinate vector of `Q^2`. -/
def e1Q : Fin 2 → ℚ := ![1, 0]

/-- The saturated line `Z e_1` in `Z^2`. -/
def lineS : Submodule ℤ (Fin 2 → ℚ) := Submodule.span ℤ {e1Q}

theorem e1Q_ne : e1Q ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [e1Q] at this

theorem lineS_le : lineS ≤ intLat 2 := by
  unfold lineS
  rw [Submodule.span_le]
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  have : e1Q = Pi.single 0 1 := by
    ext i; fin_cases i <;> simp [e1Q]
  rw [this]
  exact Submodule.subset_span ⟨0, rfl⟩

theorem rk_lineS : rk ℚ lineS = 1 := by
  unfold rk lineS
  rw [Submodule.span_span_of_tower ℤ ℚ]
  exact finrank_span_singleton e1Q_ne

theorem isZBasis_lineS : IsZBasisOf lineS (fun _ : Fin 1 => e1Q) := by
  refine ⟨?_, ?_⟩
  · exact LinearIndependent.of_subsingleton (0 : Fin 1) e1Q_ne
  · simp [lineS]

theorem deg_lineS (G : Matrix (Fin 2) (Fin 2) ℝ) (hg : 0 < G 0 0) :
    (euclid G).deg lineS = -(1 / 2) * Real.log (G 0 0) := by
  have h : ∃ (n : ℕ) (b : Fin n → Fin 2 → ℚ), IsZBasisOf lineS b := ⟨1, _, isZBasis_lineS⟩
  obtain ⟨n, b, hb, hd⟩ := deg_euclid_cases G lineS h
  have hn : n = 1 := by rw [← rk_basis hb]; exact rk_lineS
  subst hn
  rw [hd, gramDet_euclid]
  have hb0 : b 0 ∈ lineS := by rw [← hb.2]; exact Submodule.subset_span ⟨0, rfl⟩
  obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.mp hb0
  have he : e1Q ∈ Submodule.span ℤ (Set.range b) := by
    rw [hb.2]; exact Submodule.subset_span rfl
  have hrange : Set.range b = {b 0} := by
    ext x; simp [Fin.exists_fin_one, eq_comm]
  rw [hrange] at he
  obtain ⟨m', hm'⟩ := Submodule.mem_span_singleton.mp he
  have hmm : m' * m = 1 := by
    have : (m' * m) • e1Q = e1Q := by rw [mul_smul, hm, hm']
    have h0 := congrFun this 0
    simp [e1Q] at h0
    exact_mod_cast h0
  have hm2 : (m : ℝ) ^ 2 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hmm with h | h
    · rw [h.2]; norm_num
    · rw [h.2]; norm_num
  have hb0k : ∀ k, b 0 k = m * e1Q k := by
    intro k; rw [← hm]; simp
  have : (Matrix.of fun i j : Fin 1 => ∑ k, ∑ l, (b i k : ℝ) * G k l * (b j l : ℝ)) =
      Matrix.of fun _ _ => (m : ℝ) ^ 2 * G 0 0 := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst hi hj
    simp [Fin.sum_univ_two, hb0k, e1Q]
    ring
  rw [this, Matrix.det_unique]
  simp [hm2, abs_of_pos hg]

/-- `Thm107` at `Z^2`, Gram `diag(e^{-4}, e^4)`: `S = Z e_1` is saturated with `μ_min S = 2 > -2 = μ_max (M/S)` and is a
term of the canonical filtration; for the Gram matrix `diag(1, 1)` the subgroup `Z e_1` has `μ_min S = 0 = μ_max (M/S)` and
is not a term. -/
theorem thm107_instance :
    (euclid (N := 2) (Matrix.diagonal ![Real.exp (-4), Real.exp 4] : Matrix (Fin 2) (Fin 2) ℝ)).muMaxQuot (intLat 2)
        (Submodule.span ℤ {(![1, 0] : Fin 2 → ℚ)}) <
      (euclid (N := 2) (Matrix.diagonal ![Real.exp (-4), Real.exp 4] : Matrix (Fin 2) (Fin 2) ℝ)).muMin
        (Submodule.span ℤ {(![1, 0] : Fin 2 → ℚ)}) ∧
    ¬ ((euclid (N := 2) (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsCanFilt (intLat 2)
      (fun i => if i = 0 then ⊥ else if i = 1 then Submodule.span ℤ {(![1, 0] : Fin 2 → ℚ)} else intLat 2) 2) := by
  have hS : Submodule.span ℤ {(![1, 0] : Fin 2 → ℚ)} = lineS := rfl
  rw [hS]
  have hrS := rk_lineS
  constructor
  · set G2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![Real.exp (-4), Real.exp 4] with hG2
    have hdet : G2.det = 1 := by
      simp [hG2, Matrix.det_diagonal, Fin.prod_univ_two, ← Real.exp_add]
    have hg : 0 < G2 0 0 := by simp [hG2, Real.exp_pos]
    have hdS : (euclid G2).deg lineS = 2 := by
      rw [deg_lineS G2 hg]; simp [hG2]; norm_num
    have hmin : (euclid G2).muMin lineS = 2 := by
      unfold Herm.muMin
      have : {μ | ∃ S, IsSaturatedIn ℚ lineS S ∧ IsOStable ℚ S ∧ rk ℚ S < rk ℚ lineS ∧
          μ = (euclid G2).relSlope S lineS} = {2} := by
        ext μ
        constructor
        · rintro ⟨S', _, _, hlt, rfl⟩
          rw [hrS] at hlt
          have : rk ℚ S' = 0 := by omega
          rw [eq_bot_of_rk_zero this]
          unfold Herm.relSlope; rw [deg_bot, rk_bot, hrS, hdS]; norm_num
        · intro h
          rw [Set.mem_singleton_iff] at h
          subst h
          refine ⟨⊥, ⟨bot_le, ?_⟩, isOStable_rat _, by rw [rk_bot, hrS]; norm_num, ?_⟩
          · intro x _ hx; simpa using hx
          · unfold Herm.relSlope; rw [deg_bot, rk_bot, hrS, hdS]; norm_num
      rw [this]; exact csInf_singleton 2
    have hmax : (euclid G2).muMaxQuot (intLat 2) lineS ≤ 0 := by
      unfold Herm.muMaxQuot
      apply Real.sSup_le _ le_rfl
      rintro μ ⟨T, _, _, hTM, hlt, rfl⟩
      rw [hrS] at hlt
      have h2 : rk ℚ T = 2 := le_antisymm (rk_le T) hlt
      have := deg_full_le G2 hdet T hTM h2
      unfold Herm.relSlope
      rw [hdS, h2, hrS]; norm_num; linarith
    rw [hmin]; linarith
  · have hdet : (1 : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by simp
    have hdS : (euclid (1 : Matrix (Fin 2) (Fin 2) ℝ)).deg lineS = 0 := by
      rw [deg_lineS _ (by simp)]; simp
    have hM : (euclid (1 : Matrix (Fin 2) (Fin 2) ℝ)).deg (intLat 2) = 0 := deg_full_zero _ hdet
    intro h
    obtain ⟨-, -, hi⟩ := h
    obtain ⟨-, -, -, -, -, h6⟩ := hi 0 (by norm_num)
    have h6' : ∀ T : Submodule ℤ (Fin 2 → ℚ), IsOStable ℚ T → (⊥ : Submodule ℤ (Fin 2 → ℚ)) ≤ T →
        T ≤ intLat 2 → rk ℚ (⊥ : Submodule ℤ (Fin 2 → ℚ)) < rk ℚ T →
        (euclid (1 : Matrix (Fin 2) (Fin 2) ℝ)).relSlope ⊥ T =
          (euclid (1 : Matrix (Fin 2) (Fin 2) ℝ)).relSlope ⊥ lineS → T ≤ lineS := h6
    have hle := h6' (intLat 2) (isOStable_rat _) bot_le le_rfl (by rw [rk_bot, rk_intLat]; norm_num) (by
      unfold Herm.relSlope
      rw [deg_bot, rk_bot, hM, hdS, rk_intLat, hrS]; norm_num)
    have he2 : (Pi.single 1 1 : Fin 2 → ℚ) ∈ intLat 2 := Submodule.subset_span ⟨1, rfl⟩
    have := hle he2
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp this
    have h1 := congrFun ha 1
    simp [e1Q] at h1

end Inst4

end Targets
