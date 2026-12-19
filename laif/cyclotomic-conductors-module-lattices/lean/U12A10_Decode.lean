import Mathlib
import U12A6_Main
import U12A9_Bridge
import U12A9_Copies
import U12A9_Discharge
import U12A8_Args

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false

/-!
# Explicit one-query lattice decoder and verification of its decoding clauses

Constructs the concrete decoder `explicitDec` on the weighted `q`-ary module lattice `Λ_A^ω`
by applying the one-query decoder `U12A6.decode1` over `R = 𝓞 K` to the canonical filtration
oracle `CF` and the lifted target vector `t = (0, u) ∈ K^(d + m)`, and proves
`decoder_clauses_of_decode1`, establishing `U12A8.DecoderClauses` from `U12A6.decode1_correct`.
-/

open scoped NumberField
open CycA U12A1 NumberField RingOfIntegers

namespace U12A10

/-- Converts a finite-set decoder output `U12A6.DecOut L.Λ` to a list decoder output
`U12A8.DecOut L`, preserving membership and cardinality. -/
noncomputable def toA8DecOut {L : EucLat} : U12A6.DecOut L.Λ → U12A8.DecOut L
  | U12A6.DecOut.list S => U12A8.DecOut.list S.toList
  | U12A6.DecOut.sub D => U12A8.DecOut.sub D

/-- The ambient target vector `(0, u) ∈ K^(d + m)` associated to `u ∈ (𝓞 K)^m`. -/
def targetVec (K : Type) [Field K] [NumberField K] {d m : ℕ} (u : Fin m → 𝓞 K) :
    Fin (d + m) → K :=
  Fin.append (0 : Fin d → K) (fun j => (u j : K))

/-- The lattice point in `U12A2.LamA q A` corresponding to `p ∈ U12A8.LamSet K q A`. -/
def ptLamA (K : Type) [Field K] [NumberField K] (q : ℕ) [NeZero q] {d m : ℕ}
    (A : Matrix (Fin m) (Fin d) (𝓞 K ⧸ U12L13.qI K q))
    (p : U12A8.LamSet K q A) : ↥(U12A2.LamA q A) :=
  ⟨Fin.append p.1.1 p.1.2, (U12A2.mem_LamA_iff q A _).2 fun j => by
    simpa [Fin.append_left, Fin.append_right, Matrix.mulVec, dotProduct] using p.2 j⟩

/-- The explicit decoder on the concrete `q`-ary module lattice `Λ_A^ω` obtained from
`U12A6.decode1` with filtration oracle `CF`: for `ρ > 0` with `ρ² = r ∈ ℚ_{>0}`, runs
`U12A6.decode1` on `LamA q A` with weights `omegaWt d m ω2` and target `(0, u)`; at `ρ = 0`,
returns `[(0, u)]` if `(0, u) ∈ Λ_A` and `[]` otherwise; for `ρ < 0`, returns `[]`. -/
noncomputable def explicitDec (CF : U12A1.FiltOracle)
    (c : ℕ) [NeZero c] (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {c} ℚ K]
    (q : ℕ) [NeZero q] (d m : ℕ) (ω2 : ℚ) (hω2 : 0 < ω2)
    (A : Matrix (Fin m) (Fin d) (𝓞 K ⧸ U12L13.qI K q)) (u : Fin m → 𝓞 K) (ρ : ℝ) :
    U12A8.DecOut ((U12A9.concreteLatIface c K q d m ω2 hω2).LatA A) :=
  open Classical in
  if h : 0 < ρ ∧ ∃ r : ℚ, 0 < r ∧ ρ ^ 2 = (r : ℝ) then
    toA8DecOut
      (U12A6.decode1 CF c K (U12A2.LamA q A) (U12A2.omegaWt d m ω2)
        (U12A2.omegaWt_pos d m hω2) (targetVec K u) ρ h.2.choose h.2.choose_spec.1)
  else if ρ = 0 then
    if hmem : ((0 : Fin d → 𝓞 K), u) ∈ U12A8.LamSet K q A then
      U12A8.DecOut.list
        [(U12A9.concreteLatIface c K q d m ω2 hω2).pt A ⟨(0, u), hmem⟩]
    else
      U12A8.DecOut.list []
  else
    U12A8.DecOut.list []

lemma eq_zero_of_NrmW_le_zero (c : ℕ) [NeZero c] (K : Type) [Field K] [NumberField K]
    [IsCyclotomicExtension {c} ℚ K] {d m : ℕ} (ω2 : ℚ) (hω2 : 0 < ω2)
    (x : Fin d → 𝓞 K) (y : Fin m → 𝓞 K)
    (h : U12A8.NrmW K (Real.sqrt (ω2 : ℝ)) x y ≤ 0) :
    x = 0 ∧ y = 0 := by
  have hNrm_nn : ∀ z : 𝓞 K, 0 ≤ U12A8.Nrm K z := fun z => by
    unfold U12A8.Nrm; positivity
  have hNrm_zero : ∀ z : 𝓞 K, U12A8.Nrm K z = 0 → z = 0 := fun z hz => by
    rw [U12A9.Nrm_eq_form c K z] at hz
    have hfq : U12L19.form c K (z : K) (z : K) = 0 := Rat.cast_eq_zero.mp hz
    by_contra hne
    have hzk : (z : K) ≠ 0 := fun h0 => hne (RingOfIntegers.ext (by simpa using h0))
    exact (U12L19.form_self_pos c K hzk).ne' hfq
  unfold U12A8.NrmW at h
  rw [Real.sq_sqrt (Rat.cast_nonneg.mpr hω2.le)] at h
  have hω2R : (0 : ℝ) < (ω2 : ℝ) := Rat.cast_pos.mpr hω2
  have hsum1_nn : 0 ≤ ∑ i : Fin d, U12A8.Nrm K (x i) :=
    Finset.sum_nonneg fun i _ => hNrm_nn (x i)
  have hsum2_nn : 0 ≤ ∑ j : Fin m, U12A8.Nrm K (y j) :=
    Finset.sum_nonneg fun j _ => hNrm_nn (y j)
  have hsum1_eq : ∑ i : Fin d, U12A8.Nrm K (x i) = 0 := by nlinarith
  have hsum2_eq : ∑ j : Fin m, U12A8.Nrm K (y j) = 0 := by nlinarith
  constructor
  · funext i
    have hi : U12A8.Nrm K (x i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i' _ => hNrm_nn (x i')).mp hsum1_eq i (Finset.mem_univ i)
    exact hNrm_zero (x i) hi
  · funext j
    have hj : U12A8.Nrm K (y j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => hNrm_nn (y j')).mp hsum2_eq j (Finset.mem_univ j)
    exact hNrm_zero (y j) hj

section Lemmas

variable (c : ℕ) [NeZero c] (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {c} ℚ K]

lemma subLat_A6_B_eq_A2 {k : ℕ} (M : Submodule (𝓞 K) (Fin k → 𝓞 K))
    (wt : Fin k → ℚ) (hwt : ∀ i, 0 < wt i) (x y : ↥M) :
    (U12A6.subLat c K k M wt hwt).B x y = (U12A2.subLat c K M wt hwt).B x y :=
  rfl

lemma nd_subLat_A6_eq_A2 {k : ℕ} (M : Submodule (𝓞 K) (Fin k → 𝓞 K))
    (wt : Fin k → ℚ) (hwt : ∀ i, 0 < wt i) (D : Submodule ℤ ↥M) :
    nd (U12A6.subLat c K k M wt hwt) D = nd (U12A2.subLat c K M wt hwt) D :=
  rfl

lemma ndmin_subLat_A6_eq_A2 {k : ℕ} (M : Submodule (𝓞 K) (Fin k → 𝓞 K))
    (wt : Fin k → ℚ) (hwt : ∀ i, 0 < wt i) :
    ndmin (U12A6.subLat c K k M wt hwt) = ndmin (U12A2.subLat c K M wt hwt) :=
  rfl

lemma form_neg_neg (x : K) : U12L19.form c K (-x) (-x) = U12L19.form c K x x := by
  simp [U12L19.form]

/-- Equality of the weighted distance `U12A6.wtNorm` to `targetVec K u` and the weighted norm
`Real.sqrt (U12A8.NrmW ...)` on `LamSet K q A`. -/
theorem wtNorm_targetVec_eq_sqrt_NrmW (q : ℕ) [NeZero q] {d m : ℕ}
    (ω2 : ℚ) (hω2 : 0 < ω2)
    (A : Matrix (Fin m) (Fin d) (𝓞 K ⧸ U12L13.qI K q))
    (u : Fin m → 𝓞 K) (p : U12A8.LamSet K q A) :
    U12A6.wtNorm c K (U12A2.omegaWt d m ω2)
        (fun i => targetVec K u i - ((ptLamA K q A p).1 i : K)) =
      Real.sqrt (U12A8.NrmW K (Real.sqrt (ω2 : ℝ)) p.1.1 (u - p.1.2)) := by
  unfold U12A6.wtNorm
  congr 1
  unfold U12A6.wtNormSq U12A8.NrmW
  rw [Fin.sum_univ_add, Rat.cast_add, Rat.cast_sum, Rat.cast_sum,
    Real.sq_sqrt (Rat.cast_nonneg.mpr hω2.le)]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [U12A2.omegaWt_castAdd, Rat.cast_mul, U12A9.Nrm_eq_form c K (p.1.1 i)]
    congr 1
    exact congrArg (Rat.cast (K := ℝ)) (by
      dsimp only
      have ht : targetVec K u (Fin.castAdd m i) = 0 := Fin.append_left _ _ i
      have hpt : (ptLamA K q A p).1 (Fin.castAdd m i) = p.1.1 i := Fin.append_left _ _ i
      rw [ht, hpt, zero_sub, form_neg_neg])
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [U12A2.omegaWt_natAdd, one_mul, U12A9.Nrm_eq_form c K ((u - p.1.2) j)]
    exact congrArg (Rat.cast (K := ℝ)) (by
      dsimp only
      have ht : targetVec K u (Fin.natAdd d j) = (u j : K) := Fin.append_right _ _ j
      have hpt : (ptLamA K q A p).1 (Fin.natAdd d j) = p.1.2 j := Fin.append_right _ _ j
      have hsub : (((u - p.1.2) j : 𝓞 K) : K) = (u j : K) - (p.1.2 j : K) := by
        simp [Pi.sub_apply]
      rw [ht, hpt, hsub])

/-- Evaluation of `explicitDec` at a positive radius `ρ` with rational square `ρ² = r`. -/
theorem explicitDec_pos (CF : U12A1.FiltOracle)
    (q : ℕ) [NeZero q] (d m : ℕ) (ω2 : ℚ) (hω2 : 0 < ω2)
    (A : Matrix (Fin m) (Fin d) (𝓞 K ⧸ U12L13.qI K q)) (u : Fin m → 𝓞 K)
    {ρ : ℝ} (hρ : 0 < ρ) {r : ℚ} (hρr : ρ ^ 2 = (r : ℝ)) :
    ∃ hr : 0 < r,
      explicitDec CF c K q d m ω2 hω2 A u ρ =
        toA8DecOut (U12A6.decode1 CF c K (U12A2.LamA q A) (U12A2.omegaWt d m ω2)
          (U12A2.omegaWt_pos d m hω2) (targetVec K u) ρ r hr) := by
  have hr : 0 < r := by
    exact_mod_cast (by nlinarith [sq_pos_of_pos hρ] : (0 : ℝ) < (r : ℝ))
  refine ⟨hr, ?_⟩
  unfold explicitDec
  have hcond : 0 < ρ ∧ ∃ r' : ℚ, 0 < r' ∧ ρ ^ 2 = (r' : ℝ) := ⟨hρ, r, hr, hρr⟩
  rw [dif_pos hcond]
  have hreq : hcond.2.choose = r := Rat.cast_injective (hcond.2.choose_spec.2.symm.trans hρr)
  have hdec_eq : ∀ (r₁ r₂ : ℚ) (h₁ : 0 < r₁) (h₂ : 0 < r₂), r₁ = r₂ →
      U12A6.decode1 CF c K (U12A2.LamA q A) (U12A2.omegaWt d m ω2)
        (U12A2.omegaWt_pos d m hω2) (targetVec K u) ρ r₁ h₁ =
      U12A6.decode1 CF c K (U12A2.LamA q A) (U12A2.omegaWt d m ω2)
        (U12A2.omegaWt_pos d m hω2) (targetVec K u) ρ r₂ h₂ := by
    rintro r₁ _ h₁ h₂ rfl; rfl
  exact congrArg toA8DecOut (hdec_eq _ _ _ _ hreq)

/-- Evaluation of `explicitDec` at `ρ = 0` when `(0, u) ∈ Λ_A`. -/
theorem explicitDec_zero_mem (CF : U12A1.FiltOracle)
    (q : ℕ) [NeZero q] (d m : ℕ) (ω2 : ℚ) (hω2 : 0 < ω2)
    (A : Matrix (Fin m) (Fin d) (𝓞 K ⧸ U12L13.qI K q)) (u : Fin m → 𝓞 K)
    (hmem : ((0 : Fin d → 𝓞 K), u) ∈ U12A8.LamSet K q A) :
    explicitDec CF c K q d m ω2 hω2 A u 0 =
      U12A8.DecOut.list
        [(U12A9.concreteLatIface c K q d m ω2 hω2).pt A ⟨(0, u), hmem⟩] := by
  unfold explicitDec
  have h1 : ¬ (0 < (0 : ℝ) ∧ ∃ r : ℚ, 0 < r ∧ (0 : ℝ) ^ 2 = (r : ℝ)) := fun h => lt_irrefl 0 h.1
  rw [dif_neg h1, if_pos rfl, dif_pos hmem]

/-- Evaluation of `explicitDec` at `ρ = 0` when `(0, u) ∉ Λ_A`. -/
theorem explicitDec_zero_not_mem (CF : U12A1.FiltOracle)
    (q : ℕ) [NeZero q] (d m : ℕ) (ω2 : ℚ) (hω2 : 0 < ω2)
    (A : Matrix (Fin m) (Fin d) (𝓞 K ⧸ U12L13.qI K q)) (u : Fin m → 𝓞 K)
    (hmem : ((0 : Fin d → 𝓞 K), u) ∉ U12A8.LamSet K q A) :
    explicitDec CF c K q d m ω2 hω2 A u 0 = U12A8.DecOut.list [] := by
  unfold explicitDec
  have h1 : ¬ (0 < (0 : ℝ) ∧ ∃ r : ℚ, 0 < r ∧ (0 : ℝ) ^ 2 = (r : ℝ)) := fun h => lt_irrefl 0 h.1
  rw [dif_neg h1, if_pos rfl, dif_neg hmem]

/-- Evaluation of `explicitDec` at a negative radius `ρ < 0`. -/
theorem explicitDec_neg (CF : U12A1.FiltOracle)
    (q : ℕ) [NeZero q] (d m : ℕ) (ω2 : ℚ) (hω2 : 0 < ω2)
    (A : Matrix (Fin m) (Fin d) (𝓞 K ⧸ U12L13.qI K q)) (u : Fin m → 𝓞 K)
    {ρ : ℝ} (hρ : ρ < 0) :
    explicitDec CF c K q d m ω2 hω2 A u ρ = U12A8.DecOut.list [] := by
  unfold explicitDec
  have h1 : ¬ (0 < ρ ∧ ∃ r : ℚ, 0 < r ∧ ρ ^ 2 = (r : ℝ)) := fun h => not_lt.mpr hρ.le h.1
  rw [dif_neg h1, if_neg hρ.ne]

end Lemmas

section Projections

/-- Projection of `U12A1.Cor112` onto the four clauses `Cor112a`, `Cor112b`, `Cor112c`,
`Cor112p` of `U12A6_Hyp`. -/
theorem cor112_A6_of_A1 (h112 : U12A1.Cor112) :
    U12A6.Cor112a ∧ U12A6.Cor112b ∧ U12A6.Cor112c ∧ U12A6.Cor112p :=
  ⟨fun L C hC lam hlam => (h112 L C hC lam hlam).2.1,
   fun L C hC lam hlam => (h112 L C hC lam hlam).2.2.2.1,
   fun L C hC lam hlam => (h112 L C hC lam hlam).2.2.2.2.2,
   fun L C hC lam hlam => (h112 L C hC lam hlam).1⟩

/-- Projection of `U12A1.Lemma105` onto `U12A6.L105Img`. -/
theorem l105Img_of_A1 (h105 : U12A1.Lemma105) : U12A6.L105Img :=
  fun L L' f hf => (h105.1 L L' f hf).1

end Projections

/-- Verification of `U12A8.DecoderClauses` for the explicit one-query decoder `explicitDec` over
`R = 𝓞 K`, from `U12A6.decode1_correct`, a canonical filtration oracle `CF` (`IsCanonFilt CF`),
the named filtration properties `Cor112a/b/c/p` and `L105Img`, and `ν_c ≤ 1`. -/
theorem decoder_clauses_of_decode1
    (CF : U12A1.FiltOracle) (hCF : U12A1.IsCanonFilt CF)
    (c : ℕ) [NeZero c] (K : Type) [Field K] [NumberField K]
    [IsCyclotomicExtension {c} ℚ K] (q : ℕ) [NeZero q]
    {d m : ℕ} (ω2 : ℚ) (hω2 : 0 < ω2)
    (h112a : U12A6.Cor112a) (h112b : U12A6.Cor112b)
    (h112c : U12A6.Cor112c) (h112p : U12A6.Cor112p)
    (hImg : U12A6.L105Img) (hν : CycC.nu c ≤ 1) :
    U12A8.DecoderClauses K q (U12A9.concreteLatIface c K q d m ω2 hω2)
      (CycC.nu c) (Real.sqrt (ω2 : ℝ))
      (explicitDec CF c K q d m ω2 hω2) := by
  intro A u ρ r hρr
  rcases lt_trichotomy ρ 0 with hneg | rfl | hpos
  · have hdec := explicitDec_neg c K CF q d m ω2 hω2 A u hneg
    refine ⟨?_, ?_, ?_⟩
    · intro L _ p hp
      exact absurd (lt_of_le_of_lt hp hneg) (not_lt.mpr (Real.sqrt_nonneg _))
    · intro D hD
      rw [hdec] at hD; cases hD
    · intro _
      exact ⟨[], hdec, by simp⟩
  · by_cases hmem : ((0 : Fin d → 𝓞 K), u) ∈ U12A8.LamSet K q A
    · have hdec := explicitDec_zero_mem c K CF q d m ω2 hω2 A u hmem
      refine ⟨?_, ?_, ?_⟩
      · intro L hL p hp
        rw [hdec] at hL
        injection hL with hEq
        subst hEq
        have hNW : U12A8.NrmW K (Real.sqrt (ω2 : ℝ)) p.1.1 (u - p.1.2) ≤ 0 := by
          simpa using (Real.sqrt_le_iff.mp hp).2
        obtain ⟨hp1, hsub⟩ := eq_zero_of_NrmW_le_zero c K ω2 hω2 p.1.1 (u - p.1.2) hNW
        have hp2 : p.1.2 = u := (sub_eq_zero.mp hsub).symm
        have hpeq : p = ⟨(0, u), hmem⟩ := Subtype.ext (Prod.ext hp1 hp2)
        rw [hpeq]
        simp
      · intro D hD
        rw [hdec] at hD; cases hD
      · intro _
        exact ⟨[(U12A9.concreteLatIface c K q d m ω2 hω2).pt A ⟨(0, u), hmem⟩], hdec, by simp⟩
    · have hdec := explicitDec_zero_not_mem c K CF q d m ω2 hω2 A u hmem
      refine ⟨?_, ?_, ?_⟩
      · intro _ _ p hp
        have hNW : U12A8.NrmW K (Real.sqrt (ω2 : ℝ)) p.1.1 (u - p.1.2) ≤ 0 := by
          simpa using (Real.sqrt_le_iff.mp hp).2
        obtain ⟨hp1, hsub⟩ := eq_zero_of_NrmW_le_zero c K ω2 hω2 p.1.1 (u - p.1.2) hNW
        have hp2 : p.1.2 = u := (sub_eq_zero.mp hsub).symm
        have hp_in : ((0 : Fin d → 𝓞 K), u) ∈ U12A8.LamSet K q A := by
          rw [← hp1, ← hp2]
          exact p.2
        exact absurd hp_in hmem
      · intro D hD
        rw [hdec] at hD; cases hD
      · intro _
        exact ⟨[], hdec, by simp⟩
  · obtain ⟨hr, hdec⟩ := explicitDec_pos c K CF q d m ω2 hω2 A u hpos hρr
    have hfin : (U12A2.LamA q A).toAddSubgroup.index ≠ 0 := by
      rw [U12A2.index_LamA c K q A]
      exact pow_ne_zero _ (NeZero.ne q)
    have hM : Module.finrank ℤ ↥(U12A2.LamA q A) = (d + m) * c.totient :=
      U12A2.finrank_of_index_ne_zero c K (U12A2.LamA q A) hfin
    obtain ⟨hc1, hc2, hc3⟩ := U12A6.decode1_correct CF c K (U12A2.LamA q A)
      (U12A2.omegaWt d m ω2) (U12A2.omegaWt_pos d m hω2) (targetVec K u) ρ r hr
      hCF h112a h112b h112c h112p hImg U12A6.l105Idx_proved U12A6.l105Add_proved
      hM hpos hρr hν
    refine ⟨?_, ?_, ?_⟩
    · intro L hL p hp
      rw [hdec] at hL
      cases hraw : U12A6.decode1 CF c K (U12A2.LamA q A) (U12A2.omegaWt d m ω2)
          (U12A2.omegaWt_pos d m hω2) (targetVec K u) ρ r hr with
      | list S =>
        rw [hraw] at hL
        simp only [toA8DecOut] at hL
        injection hL with hEq
        subst hEq
        have hset := hc1 S hraw
        have hmemS : ptLamA K q A p ∈ (S : Set ↥(U12A2.LamA q A)) := by
          rw [hset, Set.mem_setOf_eq, wtNorm_targetVec_eq_sqrt_NrmW c K q ω2 hω2 A u p]
          exact hp
        change ptLamA K q A p ∈ S.toList
        exact Finset.mem_toList.mpr (Finset.mem_coe.mp hmemS)
      | sub D =>
        rw [hraw] at hL
        simp only [toA8DecOut] at hL
        cases hL
    · intro D hD
      rw [hdec] at hD
      cases hraw : U12A6.decode1 CF c K (U12A2.LamA q A) (U12A2.omegaWt d m ω2)
          (U12A2.omegaWt_pos d m hω2) (targetVec K u) ρ r hr with
      | list S =>
        rw [hraw] at hD
        simp only [toA8DecOut] at hD
        cases hD
      | sub D' =>
        rw [hraw] at hD
        simp only [toA8DecOut] at hD
        injection hD with hEq
        subst hEq
        obtain ⟨hDne, _, hDnd⟩ := hc2 D' hraw
        refine ⟨hDne, ?_⟩
        change nd (U12A2.subLat c K (U12A2.LamA q A) (U12A2.omegaWt d m ω2)
          (U12A2.omegaWt_pos d m hω2)) D' ≤ 2 * ρ / CycC.nu c
        rwa [← nd_subLat_A6_eq_A2 c K (U12A2.LamA q A) (U12A2.omegaWt d m ω2)
          (U12A2.omegaWt_pos d m hω2) D']
    · intro hlt
      have hlt' : 2 * ρ / CycC.nu c < ndmin (U12A6.subLat c K (d + m) (U12A2.LamA q A)
          (U12A2.omegaWt d m ω2) (U12A2.omegaWt_pos d m hω2)) := by
        rwa [ndmin_subLat_A6_eq_A2 c K (U12A2.LamA q A) (U12A2.omegaWt d m ω2)
          (U12A2.omegaWt_pos d m hω2)]
      obtain ⟨S, hS, hcard⟩ := hc3 hlt'
      have hlen : S.toList.length ≤ 1 := by rw [Finset.length_toList]; exact hcard
      refine ⟨S.toList, ?_, hlen⟩
      rw [hdec, hS]; rfl

end U12A10
