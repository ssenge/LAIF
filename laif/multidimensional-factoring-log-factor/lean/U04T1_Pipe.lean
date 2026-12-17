import Mathlib
import U04T1_Inner
import U04T1_SBThm
import U04T1_SamplingExp
import U04T1_SamplingLaw
import U04T1_Facts
namespace U04T1
open Finset MultiFactor
open scoped Classical

set_option linter.unusedSectionVars false

/-- The upper limit `⌊e^{21 d}⌋` for the sampled primes. -/
noncomputable def Xp (d : ℕ) : ℕ := ⌊Real.exp (21 * (d : ℝ))⌋₊

/-- The probability space of the sampling stage is the set of sample vectors
`σ ∈ {1..X}^{d^4}`; the quantum stage is a run of `m` independent samples of the sampler `Q b`.
Lower bound on the total weight of the runs in which the first `d` kept samples give `b`, and the
post-processing returns a basis of the full relation lattice. -/
theorem pipeline (hR4 : Lemma317)
    (post : (D m : ℕ) → ℝ → ℝ → (Fin m → Fin D → ℝ) → Option (List (Fin D → ℤ)))
    (hP : R9Post post) {N d r : ℕ} [NeZero N] (hN2 : 2 ≤ N) (hd : 1680 ≤ d) (hr : r ≤ 2)
    (hN : (N : ℝ) ≤ Real.exp ((d : ℝ) ^ 2)) {n : ℕ} (hNn : N ≤ 2 ^ n) (hnD : n ≤ (d + r) ^ 2)
    (hmom : ∀ H : ℕ, Real.exp (10 * (d : ℝ)) ≤ H →
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N =>
          Real.exp (10 * (d : ℝ)) ≤ (orderOf χ : ℝ)),
        Real.sqrt (avgR (Fintype.piFinset fun _ : Fin d => primesUpTo N (Xp d))
          (fun b => ‖Fchar χ H d b‖ ^ 2)) ≤ (d : ℝ) ^ (-(2 * (d : ℝ))) * (H : ℝ) ^ d)
    (u : Fin r → (ZMod N)ˣ) {δ ρ : ℝ}
    (Q : (b : Fin d → ℕ) → QSampler (d + r) (relLat (cU b u)) δ ρ)
    (hδ : δ ≤ Real.exp (-(33 * ((d + r : ℕ) : ℝ))))
    (hρ : ((d + r + 4 : ℕ) : ℝ) * ρ ≤ 3 / 1000) :
    (1 / 4 - 3 / 1000) * (1 - 2 * (d : ℝ) ^ (-(d : ℝ))) * (1 - Real.exp (-((d : ℝ) ^ 2))) *
        (((Omega (d ^ 4) (Xp d)).card : ℕ) : ℝ) ≤
      ∑ σ ∈ Omega (d ^ 4) (Xp d),
        if d ≤ (kept (primesUpTo N (Xp d)) σ).card then
          runProb (d + r + 4) (Q (bOf (primesUpTo N (Xp d)) d σ)).q
            (fun ω => ∃ Bl : List (Fin (d + r) → ℤ),
              post (d + r) (d + r + 4) (Real.exp (31 * ((d + r : ℕ) : ℝ)))
                (Real.exp (-(33 * ((d + r : ℕ) : ℝ))))
                (fun j => (Q (bOf (primesUpTo N (Xp d)) d σ)).dec (ω j)) = some Bl ∧
              IsLatBasis Bl (relLat (cU (bOf (primesUpTo N (Xp d)) d σ) u)))
        else 0 := by
  set X := Xp d with hX
  set P := primesUpTo N X with hPdef
  set S : Finset (Fin d → ℕ) := Fintype.piFinset fun _ : Fin d => P with hS
  have hd1 : 1 ≤ d := by omega
  have hdr : (1680 : ℝ) ≤ d := by exact_mod_cast hd
  have hPsub : P ⊆ Icc 1 X := by
    intro p hp
    simp only [hPdef, primesUpTo, mem_filter, mem_range] at hp
    simp only [mem_Icc]; exact ⟨hp.2.1.one_lt.le, by omega⟩
  have hunit : ∀ b ∈ S, ∀ i, IsUnit ((b i : ℕ) : ZMod N) := by
    intro b hb i
    rw [hS, Fintype.mem_piFinset] at hb
    have := hb i
    simp only [hPdef, primesUpTo, mem_filter] at this
    exact ZMod.isUnit_prime_of_not_dvd this.2.1 this.2.2
  -- short basis
  have hsb := short_basis hR4 (N := N) (d := d) (r := r) (by omega) hr (fun _ => u) S hunit hmom
  set Gd := S.filter (fun b => HasShortBasis (d + r) (InRel N d r b u) (Real.exp (31 * (d : ℝ)))) with hGd
  have hGdS : Gd ⊆ S := filter_subset _ _
  have hSc : (S.card : ℝ) = (P.card : ℝ) ^ d := by
    rw [hS, Fintype.card_piFinset]; simp
  -- sampling facts
  have hexp := sampling_step_exp d hd N hN
  have hΩcard : ((Omega (d ^ 4) X).card : ℝ) = (X : ℝ) ^ (d ^ 4) := by
    simp [Omega, Fintype.card_piFinset]
  set A := (Omega (d ^ 4) X).filter fun σ => d ≤ (kept P σ).card with hA
  set Bd := (Omega (d ^ 4) X).filter fun σ => ¬ d ≤ (kept P σ).card with hB
  have hBd : (Bd.card : ℝ) ≤ Real.exp (-((d : ℝ) ^ 2)) * (Omega (d ^ 4) X).card := by
    rw [hΩcard]
    convert hexp using 3
    · ext σ
      simp only [hB, Omega, kept, not_le, mem_filter]
      exact Iff.rfl
    · rfl
  have hAB : A.card + Bd.card = (Omega (d ^ 4) X).card := by
    rw [hA, hB]; exact card_filter_add_card_filter_not _
  have hAc : (1 - Real.exp (-((d : ℝ) ^ 2))) * (Omega (d ^ 4) X).card ≤ A.card := by
    have : (A.card : ℝ) + Bd.card = (Omega (d ^ 4) X).card := by exact_mod_cast hAB
    nlinarith
  have hXpos : 1 ≤ X := by
    have : (1 : ℝ) ≤ Real.exp (21 * (d : ℝ)) := Real.one_le_exp (by positivity)
    exact Nat.le_floor (by simpa using this)
  have hΩpos : (0 : ℝ) < (Omega (d ^ 4) X).card := by
    rw [hΩcard]; have : (1 : ℝ) ≤ X := by exact_mod_cast hXpos
    positivity
  have hexpd : Real.exp (-((d : ℝ) ^ 2)) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by nlinarith)
  have hPpos : 0 < P.card := by
    by_contra h0
    have hP0 : P = ∅ := by simpa using h0
    have : Bd = Omega (d ^ 4) X := by
      rw [hB]; apply filter_true_of_mem
      intro σ _; simp [kept, hP0]; omega
    rw [this] at hBd
    nlinarith
  -- law of the first d kept samples
  have hlaw := sampling_law (K := d ^ 4) (M := X) (d := d) hPsub Gd (by
    intro b hb; exact hGdS hb)
  set F := (Omega (d ^ 4) X).filter fun σ => d ≤ (kept P σ).card ∧ bOf P d σ ∈ Gd with hF
  have hAeq : (A.card : ℝ) = (((Omega (d ^ 4) X).filter fun σ => d ≤ (kept P σ).card).card : ℝ) := rfl
  have hlawR : (F.card : ℝ) * (P.card : ℝ) ^ d = (Gd.card : ℝ) * (A.card : ℝ) := by
    exact_mod_cast hlaw
  have hdd : (d : ℝ) ^ (-(d : ℝ)) ≤ 1 / 1680 := by
    have h1 : (d : ℝ) ^ (-(d : ℝ)) ≤ (d : ℝ) ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by
        have : (1 : ℝ) ≤ d := by linarith
        linarith)
    rw [Real.rpow_neg_one] at h1
    refine h1.trans ?_
    rw [one_div]; exact inv_anti₀ (by norm_num) hdr
  have hc0 : 0 ≤ 1 - 2 * (d : ℝ) ^ (-(d : ℝ)) := by linarith
  have hPd : (0 : ℝ) < (P.card : ℝ) ^ d := by positivity
  have hFlow : (1 - 2 * (d : ℝ) ^ (-(d : ℝ))) * (1 - Real.exp (-((d : ℝ) ^ 2))) *
      (Omega (d ^ 4) X).card ≤ F.card := by
    have h1 : (1 - 2 * (d : ℝ) ^ (-(d : ℝ))) * (A.card : ℝ) ≤ F.card := by
      rw [← mul_le_mul_iff_of_pos_right hPd, hlawR]
      calc (1 - 2 * (d : ℝ) ^ (-(d : ℝ))) * (A.card : ℝ) * (P.card : ℝ) ^ d
          = ((1 - 2 * (d : ℝ) ^ (-(d : ℝ))) * (P.card : ℝ) ^ d) * (A.card : ℝ) := by ring
        _ ≤ (Gd.card : ℝ) * A.card := by
            rw [← hSc]; exact mul_le_mul_of_nonneg_right hsb (by positivity)
    calc (1 - 2 * (d : ℝ) ^ (-(d : ℝ))) * (1 - Real.exp (-((d : ℝ) ^ 2))) * (Omega (d ^ 4) X).card
        = (1 - 2 * (d : ℝ) ^ (-(d : ℝ))) * ((1 - Real.exp (-((d : ℝ) ^ 2))) * (Omega (d ^ 4) X).card) := by ring
      _ ≤ (1 - 2 * (d : ℝ) ^ (-(d : ℝ))) * A.card := mul_le_mul_of_nonneg_left hAc hc0
      _ ≤ F.card := h1
  -- pointwise bound on F
  have hwin : ∀ σ ∈ F, 1 / 4 - 3 / 1000 ≤
      runProb (d + r + 4) (Q (bOf P d σ)).q
        (fun ω => ∃ Bl : List (Fin (d + r) → ℤ),
          post (d + r) (d + r + 4) (Real.exp (31 * ((d + r : ℕ) : ℝ)))
            (Real.exp (-(33 * ((d + r : ℕ) : ℝ))))
            (fun j => (Q (bOf P d σ)).dec (ω j)) = some Bl ∧
          IsLatBasis Bl (relLat (cU (bOf P d σ) u))) := by
    intro σ hσ
    rw [hF, mem_filter] at hσ
    have hb := hσ.2.2
    rw [hGd, mem_filter] at hb
    have hsh := hb.2
    have heq : (fun w => w ∈ relLat (cU (bOf P d σ) u)) = InRel N d r (bOf P d σ) u := by
      funext w; exact propext (inRel_iff_relLat _ u w).symm
    have hsh' : HasShortBasis (d + r) (fun w => w ∈ relLat (cU (bOf P d σ) u))
        (Real.exp (31 * ((d + r : ℕ) : ℝ))) := by
      rw [heq]
      refine hsb_mono hsh (Real.exp_le_exp.mpr ?_)
      push_cast; have : (0 : ℝ) ≤ r := by positivity
      nlinarith
    have hidx : (relLat (cU (bOf P d σ) u)).index ≠ 0 := by
      rw [index_relLat]; exact (subOrd_pos _).ne'
    have hdet := index_lt (D := d + r) (k := d + r) hN2 hNn hnD (cU (bOf P d σ) u)
    have hidxpos : (0 : ℝ) < ((relLat (cU (bOf P d σ) u)).index : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hidx
    have hineq := factL2 (d + r) (by omega) _ hidxpos hdet
    have := inner_success post hP (Q (bOf P d σ)) (d + r + 4)
      (Real.exp (31 * ((d + r : ℕ) : ℝ))) (Real.exp (-(33 * ((d + r : ℕ) : ℝ)))) le_rfl
      (Real.exp_pos _) (Real.exp_pos _) hidx hdet hineq hδ hsh'
    linarith
  -- assemble
  have hsum : ∑ σ ∈ F, runProb (d + r + 4) (Q (bOf P d σ)).q
        (fun ω => ∃ Bl : List (Fin (d + r) → ℤ),
          post (d + r) (d + r + 4) (Real.exp (31 * ((d + r : ℕ) : ℝ)))
            (Real.exp (-(33 * ((d + r : ℕ) : ℝ))))
            (fun j => (Q (bOf P d σ)).dec (ω j)) = some Bl ∧
          IsLatBasis Bl (relLat (cU (bOf P d σ) u))) ≥ F.card * (1 / 4 - 3 / 1000) := by
    have := Finset.card_nsmul_le_sum F _ _ hwin
    simpa [nsmul_eq_mul] using this
  have hFsub : F ⊆ Omega (d ^ 4) X := filter_subset _ _
  have hge : ∑ σ ∈ F, runProb (d + r + 4) (Q (bOf P d σ)).q
        (fun ω => ∃ Bl : List (Fin (d + r) → ℤ),
          post (d + r) (d + r + 4) (Real.exp (31 * ((d + r : ℕ) : ℝ)))
            (Real.exp (-(33 * ((d + r : ℕ) : ℝ))))
            (fun j => (Q (bOf P d σ)).dec (ω j)) = some Bl ∧
          IsLatBasis Bl (relLat (cU (bOf P d σ) u))) ≤
      ∑ σ ∈ Omega (d ^ 4) X,
        if d ≤ (kept P σ).card then
          runProb (d + r + 4) (Q (bOf P d σ)).q
            (fun ω => ∃ Bl : List (Fin (d + r) → ℤ),
              post (d + r) (d + r + 4) (Real.exp (31 * ((d + r : ℕ) : ℝ)))
                (Real.exp (-(33 * ((d + r : ℕ) : ℝ))))
                (fun j => (Q (bOf P d σ)).dec (ω j)) = some Bl ∧
              IsLatBasis Bl (relLat (cU (bOf P d σ) u)))
        else 0 := by
    calc _ = ∑ σ ∈ F, (if d ≤ (kept P σ).card then runProb (d + r + 4) (Q (bOf P d σ)).q
            (fun ω => ∃ Bl : List (Fin (d + r) → ℤ),
              post (d + r) (d + r + 4) (Real.exp (31 * ((d + r : ℕ) : ℝ)))
                (Real.exp (-(33 * ((d + r : ℕ) : ℝ))))
                (fun j => (Q (bOf P d σ)).dec (ω j)) = some Bl ∧
              IsLatBasis Bl (relLat (cU (bOf P d σ) u))) else 0) := by
          refine Finset.sum_congr rfl fun σ hσ => ?_
          rw [if_pos]; rw [hF, mem_filter] at hσ; exact hσ.2.1
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hFsub fun σ _ _ => ?_
          split_ifs
          · exact runProb_nonneg _ (fun w => (Q _).q_nonneg w) _
          · exact le_rfl
  have hc : (1 / 4 - 3 / 1000 : ℝ) * (1 - 2 * (d : ℝ) ^ (-(d : ℝ))) * (1 - Real.exp (-((d : ℝ) ^ 2))) *
      (Omega (d ^ 4) X).card ≤ F.card * (1 / 4 - 3 / 1000) := by
    have := mul_le_mul_of_nonneg_left hFlow (show (0 : ℝ) ≤ 1 / 4 - 3 / 1000 by norm_num)
    nlinarith
  linarith

end U04T1
