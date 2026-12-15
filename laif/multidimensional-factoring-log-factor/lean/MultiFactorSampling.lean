import Mathlib
import MultiFactorMoment
import MultiFactorPrimes
import MultiFactorMain
namespace MultiFactor

open Finset

set_option linter.unusedSectionVars false

/-- Counting sample vectors in `[1,X]^m` with fewer than `d` entries in `P`. -/
lemma bad_card_le (m d X : ℕ) (P : Finset ℕ) (hP : P ⊆ Icc 1 X) (hd1 : 1 ≤ d) (hdm : d ≤ m) :
    ((Fintype.piFinset fun _ : Fin m => Icc 1 X).filter
        (fun s => (univ.filter (fun i => s i ∈ P)).card < d)).card ≤
      m.choose (m - d + 1) * ((X - P.card) ^ (m - d + 1) * X ^ (d - 1)) := by
  classical
  set U := Fintype.piFinset fun _ : Fin m => Icc 1 X with hU
  have hsub : U.filter (fun s => (univ.filter (fun i => s i ∈ P)).card < d) ⊆
      (powersetCard (m - d + 1) (univ : Finset (Fin m))).biUnion (fun T =>
        Fintype.piFinset fun i : Fin m => if i ∈ T then Icc 1 X \ P else Icc 1 X) := by
    intro s hs
    rw [mem_filter] at hs
    obtain ⟨hsU, hsd⟩ := hs
    set B := univ.filter (fun i => s i ∉ P) with hB
    have hBcard : m - d + 1 ≤ B.card := by
      have h1 : (univ.filter (fun i => s i ∈ P)).card + B.card = m := by
        have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
          (fun i => s i ∈ P)
        simpa [hB] using this
      omega
    obtain ⟨T, hTB, hTcard⟩ := Finset.exists_subset_card_eq hBcard
    rw [mem_biUnion]
    refine ⟨T, mem_powersetCard.mpr ⟨subset_univ _, hTcard⟩, ?_⟩
    rw [Fintype.mem_piFinset]
    intro i
    have hsi : s i ∈ Icc 1 X := (Fintype.mem_piFinset.mp hsU) i
    split_ifs with hi
    · have : s i ∉ P := (mem_filter.mp (hTB hi)).2
      exact mem_sdiff.mpr ⟨hsi, this⟩
    · exact hsi
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  have hterm : ∀ T ∈ powersetCard (m - d + 1) (univ : Finset (Fin m)),
      (Fintype.piFinset fun i : Fin m => if i ∈ T then Icc 1 X \ P else Icc 1 X).card =
        (X - P.card) ^ (m - d + 1) * X ^ (d - 1) := by
    intro T hT
    rw [mem_powersetCard] at hT
    rw [Fintype.card_piFinset]
    have : ∀ i : Fin m, (if i ∈ T then Icc 1 X \ P else Icc 1 X).card =
        if i ∈ T then X - P.card else X := by
      intro i
      split_ifs
      · rw [card_sdiff_of_subset hP]; simp
      · simp
    simp_rw [this]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have h1 : (univ.filter (fun i : Fin m => i ∈ T)).card = m - d + 1 := by
      rw [filter_mem_eq_inter, univ_inter]; exact hT.2
    have h2 : (univ.filter (fun i : Fin m => i ∉ T)).card = d - 1 := by
      have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
        (fun i => i ∈ T)
      simp only [card_univ, Fintype.card_fin] at this
      omega
    rw [h1, h2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_powersetCard, card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- The primes `≤ ⌊e^{21 d}⌋` not dividing `N ≤ e^{d²}` have density at least `1/(168 d)`. -/
lemma primesUpTo_card_lower (d : ℕ) (hd : 1 ≤ d) (N : ℕ) [NeZero N]
    (hN : (N : ℝ) ≤ Real.exp ((d : ℝ) ^ 2)) :
    ((⌊Real.exp (21 * (d : ℝ))⌋₊ : ℕ) : ℝ) ≤
      168 * d * ((primesUpTo N ⌊Real.exp (21 * (d : ℝ))⌋₊).card : ℝ) := by
  set X := ⌊Real.exp (21 * (d : ℝ))⌋₊ with hXdef
  set P := primesUpTo N X with hP
  set Q := Nat.primesLE X with hQ
  have hPQ : P ⊆ Q := by
    intro p hp
    simp only [hP, primesUpTo, mem_filter, mem_range, Nat.lt_succ_iff] at hp
    exact Nat.mem_primesLE.mpr ⟨hp.1, hp.2.1⟩
  have hQdiff : Q \ P ⊆ N.primeFactors := by
    intro p hp
    rw [mem_sdiff] at hp
    obtain ⟨hpQ, hpP⟩ := hp
    have hpr := (Nat.mem_primesLE.mp hpQ)
    have : p ∣ N := by
      by_contra hnd
      exact hpP (by simp only [hP, primesUpTo, mem_filter, mem_range, Nat.lt_succ_iff]; exact ⟨hpr.1, hpr.2, hnd⟩)
    exact Nat.mem_primeFactors.mpr ⟨hpr.2, this, NeZero.ne N⟩
  have hωN := card_primeFactors_le N d (NeZero.ne N) hN
  have hdiff : ((Q \ P).card : ℝ) ≤ 2 * (d : ℝ) ^ 2 :=
    le_trans (by exact_mod_cast Finset.card_le_card hQdiff) hωN
  have hsplit : (Q.card : ℝ) = P.card + (Q \ P).card := by
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card hPQ).symm.trans (by ring)
  have hQcard : (Q.card : ℝ) = Nat.primeCounting X := by
    rw [hQ, Nat.primesLE_card_eq_primeCounting]
  have hpi := pi_lower d hd
  have hdens := pi_density d hd
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hPc : (Nat.primeCounting X : ℝ) / 2 ≤ P.card := by
    rw [← hQcard] at hpi ⊢; linarith
  calc (X : ℝ) ≤ 84 * d * (Nat.primeCounting X : ℝ) := hdens
    _ ≤ 84 * d * (2 * P.card) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 168 * d * P.card := by ring

/-- Sampling step: for `d ≥ 1680` and `N ≤ e^{d²}`, among `d⁴` independent uniform integers in
`[1, ⌊e^{21 d}⌋]` there are fewer than `d` primes not dividing `N` with probability at most
`1/N` (the number of bad sample vectors is at most `1/N` times the number of all sample
vectors). -/
theorem sampling_step :
    ∀ d : ℕ, 1680 ≤ d → ∀ (N : ℕ) [NeZero N], (N : ℝ) ≤ Real.exp ((d : ℝ) ^ 2) →
      (((Fintype.piFinset fun _ : Fin (d ^ 4) => Icc 1 ⌊Real.exp (21 * (d : ℝ))⌋₊).filter
        (fun s => (univ.filter (fun i => s i ∈ primesUpTo N ⌊Real.exp (21 * (d : ℝ))⌋₊)).card < d)).card : ℝ)
        ≤ (1 / (N : ℝ)) * ((⌊Real.exp (21 * (d : ℝ))⌋₊ : ℝ) ^ (d ^ 4)) := by
  intro d hd N _ hN
  have hd1 : 1 ≤ d := by omega
  have hdr : (1680 : ℝ) ≤ d := by exact_mod_cast hd
  set X := ⌊Real.exp (21 * (d : ℝ))⌋₊ with hXdef
  set P := primesUpTo N X with hP
  set m := d ^ 4 with hm
  have hxx : (35281 : ℝ) ≤ Real.exp (21 * (d : ℝ)) := by
    have := Real.add_one_le_exp (21 * (d : ℝ)); linarith
  have hXr : (22 : ℝ) ≤ X := by
    have h2 : Real.exp (21 * (d : ℝ)) - 1 < X := Nat.sub_one_lt_floor _
    linarith
  have hXpos : (0 : ℝ) < X := by linarith
  have hPsub : P ⊆ Icc 1 X := by
    intro p hp
    simp only [hP, primesUpTo, mem_filter, mem_range, Nat.lt_succ_iff] at hp
    exact mem_Icc.mpr ⟨hp.2.1.one_lt.le, hp.1⟩
  have hpX : P.card ≤ X := by
    have := Finset.card_le_card hPsub; simpa using this
  have hdm : d ≤ m := by
    rw [hm]; calc d = d ^ 1 := (pow_one d).symm
      _ ≤ d ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hbad := bad_card_le m d X P hPsub hd1 hdm
  set k := m - d + 1 with hk
  have hkd : k + (d - 1) = m := by omega
  have hkr : (k : ℝ) = (d : ℝ) ^ 4 - d + 1 := by
    have : k + d = m + 1 := by omega
    have h2 : (k : ℝ) + d = (m : ℝ) + 1 := by exact_mod_cast this
    rw [hm] at h2; push_cast at h2; linarith
  have hchoose : ((m.choose k : ℕ) : ℝ) ≤ (m : ℝ) ^ (d - 1) := by
    have h1 : m.choose k = m.choose (d - 1) := by
      rw [← Nat.choose_symm (show d - 1 ≤ m by omega)]; congr 1; omega
    rw [h1]; exact_mod_cast Nat.choose_le_pow m (d - 1)
  have hdens := primesUpTo_card_lower d hd1 N hN
  have hdpos : (0 : ℝ) < d := by linarith
  have hq : (1 : ℝ) / (168 * d) ≤ (P.card : ℝ) / X := by
    rw [div_le_div_iff₀ (by positivity) hXpos]
    linarith
  have h1q : 0 ≤ 1 - (P.card : ℝ) / X := by
    rw [sub_nonneg, div_le_one hXpos]; exact_mod_cast hpX
  have hexpq : 1 - (P.card : ℝ) / X ≤ Real.exp (-(1 / (168 * (d : ℝ)))) := by
    have := Real.add_one_le_exp (-(1 / (168 * (d : ℝ))))
    linarith
  have hpow : (1 - (P.card : ℝ) / X) ^ k ≤ Real.exp (-(k : ℝ) / (168 * d)) := by
    calc (1 - (P.card : ℝ) / X) ^ k ≤ (Real.exp (-(1 / (168 * (d : ℝ))))) ^ k :=
          pow_le_pow_left₀ h1q hexpq k
      _ = Real.exp (-(k : ℝ) / (168 * d)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp1 : Real.exp (-(k : ℝ) / (168 * d)) ≤ Real.exp (-((d : ℝ) ^ 3 / 336)) := by
    apply Real.exp_le_exp.mpr
    have h4 : (d : ℝ) ^ 4 / 2 ≥ d - 1 := by nlinarith [pow_pos hdpos 3, pow_pos hdpos 2]
    have hk2 : (d : ℝ) ^ 4 ≤ 2 * k := by rw [hkr]; nlinarith
    rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [pow_pos hdpos 3]
  have hm1 : (m : ℝ) ^ (d - 1) ≤ Real.exp (4 * (d : ℝ) ^ 2) := by
    have hdexp : (d : ℝ) ≤ Real.exp d := by
      have := Real.add_one_le_exp (d : ℝ); linarith
    have h4 : (m : ℝ) ≤ Real.exp (4 * d) := by
      calc (m : ℝ) = (d : ℝ) ^ 4 := by rw [hm]; push_cast; ring
        _ ≤ (Real.exp d) ^ 4 := pow_le_pow_left₀ hdpos.le hdexp 4
        _ = Real.exp (4 * d) := by rw [← Real.exp_nat_mul]; norm_num
    calc (m : ℝ) ^ (d - 1) ≤ (Real.exp (4 * d)) ^ (d - 1) :=
          pow_le_pow_left₀ (by positivity) h4 _
      _ = Real.exp ((d - 1 : ℕ) * (4 * d)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (4 * (d : ℝ) ^ 2) := by
          apply Real.exp_le_exp.mpr
          have : ((d - 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d 1
          nlinarith
  have hfinal : Real.exp (4 * (d : ℝ) ^ 2) * Real.exp (-((d : ℝ) ^ 3 / 336)) ≤
      Real.exp (-((d : ℝ) ^ 2)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    nlinarith [pow_pos hdpos 2]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 : Real.exp (-((d : ℝ) ^ 2)) ≤ 1 / (N : ℝ) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hNpos hN
  -- assemble
  have hcast : (((X - P.card : ℕ)) : ℝ) = (X : ℝ) - P.card := by
    rw [Nat.cast_sub hpX]
  have hXm : (X : ℝ) ^ m = (X : ℝ) ^ k * (X : ℝ) ^ (d - 1) := by rw [← pow_add, hkd]
  have hmain : ((X : ℝ) - P.card) ^ k * (X : ℝ) ^ (d - 1) =
      (X : ℝ) ^ m * (1 - (P.card : ℝ) / X) ^ k := by
    have hx : (X : ℝ) - P.card = X * (1 - (P.card : ℝ) / X) := by field_simp
    rw [hXm, hx, mul_pow]; ring
  have hB : ((Fintype.piFinset fun _ : Fin m => Icc 1 X).filter
        (fun s => (univ.filter (fun i => s i ∈ P)).card < d)).card ≤
      m.choose k * ((X - P.card) ^ k * X ^ (d - 1)) := hbad
  have hB' : (((Fintype.piFinset fun _ : Fin m => Icc 1 X).filter
        (fun s => (univ.filter (fun i => s i ∈ P)).card < d)).card : ℝ) ≤
      (m.choose k : ℝ) * (((X : ℝ) - P.card) ^ k * (X : ℝ) ^ (d - 1)) := by
    have := (Nat.cast_le (α := ℝ)).mpr hB
    push_cast [hcast] at this ⊢
    simpa [Nat.cast_sub hpX] using this
  rw [hmain] at hB'
  have hXm0 : (0 : ℝ) ≤ (X : ℝ) ^ m := by positivity
  calc _ ≤ (m.choose k : ℝ) * ((X : ℝ) ^ m * (1 - (P.card : ℝ) / X) ^ k) := hB'
    _ ≤ (m : ℝ) ^ (d - 1) * ((X : ℝ) ^ m * Real.exp (-((d : ℝ) ^ 3 / 336))) := by
        apply mul_le_mul hchoose _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (hpow.trans hexp1) hXm0
    _ ≤ Real.exp (4 * (d : ℝ) ^ 2) * ((X : ℝ) ^ m * Real.exp (-((d : ℝ) ^ 3 / 336))) :=
        mul_le_mul_of_nonneg_right hm1 (by positivity)
    _ = (Real.exp (4 * (d : ℝ) ^ 2) * Real.exp (-((d : ℝ) ^ 3 / 336))) * (X : ℝ) ^ m := by ring
    _ ≤ Real.exp (-((d : ℝ) ^ 2)) * (X : ℝ) ^ m := mul_le_mul_of_nonneg_right hfinal hXm0
    _ ≤ (1 / (N : ℝ)) * (X : ℝ) ^ m := mul_le_mul_of_nonneg_right hN1 hXm0

end MultiFactor
