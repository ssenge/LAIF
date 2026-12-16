import Mathlib
import MultiFactorSBGeom
namespace MultiFactor

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

lemma rpow_neg_two_mul (d : ℕ) (hd : 1 ≤ d) :
    (d : ℝ) ^ (-(2 * (d : ℝ))) = ((d : ℝ) ^ (-(d : ℝ))) ^ 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have e2 : (d : ℝ) ^ (-(2 * (d : ℝ))) = ((d : ℝ) ^ (2 * d))⁻¹ := by
    have := rpow_neg_nat' _ hd0 (2 * d)
    push_cast at this; exact this
  rw [e2, rpow_neg_nat' _ hd0 d, pow_mul', inv_pow]

/-- [1, Thm 3.18] (via [1, Prop. 3.14]) in the form used in the proof of Theorem 1, derived from
the cited lemmas [1, Lemmas 3.4, 3.7, 3.8, 3.16, 3.17]: if the second moment bound holds for the
uniform distribution on a finite set `S` of tuples of units, then with probability `1 - O(d^{-d})`
the lattice `L` has a basis of vectors of norm at most `e^{42 (d + r)}`. -/
theorem shortBasisFromMoments_of_cited (h34 : Lemma34) (h37 : Lemma37) (h38 : Lemma38)
    (h316 : Lemma316) (h317 : Lemma317) : ShortBasisFromMoments := by
  obtain ⟨C, hC0, hC⟩ := h38
  obtain ⟨n0, hn0⟩ := eventually_poly_le
  set d0 : ℕ := max (max n0 4) ⌈4 * C⌉₊ with hd0def
  refine ⟨max 2 ((d0 : ℝ) ^ d0), ?_⟩
  intro N _ d r x S hd2 hrd hN hSne hunit hmom
  have hd1 : 1 ≤ d := by omega
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
  have hs : (0 : ℝ) < S.card := by exact_mod_cast hSne.card_pos
  set q : ℝ := (d : ℝ) ^ (-(d : ℝ)) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hdpos _
  have hq1 : q ≤ 1 := by
    have := inv_rpow_le d hd1
    refine this.trans ?_
    rw [div_le_one hdpos]; exact_mod_cast hd1
  by_cases hdd : d < d0
  · -- small d: the bound is trivial
    have hKd : (1 : ℝ) ≤ max 2 ((d0 : ℝ) ^ d0) * q := by
      have h1 : (d : ℝ) ^ d ≤ (d0 : ℝ) ^ d0 := by
        have : d ^ d ≤ d0 ^ d0 :=
          (Nat.pow_le_pow_left hdd.le d).trans (Nat.pow_le_pow_right (by omega) hdd.le)
        exact_mod_cast this
      have h2 : q = ((d : ℝ) ^ d)⁻¹ := rpow_neg_nat' _ hdpos d
      have hpd : (0 : ℝ) < (d : ℝ) ^ d := by positivity
      calc (1 : ℝ) = (d : ℝ) ^ d * q := by rw [h2]; field_simp
        _ ≤ max 2 ((d0 : ℝ) ^ d0) * q := by
            gcongr; exact h1.trans (le_max_right _ _)
    have : (1 - max 2 ((d0 : ℝ) ^ d0) * q) * (S.card : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hs.le
    exact this.trans (Nat.cast_nonneg _)
  · -- large d
    push_neg at hdd
    have hd4 : 4 ≤ d := by
      have : 4 ≤ d0 := le_trans (le_max_right _ _) (le_max_left _ _)
      omega
    have hdn0 : n0 ≤ d + r := by
      have : n0 ≤ d0 := le_trans (le_max_left _ _) (le_max_left _ _)
      omega
    have hdC : 4 * C ≤ d := by
      have : ⌈4 * C⌉₊ ≤ d0 := le_max_right _ _
      have h2 : ⌈4 * C⌉₊ ≤ d := this.trans hdd
      exact (Nat.le_ceil _).trans (by exact_mod_cast h2)
    have hnum := hn0 (d + r) hdn0
    obtain ⟨hM, -⟩ := h34 N d hd1 hN
    have hM1 := Mstar_pos N d
    set M := Mstar N d with hMdef
    -- the exceptional sets
    set H0 := H0f d r with hH0
    set H1 := H1f d r with hH1
    have hH0ge : (d : ℝ) * Real.exp (31 * ((d + r : ℕ) : ℝ)) ≤ H0 := H0f_ge d r
    have hlt : H0f d r ≤ H1f d r := by
      unfold H1f
      have : 1 ≤ kf d r := by
        have : (1 : ℝ) ≤ kf d r := by
          have h5 : (1 : ℝ) ≤ (5 / 2 : ℝ) ^ (d + r) := one_le_pow₀ (by norm_num)
          have : (1 : ℝ) ≤ (d : ℝ) * ((d + r : ℕ) : ℝ) * (5 / 2 : ℝ) ^ (d + r) :=
            one_le_mul_of_one_le_of_one_le
              (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hd1) (by exact_mod_cast (by omega : 1 ≤ d + r))) h5
          exact this.trans (kf_ge d r)
        exact_mod_cast this
      nlinarith
    have hH1ge : (d : ℝ) * Real.exp (31 * ((d + r : ℕ) : ℝ)) ≤ H1 := by
      refine hH0ge.trans ?_; exact_mod_cast hlt
    have hmomH : ∀ H : ℕ, (d : ℝ) * Real.exp (31 * ((d + r : ℕ) : ℝ)) ≤ H →
        ((S.filter (fun b => q * (2 * (H : ℝ) + 1) ^ d < Zsum N d H b)).card : ℝ) ≤
          (S.card : ℝ) * (d : ℝ) ^ (-(2 * (d : ℝ))) := by
      intro H hH
      have hE : Real.exp (10 * (d : ℝ)) ≤ H := by
        have h1 : Real.exp (10 * (d : ℝ)) ≤ Real.exp (31 * ((d + r : ℕ) : ℝ)) :=
          Real.exp_le_exp.mpr (by push_cast; nlinarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)])
        have h2 : Real.exp (31 * ((d + r : ℕ) : ℝ)) ≤ (d : ℝ) * Real.exp (31 * ((d + r : ℕ) : ℝ)) := by
          have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
          nlinarith [Real.exp_pos (31 * ((d + r : ℕ) : ℝ))]
        linarith
      have hH1' : 1 ≤ H := by
        have : (1 : ℝ) ≤ H := (Real.one_le_exp (by positivity)).trans hE
        exact_mod_cast this
      exact bad_count N d H S hd1 hH1' (hmom H hE)
    have hb0 := hmomH H0 hH0ge
    have hb1 := hmomH H1 hH1ge
    set Bad0 := S.filter (fun b => q * (2 * (H0 : ℝ) + 1) ^ d < Zsum N d H0 b) with hBad0
    set Bad1 := S.filter (fun b => q * (2 * (H1 : ℝ) + 1) ^ d < Zsum N d H1 b) with hBad1
    have hsub : S \ (Bad0 ∪ Bad1) ⊆ S.filter (fun b => HasShortBasis (d + r) (InRel N d r b x)
        (Real.exp (42 * ((d : ℝ) + r)))) := by
      intro b hb
      rw [Finset.mem_sdiff, Finset.mem_union] at hb
      obtain ⟨hbS, hnot⟩ := hb
      push_neg at hnot
      refine Finset.mem_filter.mpr ⟨hbS, ?_⟩
      have n0' := hnot.1; have n1' := hnot.2
      simp only [hBad0, hBad1, Finset.mem_filter, not_and, not_lt] at n0' n1'
      exact basis_of_good h37 C hC0 hC h316 h317 N d r M b x (hunit b hbS) hd4 hdC hnum hM1 hM
        (n0' hbS) (n1' hbS)
    have hcard : (S.card : ℝ) ≤ ((S \ (Bad0 ∪ Bad1)).card : ℝ) + Bad0.card + Bad1.card := by
      have h1 : S.card ≤ (S \ (Bad0 ∪ Bad1)).card + (Bad0 ∪ Bad1).card := by
        calc S.card ≤ ((S \ (Bad0 ∪ Bad1)) ∪ (Bad0 ∪ Bad1)).card :=
              Finset.card_le_card (fun x hx => by
                by_cases h : x ∈ Bad0 ∪ Bad1
                · exact Finset.mem_union_right _ h
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩))
          _ ≤ _ := Finset.card_union_le _ _
      have h2 : (Bad0 ∪ Bad1).card ≤ Bad0.card + Bad1.card := Finset.card_union_le _ _
      exact_mod_cast h1.trans (by omega)
    have hgood : ((S \ (Bad0 ∪ Bad1)).card : ℝ) ≤ ((S.filter (fun b => HasShortBasis (d + r)
        (InRel N d r b x) (Real.exp (42 * ((d : ℝ) + r))))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hq2 : (d : ℝ) ^ (-(2 * (d : ℝ))) = q ^ 2 := rpow_neg_two_mul d hd1
    have hK : (2 : ℝ) ≤ max 2 ((d0 : ℝ) ^ d0) := le_max_left _ _
    have hq2le : q ^ 2 ≤ q := by nlinarith
    have : (1 - max 2 ((d0 : ℝ) ^ d0) * q) * (S.card : ℝ) ≤ ((S \ (Bad0 ∪ Bad1)).card : ℝ) := by
      rw [hq2] at hb0 hb1
      nlinarith [mul_le_mul_of_nonneg_left hK (mul_nonneg hq0.le hs.le)]
    exact this.trans hgood

#print axioms shortBasisFromMoments_of_cited

end MultiFactor
