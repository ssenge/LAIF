import Mathlib
import U04T1_SBMain
namespace U04T1

open Finset MultiFactor
open scoped Classical

set_option linter.unusedSectionVars false

lemma hsb_mono {n : ℕ} {L : (Fin n → ℤ) → Prop} {B B' : ℝ}
    (h : HasShortBasis n L B) (hle : B ≤ B') : HasShortBasis n L B' := by
  obtain ⟨g, h1, h2, h3⟩ := h
  exact ⟨g, h1, fun i => (h2 i).trans hle, h3⟩

/-- Short basis theorem. If the second moment bound holds for the uniform distribution on a finite set
`S` of tuples of units (`b_1, ..., b_d`), then with probability at least `1 - 2 d^{-d}` over `b ∈ S`,
for every choice of `x_1, ..., x_r` (even depending on `b`), `r ≤ 2`, the lattice
`{(e, f) : ∏ b_i^{e_i} ∏ x_j^{f_j} = 1}` has a basis of vectors of Euclidean norm at most `e^{31 d}`.
The only cited ingredient is the lattice basis lemma `Lemma317` with `M = 1`. -/
theorem short_basis (hR4 : Lemma317) {N d r : ℕ} [NeZero N] (hd : 336 ≤ d) (hr : r ≤ 2)
    (x : (Fin d → ℕ) → Fin r → (ZMod N)ˣ) (S : Finset (Fin d → ℕ))
    (hunit : ∀ b ∈ S, ∀ i, IsUnit ((b i : ℕ) : ZMod N))
    (hmom : ∀ H : ℕ, Real.exp (10 * (d : ℝ)) ≤ H →
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N =>
          Real.exp (10 * (d : ℝ)) ≤ (orderOf χ : ℝ)),
        Real.sqrt (avgR S (fun b => ‖Fchar χ H d b‖ ^ 2)) ≤
          (d : ℝ) ^ (-(2 * (d : ℝ))) * (H : ℝ) ^ d) :
    (1 - 2 * (d : ℝ) ^ (-(d : ℝ))) * (S.card : ℝ) ≤
      ((S.filter (fun b => HasShortBasis (d + r) (InRel N d r b (x b))
        (Real.exp (31 * (d : ℝ))))).card : ℝ) := by
  have hd1 : 1 ≤ d := by omega
  have hd6 : 6 ≤ d := by omega
  set Good := S.filter (fun b => Zsum N d (H0par d r) b ≤
      (d : ℝ) ^ (-(d : ℝ)) * (2 * (H0par d r : ℝ) + 1) ^ d ∧
      Zsum N d (H1par d r) b ≤ (d : ℝ) ^ (-(d : ℝ)) * (2 * (H1par d r : ℝ) + 1) ^ d) with hGood
  -- Good implies short basis
  have hsub : Good ⊆ S.filter (fun b => HasShortBasis (d + r) (InRel N d r b (x b))
        (Real.exp (31 * (d : ℝ)))) := by
    intro b hb
    rw [hGood, mem_filter] at hb
    rw [mem_filter]
    refine ⟨hb.1, ?_⟩
    obtain ⟨g, hg1, hg2, hg3⟩ := exists_family hd6 b (hunit b hb.1) (x b) hb.2.1 hb.2.2
    have hidx : (relLat (cU b (x b))).index ≠ 0 := by
      rw [index_relLat]; exact (subOrd_pos _).ne'
    have hH1pos : (0 : ℝ) < H1par d r := by
      have h1 := H0par_le_H1par d r hd1
      have h2 : 0 < H0par d r := by
        unfold H0par; have := Tpar_pos d; positivity
      exact_mod_cast lt_of_lt_of_le h2 h1
    have hb4 := hR4 (d + r) (by omega) (relLat (cU b (x b))) (relLat (cU b (x b))) hidx hidx 1
      le_rfl (fun v hv => by simpa using hv) (H1par d r : ℝ) hH1pos g hg1 hg2 hg3
    have hb5 := hsb_mono hb4 (by
      have := norm_bound d r hd hr
      simpa using this)
    have heq : (fun w => w ∈ relLat (cU b (x b))) = InRel N d r b (x b) := by
      funext w; exact propext (inRel_iff_relLat b (x b) w).symm
    rw [heq] at hb5
    exact hb5
  -- bad events
  have hbad : ∀ H : ℕ, Real.exp (10 * (d : ℝ)) ≤ H → 1 ≤ H →
      ((S.filter (fun b => (d : ℝ) ^ (-(d : ℝ)) * (2 * (H : ℝ) + 1) ^ d < Zsum N d H b)).card : ℝ) ≤
        (S.card : ℝ) * (d : ℝ) ^ (-(2 * (d : ℝ))) :=
    fun H hH hH1 => bad_count N d H S hd1 hH1 (hmom H hH)
  have hH0le : Real.exp (10 * (d : ℝ)) ≤ (H0par d r : ℝ) := exp_le_H0par d r hd1
  have hH1le : Real.exp (10 * (d : ℝ)) ≤ (H1par d r : ℝ) :=
    hH0le.trans (by exact_mod_cast H0par_le_H1par d r hd1)
  have hH0pos : 1 ≤ H0par d r := by
    unfold H0par; have := Tpar_pos d; have h3 : 1 ≤ Tpar d ^ 3 := Nat.one_le_pow _ _ this
    have h4 : 1 ≤ d + r := by omega
    nlinarith
  have hH1pos : 1 ≤ H1par d r := le_trans hH0pos (H0par_le_H1par d r hd1)
  have hb0 := hbad _ hH0le hH0pos
  have hb1 := hbad _ hH1le hH1pos
  have hcover : S.filter (fun b => ¬ (Zsum N d (H0par d r) b ≤
      (d : ℝ) ^ (-(d : ℝ)) * (2 * (H0par d r : ℝ) + 1) ^ d ∧
      Zsum N d (H1par d r) b ≤ (d : ℝ) ^ (-(d : ℝ)) * (2 * (H1par d r : ℝ) + 1) ^ d)) ⊆
      S.filter (fun b => (d : ℝ) ^ (-(d : ℝ)) * (2 * (H0par d r : ℝ) + 1) ^ d < Zsum N d (H0par d r) b) ∪
      S.filter (fun b => (d : ℝ) ^ (-(d : ℝ)) * (2 * (H1par d r : ℝ) + 1) ^ d < Zsum N d (H1par d r) b) := by
    intro b hb
    simp only [mem_filter, mem_union, not_and_or, not_le] at hb ⊢
    rcases hb.2 with h | h
    · exact Or.inl ⟨hb.1, h⟩
    · exact Or.inr ⟨hb.1, h⟩
  have hcard : (S.card : ℝ) = (Good.card : ℝ) + ((S.filter (fun b => ¬ (Zsum N d (H0par d r) b ≤
      (d : ℝ) ^ (-(d : ℝ)) * (2 * (H0par d r : ℝ) + 1) ^ d ∧
      Zsum N d (H1par d r) b ≤ (d : ℝ) ^ (-(d : ℝ)) * (2 * (H1par d r : ℝ) + 1) ^ d))).card : ℝ) := by
    rw [hGood]
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := S) _).symm
  have hcu := Finset.card_le_card hcover
  have hcu' := Finset.card_union_le
    (S.filter (fun b => (d : ℝ) ^ (-(d : ℝ)) * (2 * (H0par d r : ℝ) + 1) ^ d < Zsum N d (H0par d r) b))
    (S.filter (fun b => (d : ℝ) ^ (-(d : ℝ)) * (2 * (H1par d r : ℝ) + 1) ^ d < Zsum N d (H1par d r) b))
  have hnotgood : ((S.filter (fun b => ¬ (Zsum N d (H0par d r) b ≤
      (d : ℝ) ^ (-(d : ℝ)) * (2 * (H0par d r : ℝ) + 1) ^ d ∧
      Zsum N d (H1par d r) b ≤ (d : ℝ) ^ (-(d : ℝ)) * (2 * (H1par d r : ℝ) + 1) ^ d))).card : ℝ) ≤
      2 * ((S.card : ℝ) * (d : ℝ) ^ (-(2 * (d : ℝ)))) := by
    have : ((S.filter (fun b => ¬ (Zsum N d (H0par d r) b ≤
      (d : ℝ) ^ (-(d : ℝ)) * (2 * (H0par d r : ℝ) + 1) ^ d ∧
      Zsum N d (H1par d r) b ≤ (d : ℝ) ^ (-(d : ℝ)) * (2 * (H1par d r : ℝ) + 1) ^ d))).card : ℝ) ≤
        ((S.filter (fun b => (d : ℝ) ^ (-(d : ℝ)) * (2 * (H0par d r : ℝ) + 1) ^ d < Zsum N d (H0par d r) b)).card : ℝ) +
        ((S.filter (fun b => (d : ℝ) ^ (-(d : ℝ)) * (2 * (H1par d r : ℝ) + 1) ^ d < Zsum N d (H1par d r) b)).card : ℝ) := by
      exact_mod_cast hcu.trans hcu'
    linarith
  have hexp : (d : ℝ) ^ (-(2 * (d : ℝ))) ≤ (d : ℝ) ^ (-(d : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd1)
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  calc (1 - 2 * (d : ℝ) ^ (-(d : ℝ))) * (S.card : ℝ)
      ≤ (S.card : ℝ) - 2 * ((S.card : ℝ) * (d : ℝ) ^ (-(2 * (d : ℝ)))) := by nlinarith
    _ ≤ (Good.card : ℝ) := by linarith
    _ ≤ _ := by exact_mod_cast Finset.card_le_card hsub

end U04T1
