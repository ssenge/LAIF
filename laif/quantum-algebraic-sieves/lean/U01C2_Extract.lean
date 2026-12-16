import Mathlib
import U01C2_Cancel

/-!
Extraction of the labelled cover sum by inclusion and exclusion.

For weights `g u v Z` that are polynomials in an indeterminate `r` with no monomial below `r^|Z|`
and coefficient `f u v Z` at `r^|Z|`, the coefficient of `r^|Lb|` in `∑_Y det S(Y)` equals the sum
`lam f` over labelled covers, over a ring of characteristic two.
-/

open Finset Equiv Polynomial
open scoped Classical

namespace U01C2

/-- Coefficients of a product of polynomials with prescribed lowest degrees. -/
theorem coeff_prod_low {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (P : ι → R[X])
    (d : ι → ℕ) (hP : ∀ i ∈ s, ∀ e < d i, (P i).coeff e = 0) (N : ℕ) (hN : N ≤ ∑ i ∈ s, d i) :
    (∏ i ∈ s, P i).coeff N = if N = ∑ i ∈ s, d i then ∏ i ∈ s, (P i).coeff (d i) else 0 := by
  have hdvd : ∀ i ∈ s, ∃ Q : R[X], P i = X ^ d i * Q := by
    intro i hi
    have : (X : R[X]) ^ d i ∣ P i := by
      rw [Polynomial.X_pow_dvd_iff]; exact hP i hi
    obtain ⟨Q, hQ⟩ := this
    exact ⟨Q, hQ⟩
  choose! Q hQ using hdvd
  have e1 : ∏ i ∈ s, P i = X ^ (∑ i ∈ s, d i) * ∏ i ∈ s, Q i := by
    rw [Finset.prod_congr rfl hQ, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [e1, Polynomial.coeff_X_pow_mul']
  by_cases h : N = ∑ i ∈ s, d i
  · rw [if_pos h, if_pos (le_of_eq h.symm)]
    rw [h, Nat.sub_self, Polynomial.coeff_zero_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hQ i hi, Polynomial.coeff_X_pow_mul']
    simp
  · rw [if_neg h, if_neg (by omega)]

/-- Number of supersets of `U` among subsets of the universe. -/
theorem card_supersets {Lb : Type*} [Fintype Lb] (U : Finset Lb) :
    (univ.filter fun Y : Finset Lb => U ⊆ Y).card = 2 ^ (Fintype.card Lb - U.card) := by
  have : (univ.filter fun Y : Finset Lb => U ⊆ Y) = Finset.Icc U univ := by
    ext Y; simp
  rw [this, Finset.card_Icc_finset (Finset.subset_univ U)]
  simp

section partitions

variable {V : Type*} [Fintype V] [DecidableEq V] {Lb : Type*} [Fintype Lb]

/-- The label sets form an ordered partition of the labels into nonempty parts. -/
def Part (p : V → Finset Lb) : Prop := (∀ u, (p u).Nonempty) ∧ ∀ l, ∃! u, l ∈ p u

theorem sum_card_eq (p : V → Finset Lb) :
    ∑ u, (p u).card = ∑ l, (univ.filter fun u => l ∈ p u).card := by
  have h1 : ∀ u, (p u).card = ∑ l, if l ∈ p u then 1 else 0 := by
    intro u; rw [Finset.sum_boole]; simp
  have h2 : ∀ l, (univ.filter fun u => l ∈ p u).card = ∑ u, if l ∈ p u then 1 else 0 := by
    intro l; rw [Finset.sum_boole]; simp
  simp only [h1, h2]
  rw [Finset.sum_comm]

theorem part_of_cover (p : V → Finset Lb) (hU : univ.biUnion p = univ)
    (hs : ∑ u, (p u).card = Fintype.card Lb) (hne : ∀ u, (p u).Nonempty) : Part p := by
  refine ⟨hne, ?_⟩
  have hc : ∀ l, 1 ≤ (univ.filter fun u => l ∈ p u).card := by
    intro l
    have : l ∈ univ.biUnion p := by rw [hU]; exact mem_univ _
    obtain ⟨u, -, hu⟩ := Finset.mem_biUnion.1 this
    exact Finset.card_pos.2 ⟨u, by simp [hu]⟩
  have hsum : ∑ l : Lb, (univ.filter fun u => l ∈ p u).card = ∑ _l : Lb, 1 := by
    rw [← sum_card_eq, hs]; simp
  have heq := (Finset.sum_eq_sum_iff_of_le (fun l _ => hc l)).1 hsum.symm
  intro l
  have h1 := (heq l (mem_univ _)).symm
  obtain ⟨u, hu⟩ := Finset.card_eq_one.1 h1
  refine ⟨u, ?_, ?_⟩
  · have : u ∈ (univ.filter fun u => l ∈ p u) := by rw [hu]; simp
    simpa using this
  · intro v hv
    have : v ∈ (univ.filter fun u => l ∈ p u) := by simpa using hv
    rw [hu] at this; simpa using this

theorem cover_of_part {p : V → Finset Lb} (h : Part p) :
    univ.biUnion p = univ ∧ ∑ u, (p u).card = Fintype.card Lb := by
  have hc : ∀ l, (univ.filter fun u => l ∈ p u).card = 1 := by
    intro l
    obtain ⟨u, hu, huniq⟩ := h.2 l
    rw [Finset.card_eq_one]
    exact ⟨u, by ext v; simp only [mem_filter, mem_univ, true_and, mem_singleton]
                 exact ⟨fun hv => huniq v hv, fun hv => hv ▸ hu⟩⟩
  refine ⟨?_, ?_⟩
  · ext l; simp only [mem_biUnion, mem_univ, true_and, iff_true]
    obtain ⟨u, hu, _⟩ := h.2 l
    exact ⟨u, hu⟩
  · rw [sum_card_eq]; simp [hc]

/-- Fibres of a labelling. -/
noncomputable def fiber (g : Lb → V) (u : V) : Finset Lb := univ.filter fun l => g l = u

theorem mem_fiber {g : Lb → V} {u : V} {l : Lb} : l ∈ fiber g u ↔ g l = u := by
  simp [fiber]

theorem sum_part_eq_sum_surj {A : Type*} [AddCommMonoid A] (F : (V → Finset Lb) → A) :
    ∑ p : V → Finset Lb, (if Part p then F p else 0) =
      ∑ g : Lb → V, (if Function.Surjective g then F (fiber g) else 0) := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine (Finset.sum_bij (fun g _ => fiber g) ?_ ?_ ?_ ?_).symm
  · intro g hg
    simp only [mem_filter, mem_univ, true_and] at hg ⊢
    refine ⟨fun u => ?_, fun l => ⟨g l, ?_, ?_⟩⟩
    · obtain ⟨l, hl⟩ := hg u
      exact ⟨l, mem_fiber.2 hl⟩
    · exact mem_fiber.2 rfl
    · intro v hv; exact (mem_fiber.1 hv).symm
  · intro g _ g' _ h
    funext l
    have : l ∈ fiber g (g l) := mem_fiber.2 rfl
    rw [h] at this
    exact (mem_fiber.1 this).symm
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    choose f hf using fun l => (hp.2 l).exists
    refine ⟨f, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      intro u
      obtain ⟨l, hl⟩ := hp.1 u
      have := (hp.2 l).unique (hf l) hl
      exact ⟨l, this⟩
    · funext u
      ext l
      rw [mem_fiber]
      constructor
      · intro h; exact h ▸ hf l
      · intro h; exact (hp.2 l).unique (hf l) h
  · intro g _; rfl

end partitions

section extract

variable {R : Type*} [CommRing R] {V : Type*} [Fintype V] [LinearOrder V]
  {Lb : Type*} [Fintype Lb]

/-- The matrix of a label set `Z`: weight of `u → v` for `u ≠ v`, zero on the diagonal. -/
noncomputable def Mmat (g : V → V → Finset Lb → R[X]) (Z : Finset Lb) : Matrix V V R[X] :=
  fun u v => if u = v then 0 else g u v Z

/-- The matrix `S(Y) = ∑_{Z ⊆ Y} M(Z)`. -/
noncomputable def Smat (g : V → V → Finset Lb → R[X]) (Y : Finset Lb) : Matrix V V R[X] :=
  ∑ Z ∈ Y.powerset, Mmat g Z

/-- `q = ∑_Y det S(Y)`. -/
noncomputable def qpoly (g : V → V → Finset Lb → R[X]) : R[X] :=
  ∑ Y : Finset Lb, (Smat g Y).det

theorem det_char_two {A : Type*} [CommRing A] [CharP A 2] (M : Matrix V V A) :
    M.det = ∑ σ : Perm V, ∏ u, M u (σ u) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have : ∀ ε : ℤˣ, ∀ x : A, ε • x = x := by
    intro ε x
    rcases Int.units_eq_one_or ε with h | h
    · simp [h]
    · simp [h, CharTwo.neg_eq]
  rw [this]
  simp [Matrix.transpose_apply]

theorem sum_cover_count {A : Type*} [CommRing A] [CharP A 2] (T : Perm V → (V → Finset Lb) → A) (σ : Perm V) :
    ∑ Y : Finset Lb, ∑ p ∈ Fintype.piFinset (fun _ : V => Y.powerset), T σ p =
      ∑ p : V → Finset Lb, if univ.biUnion p = univ then T σ p else 0 := by
  have h1 : ∀ Y : Finset Lb, ∑ p ∈ Fintype.piFinset (fun _ : V => Y.powerset), T σ p =
      ∑ p : V → Finset Lb, if univ.biUnion p ⊆ Y then T σ p else 0 := by
    intro Y
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p
    simp [Fintype.mem_piFinset, Finset.biUnion_subset]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_filter]
  rw [Finset.sum_const, card_supersets]
  by_cases hU : univ.biUnion p = univ
  · rw [if_pos hU, hU]; simp
  · rw [if_neg hU]
    have hlt : (univ.biUnion p).card < Fintype.card Lb := by
      rw [← Finset.card_univ]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, hU⟩)
    have : Fintype.card Lb - (univ.biUnion p).card ≠ 0 := by omega
    have h2 : ((2 : ℕ) : A) = 0 := CharP.cast_eq_zero A 2
    rw [nsmul_eq_mul, Nat.cast_pow, h2, zero_pow this, zero_mul]

variable [CharP R 2]

/-- Hypotheses on the weight polynomials. -/
structure GoodWeights (f : V → V → Finset Lb → R) (g : V → V → Finset Lb → R[X]) : Prop where
  empty : ∀ u v, g u v ∅ = 0
  low : ∀ u v Z, ∀ e < Z.card, (g u v Z).coeff e = 0
  top : ∀ u v Z, Z.Nonempty → (g u v Z).coeff Z.card = f u v Z

theorem coeff_term {f : V → V → Finset Lb → R} {g : V → V → Finset Lb → R[X]}
    (hg : GoodWeights f g) (σ : Perm V) (p : V → Finset Lb) (hU : univ.biUnion p = univ) :
    (∏ u, Mmat g (p u) u (σ u)).coeff (Fintype.card Lb) =
      if (∀ u, σ u ≠ u) ∧ Part p then ∏ u, f u (σ u) (p u) else 0 := by
  by_cases hf : ∀ u, σ u ≠ u
  · have e1 : ∏ u, Mmat g (p u) u (σ u) = ∏ u, g u (σ u) (p u) := by
      refine Finset.prod_congr rfl fun u _ => ?_
      simp [Mmat, (hf u).symm]
    rw [e1]
    have hle : Fintype.card Lb ≤ ∑ u, (p u).card := by
      calc Fintype.card Lb = (univ.biUnion p).card := by rw [hU]; simp
        _ ≤ _ := Finset.card_biUnion_le
    rw [coeff_prod_low univ (fun u => g u (σ u) (p u)) (fun u => (p u).card)
      (fun u _ e he => hg.low _ _ _ e he) _ hle]
    by_cases hs : Fintype.card Lb = ∑ u, (p u).card
    · rw [if_pos hs]
      by_cases hne : ∀ u, (p u).Nonempty
      · have hP := part_of_cover p hU hs.symm hne
        rw [if_pos ⟨hf, hP⟩]
        exact Finset.prod_congr rfl fun u _ => hg.top _ _ _ (hne u)
      · push_neg at hne
        obtain ⟨u, hu⟩ := hne
        have : ¬ ((∀ u, σ u ≠ u) ∧ Part p) := fun h => by
          have := h.2.1 u; rw [hu] at this; simp at this
        rw [if_neg this]
        exact Finset.prod_eq_zero (mem_univ u) (by rw [hu, hg.empty]; simp)
    · rw [if_neg hs]
      have : ¬ ((∀ u, σ u ≠ u) ∧ Part p) := fun h => hs (cover_of_part h.2).2.symm
      rw [if_neg this]
  · push_neg at hf
    obtain ⟨u, hu⟩ := hf
    have : ∏ u, Mmat g (p u) u (σ u) = 0 :=
      Finset.prod_eq_zero (mem_univ u) (by simp [Mmat, hu])
    rw [this]
    have h2 : ¬ ((∀ u, σ u ≠ u) ∧ Part p) := fun h => h.1 u hu
    rw [if_neg h2]; simp

/-- Extraction by inclusion and exclusion (characteristic two). -/
theorem coeff_qpoly {f : V → V → Finset Lb → R} {g : V → V → Finset Lb → R[X]}
    (hg : GoodWeights f g) : (qpoly g).coeff (Fintype.card Lb) = lam f := by
  have hq : qpoly g = ∑ σ : Perm V, ∑ p : V → Finset Lb,
      if univ.biUnion p = univ then ∏ u, Mmat g (p u) u (σ u) else 0 := by
    unfold qpoly
    have hS : ∀ Y, (Smat g Y).det = ∑ σ : Perm V, ∑ p ∈ Fintype.piFinset (fun _ : V => Y.powerset),
        ∏ u, Mmat g (p u) u (σ u) := by
      intro Y
      rw [det_char_two]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← Finset.prod_univ_sum (fun _ : V => Y.powerset) (fun u Z => Mmat g Z u (σ u))]
      refine Finset.prod_congr rfl fun u _ => ?_
      simp [Smat, Matrix.sum_apply]
    simp only [hS]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    exact sum_cover_count (fun σ p => ∏ u, Mmat g (p u) u (σ u)) σ
  rw [hq, Polynomial.finsetSum_coeff]
  simp only [Polynomial.finsetSum_coeff]
  unfold lam
  refine Finset.sum_congr rfl fun σ _ => ?_
  have : ∀ p : V → Finset Lb, (if univ.biUnion p = univ then ∏ u, Mmat g (p u) u (σ u) else 0 : R[X]).coeff
      (Fintype.card Lb) = if Part p then (if ∀ u, σ u ≠ u then ∏ u, f u (σ u) (p u) else 0) else 0 := by
    intro p
    by_cases hU : univ.biUnion p = univ
    · rw [if_pos hU, coeff_term hg σ p hU]
      by_cases h1 : ∀ u, σ u ≠ u <;> by_cases h2 : Part p <;> simp [h1, h2]
    · rw [if_neg hU]
      have : ¬ Part p := fun h => hU (cover_of_part h).1
      simp [this]
  simp only [this]
  refine (sum_part_eq_sum_surj (fun p => if ∀ u, σ u ≠ u then ∏ u, f u (σ u) (p u) else 0)).trans ?_
  refine Finset.sum_congr rfl fun gg _ => ?_
  by_cases h1 : ∀ u, σ u ≠ u <;> by_cases h2 : Function.Surjective gg <;>
    simp [h1, h2, covWeight, fiber]

end extract

end U01C2
