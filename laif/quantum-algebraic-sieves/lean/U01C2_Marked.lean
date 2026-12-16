import Mathlib
import U01C2_Test
import U01C2_Frac
import U01C2_Cost

/-!
Marked points of the sieve test for a Hamiltonian cycle problem.

Vertices are `Fin n`.  A tour is a cyclic ordering `e : Fin n ≃ Fin n` with consecutive vertices
adjacent; it is admissible for a subset `S` of the vertices (the first part of a partition) if `S`
has `n₁` elements and exactly `m` consecutive pairs of the tour lie inside `S`.  The coefficient
polynomials `c S j` of the sieve are nonzero exactly when an admissible tour of weight `j` exists.
-/

open Finset
open scoped Classical

namespace U01C2

variable {n : ℕ} [NeZero n]

/-- A tour: a cyclic ordering of all vertices along edges of `G`. -/
def IsTour (G : SimpleGraph (Fin n)) (e : Fin n ≃ Fin n) : Prop :=
  ∀ i, G.Adj (e i) (e (finRotate n i))

/-- The weight of a tour. -/
def tourWt (ℓ : Fin n → Fin n → ℕ) (e : Fin n ≃ Fin n) : ℕ :=
  ∑ i, ℓ (e i) (e (finRotate n i))

/-- A tour is admissible for the first part `S` of a partition. -/
def Admissible (e : Fin n ≃ Fin n) (S : Finset (Fin n)) : Prop :=
  S.card = nOne n ∧ arcsInside (S.map e.symm.toEmbedding) = mLab n

/-- Properties of the coefficient polynomials `c S j` (in the weight variable) of the sieve for the
partition with first part `S`: nonzero exactly when an admissible tour of weight `j` exists, of
total degree at most `n`, and zero beyond the total weight `w`. -/
structure SieveCoeffs (G : SimpleGraph (Fin n)) (ℓ : Fin n → Fin n → ℕ) (w v : ℕ)
    (c : Finset (Fin n) → ℕ → MvPolynomial (Fin v) (ZMod 2)) : Prop where
  sound : ∀ S j, (¬ ∃ e, IsTour G e ∧ tourWt ℓ e = j ∧ Admissible e S) → c S j = 0
  complete : ∀ S j, (∃ e, IsTour G e ∧ tourWt ℓ e = j ∧ Admissible e S) → c S j ≠ 0
  deg : ∀ S j, (c S j).totalDegree ≤ n
  support : ∀ S j, w < j → c S j = 0

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {v : ℕ}

/-- Marked points `(S, f)`: `|S| = n₁` and the test value is nonzero. -/
noncomputable def marked (g : Fˣ) (c : Finset (Fin n) → ℕ → MvPolynomial (Fin v) (ZMod 2))
    (w W : ℕ) : Finset (Finset (Fin n) × (Fin (v + 1) → F)) :=
  univ.filter fun p => p.1.card = nOne n ∧ gammaW g (c p.1) w W p.2 ≠ 0

theorem marked_empty {G : SimpleGraph (Fin n)} {ℓ : Fin n → Fin n → ℕ} {w : ℕ}
    {c : Finset (Fin n) → ℕ → MvPolynomial (Fin v) (ZMod 2)} (hc : SieveCoeffs G ℓ w v c)
    (g : Fˣ) (hg : orderOf g = Fintype.card F - 1) (hN : w < Fintype.card F - 1) (W : ℕ)
    (hW : W < Fintype.card F - 1)
    (hno : ∀ e, IsTour G e → W < tourWt ℓ e) : marked g c w W = (∅ : Finset _) := by
  ext ⟨S, f⟩
  simp only [marked, mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
  rintro ⟨-, h⟩
  apply h
  refine gammaW_zero g hg (c S) w W hN hW (fun j hj => hc.support S j hj) ?_ f
  intro j hj
  apply hc.sound
  rintro ⟨e, he, hwt, -⟩
  have := hno e he
  omega

/-- The marked fraction is at least `P_n / (2 (n+1))`. -/
theorem marked_fraction_ge {G : SimpleGraph (Fin n)} {ℓ : Fin n → Fin n → ℕ} {w : ℕ}
    {c : Finset (Fin n) → ℕ → MvPolynomial (Fin v) (ZMod 2)} (hc : SieveCoeffs G ℓ w v c)
    (hn : 6 ≤ n) (g : Fˣ) (hg : orderOf g = Fintype.card F - 1)
    (hN : w < Fintype.card F - 1) (W : ℕ) (hW : W ≤ w) (hF : 2 * (n + w) ≤ Fintype.card F)
    (e : Fin n ≃ Fin n) (he : IsTour G e) (hwt : tourWt ℓ e ≤ W) :
    Pn n / (2 * (n + 1)) ≤
      ((marked g c w W).card : ℝ) / (2 ^ n * (Fintype.card F : ℝ) ^ (v + 1)) ∧
    (marked g c w W).Nonempty := by
  set A : Finset (Finset (Fin n)) := univ.filter fun S => Admissible e S with hA
  have hAcard := admissible_count_vertices n hn e
  have hAc : (nOne n - 1).choose (rr n - 1) * (nTwo n - 1).choose (rr n - 1) ≤ A.card := by
    refine hAcard.trans (le_of_eq ?_)
    apply congrArg Finset.card
    rw [hA]; unfold Admissible; congr!
  have hmf := marked_fraction (marked g c w W) A (by
    intro S hS
    simp only [hA, mem_filter, mem_univ, true_and] at hS
    have hex : ∃ j ≤ W, c S j ≠ 0 := ⟨tourWt ℓ e, hwt, hc.complete S _ ⟨e, he, rfl, hS⟩⟩
    have hcnt := gammaW_count g hg (c S) w W hN (by omega) (fun j hj => hc.support S j hj)
      (hc.deg S) hex (by omega)
    have hsplit : (Finset.univ.filter fun f : Fin (v + 1) → F => gammaW g (c S) w W f = 0).card +
        (Finset.univ.filter fun f : Fin (v + 1) → F => ¬ gammaW g (c S) w W f = 0).card =
        Fintype.card (Fin (v + 1) → F) := by
      rw [Finset.card_filter_add_card_filter_not]; simp
    have hcard : Fintype.card (Fin (v + 1) → F) = Fintype.card F ^ (v + 1) := by simp
    have : (Finset.univ.filter fun f : Fin (v + 1) → F => (S, f) ∈ marked g c w W) =
        Finset.univ.filter fun f : Fin (v + 1) → F => ¬ gammaW g (c S) w W f = 0 := by
      ext f; simp [marked, hS.1]
    rw [this, hcard]
    omega)
  have hNX : 0 < Fintype.card (Fin (v + 1) → F) := Fintype.card_pos
  have hcard : Fintype.card (Fin (v + 1) → F) = Fintype.card F ^ (v + 1) := by simp
  have hpos : 0 < (nOne n - 1).choose (rr n - 1) * (nTwo n - 1).choose (rr n - 1) := by
    have h := Pn_pos n hn
    unfold Pn at h
    by_contra h0
    have : (nOne n - 1).choose (rr n - 1) * (nTwo n - 1).choose (rr n - 1) = 0 := by omega
    rw [this] at h; simp at h
  refine ⟨?_, ?_⟩
  · have hC := choose_middle n
    have hCpos : (0 : ℝ) < n.choose (nOne n) := by
      exact_mod_cast Nat.choose_pos (by simp only [nOne]; omega)
    have hX : (0 : ℝ) < (Fintype.card F : ℝ) ^ (v + 1) := by
      have : 0 < Fintype.card F := Fintype.card_pos
      positivity
    have hm : (((nOne n - 1).choose (rr n - 1) * (nTwo n - 1).choose (rr n - 1) : ℕ) : ℝ) *
        (Fintype.card F : ℝ) ^ (v + 1) ≤ 2 * (marked g c w W).card := by
      have : ((nOne n - 1).choose (rr n - 1) * (nTwo n - 1).choose (rr n - 1)) *
          Fintype.card (Fin (v + 1) → F) ≤ 2 * (marked g c w W).card :=
        (Nat.mul_le_mul_right _ hAc).trans hmf
      rw [hcard] at this
      exact_mod_cast this
    have hC' : (2 : ℝ) ^ n ≤ (n + 1) * n.choose (nOne n) := by exact_mod_cast hC
    unfold Pn
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    set a : ℝ := (((nOne n - 1).choose (rr n - 1) * (nTwo n - 1).choose (rr n - 1) : ℕ) : ℝ)
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    have hM0 : (0 : ℝ) ≤ (marked g c w W).card := Nat.cast_nonneg _
    have k1 := mul_le_mul_of_nonneg_right hm (pow_nonneg (show (0:ℝ) ≤ 2 by norm_num) n)
    have k2 := mul_le_mul_of_nonneg_left hC' hM0
    nlinarith
  · by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne] at hmf
    simp only [card_empty, mul_zero, nonpos_iff_eq_zero] at hmf
    have : 0 < A.card * Fintype.card (Fin (v + 1) → F) :=
      Nat.mul_pos (lt_of_lt_of_le hpos hAc) hNX
    omega

end U01C2
