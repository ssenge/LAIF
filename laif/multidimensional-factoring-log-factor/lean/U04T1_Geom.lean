import Mathlib
import MultiFactorSBHyp
namespace U04T1

open Finset MultiFactor
open scoped Classical

set_option linter.unusedSectionVars false

/-- The cell index of an integer vector, for cells of side `H0` in the cube of half side `H1`. -/
def cellOf {s : ℕ} (H0 H1 : ℕ) (e : Fin s → ℤ) : Fin s → ℕ := fun i => (e i + H1).toNat / H0

lemma cellOf_same {s H0 H1 : ℕ} (hH0 : 0 < H0) {e e' : Fin s → ℤ} (i : Fin s)
    (he : e i + H1 ≥ 0) (he' : e' i + H1 ≥ 0) (h : cellOf H0 H1 e i = cellOf H0 H1 e' i) :
    |e' i - e i| < H0 := by
  unfold cellOf at h
  have h1 := Nat.div_add_mod (e i + H1).toNat H0
  have h2 := Nat.div_add_mod (e' i + H1).toNat H0
  have h3 := Nat.mod_lt (e i + H1).toNat hH0
  have h4 := Nat.mod_lt (e' i + H1).toNat hH0
  rw [← h] at h2
  generalize H0 * ((e i + H1).toNat / H0) = m at h1 h2
  rw [abs_lt]
  constructor <;> omega

/-- Two cells on the same line (all coordinates but `j` equal) occupied by lattice points on a
hyperplane with maximal coefficient at `j` have indices at distance at most `s - 1`. -/
lemma cell_line {s : ℕ} (H0 H1 : ℕ) (hH0 : 0 < H0) (v : Fin s → ℝ) (j : Fin s)
    (hj : ∀ i, |v i| ≤ |v j|) (hvj : 0 < |v j|) {e e' : Fin s → ℤ}
    (he : ∀ i, e i + H1 ≥ 0) (he' : ∀ i, e' i + H1 ≥ 0)
    (h0 : ∑ i, v i * (e i : ℝ) = 0) (h0' : ∑ i, v i * (e' i : ℝ) = 0)
    (hsame : ∀ i, i ≠ j → cellOf H0 H1 e i = cellOf H0 H1 e' i) :
    cellOf H0 H1 e' j ≤ cellOf H0 H1 e j + (s - 1) := by
  have hsum : ∑ i, v i * ((e' i : ℝ) - e i) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, h0, h0', sub_self]
  have hsplit := Finset.add_sum_erase univ (fun i => v i * ((e' i : ℝ) - e i)) (Finset.mem_univ j)
  rw [hsum] at hsplit
  have hbound : |v j * ((e' j : ℝ) - e j)| ≤ ∑ i ∈ univ.erase j, |v j| * H0 := by
    have : v j * ((e' j : ℝ) - e j) = - ∑ i ∈ univ.erase j, v i * ((e' i : ℝ) - e i) := by linarith
    rw [this, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [abs_mul]
    have hi' : i ≠ j := Finset.ne_of_mem_erase hi
    have := cellOf_same hH0 i (he i) (he' i) (hsame i hi')
    have h2 : |((e' i : ℝ) - e i)| ≤ H0 := by
      have : ((|e' i - e i| : ℤ) : ℝ) < H0 := by exact_mod_cast this
      rw [Int.cast_abs, Int.cast_sub] at this
      exact this.le
    exact mul_le_mul (hj i) h2 (abs_nonneg _) hvj.le
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, abs_mul] at hbound
  have hΔ : |(e' j : ℝ) - e j| ≤ ((s - 1 : ℕ) : ℝ) * H0 := by
    have : |v j| * |(e' j : ℝ) - e j| ≤ |v j| * (((s - 1 : ℕ) : ℝ) * H0) := by
      calc _ ≤ _ := hbound
        _ = _ := by ring
    exact le_of_mul_le_mul_left this hvj
  have hΔ' : (e' j - e j : ℤ) ≤ ((s - 1 : ℕ) : ℤ) * H0 := by
    have : ((e' j - e j : ℤ) : ℝ) ≤ (((s - 1 : ℕ) : ℤ) * H0 : ℤ) := by
      push_cast; exact (le_abs_self _).trans hΔ
    exact_mod_cast this
  unfold cellOf
  have h1 := Nat.div_add_mod (e j + H1).toNat H0
  have h2 := Nat.div_add_mod (e' j + H1).toNat H0
  have h3 := Nat.mod_lt (e j + H1).toNat hH0
  have h4 := Nat.mod_lt (e' j + H1).toNat hH0
  set q := (e j + H1).toNat / H0
  set q' := (e' j + H1).toNat / H0
  by_contra hcon
  push_neg at hcon
  have hq : q + (s - 1) + 1 ≤ q' := hcon
  have : ((q' : ℤ) - q - 1) * H0 < ((s - 1 : ℕ) : ℤ) * H0 := by
    have a1 : (H0 * q' : ℤ) ≤ e' j + H1 := by
      have : (H0 * q' : ℕ) ≤ (e' j + H1).toNat := by omega
      have h5 : ((e' j + H1).toNat : ℤ) = e' j + H1 := Int.toNat_of_nonneg (he' j)
      have : ((H0 * q' : ℕ) : ℤ) ≤ (e' j + H1).toNat := by exact_mod_cast this
      push_cast at this; linarith
    have a2 : (e j + H1 : ℤ) < H0 * q + H0 := by
      have h5 : ((e j + H1).toNat : ℤ) = e j + H1 := Int.toNat_of_nonneg (he j)
      have : (((e j + H1).toNat : ℕ) : ℤ) < H0 * q + H0 := by
        have : (e j + H1).toNat < H0 * q + H0 := by omega
        exact_mod_cast this
      linarith
    nlinarith
  have hs1 : (q : ℤ) + ((s - 1 : ℕ) : ℤ) + 1 ≤ q' := by exact_mod_cast hq
  have hpos : (0 : ℤ) < H0 := by exact_mod_cast hH0
  have : ((q' : ℤ) - q - 1) < ((s - 1 : ℕ) : ℤ) := lt_of_mul_lt_mul_right this hpos.le
  omega

/-- Number of cells on the hyperplane. -/
lemma cells_card_le {s : ℕ} (hs : 1 ≤ s) (L : AddSubgroup (Fin s → ℤ)) (H0 Λ : ℕ) (hH0 : 0 < H0)
    (v : Fin s → ℝ) (hv : v ≠ 0)
    (hL : ∀ e ∈ L, e ∈ cube s (Λ * H0) → ∑ i, v i * (e i : ℝ) = 0) :
    (((cube s (Λ * H0)).filter (· ∈ L)).image (cellOf H0 (Λ * H0))).card ≤ s * (2 * Λ + 1) ^ (s - 1) := by
  set H1 := Λ * H0 with hH1
  set A := (cube s H1).filter (· ∈ L) with hA
  set Q := A.image (cellOf H0 H1) with hQ
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image (univ : Finset (Fin s)) (fun i => |v i|)
    ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  have hj' : ∀ i, |v i| ≤ |v j| := fun i => hj i (Finset.mem_univ i)
  have hvj : 0 < |v j| := by
    by_contra hcon
    apply hv
    funext i
    have := hj' i
    have : |v i| = 0 := le_antisymm (by linarith [not_lt.mp hcon]) (abs_nonneg _)
    simpa using this
  have hmemA : ∀ e ∈ A, (∀ i, e i + H1 ≥ 0) ∧ ∑ i, v i * (e i : ℝ) = 0 := by
    intro e he
    rw [hA, mem_filter] at he
    refine ⟨fun i => ?_, hL e he.2 he.1⟩
    have := (Fintype.mem_piFinset.mp he.1) i
    rw [mem_Icc] at this; omega
  set f : (Fin s → ℕ) → (Fin s → ℕ) := fun k => Function.update k j 0 with hf
  -- fibers of f have at most s elements
  have hfib : ∀ a ∈ Q.image f, (Q.filter (fun k => f k = a)).card ≤ s := by
    intro a _
    set F := Q.filter (fun k => f k = a) with hF
    have hline : ∀ k ∈ F, ∀ k' ∈ F, k' j ≤ k j + (s - 1) := by
      intro k hk k' hk'
      rw [hF, mem_filter] at hk hk'
      obtain ⟨e, he, rfl⟩ := mem_image.mp hk.1
      obtain ⟨e', he', rfl⟩ := mem_image.mp hk'.1
      refine cell_line H0 H1 hH0 v j hj' hvj (hmemA e he).1 (hmemA e' he').1 (hmemA e he).2
        (hmemA e' he').2 (fun i hi => ?_)
      have := hk.2.trans hk'.2.symm
      have h2 := congrFun this i
      simpa [hf, Function.update_of_ne hi] using h2
    rcases F.eq_empty_or_nonempty with h | hne
    · rw [h]; simp
    obtain ⟨k0, hk0, hmin⟩ := Finset.exists_min_image F (fun k => k j) hne
    calc F.card ≤ (Icc (k0 j) (k0 j + (s - 1))).card := by
          apply Finset.card_le_card_of_injOn (fun k => k j)
          · intro k hk
            rw [mem_coe, mem_Icc]
            exact ⟨hmin k hk, hline k0 hk0 k hk⟩
          · intro k hk k' hk' h
            have hk1 := (Finset.mem_filter.mp (mem_coe.mp hk)).2
            have hk1' := (Finset.mem_filter.mp (mem_coe.mp hk')).2
            funext i
            by_cases hi : i = j
            · subst hi; exact h
            · have := congrFun (hk1.trans hk1'.symm) i
              simpa [hf, Function.update_of_ne hi] using this
      _ = s := by simp; omega
  have hP : Q.image f ⊆ Fintype.piFinset (fun i : Fin s => if i = j then ({0} : Finset ℕ) else range (2 * Λ + 1)) := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := mem_image.mp ha
    obtain ⟨e, he, rfl⟩ := mem_image.mp hk
    rw [Fintype.mem_piFinset]
    intro i
    by_cases hi : i = j
    · subst hi; simp [hf]
    · rw [if_neg hi]
      simp only [hf, Function.update_of_ne hi, mem_range]
      have h1 := (Fintype.mem_piFinset.mp (mem_filter.mp he).1) i
      rw [mem_Icc] at h1
      unfold cellOf
      have : (e i + H1).toNat ≤ 2 * (Λ * H0) := by omega
      have h2 : (e i + H1).toNat / H0 ≤ 2 * Λ := by
        apply Nat.div_le_of_le_mul; nlinarith
      omega
  have hPcard : (Fintype.piFinset (fun i : Fin s => if i = j then ({0} : Finset ℕ) else range (2 * Λ + 1))).card
      = (2 * Λ + 1) ^ (s - 1) := by
    rw [Fintype.card_piFinset]
    have : ∀ i : Fin s, (if i = j then ({0} : Finset ℕ) else range (2 * Λ + 1)).card
        = if i = j then 1 else 2 * Λ + 1 := by
      intro i; split_ifs <;> simp
    simp_rw [this]
    rw [Finset.prod_ite]
    simp [Finset.filter_ne' , Finset.card_erase_of_mem]
  calc Q.card ≤ s * (Q.image f).card := Finset.card_le_mul_card_image Q s hfib
    _ ≤ s * (2 * Λ + 1) ^ (s - 1) := by
        apply Nat.mul_le_mul_left
        rw [← hPcard]; exact Finset.card_le_card hP

/-- If the lattice points of `L` in the cube of half side `Λ H0` lie in a hyperplane through the origin
then there are at most `s (2Λ+1)^{s-1}` times as many as in the cube of half side `H0`. -/
theorem cube_count_hyperplane {s : ℕ} (hs : 1 ≤ s) (L : AddSubgroup (Fin s → ℤ)) (H0 Λ : ℕ)
    (hH0 : 0 < H0) (v : Fin s → ℝ) (hv : v ≠ 0)
    (hL : ∀ e ∈ L, e ∈ cube s (Λ * H0) → ∑ i, v i * (e i : ℝ) = 0) :
    cubeCount L (Λ * H0) ≤ s * (2 * Λ + 1) ^ (s - 1) * cubeCount L H0 := by
  set H1 := Λ * H0 with hH1
  set A := (cube s H1).filter (· ∈ L) with hA
  have hfib : ∀ a ∈ A.image (cellOf H0 H1), (A.filter (fun e => cellOf H0 H1 e = a)).card ≤ cubeCount L H0 := by
    intro a ha
    obtain ⟨e0, he0, rfl⟩ := mem_image.mp ha
    have hmem : ∀ e ∈ A, (∀ i, e i + H1 ≥ 0) ∧ e ∈ L := by
      intro e he
      rw [hA, mem_filter] at he
      refine ⟨fun i => ?_, he.2⟩
      have := (Fintype.mem_piFinset.mp he.1) i
      rw [mem_Icc] at this; omega
    unfold cubeCount
    apply Finset.card_le_card_of_injOn (fun e => e - e0)
    · intro e he
      have he' := Finset.mem_filter.mp (mem_coe.mp he)
      rw [mem_coe, mem_filter]
      refine ⟨?_, sub_mem (hmem e he'.1).2 (hmem e0 he0).2⟩
      unfold cube
      rw [Fintype.mem_piFinset]
      intro i
      have := cellOf_same hH0 i ((hmem e0 he0).1 i) ((hmem e he'.1).1 i) (congrFun he'.2.symm i)
      rw [abs_lt] at this
      rw [mem_Icc]; simp only [Pi.sub_apply]; omega
    · intro e _ e' _ h
      simpa using h
  have h1 := Finset.card_le_mul_card_image A (cubeCount L H0) hfib
  have h2 := cells_card_le hs L H0 Λ hH0 v hv hL
  calc cubeCount L H1 = A.card := rfl
    _ ≤ cubeCount L H0 * (A.image (cellOf H0 H1)).card := h1
    _ ≤ cubeCount L H0 * (s * (2 * Λ + 1) ^ (s - 1)) := Nat.mul_le_mul_left _ h2
    _ = _ := by ring

end U04T1
