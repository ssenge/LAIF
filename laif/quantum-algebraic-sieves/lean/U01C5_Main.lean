import Mathlib
import U01C5_Expo
import U01C5_Dyadic
import U01C5_Prop42
import U01C5_Grover

/-!
Main statements for the packing algorithm of 4-sets.

Parameters: `p ≥ 1300`, `p1 = ⌊0.1658 p⌋`, `p2 = ⌊0.8216 p⌋`, `p0 = p - p1 - p2`,
`N = 4 p`, `j = p1 + 2 p2`, `ℓ = 4 p0 + 3 p1 + 2 p2`.
-/

namespace U01C5

open Finset
open scoped Classical

noncomputable section

/-- The lower bound `P_lb` on the probability of the good event. -/
def Plb (p p1 p2 : ℕ) : ℝ :=
  (((p.choose (p1 + p2) : ℝ) * ((p1 + p2).choose p2 : ℝ)) * 4 ^ p1 * 6 ^ p2) /
    (2 * ((4 * p : ℕ) + 1 : ℝ) * ((4 * p).choose (p1 + 2 * p2) : ℝ))

lemma floor_facts (p : ℕ) (hp : 1300 ≤ p) :
    (0.1658 : ℝ) * p - 1 < ⌊(0.1658 : ℝ) * p⌋₊ ∧ (⌊(0.1658 : ℝ) * p⌋₊ : ℝ) ≤ 0.1658 * p ∧
    (0.8216 : ℝ) * p - 1 < ⌊(0.8216 : ℝ) * p⌋₊ ∧ (⌊(0.8216 : ℝ) * p⌋₊ : ℝ) ≤ 0.8216 * p := by
  have h1 : (0 : ℝ) ≤ 0.1658 * p := by positivity
  have h2 : (0 : ℝ) ≤ 0.8216 * p := by positivity
  refine ⟨?_, Nat.floor_le h1, ?_, Nat.floor_le h2⟩
  · have := Nat.lt_floor_add_one ((0.1658 : ℝ) * p); linarith
  · have := Nat.lt_floor_add_one ((0.8216 : ℝ) * p); linarith

lemma Plb_pos (p p1 p2 : ℕ) (h1 : p1 + p2 ≤ p) (h2 : p2 ≤ p1 + p2) (h3 : p1 + 2 * p2 ≤ 4 * p) :
    0 < Plb p p1 p2 := by
  unfold Plb
  have a : (0 : ℝ) < p.choose (p1 + p2) := by exact_mod_cast Nat.choose_pos h1
  have b : (0 : ℝ) < (p1 + p2).choose p2 := by exact_mod_cast Nat.choose_pos h2
  have c : (0 : ℝ) < (4 * p).choose (p1 + 2 * p2) := by exact_mod_cast Nat.choose_pos h3
  positivity

/-- Cost of the amplified search: `2^ℓ / √P_lb ≤ 3 p^{3/2} 5.976^p`. -/
theorem cost_bound (p p1 p2 : ℕ) (hp : 1300 ≤ p)
    (hx1 : (0.1658 : ℝ) * p - 1 < p1) (hx2 : (p1 : ℝ) ≤ 0.1658 * p)
    (hy1 : (0.8216 : ℝ) * p - 1 < p2) (hy2 : (p2 : ℝ) ≤ 0.8216 * p) :
    (2 : ℝ) ^ (4 * (p - p1 - p2) + 3 * p1 + 2 * p2) / Real.sqrt (Plb p p1 p2) ≤
      Real.sqrt (9 * (p : ℝ) ^ 3) * (5.976 : ℝ) ^ p := by
  have hE := expo_main p p1 p2 hp hx1 hx2 hy1 hy2
  have hpr : (1300 : ℝ) ≤ p := by exact_mod_cast hp
  have hle1 : p1 + p2 ≤ p := by
    have : ((p1 + p2 : ℕ) : ℝ) ≤ p := by push_cast; linarith
    exact_mod_cast this
  have hP := Plb_pos p p1 p2 hle1 (Nat.le_add_left _ _) (by
    have : ((p1 + 2 * p2 : ℕ) : ℝ) ≤ ((4 * p : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this)
  set ℓ := 4 * (p - p1 - p2) + 3 * p1 + 2 * p2
  set Ab : ℝ := ((p.choose (p1 + p2) : ℝ) * ((p1 + p2).choose p2 : ℝ)) * 4 ^ p1 * 6 ^ p2
  set D : ℝ := 2 * ((4 * p : ℕ) + 1 : ℝ) * ((4 * p).choose (p1 + 2 * p2) : ℝ)
  have hDpos : 0 < D := by
    have : (0 : ℝ) < ((4 * p).choose (p1 + 2 * p2) : ℝ) := by
      have : ((p1 + 2 * p2 : ℕ) : ℝ) ≤ ((4 * p : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast Nat.choose_pos (by exact_mod_cast this)
    positivity
  have hPe : Plb p p1 p2 = Ab / D := rfl
  have hApos : 0 < Ab := by
    have := hP; rw [hPe] at this; exact (div_pos_iff_of_pos_right hDpos).1 this
  have hsq : ((2 : ℝ) ^ ℓ) ^ 2 / Plb p p1 p2 ≤ (Real.sqrt (9 * (p : ℝ) ^ 3) * (5.976 : ℝ) ^ p) ^ 2 := by
    have e1 : ((2 : ℝ) ^ ℓ) ^ 2 = 4 ^ ℓ := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have e2 : ((5.976 : ℝ) ^ p) ^ 2 = 5.976 ^ (2 * p) := by rw [← pow_mul, mul_comm]
    rw [hPe, mul_pow, Real.sq_sqrt (by positivity), e1, e2, div_div_eq_mul_div, div_le_iff₀ hApos]
    linarith [hE]
  have hnn : 0 ≤ Real.sqrt (9 * (p : ℝ) ^ 3) * (5.976 : ℝ) ^ p := by positivity
  have h2 : (2 : ℝ) ^ ℓ / Real.sqrt (Plb p p1 p2) ≤ Real.sqrt (9 * (p : ℝ) ^ 3) * (5.976 : ℝ) ^ p := by
    apply le_of_sq_le_sq _ hnn
    rw [div_pow, Real.sq_sqrt hP.le]
    exact hsq
  exact h2


/-- One evaluation of the run function succeeds with probability at least `0.7 * P_lb` when the
family has a packing of the required size, for a suitable dyadic threshold `ρ`. -/
theorem succ_prob {U : Type*} [Fintype U] [LinearOrder U] (K : Type*) [Field K] [Fintype K]
    [CharP K 2] (F : Finset (Finset U)) (hF : ∀ A ∈ F, A.card = 4)
    (p p0 p1 p2 : ℕ) (hp : 1300 ≤ p) (h1 : p1 = ⌊(0.1658 : ℝ) * p⌋₊)
    (h2 : p2 = ⌊(0.8216 : ℝ) * p⌋₊) (h0 : p0 = p - p1 - p2)
    (s : ℕ) (hT : 2 * (4 * p) ^ 2 ≤ 2 ^ s)
    (hK : 16 * Fintype.card U ≤ Fintype.card K)
    (ℬ : Finset (Finset U)) (hB : ℬ ⊆ F)
    (hd : ∀ A ∈ ℬ, ∀ B ∈ ℬ, A ≠ B → Disjoint A B) (hc : ℬ.card = p) :
    ∃ ρ : ℕ, 0 < ρ ∧ ρ < 2 ^ s ∧
      (7 / 10 : ℝ) * Plb p p1 p2 * ((2 ^ s : ℕ) : ℝ) ^ Fintype.card U *
          (Fintype.card K : ℝ) ^ Fintype.card (Var U (Fin (4 * p0 + 3 * p1 + 2 * p2))) ≤
        ((Finset.univ.filter fun q : (U → Fin (2 ^ s)) ×
            (Var U (Fin (4 * p0 + 3 * p1 + 2 * p2)) → K) =>
          runVal K F p0 p1 p2 (2 ^ s) ρ q.1 q.2 ≠ 0).card : ℝ) := by
  obtain ⟨hx1, hx2, hy1, hy2⟩ := floor_facts p hp
  rw [← h1] at hx1 hx2
  rw [← h2] at hy1 hy2
  have hpr : (1300 : ℝ) ≤ p := by exact_mod_cast hp
  have hle1 : p1 + p2 ≤ p := by
    have : ((p1 + p2 : ℕ) : ℝ) ≤ p := by push_cast; linarith
    exact_mod_cast this
  have hp2 : 1 ≤ p2 := by
    have : (1 : ℝ) ≤ p2 := by linarith
    exact_mod_cast this
  have hj : 2 * (p1 + 2 * p2) ≤ 4 * p := by
    have : ((2 * (p1 + 2 * p2) : ℕ) : ℝ) ≤ ((4 * p : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hN : 4 ≤ 4 * p := by omega
  obtain ⟨ρ, hρ0, hρT, hρd⟩ := exists_dyadic (4 * p) (p1 + 2 * p2) (2 ^ s) hN (by omega) hj hT
  refine ⟨ρ, hρ0, hρT, ?_⟩
  have hsum : p0 + p1 + p2 = p := by omega
  have hdy := dyadic_bound (4 * p) (p1 + 2 * p2) (2 ^ s) ρ hN (by omega) hj hT hρd
  have hn4 : 4 * p ≤ Fintype.card U := by
    have := four_p_le ℬ (fun A hA => hF A (hB hA)) hd
    rw [hc] at this; exact this
  have hpr' := prop42 K F hF p0 p1 p2 (2 ^ s) ρ hρT.le hK ℬ hB hd (by rw [hc, hsum])
  refine le_trans ?_ hpr'
  have hcard := card_event_eq ℬ hd (fun A hA => hF A (hB hA)) p0 p1 p2 (by rw [hc, hsum]) (2 ^ s) ρ hρT.le
  rw [hsum] at hcard
  set T : ℕ := 2 ^ s
  have hTpos : (0 : ℝ) < T := by positivity
  have hρle : (ρ : ℝ) ≤ T := by exact_mod_cast hρT.le
  have hcastE : ((Finset.univ.filter fun r : U → Fin T => EP ℬ p0 p1 p2 (part T ρ r)).card : ℝ) =
      (((p.choose (p1 + p2) : ℝ) * ((p1 + p2).choose p2 : ℝ)) * 4 ^ p1 * 6 ^ p2) *
        (ρ : ℝ) ^ (p1 + 2 * p2) * ((T : ℝ) - ρ) ^ (4 * p0 + 3 * p1 + 2 * p2) *
        (T : ℝ) ^ (Fintype.card U - 4 * p) := by
    rw [hcard]; push_cast
    rw [Nat.cast_sub hρT.le]
  have hjl : (p1 + 2 * p2) + (4 * p0 + 3 * p1 + 2 * p2) = 4 * p := by omega
  have hCpos : (0 : ℝ) < ((4 * p).choose (p1 + 2 * p2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hAb : 0 ≤ (((p.choose (p1 + p2) : ℝ) * ((p1 + p2).choose p2 : ℝ)) * 4 ^ p1 * 6 ^ p2) := by positivity
  have hq : (ρ : ℝ) / T = ρ / T := rfl
  -- main inequality
  have hmain : Plb p p1 p2 * (T : ℝ) ^ Fintype.card U ≤
      ((Finset.univ.filter fun r : U → Fin T => EP ℬ p0 p1 p2 (part T ρ r)).card : ℝ) := by
    rw [hcastE]
    have hN4 : 4 * p - (p1 + 2 * p2) = 4 * p0 + 3 * p1 + 2 * p2 := by omega
    rw [hN4] at hdy
    have hTn : (T : ℝ) ^ Fintype.card U = (T : ℝ) ^ (4 * p) * (T : ℝ) ^ (Fintype.card U - 4 * p) := by
      rw [← pow_add]; congr 1; omega
    have hT4 : (T : ℝ) ^ (4 * p) = (T : ℝ) ^ (p1 + 2 * p2) * (T : ℝ) ^ (4 * p0 + 3 * p1 + 2 * p2) := by
      rw [← pow_add, hjl]
    have hrho : (ρ : ℝ) ^ (p1 + 2 * p2) * ((T : ℝ) - ρ) ^ (4 * p0 + 3 * p1 + 2 * p2) =
        (T : ℝ) ^ (4 * p) * (((ρ : ℝ) / T) ^ (p1 + 2 * p2) *
          (1 - (ρ : ℝ) / T) ^ (4 * p0 + 3 * p1 + 2 * p2)) := by
      rw [hT4, div_pow, one_sub_div hTpos.ne', div_pow]
      field_simp
    unfold Plb
    set Ab := (((p.choose (p1 + p2) : ℝ) * ((p1 + p2).choose p2 : ℝ)) * 4 ^ p1 * 6 ^ p2)
    set C := ((4 * p).choose (p1 + 2 * p2) : ℝ)
    set W := ((ρ : ℝ) / T) ^ (p1 + 2 * p2) * (1 - (ρ : ℝ) / T) ^ (4 * p0 + 3 * p1 + 2 * p2)
    have hW : 1 / (2 * (((4 * p : ℕ) : ℝ) + 1)) ≤ C * W := by
      have : C * ((ρ : ℝ) / T) ^ (p1 + 2 * p2) * (1 - (ρ : ℝ) / T) ^ (4 * p0 + 3 * p1 + 2 * p2) = C * W := by
        ring
      rw [← this]; exact hdy
    have hD : 0 < 2 * (((4 * p : ℕ) : ℝ) + 1) * C := by positivity
    have hW' : 1 / (2 * (((4 * p : ℕ) : ℝ) + 1) * C) ≤ W := by
      rw [div_le_iff₀ hD]
      have := mul_le_mul_of_nonneg_right hW (by positivity : (0 : ℝ) ≤ 2 * (((4 * p : ℕ) : ℝ) + 1))
      have h2 : 0 < 2 * (((4 * p : ℕ) : ℝ) + 1) := by positivity
      rw [div_le_iff₀ h2] at hW
      nlinarith
    rw [hTn, mul_assoc Ab, hrho]
    have hTp : (0 : ℝ) ≤ (T : ℝ) ^ (4 * p) := by positivity
    have hTq : (0 : ℝ) ≤ (T : ℝ) ^ (Fintype.card U - 4 * p) := by positivity
    calc Ab / (2 * (((4 * p : ℕ) : ℝ) + 1) * C) * ((T : ℝ) ^ (4 * p) * (T : ℝ) ^ (Fintype.card U - 4 * p))
        = Ab * (1 / (2 * (((4 * p : ℕ) : ℝ) + 1) * C)) *
            ((T : ℝ) ^ (4 * p) * (T : ℝ) ^ (Fintype.card U - 4 * p)) := by ring
      _ ≤ Ab * W * ((T : ℝ) ^ (4 * p) * (T : ℝ) ^ (Fintype.card U - 4 * p)) := by
          gcongr
      _ = Ab * ((T : ℝ) ^ (4 * p) * W) * (T : ℝ) ^ (Fintype.card U - 4 * p) := by ring
  have hKp : (0 : ℝ) ≤ (Fintype.card K : ℝ) ^ Fintype.card (Var U (Fin (4 * p0 + 3 * p1 + 2 * p2))) := by
    positivity
  have := mul_le_mul_of_nonneg_right hmain hKp
  nlinarith [this]

end

end U01C5
