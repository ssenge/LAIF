import Mathlib
import U01C5_C5

/-!
Final statement of the packing algorithm analysis, and instances showing that its hypotheses
are satisfiable and cannot be dropped.
-/

namespace U01C5

open Finset
open scoped Classical

noncomputable section

lemma sum_eq_p (p p0 p1 p2 : ℕ) (hp : 1300 ≤ p) (h1 : p1 = ⌊(0.1658 : ℝ) * p⌋₊)
    (h2 : p2 = ⌊(0.8216 : ℝ) * p⌋₊) (h0 : p0 = p - p1 - p2) : p0 + p1 + p2 = p := by
  obtain ⟨_, hx2, _, hy2⟩ := floor_facts p hp
  rw [← h1] at hx2
  rw [← h2] at hy2
  have : ((p1 + p2 : ℕ) : ℝ) ≤ p := by
    push_cast
    have : (1300 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have : p1 + p2 ≤ p := by exact_mod_cast this
  omega

/-- Main theorem for the packing algorithm.
(a) A nonzero run value certifies a pairwise disjoint subfamily of `p` sets.
(b) If such a subfamily exists, one evaluation succeeds with probability at least `0.7 P_lb`
for some dyadic threshold.
(c) Twelve rounds of amplified search fail with probability below `0.032`, and each round
succeeds with probability at least `1/4` whenever the initial success probability lies in
`[0.7 P_lb, 3/4]`.
(d) The total oracle cost times `2^ℓ` is `O(p^{3/2} 5.976^p)`. -/
theorem c5_main {U : Type*} [Fintype U] [LinearOrder U] (K : Type*) [Field K] [Fintype K]
    [CharP K 2] (F : Finset (Finset U)) (hF : ∀ A ∈ F, A.card = 4)
    (p p0 p1 p2 : ℕ) (hp : 1300 ≤ p) (h1 : p1 = ⌊(0.1658 : ℝ) * p⌋₊)
    (h2 : p2 = ⌊(0.8216 : ℝ) * p⌋₊) (h0 : p0 = p - p1 - p2)
    (s : ℕ) (hT : 2 * (4 * p) ^ 2 ≤ 2 ^ s) (hK : 16 * Fintype.card U ≤ Fintype.card K) :
    (∀ (T ρ : ℕ) (r : U → Fin T) (a : Var U (Fin (4 * p0 + 3 * p1 + 2 * p2)) → K),
        runVal K F p0 p1 p2 T ρ r a ≠ 0 →
          ∃ 𝒜 ⊆ F, 𝒜.card = p ∧ ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → Disjoint A B) ∧
    ((∃ ℬ ⊆ F, ℬ.card = p ∧ ∀ A ∈ ℬ, ∀ B ∈ ℬ, A ≠ B → Disjoint A B) →
      ∃ ρ : ℕ, 0 < ρ ∧ ρ < 2 ^ s ∧
        (7 / 10 : ℝ) * Plb p p1 p2 * ((2 ^ s : ℕ) : ℝ) ^ Fintype.card U *
            (Fintype.card K : ℝ) ^ Fintype.card (Var U (Fin (4 * p0 + 3 * p1 + 2 * p2))) ≤
          ((Finset.univ.filter fun q : (U → Fin (2 ^ s)) ×
              (Var U (Fin (4 * p0 + 3 * p1 + 2 * p2)) → K) =>
            runVal K F p0 p1 p2 (2 ^ s) ρ q.1 q.2 ≠ 0).card : ℝ)) ∧
    ((3 / 4 : ℝ) ^ 12 < 0.032) ∧
    (∀ ε : ℝ, 7 / 10 * Plb p p1 p2 ≤ ε → ε ≤ 3 / 4 →
      ∃ θ : ℝ, 0 < θ ∧ θ < Real.pi / 2 ∧ Real.sin θ ^ 2 = ε ∧
        1 / 4 ≤ gAvg θ ⌈1 / Real.sqrt (7 / 10 * Plb p p1 p2)⌉₊) ∧
    (12 * (((⌈1 / Real.sqrt (7 / 10 * Plb p p1 p2)⌉₊ : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (4 * p0 + 3 * p1 + 2 * p2) ≤
      12 * (2 * (2 : ℝ) ^ (4 * p0 + 3 * p1 + 2 * p2) +
        (6 / 5) * (Real.sqrt (9 * (p : ℝ) ^ 3) * (5.976 : ℝ) ^ p))) := by
  have hsum := sum_eq_p p p0 p1 p2 hp h1 h2 h0
  obtain ⟨hx1, hx2, hy1, hy2⟩ := floor_facts p hp
  rw [← h1] at hx1 hx2
  rw [← h2] at hy1 hy2
  have hpr : (1300 : ℝ) ≤ p := by exact_mod_cast hp
  have hle1 : p1 + p2 ≤ p := by omega
  have hP := Plb_pos p p1 p2 hle1 (Nat.le_add_left _ _) (by
    have : ((p1 + 2 * p2 : ℕ) : ℝ) ≤ ((4 * p : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this)
  refine ⟨?_, ?_, fail_twelve, ?_, ?_⟩
  · intro T ρ r a hQ
    obtain ⟨𝒜, hA, hc, hd⟩ := packing_of_Qc_ne_zero (L := Fin (4 * p0 + 3 * p1 + 2 * p2)) F
      (part T ρ r) p0 p1 p2 hF (by simp) _ _ _ hQ
    exact ⟨𝒜, hA, by rw [hc]; exact hsum, hd⟩
  · rintro ⟨ℬ, hB, hc, hd⟩
    exact succ_prob K F hF p p0 p1 p2 hp h1 h2 h0 s hT hK ℬ hB hd hc
  · intro ε he1 he2
    obtain ⟨θ, a, b, c, d, _⟩ := amplify _ ε (by positivity) he1 he2
    exact ⟨θ, a, b, c, d⟩
  · have := total_cost p p1 p2 hp hx1 hx2 hy1 hy2
    rw [h0] at *
    exact this

/-- A concrete family with a packing, and the nonvanishing of the generic sieve polynomial
there. -/
theorem nonvac_packing :
    Qgen (ZMod 2) (L := Fin 4) ({Finset.univ} : Finset (Finset (Fin 4))) ∅ 1 0 0 ≠ 0 := by
  have hP : PackingData ({Finset.univ} : Finset (Finset (Fin 4))) ∅ 1 0 0 {Finset.univ} := by
    refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro A hA B hB hAB; simp at hA hB; exact absurd (hA.trans hB.symm) hAB
    · intro A _; simp
    · simp
    · simp
    · simp
  exact Qgen_ne_zero (ZMod 2) (L := Fin 4) _ ∅ 1 0 0 (by intro A hA; simp at hA; subst hA; simp) (by simp) _ hP

/-- Without a packing the run value vanishes identically. -/
theorem nonvac_no_packing (T ρ : ℕ) (r : Fin 4 → Fin T)
    (a : Var (Fin 4) (Fin (4 * 1 + 3 * 0 + 2 * 0)) → ZMod 2) :
    runVal (ZMod 2) (∅ : Finset (Finset (Fin 4))) 1 0 0 T ρ r a = 0 := by
  by_contra hQ
  obtain ⟨𝒜, hA, hc, _⟩ := packing_of_Qc_ne_zero (L := Fin (4 * 1 + 3 * 0 + 2 * 0))
    (∅ : Finset (Finset (Fin 4))) (part T ρ r) 1 0 0 (by simp) (by simp) _ _ _ hQ
  have : 𝒜 = ∅ := Finset.subset_empty.1 hA
  subst this
  simp at hc

lemma gAvg_one (θ : ℝ) : gAvg θ 1 = Real.sin θ ^ 2 := by simp [gAvg]

/-- The amplification bound fails without the condition on the number of iterations. -/
theorem nonvac_amplify : ¬ (1 / 4 : ℝ) ≤ gAvg (Real.arcsin (1 / 10)) 1 := by
  rw [gAvg_one, Real.sin_arcsin (by norm_num) (by norm_num)]
  norm_num

/-- A finite field of characteristic two with `2^6` elements. -/
instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

noncomputable instance : Fintype (GaloisField 2 6) := Fintype.ofFinite _

theorem nonvac_field : Fintype.card (GaloisField 2 6) = 2 ^ 6 ∧ CharP (GaloisField 2 6) 2 :=
  ⟨by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 6 (by norm_num), inferInstance⟩

end

end U01C5
