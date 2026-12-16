import Mathlib
import LegG
import LegF
import U08T2_Wrong
import U08T2_Space

/-!
# Theorem 2 for every odd prime

For every odd prime `p`, every monic squarefree quadratic `(x + s)² - D` (`D ≠ 0`) over `F_p`, with the
Weil bound for the quadratic character and the dihedral hidden subgroup algorithm (with its time and
quantum space) as named hypotheses:

* for `p < 17` an exhaustive search over the `p²` candidates reading all `p` values has cost at most
  `2^{C' √(log₂ p)}`;
* for `p ≥ 17` one round (random offsets, injective encoding, coset states, decoder, the step of
  Theorem 1 for `h = (x + s)²`, and `numTests p = O(log p)` random tests of the candidate) succeeds with
  probability at least `1/16`, the success probability `θ` of the step of Theorem 1 is the exact quantity
  of that theorem, a wrong candidate passes the tests for at most a fraction `1/(16 p)` of the test tuples,
  the expected number of oracle calls and the running time of the restart loop are at most
  `2^{C' √(log₂ p)}`, the quantum register has at most `Cq log₂ p` qubits and the classical memory is at
  most `2^{C' √(log₂ p)}`.
-/

open Finset Polynomial

namespace U08T2

open LegG

/-- The dihedral hidden subgroup algorithm of [5, Thm. 1.1] with the polynomial-space version [10]: there is
`C > 0` such that for every prime `p ≥ 3` there are `N ≤ 2^{C √(log₂ p)}` coset states with independent
uniform labels, a measurement with running time `T ≤ 2^{C √(log₂ p)}` and quantum space `S ≤ C log₂ p`
that outputs the hidden shift with probability at least `1/2`, for every shift. -/
def KuperbergDHSPSpace : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p →
    ∃ (N T S : ℕ) (D : Decoder p N), (N : ℝ) ≤ (2 : ℝ) ^ (C * Real.sqrt (Real.logb 2 p)) ∧
      (T : ℝ) ≤ (2 : ℝ) ^ (C * Real.sqrt (Real.logb 2 p)) ∧ (S : ℝ) ≤ C * Real.logb 2 p ∧
      ∀ t : ZMod p, 1 / 2 ≤ dihedralSuccess D t

/-- The quadratic character as a complex multiplicative character. -/
noncomputable def chiC (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

lemma chiC_ne_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : chiC p ≠ 1 := by
  unfold chiC
  refine (MulChar.ringHomComp_ne_one_iff (f := Int.castRingHom ℂ) Int.cast_injective).mpr
    (quadraticChar_ne_one ?_)
  rw [ZMod.ringChar_zmod_n]; exact hp

/-- Success probability of the step of Theorem 1 with `h = (x + s)²` and constant term `D`. -/
noncomputable def theta {p : ℕ} [Fact p.Prime] (s D : ZMod p) : ℝ :=
  LegF.successProb (chiC p) ZMod.stdAddChar ((X + C s) ^ 2) D

lemma natDegree_sq (p : ℕ) [Fact p.Prime] (s : ZMod p) : ((X + C s) ^ 2 : (ZMod p)[X]).natDegree = 2 := by
  rw [natDegree_pow, natDegree_X_add_C]

lemma theta_ge {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (s D : ZMod p) :
    (1 - 2 / (p : ℝ)) ^ 2 / 2 ≤ theta s D := by
  have hp2 : p ≠ 2 := by omega
  have hd := natDegree_sq p s
  have := LegF.theorem1 (chiC p) (chiC_ne_one hp2) ZMod.stdAddChar (ZMod.isPrimitive_stdAddChar p)
    ((X + C s) ^ 2) (by rw [hd]; norm_num) (by rw [hd, ZMod.card]; omega) D
  rw [hd, ZMod.card] at this
  unfold theta
  simpa using this

lemma theta_le_one {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (s D : ZMod p) : theta s D ≤ 1 := by
  have hp2 : p ≠ 2 := by omega
  have hd := natDegree_sq p s
  have h1 : 1 ≤ ((X + C s) ^ 2 : (ZMod p)[X]).natDegree := by rw [hd]; norm_num
  have hq : ((X + C s) ^ 2 : (ZMod p)[X]).natDegree < Fintype.card (ZMod p) := by
    rw [hd, ZMod.card]; omega
  unfold theta
  rw [LegF.success_exact (chiC p) (chiC_ne_one hp2) ZMod.stdAddChar (ZMod.isPrimitive_stdAddChar p)
    _ h1 hq D, ← Finset.sum_div]
  have hq0 : (0 : ℝ) < (Fintype.card (ZMod p) : ℝ) ^ 2 := by positivity
  rw [div_le_one hq0]
  have hsum := LegF.sum_rankDiff ((X + C s) ^ 2 : (ZMod p)[X]) h1 D
  have hN : LegF.nonzeroCount ((X + C s) ^ 2 : (ZMod p)[X]) D ≤ Fintype.card (ZMod p) := by
    unfold LegF.nonzeroCount; exact (Finset.card_filter_le _ _).trans (by simp)
  have h2 := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.range ((X + C s) ^ 2 : (ZMod p)[X]).natDegree)
    (f := fun j => (((LegF.rankDiff ((X + C s) ^ 2 : (ZMod p)[X]) D j).card : ℕ) : ℝ))
    (fun _ _ => by positivity)
  have h3 : (∑ j ∈ Finset.range ((X + C s) ^ 2 : (ZMod p)[X]).natDegree,
      (((LegF.rankDiff ((X + C s) ^ 2 : (ZMod p)[X]) D j).card : ℕ) : ℝ)) =
      (LegF.nonzeroCount ((X + C s) ^ 2 : (ZMod p)[X]) D : ℝ) := by
    exact_mod_cast hsum
  rw [h3] at h2
  have h4 : (LegF.nonzeroCount ((X + C s) ^ 2 : (ZMod p)[X]) D : ℝ) ≤ Fintype.card (ZMod p) := by
    exact_mod_cast hN
  refine h2.trans ?_
  exact pow_le_pow_left₀ (by positivity) h4 2

/-- Round and cost bounds for a fixed decoder (the assembly of `LegG.theorem2_cost` with the decoder given). -/
lemma round_core (hW : WeilBound) (C C1 : ℝ) (p : ℕ) [Fact p.Prime] (hp17 : 17 ≤ p) (s D : ZMod p)
    (N T : ℕ) (Dec : Decoder p N)
    (hN : (N : ℝ) ≤ (2 : ℝ) ^ (C * Real.sqrt (Real.logb 2 p)))
    (hT : (T : ℝ) ≤ (2 : ℝ) ^ (C * Real.sqrt (Real.logb 2 p)))
    (hDec : ∀ t : ZMod p, 1 / 2 ≤ dihedralSuccess Dec t)
    (Q1 : ℕ) (hQ1 : (Q1 : ℝ) ≤ (2 : ℝ) ^ (C1 * Real.sqrt (Real.logb 2 p))) (θ : ℝ)
    (hθ : (1 - 2 / (p : ℝ)) ^ 2 / 2 ≤ θ) (hθ1 : θ ≤ 1) (hD : D ≠ 0) :
    ∃ m : ℕ, (m : ℝ) ≤ 200 * (Real.log p + 1) + 1 ∧
      2 * ((univ : Finset (Fin m → ZMod p)).filter fun A =>
        ¬ Function.Injective (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A)).card ≤ p ^ m ∧
      (∀ A : Fin m → ZMod p,
        Function.Injective (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A) →
        1 / 2 ≤ processSuccess (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A) Dec (2 * s)) ∧
      1 / 16 ≤ roundSuccess s D m Dec θ ∧ roundSuccess s D m Dec θ ≤ 1 ∧
      expectedRounds (roundSuccess s D m Dec θ) * (2 * m * N + Q1 + T) ≤
        (2 : ℝ) ^ ((max C C1 + 11) * Real.sqrt (Real.logb 2 p)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpR : (17 : ℝ) ≤ p := by exact_mod_cast hp17
  set m : ℕ := ⌈200 * (Real.log p + 1)⌉₊ with hmdef
  have hm_ge : 200 * (Real.log p + 1) ≤ m := Nat.le_ceil _
  have hm_le : (m : ℝ) ≤ 200 * (Real.log p + 1) + 1 := by
    have := Nat.ceil_lt_add_one (a := 200 * (Real.log p + 1)) (by
      have : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
      linarith)
    linarith
  have hbad := injective_offsets hW hp17 s hD m hm_ge
  have hgood : ∀ A : Fin m → ZMod p,
      Function.Injective (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A) →
      1 / 2 ≤ processSuccess (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A) Dec (2 * s) := by
    intro A hA
    rw [process_success_eq _ hA]
    exact hDec _
  have hθ14 : 1 / 4 ≤ θ := by
    have h1 : (1 : ℝ) / 2 ≤ (1 - 2 / (p : ℝ)) ^ 2 := by
      have h2 : 2 / (p : ℝ) ≤ 2 / 17 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpR
      nlinarith
    linarith
  have hθ0 : 0 ≤ θ := by linarith
  have hρ1 : 1 / 16 ≤ roundSuccess s D m Dec θ := by
    have := roundSuccess_ge s D m Dec θ hθ0 hbad hgood
    linarith
  have hρ2 := roundSuccess_le_one s D m Dec θ hθ0 hθ1
  refine ⟨m, hm_le, hbad, hgood, hρ1, hρ2, ?_⟩
  set ρ := roundSuccess s D m Dec θ
  have hρ0 : 0 < ρ := by linarith
  rw [expectedRounds_eq hρ0 hρ2]
  set L := Real.logb 2 p
  set Cm := max C C1
  have hLnn : 0 ≤ Real.sqrt L := Real.sqrt_nonneg _
  have hX : ∀ c : ℝ, c ≤ Cm → (2 : ℝ) ^ (c * Real.sqrt L) ≤ (2 : ℝ) ^ (Cm * Real.sqrt L) := fun c hc =>
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hc hLnn)
  set X := (2 : ℝ) ^ (Cm * Real.sqrt L)
  have hNX : (N : ℝ) ≤ X := hN.trans (hX C (le_max_left _ _))
  have hTX : (T : ℝ) ≤ X := hT.trans (hX C (le_max_left _ _))
  have hQX : (Q1 : ℝ) ≤ X := hQ1.trans (hX C1 (le_max_right _ _))
  have hX0 : 0 ≤ X := by positivity
  have hmpoly := cost_poly_le p (by omega) m hm_le
  have hinv : 1 / ρ ≤ 16 := by
    rw [div_le_iff₀ hρ0]; linarith
  have hcost0 : (0 : ℝ) ≤ 2 * m * N + Q1 + T := by positivity
  calc 1 / ρ * (2 * (m : ℝ) * N + Q1 + T) ≤ 16 * (2 * (m : ℝ) * N + Q1 + T) :=
        mul_le_mul_of_nonneg_right hinv hcost0
    _ ≤ 16 * (2 * (m : ℝ) * X + X + X) := by
        have : (2 * (m : ℝ) * N) ≤ 2 * (m : ℝ) * X :=
          mul_le_mul_of_nonneg_left hNX (by positivity)
        linarith
    _ = X * (16 * (2 * (m : ℝ) + 2)) := by ring
    _ ≤ X * (2 : ℝ) ^ (11 * Real.sqrt L) := mul_le_mul_of_nonneg_left hmpoly hX0
    _ = (2 : ℝ) ^ ((Cm + 11) * Real.sqrt L) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring

/-- **Theorem 2 for every odd prime.** See the module description. -/
theorem theorem2_full (hW : WeilBound) (hK : KuperbergDHSPSpace) :
    ∃ C' Cq : ℝ, 0 < C' ∧ 0 < Cq ∧ ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (s D : ZMod p), D ≠ 0 →
      (p < 17 ∧ (p : ℝ) ≤ (2 : ℝ) ^ (C' * Real.sqrt (Real.logb 2 p)) ∧
        ((p ^ 3 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (C' * Real.sqrt (Real.logb 2 p)) ∧
        ∃ (α E : ZMod p), E ≠ 0 ∧ ∀ x : ZMod p,
          quadraticChar (ZMod p) ((x + α) ^ 2 - E) = quadraticChar (ZMod p) ((x + s) ^ 2 - D)) ∨
      (17 ≤ p ∧ ∃ (m N T S : ℕ) (Dec : Decoder p N),
        (m : ℝ) ≤ 200 * (Real.log p + 1) + 1 ∧
        (numTests p : ℝ) ≤ 100 * (Real.logb 2 p + 3) + 1 ∧
        2 * ((univ : Finset (Fin m → ZMod p)).filter fun A =>
          ¬ Function.Injective (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A)).card ≤ p ^ m ∧
        (∀ A : Fin m → ZMod p,
          Function.Injective (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A) →
          1 / 2 ≤ processSuccess (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A) Dec (2 * s)) ∧
        (1 - 2 / (p : ℝ)) ^ 2 / 2 ≤ theta s D ∧ theta s D ≤ 1 ∧
        1 / 16 ≤ roundSuccess s D m Dec (theta s D) ∧ roundSuccess s D m Dec (theta s D) ≤ 1 ∧
        (∀ (α E : ZMod p), E ≠ 0 → (α, E) ≠ (s, D) →
          ((((univ : Finset (Fin (numTests p) → ZMod p)).filter fun X => ∀ i,
            quadraticChar (ZMod p) ((X i + α) ^ 2 - E) = quadraticChar (ZMod p) ((X i + s) ^ 2 - D)).card : ℕ) : ℝ)
              ≤ (1 / (16 * p)) * (p : ℝ) ^ numTests p) ∧
        expectedRounds (roundSuccess s D m Dec (theta s D)) *
            (2 * m * N + ((2 + numTests p : ℕ) : ℝ) + T) ≤
          (2 : ℝ) ^ (C' * Real.sqrt (Real.logb 2 p)) ∧
        ((1 + Nat.clog 2 p + 2 * m + S : ℕ) : ℝ) ≤ Cq * Real.logb 2 p ∧
        (((m + N + numTests p + 3) * (Nat.clog 2 p + 1) : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (C' * Real.sqrt (Real.logb 2 p))) := by
  obtain ⟨C, hC, hKp⟩ := hK
  refine ⟨C + 30, C + 503, by positivity, by positivity, ?_⟩
  intro p _ hp2 s D hD
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le; omega
  by_cases hp17 : 17 ≤ p
  · right
    refine ⟨hp17, ?_⟩
    obtain ⟨N, T, S, Dec, hN, hT, hS, hDec⟩ := hKp p hp3
    obtain ⟨hL4, _⟩ := logb_facts p (by omega)
    have hQ1 := two_add_numTests_le p (by omega)
    obtain ⟨m, hm, hbad, hgood, h16, h1, hcost⟩ :=
      round_core hW C 9 p hp17 s D N T Dec hN hT hDec (2 + numTests p) hQ1 (theta s D)
        (theta_ge hp3 s D) (theta_le_one hp3 s D) hD
    refine ⟨m, N, T, S, Dec, hm, numTests_le p (by omega), hbad, hgood, theta_ge hp3 s D,
      theta_le_one hp3 s D, h16, h1, ?_, ?_, ?_, ?_⟩
    · intro α E hE hne
      exact wrong_pass_fraction hW hp17 hE hD hne
    · refine hcost.trans ?_
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have : max C 9 + 11 ≤ C + 30 := by
        rcases max_cases C 9 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
      exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
    · have := qspace_le p (by omega) m S C hm hS hC.le
      have h2 : (1 + Nat.clog 2 p + 2 * m + S : ℕ) = (1 + Nat.clog 2 p + 2 * m + S : ℕ) := rfl
      linarith
    · refine (cspace_le p (by omega) m N C hC.le hm hN).trans ?_
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  · left
    have hp16 : p < 17 := by omega
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    set L := Real.logb 2 p with hLdef
    have hL0 : 0 ≤ L := Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ p))
    have hLp : (2 : ℝ) ^ L = p := Real.rpow_logb (by norm_num) (by norm_num) hp0
    have hL5 : L ≤ 5 := by
      rw [hLdef, Real.logb_le_iff_le_rpow (by norm_num) hp0]
      norm_num; exact_mod_cast (by omega : p ≤ 32)
    have hs3 : Real.sqrt L ≤ 3 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL0
    have hs0 := Real.sqrt_nonneg L
    have hC30 : 0 < C + 30 := by linarith
    refine ⟨hp16, ?_, ?_, s, D, hD, fun x => rfl⟩
    · rw [← hLp]
      conv_lhs => rw [hLp, ← hLp]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith
    · have : ((p ^ 3 : ℕ) : ℝ) = (2 : ℝ) ^ (3 * L) := by
        rw [mul_comm, Real.rpow_mul (by norm_num), hLp, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]; norm_cast
      rw [this]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith

end U08T2
