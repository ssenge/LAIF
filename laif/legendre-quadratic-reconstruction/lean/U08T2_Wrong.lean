import Mathlib
import LegG

/-!
# Theorem 2, step 5: a wrong candidate is rejected by random tests

For a prime `p ≥ 17`, two monic squarefree quadratics `(X + α)² - D` and `(X + β)² - E` with
`D, E ≠ 0` and `(α, D) ≠ (β, E)` have quadratic-character tables that agree on at most `99/100 p` points,
assuming the Weil bound for the quadratic character. Consequently `r` independent uniform test points all
agree for at most a `(99/100)^r` fraction of the `r`-tuples.
-/

open Finset Polynomial

namespace U08T2

open LegG

/-- The product of two distinct monic squarefree quadratics `(X+α)²-D`, `(X+β)²-E` is not a constant
times a square. -/
lemma qpoly_not_sq' {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {D E : ZMod p} (hD : D ≠ 0) {α β : ZMod p}
    (hne : (α, D) ≠ (β, E)) :
    ¬ ∃ (c : ZMod p) (g : Polynomial (ZMod p)), qpoly α D * qpoly β E = C c * g ^ 2 := by
  rintro ⟨c, g, h⟩
  have hu := qpoly_monic α D
  have hv := qpoly_monic β E
  have hsq := qpoly_squarefree hp hD α
  have huv0 : qpoly α D * qpoly β E ≠ 0 := (hu.mul hv).ne_zero
  have hc : c ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at h
    exact huv0 h
  have hdvd : qpoly α D ∣ g ^ 2 := by
    have : qpoly α D ∣ C c * g ^ 2 := h ▸ dvd_mul_right _ _
    exact (isUnit_C.2 (Ne.isUnit hc)).dvd_mul_left.1 this
  have hdg : qpoly α D ∣ g :=
    (hsq.dvd_pow_iff_dvd (by norm_num)).1 hdvd
  obtain ⟨g1, hg1⟩ := hdg
  have hv' : qpoly β E = C c * qpoly α D * g1 ^ 2 := by
    apply mul_left_cancel₀ hu.ne_zero
    rw [h, hg1]; ring
  have hvd : qpoly α D ∣ qpoly β E := ⟨C c * g1 ^ 2, by rw [hv']; ring⟩
  have heq : qpoly α D = qpoly β E :=
    (eq_of_monic_of_dvd_of_natDegree_le hu hv hvd (by rw [qpoly_natDegree, qpoly_natDegree])).symm
  have e0 := congrArg (Polynomial.eval 0) heq
  have e1 := congrArg (Polynomial.eval 1) heq
  simp only [qpoly_eval] at e0 e1
  have h2 : (2 : ZMod p) * (α - β) = 0 := by linear_combination e1 - e0
  have hab : α = β := by
    rcases mul_eq_zero.1 h2 with h2 | h2
    · exact absurd h2 (two_ne_zero_zmod hp)
    · exact sub_eq_zero.1 h2
  subst hab
  apply hne
  have : D = E := by linear_combination -e0
  rw [this]

/-- Weil sum for the product of two distinct quadratics. -/
lemma weil_pair' {p : ℕ} [Fact p.Prime] (hW : WeilBound) (hp : p ≠ 2) {D E : ZMod p} (hD : D ≠ 0)
    {α β : ZMod p} (hne : (α, D) ≠ (β, E)) :
    |∑ a : ZMod p, (quadraticChar (ZMod p) (((a + α) ^ 2 - D) * ((a + β) ^ 2 - E)) : ℝ)| ≤
      3 * Real.sqrt p := by
  classical
  have hmon : (qpoly α D * qpoly β E).Monic := (qpoly_monic α D).mul (qpoly_monic β E)
  have hdeg : (qpoly α D * qpoly β E).natDegree = 4 := by
    rw [natDegree_mul (qpoly_monic α D).ne_zero (qpoly_monic β E).ne_zero, qpoly_natDegree,
      qpoly_natDegree]
  have hm := hW p hp (qpoly α D * qpoly β E)
    ((((qpoly α D * qpoly β E).map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).roots.toFinset.card))
    hmon (qpoly_not_sq' hp hD hne) rfl
  have hle : ((((qpoly α D * qpoly β E).map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).roots.toFinset.card : ℕ) : ℝ) ≤ 4 := by
    have h1 := Multiset.toFinset_card_le
      ((qpoly α D * qpoly β E).map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).roots
    have h2 := card_roots' ((qpoly α D * qpoly β E).map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))
    rw [natDegree_map, hdeg] at h2
    exact_mod_cast h1.trans h2
  have hs : (0 : ℝ) ≤ Real.sqrt p := Real.sqrt_nonneg _
  simp only [eval_mul, qpoly_eval] at hm
  refine hm.trans ?_
  nlinarith

/-- The two quadratics `(a+α)²-D`, `(a+β)²-E` have at most one common zero. -/
lemma common_zero_le {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {D E : ZMod p} {α β : ZMod p}
    (hne : (α, D) ≠ (β, E)) :
    ((univ : Finset (ZMod p)).filter fun a => (a + α) ^ 2 - D = 0 ∧ (a + β) ^ 2 - E = 0).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [mem_filter, mem_univ, true_and] at ha hb
  by_cases hab : α = β
  · subst hab
    exfalso
    apply hne
    have : D = E := by linear_combination ha.2 - ha.1 - 0
    rw [this]
  · have h1 : (2 : ZMod p) * (α - β) * (a - b) = 0 := by
      linear_combination (ha.1 - ha.2) - (hb.1 - hb.2)
    rcases mul_eq_zero.1 h1 with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h (two_ne_zero_zmod hp)
      · exact absurd (sub_eq_zero.1 h) hab
    · exact sub_eq_zero.1 h

/-- The number of points where two distinct quadratics have equal character is at most
`p/2 + 3√p/2 + 1`. -/
lemma agree_card_le' {p : ℕ} [Fact p.Prime] (hW : WeilBound) (hp : p ≠ 2) {D E : ZMod p} (hD : D ≠ 0)
    (hE : E ≠ 0) {α β : ZMod p} (hne : (α, D) ≠ (β, E)) :
    (((univ : Finset (ZMod p)).filter fun a => quadraticChar (ZMod p) ((a + α) ^ 2 - D) =
        quadraticChar (ZMod p) ((a + β) ^ 2 - E)).card : ℝ) ≤ p / 2 + 3 * Real.sqrt p / 2 + 1 := by
  classical
  set u : ZMod p → ZMod p := fun a => (a + α) ^ 2 - D with hu
  set v : ZMod p → ZMod p := fun a => (a + β) ^ 2 - E with hv
  set χ := quadraticChar (ZMod p)
  have hsum := weil_pair' hW hp hD hne
  set T := (univ : Finset (ZMod p)).filter fun a => χ (u a * v a) = 1 with hT
  set Z := (univ : Finset (ZMod p)).filter fun a => u a = 0 ∧ v a = 0 with hZ
  have hZ1 : Z.card ≤ 1 := common_zero_le hp hne
  have hsub : (univ.filter fun a => χ (u a) = χ (v a)) ⊆ T ∪ Z := by
    intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha
    simp only [hT, hZ, mem_union, mem_filter, mem_univ, true_and]
    by_cases h0 : u a = 0
    · right
      refine ⟨h0, ?_⟩
      rw [h0, MulChar.map_zero] at ha
      exact (quadraticChar_eq_zero_iff).1 ha.symm
    · left
      rw [map_mul, ← ha]
      have := quadraticChar_sq_one h0
      rw [← sq]; exact this
  have hcardA : (univ.filter fun a => χ (u a) = χ (v a)).card ≤ T.card + 1 :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hZ1 _))
  have hTsum : (T.card : ℝ) = ∑ a : ZMod p, if χ (u a * v a) = 1 then (1 : ℝ) else 0 := by
    rw [hT, Finset.card_filter]; push_cast; rfl
  have hpt : ∀ a : ZMod p, 2 * (if χ (u a * v a) = 1 then (1 : ℝ) else 0) ≤
      (χ (u a * v a) : ℝ) + 1 := by
    intro a
    rcases (chi_cases (u a * v a) : χ (u a * v a) = 0 ∨ χ (u a * v a) = 1 ∨ χ (u a * v a) = -1) with
      h | h | h <;> rw [h] <;> norm_num
  have h2T : 2 * (T.card : ℝ) ≤ (∑ a : ZMod p, (χ (u a * v a) : ℝ)) + p := by
    rw [hTsum, Finset.mul_sum]
    calc _ ≤ ∑ a : ZMod p, ((χ (u a * v a) : ℝ) + 1) := Finset.sum_le_sum fun a _ => hpt a
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  have hS := (abs_le.1 hsum).2
  have hc : ((univ.filter fun a => χ (u a) = χ (v a)).card : ℝ) ≤ T.card + 1 := by exact_mod_cast hcardA
  linarith

/-- For `p ≥ 17`, a wrong candidate agrees with the true quadratic on at most `99/100 p` points. -/
theorem wrong_agree_le {p : ℕ} [Fact p.Prime] (hW : WeilBound) (hp17 : 17 ≤ p) {D E : ZMod p}
    (hD : D ≠ 0) (hE : E ≠ 0) {α β : ZMod p} (hne : (α, D) ≠ (β, E)) :
    (((univ : Finset (ZMod p)).filter fun a => quadraticChar (ZMod p) ((a + α) ^ 2 - D) =
        quadraticChar (ZMod p) ((a + β) ^ 2 - E)).card : ℝ) ≤ 99 / 100 * p := by
  have hp2 : p ≠ 2 := by omega
  refine (agree_card_le' hW hp2 hD hE hne).trans (beta_le p ?_)
  exact_mod_cast hp17

/-- `r` independent uniform test points: the number of `r`-tuples on which a wrong candidate agrees with
the true quadratic everywhere is at most `(99/100 p)^r`. -/
theorem wrong_pass_card_le {p : ℕ} [Fact p.Prime] (hW : WeilBound) (hp17 : 17 ≤ p) {D E : ZMod p}
    (hD : D ≠ 0) (hE : E ≠ 0) {α β : ZMod p} (hne : (α, D) ≠ (β, E)) (r : ℕ) :
    ((((univ : Finset (Fin r → ZMod p)).filter fun X => ∀ i, quadraticChar (ZMod p) ((X i + α) ^ 2 - D) =
        quadraticChar (ZMod p) ((X i + β) ^ 2 - E)).card : ℕ) : ℝ) ≤ (99 / 100 * p) ^ r := by
  classical
  set A := (univ : Finset (ZMod p)).filter fun a => quadraticChar (ZMod p) ((a + α) ^ 2 - D) =
        quadraticChar (ZMod p) ((a + β) ^ 2 - E) with hA
  have hcard : ((univ : Finset (Fin r → ZMod p)).filter fun X => ∀ i, quadraticChar (ZMod p) ((X i + α) ^ 2 - D) =
        quadraticChar (ZMod p) ((X i + β) ^ 2 - E)).card = A.card ^ r := by
    have : ((univ : Finset (Fin r → ZMod p)).filter fun X => ∀ i, quadraticChar (ZMod p) ((X i + α) ^ 2 - D) =
        quadraticChar (ZMod p) ((X i + β) ^ 2 - E)) = Fintype.piFinset (fun _ : Fin r => A) := by
      ext X; simp [hA, Fintype.mem_piFinset]
    rw [this, Fintype.card_piFinset]; simp
  rw [hcard]; push_cast
  exact pow_le_pow_left₀ (by positivity) (wrong_agree_le hW hp17 hD hE hne) r

/-- Number of tests that makes a wrong candidate pass with fraction at most `1/(16 p)`:
`r = ⌈100 (log p + log 16)⌉`. -/
noncomputable def numTests (p : ℕ) : ℕ := ⌈100 * (Real.log p + Real.log 16)⌉₊

lemma numTests_pass {p : ℕ} (hp : 1 ≤ p) : (99 / 100 : ℝ) ^ numTests p ≤ 1 / (16 * p) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hge : 100 * (Real.log p + Real.log 16) ≤ numTests p := Nat.le_ceil _
  have h1 : (99 / 100 : ℝ) ≤ Real.exp (-(1 / 100)) := by
    have := Real.add_one_le_exp (-(1 / 100 : ℝ)); linarith
  calc (99 / 100 : ℝ) ^ numTests p ≤ (Real.exp (-(1 / 100))) ^ numTests p :=
        pow_le_pow_left₀ (by norm_num) h1 _
    _ = Real.exp (-(1 / 100) * numTests p) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-(Real.log p + Real.log 16)) := by
        apply Real.exp_le_exp.2; nlinarith
    _ = 1 / (16 * p) := by
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hp0,
          Real.exp_log (by norm_num)]
        field_simp

/-- Soundness of the candidate test: with `numTests p` uniform points, a wrong candidate passes for at most
a fraction `1/(16 p)` of the test tuples. -/
theorem wrong_pass_fraction {p : ℕ} [Fact p.Prime] (hW : WeilBound) (hp17 : 17 ≤ p) {D E : ZMod p}
    (hD : D ≠ 0) (hE : E ≠ 0) {α β : ZMod p} (hne : (α, D) ≠ (β, E)) :
    ((((univ : Finset (Fin (numTests p) → ZMod p)).filter fun X => ∀ i,
        quadraticChar (ZMod p) ((X i + α) ^ 2 - D) = quadraticChar (ZMod p) ((X i + β) ^ 2 - E)).card : ℕ) : ℝ)
      ≤ (1 / (16 * p)) * (p : ℝ) ^ numTests p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine (wrong_pass_card_le hW hp17 hD hE hne _).trans ?_
  rw [mul_pow]
  have := numTests_pass (p := p) (Fact.out : p.Prime).one_lt.le
  calc (99 / 100 : ℝ) ^ numTests p * (p : ℝ) ^ numTests p ≤ (1 / (16 * p)) * (p : ℝ) ^ numTests p :=
        mul_le_mul_of_nonneg_right this (by positivity)

/-- The true quadratic always passes its own test. -/
theorem true_pass_all {p : ℕ} [Fact p.Prime] (α D : ZMod p) (r : ℕ) :
    ((univ : Finset (Fin r → ZMod p)).filter fun X => ∀ i,
        quadraticChar (ZMod p) ((X i + α) ^ 2 - D) = quadraticChar (ZMod p) ((X i + α) ^ 2 - D)) =
      univ := by
  ext X; simp

/-- Non-vacuity of the soundness bound: the conclusion needs `(α, D) ≠ (β, E)`; for the same candidate the
agreement count is all of `F_p`, which exceeds `99/100 p`. -/
theorem wrong_agree_fails_same {p : ℕ} [Fact p.Prime] (α D : ZMod p) :
    ¬ (((univ : Finset (ZMod p)).filter fun a => quadraticChar (ZMod p) ((a + α) ^ 2 - D) =
        quadraticChar (ZMod p) ((a + α) ^ 2 - D)).card : ℝ) ≤ 99 / 100 * p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have e : ((univ : Finset (ZMod p)).filter fun a => quadraticChar (ZMod p) ((a + α) ^ 2 - D) =
        quadraticChar (ZMod p) ((a + α) ^ 2 - D)) = univ := by ext; simp
  rw [e, card_univ, ZMod.card]
  intro h; linarith

end U08T2
