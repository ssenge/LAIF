import Mathlib
import LegendreRecon.Shift

/-!
# Theorem 2 components (injectivity, coset states, assembly)

Statements:
* `WeilBound : Prop`   Weil/Schmidt bound for the quadratic character (hypothesis, not proved).
* `KuperbergDHSP : Prop`   Kuperberg's dihedral hidden subgroup algorithm (hypothesis, not proved);
  `KuperbergAt C p` is its statement for one prime.
* C1 `reflect_eq_shift`, `valueMap_eq_f`.
* C2 `agree_card_le` (agreement count `<= p/2 + 3 sqrt p/2 + 1`), `beta_le_half_add` (fraction
  `<= 1/2 + 2/sqrt p`), `injective_offsets` (injectivity for `m >= 200 (log p + 1)` offsets, via
  `LegendreRecon.card_not_injective_le`).
* C3 `fibre_eq`, `valueProb_eq`, `labelProb_eq`, `label_marginal` (exactly uniform labels),
  `qubitState_eq` (the qubit is the coset state up to phase), `process_success_eq`.
* C4/C5 `theorem2_cost` (assembly with `WeilBound` and `KuperbergDHSP` as hypotheses; total cost
  `2^(C' sqrt(log2 p))`).
* Non-vacuity: `weil_linear`, `weil_square_fails`, `injective_offsets_fails_m0`, `guess_fails`,
  `kuperbergAt_two`, `kuperbergAt_three`, `theorem2_cost_side_hyps`.

The success probability `theta >= (1 - 2/p)^2/2` of one
step of Theorem 1 with `d = 2` enters `theorem2_cost` as a numeric hypothesis `hθ`.
-/

open Finset Polynomial
open scoped Matrix ComplexOrder

namespace LegG

open scoped Classical in
/-- Weil bound for the quadratic character (Weil 1948; Schmidt, "Equations over finite fields", Thm. 2C;
Lidl-Niederreiter, "Finite Fields", Thm. 5.41 with `d = 2`): if `p` is an odd prime, `f` is a monic
polynomial over `F_p` with exactly `m` distinct roots in the algebraic closure and `f` is not of the form
`c * g^2`, then `|∑_a χ(f(a))| ≤ (m - 1) √p`, `χ` the quadratic character. -/
def WeilBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (f : Polynomial (ZMod p)) (m : ℕ), f.Monic →
    (¬ ∃ (c : ZMod p) (g : Polynomial (ZMod p)), f = Polynomial.C c * g ^ 2) →
    (f.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).roots.toFinset.card = m →
    |∑ a : ZMod p, (quadraticChar (ZMod p) (f.eval a) : ℝ)| ≤ ((m : ℝ) - 1) * Real.sqrt p

/-- The monic quadratic `(X + α)^2 - D`. -/
noncomputable def qpoly {p : ℕ} [Fact p.Prime] (α D : ZMod p) : Polynomial (ZMod p) :=
  (X + C α) ^ 2 - C D

lemma qpoly_eval {p : ℕ} [Fact p.Prime] (α D a : ZMod p) : (qpoly α D).eval a = (a + α) ^ 2 - D := by
  simp [qpoly]

lemma qpoly_natDegree {p : ℕ} [Fact p.Prime] (α D : ZMod p) : (qpoly α D).natDegree = 2 := by
  unfold qpoly
  rw [natDegree_sub_C]
  rw [natDegree_pow, natDegree_X_add_C]

lemma qpoly_monic {p : ℕ} [Fact p.Prime] (α D : ZMod p) : (qpoly α D).Monic := by
  unfold qpoly
  refine Monic.sub_of_left ((monic_X_add_C α).pow 2) ?_
  rw [degree_pow, degree_X_add_C]
  exact lt_of_le_of_lt degree_C_le (by norm_num)

lemma qpoly_squarefree {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {D : ZMod p} (hD : D ≠ 0) (α : ZMod p) :
    Squarefree (qpoly α D) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    have hp2 : p ∣ 2 := this
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 hp2)
  apply Separable.squarefree
  rw [Polynomial.separable_def]
  have hd : derivative (qpoly α D) = C 2 * (X + C α) := by
    unfold qpoly
    simp [derivative_pow]
  rw [hd]
  refine ⟨C (-D⁻¹), C ((2 * D)⁻¹) * (X + C α), ?_⟩
  unfold qpoly
  have e1 : (C ((2 * D)⁻¹) * C 2 : (ZMod p)[X]) = C D⁻¹ := by
    rw [← C_mul]; congr 1; field_simp
  have e2 : (C D⁻¹ * C D : (ZMod p)[X]) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hD, C_1]
  simp only [map_neg]
  linear_combination (X + C α) ^ 2 * e1 + e2

lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
  exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 this)

lemma qpoly_not_sq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {D : ZMod p} (hD : D ≠ 0) {α β : ZMod p}
    (hne : α ≠ β) : ¬ ∃ (c : ZMod p) (g : Polynomial (ZMod p)), qpoly α D * qpoly β D = C c * g ^ 2 := by
  rintro ⟨c, g, h⟩
  have hu := qpoly_monic α D
  have hv := qpoly_monic β D
  have hsq := qpoly_squarefree hp hD α
  have huv0 : qpoly α D * qpoly β D ≠ 0 := (hu.mul hv).ne_zero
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
  have hv' : qpoly β D = C c * qpoly α D * g1 ^ 2 := by
    apply mul_left_cancel₀ hu.ne_zero
    rw [h, hg1]; ring
  have hvd : qpoly α D ∣ qpoly β D := ⟨C c * g1 ^ 2, by rw [hv']; ring⟩
  have heq : qpoly α D = qpoly β D :=
    (eq_of_monic_of_dvd_of_natDegree_le hu hv hvd (by rw [qpoly_natDegree, qpoly_natDegree])).symm
  have e0 := congrArg (Polynomial.eval 0) heq
  have e1 := congrArg (Polynomial.eval 1) heq
  simp only [qpoly_eval] at e0 e1
  apply hne
  have : (2 : ZMod p) * (α - β) = 0 := by linear_combination e1 - e0
  rcases mul_eq_zero.1 this with h2 | h2
  · exact absurd h2 (two_ne_zero_zmod hp)
  · exact sub_eq_zero.1 h2

lemma chi_cases {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    quadraticChar (ZMod p) x = 0 ∨ quadraticChar (ZMod p) x = 1 ∨ quadraticChar (ZMod p) x = -1 :=
  quadraticChar_isQuadratic (ZMod p) x

/-- Weil sum for the product of two distinct shifted quadratics. -/
lemma weil_pair {p : ℕ} [Fact p.Prime] (hW : WeilBound) (hp : p ≠ 2) {D : ZMod p} (hD : D ≠ 0)
    {α β : ZMod p} (hne : α ≠ β) :
    |∑ a : ZMod p, (quadraticChar (ZMod p) (((a + α) ^ 2 - D) * ((a + β) ^ 2 - D)) : ℝ)| ≤
      3 * Real.sqrt p := by
  classical
  have hmon : (qpoly α D * qpoly β D).Monic := (qpoly_monic α D).mul (qpoly_monic β D)
  have hdeg : (qpoly α D * qpoly β D).natDegree = 4 := by
    rw [natDegree_mul (qpoly_monic α D).ne_zero (qpoly_monic β D).ne_zero, qpoly_natDegree,
      qpoly_natDegree]
  have hm := hW p hp (qpoly α D * qpoly β D)
    ((((qpoly α D * qpoly β D).map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).roots.toFinset.card))
    hmon (qpoly_not_sq hp hD hne) rfl
  have hle : ((((qpoly α D * qpoly β D).map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).roots.toFinset.card : ℕ) : ℝ) ≤ 4 := by
    have h1 := Multiset.toFinset_card_le
      ((qpoly α D * qpoly β D).map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).roots
    have h2 := card_roots' ((qpoly α D * qpoly β D).map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))
    rw [natDegree_map, hdeg] at h2
    exact_mod_cast h1.trans h2
  have hs : (0 : ℝ) ≤ Real.sqrt p := Real.sqrt_nonneg _
  simp only [eval_mul, qpoly_eval] at hm
  refine hm.trans ?_
  nlinarith

/-- C2: the number of offsets `a` with `χ(f(x+a)) = χ(f(y+a))`, `x ≠ y`, is at most `p/2 + 3√p/2 + 1`,
where `α = x + s`, `β = y + s`. -/
lemma agree_card_le {p : ℕ} [Fact p.Prime] (hW : WeilBound) (hp : p ≠ 2) {D : ZMod p} (hD : D ≠ 0)
    {α β : ZMod p} (hne : α ≠ β) :
    (((univ : Finset (ZMod p)).filter fun a => quadraticChar (ZMod p) ((a + α) ^ 2 - D) =
        quadraticChar (ZMod p) ((a + β) ^ 2 - D)).card : ℝ) ≤ p / 2 + 3 * Real.sqrt p / 2 + 1 := by
  classical
  set u : ZMod p → ZMod p := fun a => (a + α) ^ 2 - D with hu
  set v : ZMod p → ZMod p := fun a => (a + β) ^ 2 - D with hv
  set χ := quadraticChar (ZMod p)
  have hsum := weil_pair hW hp hD hne
  set T := (univ : Finset (ZMod p)).filter fun a => χ (u a * v a) = 1 with hT
  set Z := (univ : Finset (ZMod p)).filter fun a => u a = 0 ∧ v a = 0 with hZ
  have hZ1 : Z.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [hZ, mem_filter, mem_univ, true_and, hu, hv] at ha hb
    have h1 : (2 : ZMod p) * (α - β) * (a - b) = 0 := by
      linear_combination (ha.1 - ha.2) - (hb.1 - hb.2)
    rcases mul_eq_zero.1 h1 with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h (two_ne_zero_zmod hp)
      · exact absurd (sub_eq_zero.1 h) hne
    · exact sub_eq_zero.1 h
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

/-- Agreement fraction: for `p ≥ 17` the bound of `agree_card_le` is at most `(99/100) p`; more precisely
the fraction is `β ≤ 1/2 + 2/√p`, and `1/2 + 2/√p ≤ 99/100` once `p ≥ 17`. -/
lemma beta_le (p : ℝ) (hp : 17 ≤ p) : p / 2 + 3 * Real.sqrt p / 2 + 1 ≤ 99 / 100 * p := by
  have hs : Real.sqrt p ^ 2 = p := Real.sq_sqrt (by linarith)
  have h41 : (4.1 : ℝ) ≤ Real.sqrt p := by
    apply Real.le_sqrt_of_sq_le; norm_num; linarith
  nlinarith

/-- The agreement fraction `β = (p/2 + 3√p/2 + 1)/p` is at most `1/2 + 2/√p` for `p ≥ 4`. -/
lemma beta_le_half_add (p : ℝ) (hp : 4 ≤ p) :
    (p / 2 + 3 * Real.sqrt p / 2 + 1) / p ≤ 1 / 2 + 2 / Real.sqrt p := by
  have hs : Real.sqrt p ^ 2 = p := Real.sq_sqrt (by linarith)
  have h2 : (2 : ℝ) ≤ Real.sqrt p := by
    apply Real.le_sqrt_of_sq_le; linarith
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < Real.sqrt p := by linarith
  rw [div_le_iff₀ hp0]
  have : (1 / 2 + 2 / Real.sqrt p) * p = p / 2 + 2 * Real.sqrt p := by
    field_simp; nlinarith
  rw [this]
  nlinarith

lemma pow_small (p : ℝ) (hp : 1 ≤ p) (m : ℕ) (hm : 200 * (Real.log p + 1) ≤ m) :
    2 * (p ^ 2 * (99 / 100 : ℝ) ^ m) ≤ 1 := by
  have hp0 : 0 < p := by linarith
  have h1 : (99 / 100 : ℝ) ≤ Real.exp (-(1 / 100)) := by
    have := Real.add_one_le_exp (-(1 / 100 : ℝ)); linarith
  have h2 : (99 / 100 : ℝ) ^ m ≤ Real.exp (-(m / 100 : ℝ)) := by
    calc (99 / 100 : ℝ) ^ m ≤ (Real.exp (-(1 / 100))) ^ m :=
          pow_le_pow_left₀ (by norm_num) h1 m
      _ = Real.exp (-(m / 100 : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have h3 : Real.exp (-(m / 100 : ℝ)) ≤ Real.exp (-(2 * Real.log p + 2)) := by
    apply Real.exp_le_exp.2; linarith
  have h4 : p ^ 2 = Real.exp (2 * Real.log p) := by
    rw [show 2 * Real.log p = Real.log p + Real.log p by ring, Real.exp_add, Real.exp_log hp0]; ring
  have h5 : p ^ 2 * Real.exp (-(2 * Real.log p + 2)) = Real.exp (-2) := by
    rw [h4, ← Real.exp_add]; congr 1; ring
  have h6 : (1 : ℝ) / 2 ≥ Real.exp (-2) := by
    have h : (3 : ℝ) ≤ Real.exp 2 := by have := Real.add_one_le_exp (2 : ℝ); linarith
    rw [Real.exp_neg, ge_iff_le]
    have h0 : (0 : ℝ) < Real.exp 2 := Real.exp_pos 2
    rw [inv_le_comm₀ h0 (by norm_num)]
    linarith
  have : p ^ 2 * (99 / 100 : ℝ) ^ m ≤ p ^ 2 * Real.exp (-(2 * Real.log p + 2)) :=
    mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
  rw [h5] at this
  linarith

/-- C2, per pair: for `x ≠ y` at most `⌊p/2 + 3√p/2 + 1⌋` offsets give equal character values. -/
lemma pair_agree_nat {p : ℕ} [Fact p.Prime] (hW : WeilBound) (hp : p ≠ 2) (s : ZMod p) {D : ZMod p}
    (hD : D ≠ 0) (x y : ZMod p) (hxy : x ≠ y) :
    ((univ : Finset (ZMod p)).filter fun a =>
      quadraticChar (ZMod p) (LegendreRecon.quad s D (x + a)) =
        quadraticChar (ZMod p) (LegendreRecon.quad s D (y + a))).card ≤
      ⌊(p : ℝ) / 2 + 3 * Real.sqrt p / 2 + 1⌋₊ := by
  apply Nat.le_floor
  have hne : x + s ≠ y + s := fun h => hxy (add_right_cancel h)
  have := agree_card_le hW hp hD hne
  refine le_trans (le_of_eq ?_) this
  congr 2
  ext a
  rw [mem_filter, mem_filter]
  simp only [mem_univ, true_and, LegendreRecon.quad]
  rw [show x + a + s = a + (x + s) by ring, show y + a + s = a + (y + s) by ring]

/-- Injectivity for `m = O(log p)` offsets (`C2`): if `m ≥ 200 (log p + 1)` then at least half of the
offset tuples make `x ↦ (χ f(x + a_i))_i` injective. -/
theorem injective_offsets {p : ℕ} [Fact p.Prime] (hW : WeilBound) (hp17 : 17 ≤ p) (s : ZMod p)
    {D : ZMod p} (hD : D ≠ 0) (m : ℕ) (hm : 200 * (Real.log p + 1) ≤ m) :
    2 * ((univ : Finset (Fin m → ZMod p)).filter fun A =>
        ¬ Function.Injective (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A)).card ≤ p ^ m := by
  have hp2 : p ≠ 2 := by omega
  have hpR : (17 : ℝ) ≤ p := by exact_mod_cast hp17
  have hcard := LegendreRecon.card_not_injective_le (F := ZMod p)
    (fun y => quadraticChar (ZMod p) (LegendreRecon.quad s D y)) m
    ⌊(p : ℝ) / 2 + 3 * Real.sqrt p / 2 + 1⌋₊ (fun x y hxy => pair_agree_nat hW hp2 s hD x y hxy)
  have hc : (⌊(p : ℝ) / 2 + 3 * Real.sqrt p / 2 + 1⌋₊ : ℝ) ≤ 99 / 100 * p :=
    (Nat.floor_le (by positivity)).trans (beta_le p hpR)
  have hsmall := pow_small p (by linarith) m hm
  have hcardR : (Fintype.card (ZMod p) : ℝ) = p := by simp
  have key : (2 * (filter (fun A : Fin m → ZMod p => ¬ Function.Injective (LegendreRecon.f0
      (fun y => quadraticChar (ZMod p) y) s D A)) univ).card : ℝ) ≤ (p : ℝ) ^ m := by
    have h1 : ((filter (fun A : Fin m → ZMod p => ¬ Function.Injective (LegendreRecon.f0
      (fun y => quadraticChar (ZMod p) y) s D A)) univ).card : ℝ) ≤
        (p : ℝ) ^ 2 * (⌊(p : ℝ) / 2 + 3 * Real.sqrt p / 2 + 1⌋₊ : ℝ) ^ m := by
      have := (Nat.cast_le (α := ℝ)).2 hcard
      push_cast at this
      rw [hcardR] at this
      exact this
    have h2 : (⌊(p : ℝ) / 2 + 3 * Real.sqrt p / 2 + 1⌋₊ : ℝ) ^ m ≤ (99 / 100 * p) ^ m :=
      pow_le_pow_left₀ (by positivity) hc m
    calc _ ≤ 2 * ((p : ℝ) ^ 2 * (99 / 100 * p) ^ m) := by
          have := mul_le_mul_of_nonneg_left h2 (sq_nonneg (p : ℝ))
          linarith
      _ = (2 * ((p : ℝ) ^ 2 * (99 / 100 : ℝ) ^ m)) * (p : ℝ) ^ m := by rw [mul_pow]; ring
      _ ≤ 1 * (p : ℝ) ^ m := mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = _ := one_mul _
  exact_mod_cast key

/-- The additive character `x ↦ exp(2πi x/p)` of `ZMod p`. -/
noncomputable abbrev psi {p : ℕ} [NeZero p] : AddChar (ZMod p) ℂ := ZMod.stdAddChar

lemma psi_norm {p : ℕ} [NeZero p] (x : ZMod p) : ‖(psi x : ℂ)‖ = 1 := by
  simp [psi, ZMod.stdAddChar_apply]

/-- Value register map of step C3: `(b, x) ↦ f_b(x)` where `f₀ = φ` and `f₁(x) = φ(x - t)`. -/
def valueMap {p : ℕ} {V : Type*} (φ : ZMod p → V) (t : ZMod p) : Bool × ZMod p → V
  | (false, x) => φ x
  | (true, x) => φ (x - t)

/-- Fibre of the value map over a value `w`. -/
def fibre {p : ℕ} [NeZero p] {V : Type*} [DecidableEq V] (φ : ZMod p → V) (t : ZMod p) (w : V) :
    Finset (Bool × ZMod p) :=
  univ.filter fun u => valueMap φ t u = w

/-- Measuring the value register: the post-measurement state is the uniform superposition over the fibre. -/
noncomputable def fibreState {p : ℕ} [NeZero p] {V : Type*} [DecidableEq V] (φ : ZMod p → V) (t : ZMod p) (w : V) :
    Bool × ZMod p → ℂ :=
  fun u => if valueMap φ t u = w then 1 / Real.sqrt (fibre φ t w).card else 0

/-- Exact fibres (C3): if `φ` is injective, the fibre over `φ z` is `{(0, z), (1, z + t)}`. -/
lemma fibre_eq {p : ℕ} [NeZero p] {V : Type*} [DecidableEq V] (φ : ZMod p → V)
    (hφ : Function.Injective φ) (t z : ZMod p) :
    fibre φ t (φ z) = {(false, z), (true, z + t)} := by
  ext ⟨b, x⟩
  rw [fibre, Finset.mem_filter]
  cases b <;> simp [valueMap, hφ.eq_iff, sub_eq_iff_eq_add]

lemma fibre_card {p : ℕ} [NeZero p] {V : Type*} [DecidableEq V] (φ : ZMod p → V)
    (hφ : Function.Injective φ) (t z : ZMod p) : (fibre φ t (φ z)).card = 2 := by
  rw [fibre_eq φ hφ]
  rw [Finset.card_pair]
  simp

/-- Fourier transform of the second register: `|b, x⟩ ↦ p^{-1/2} ∑_k ψ(k x) |b, k⟩`; the amplitude of
`|b, k⟩` in the image of the vector `v` is `p^{-1/2} ∑_x ψ(k x) v(b, x)`. -/
noncomputable def dft2 {p : ℕ} [NeZero p] (v : Bool × ZMod p → ℂ) : Bool × ZMod p → ℂ :=
  fun u => ((1 / Real.sqrt p : ℝ) : ℂ) * ∑ x : ZMod p, psi (u.2 * x) * v (u.1, x)

/-- The dihedral coset state with label `k` and hidden shift `t`: `(|0⟩ + ψ(k t)|1⟩)/√2`. -/
noncomputable def coset {p : ℕ} [NeZero p] (t k : ZMod p) : Bool → ℂ
  | false => ((1 / Real.sqrt 2 : ℝ) : ℂ)
  | true => psi (k * t) * ((1 / Real.sqrt 2 : ℝ) : ℂ)

lemma fibreState_apply {p : ℕ} [NeZero p] {V : Type*} [DecidableEq V] (φ : ZMod p → V)
    (hφ : Function.Injective φ) (t z : ZMod p) (u : Bool × ZMod p) :
    fibreState φ t (φ z) u =
      if u = (false, z) ∨ u = (true, z + t) then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0 := by
  have hmem : valueMap φ t u = φ z ↔ u = (false, z) ∨ u = (true, z + t) := by
    have := fibre_eq φ hφ t z
    have h2 : u ∈ fibre φ t (φ z) ↔ valueMap φ t u = φ z := by rw [fibre, mem_filter]; simp
    rw [← h2, this]; simp
  unfold fibreState
  rw [fibre_card φ hφ t z]
  by_cases h : u = (false, z) ∨ u = (true, z + t)
  · rw [if_pos (hmem.2 h), if_pos h]; push_cast; simp
  · rw [if_neg (fun h' => h (hmem.1 h')), if_neg h]

/-- The amplitude of `|b, k⟩` after the Fourier transform of the second register. -/
lemma dft2_fibre {p : ℕ} [NeZero p] {V : Type*} [DecidableEq V] (φ : ZMod p → V)
    (hφ : Function.Injective φ) (t z : ZMod p) (b : Bool) (k : ZMod p) :
    dft2 (fibreState φ t (φ z)) (b, k) =
      ((1 / Real.sqrt p : ℝ) : ℂ) * (psi (k * z) * coset t k b) := by
  unfold dft2
  simp only [fibreState_apply φ hφ]
  cases b
  · rw [Finset.sum_eq_single z]
    · simp [coset]
    · intro x _ hx; simp [hx]
    · simp
  · rw [Finset.sum_eq_single (z + t)]
    · simp only [coset, mul_add, AddChar.map_add_eq_mul, true_or, or_true, if_true]
      push_cast; ring
    · intro x _ hx; simp [hx]
    · simp

/-- Exactly uniform labels: for every `z` and every label `k`, the probability of measuring `k` in the
second register is `1/p`, independent of `k`, `z`, `t`. -/
lemma label_prob {p : ℕ} [NeZero p] {V : Type*} [DecidableEq V] (φ : ZMod p → V)
    (hφ : Function.Injective φ) (t z k : ZMod p) :
    ∑ b : Bool, ‖dft2 (fibreState φ t (φ z)) (b, k)‖ ^ 2 = 1 / p := by
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  simp only [dft2_fibre φ hφ, Fintype.sum_bool, norm_mul, mul_pow]
  simp [coset, psi_norm, norm_mul, mul_pow]
  ring

/-- Probability of the value `w` when the value register is measured: fibre size over `2p`. -/
noncomputable def valueProb {p : ℕ} [NeZero p] {V : Type*} [DecidableEq V] (φ : ZMod p → V) (t : ZMod p)
    (w : V) : ℝ := (fibre φ t w).card / (2 * p)

/-- Probability of the label `k` after the Fourier transform, given the value `φ z`. -/
noncomputable def labelProb {p : ℕ} [NeZero p] {V : Type*} [DecidableEq V] (φ : ZMod p → V) (t z k : ZMod p) :
    ℝ := ∑ b : Bool, ‖dft2 (fibreState φ t (φ z)) (b, k)‖ ^ 2

/-- Exactly uniform values: with `φ` injective every value `φ z` has probability `1/p`. -/
lemma valueProb_eq {p : ℕ} [NeZero p] {V : Type*} [DecidableEq V] (φ : ZMod p → V)
    (hφ : Function.Injective φ) (t z : ZMod p) : valueProb φ t (φ z) = 1 / p := by
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  unfold valueProb
  rw [fibre_card φ hφ]
  field_simp
  norm_num

/-- Exactly uniform labels: `labelProb = 1/p` for every `z`, `k`. -/
lemma labelProb_eq {p : ℕ} [NeZero p] {V : Type*} [DecidableEq V] (φ : ZMod p → V)
    (hφ : Function.Injective φ) (t z k : ZMod p) : labelProb φ t z k = 1 / p :=
  label_prob φ hφ t z k

/-- The marginal law of the label is uniform: `∑_z P(z) P(k | z) = 1/p`. -/
lemma label_marginal {p : ℕ} [NeZero p] {V : Type*} [DecidableEq V] (φ : ZMod p → V)
    (hφ : Function.Injective φ) (t k : ZMod p) :
    ∑ z : ZMod p, valueProb φ t (φ z) * labelProb φ t z k = 1 / p := by
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  simp only [valueProb_eq φ hφ, labelProb_eq φ hφ, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul]
  field_simp

/-- The normalised qubit left after measuring the label `k`. -/
noncomputable def qubitState {p : ℕ} [NeZero p] {V : Type*} [DecidableEq V] (φ : ZMod p → V) (t z k : ZMod p)
    (b : Bool) : ℂ :=
  dft2 (fibreState φ t (φ z)) (b, k) / ((Real.sqrt (labelProb φ t z k) : ℝ) : ℂ)

/-- C3: the qubit left is, up to the global phase `ψ(k z)`, the dihedral coset state with label `k`. -/
lemma qubitState_eq {p : ℕ} [NeZero p] {V : Type*} [DecidableEq V] (φ : ZMod p → V)
    (hφ : Function.Injective φ) (t z k : ZMod p) (b : Bool) :
    qubitState φ t z k b = psi (k * z) * coset t k b := by
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  unfold qubitState
  rw [dft2_fibre φ hφ, labelProb_eq φ hφ]
  have hs : Real.sqrt (1 / (p : ℝ)) = 1 / Real.sqrt p := by
    rw [Real.sqrt_div' _ hp.le]; simp
  rw [hs]
  have hs0 : (Real.sqrt p : ℝ) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have hs0' : ((Real.sqrt p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs0
  push_cast
  field_simp

lemma coset_norm {p : ℕ} [NeZero p] (t k : ZMod p) : ∑ b : Bool, ‖coset t k b‖ ^ 2 = 1 := by
  simp [coset, Fintype.sum_bool, psi_norm, norm_mul]
  norm_num

/-- The `N`-fold coset state `⊗_i coset(t, k_i)` on `N` qubits. -/
noncomputable def tensorVec {p : ℕ} [NeZero p] {N : ℕ} (t : ZMod p) (k : Fin N → ZMod p) :
    (Fin N → Bool) → ℂ := fun β => ∏ i, coset t (k i) (β i)

/-- A measurement of `N` qubits that may depend on the labels `k`: a POVM `{M k t'}_{t'}` indexed by
the guess `t'`. -/
structure Decoder (p N : ℕ) [NeZero p] where
  M : (Fin N → ZMod p) → ZMod p → Matrix (Fin N → Bool) (Fin N → Bool) ℂ
  psd : ∀ k t', (M k t').PosSemidef
  sum_one : ∀ k, ∑ t', M k t' = 1

/-- Probability that the decoder outputs the hidden shift `t` from `N` dihedral coset states with
independent uniform labels. -/
noncomputable def dihedralSuccess {p N : ℕ} [NeZero p] (D : Decoder p N) (t : ZMod p) : ℝ :=
  (1 / (p : ℝ) ^ N) * ∑ k : Fin N → ZMod p,
    (star (tensorVec t k) ⬝ᵥ (D.M k t *ᵥ tensorVec t k)).re

/-- Kuperberg's property at `p` with constant `C`: there are `N ≤ 2^{C √(log₂ p)}` coset states with
independent uniform labels and a measurement (a POVM depending on the labels, with running time
`T ≤ 2^{C √(log₂ p)}`) which outputs the hidden shift with probability at least `1/2`, for every `t`. -/
def KuperbergAt (C : ℝ) (p : ℕ) [NeZero p] : Prop :=
  ∃ (N T : ℕ) (D : Decoder p N), (N : ℝ) ≤ (2 : ℝ) ^ (C * Real.sqrt (Real.logb 2 p)) ∧
    (T : ℝ) ≤ (2 : ℝ) ^ (C * Real.sqrt (Real.logb 2 p)) ∧ ∀ t : ZMod p, 1 / 2 ≤ dihedralSuccess D t

/-- Kuperberg's algorithm for the dihedral hidden subgroup problem (Kuperberg, SIAM J. Comput. 35 (2005),
Thm. 1.1; with `O(log p)` quantum space: Regev, arXiv:quant-ph/0406151): there is `C > 0` such that
for every prime `p ≥ 3` the property `KuperbergAt C p` holds. -/
def KuperbergDHSP : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → KuperbergAt C p

lemma star_smul_quadratic {n : Type*} [Fintype n] (c : ℂ) (hc : ‖c‖ = 1)
    (M : Matrix n n ℂ) (v : n → ℂ) :
    star (c • v) ⬝ᵥ (M *ᵥ (c • v)) = star v ⬝ᵥ (M *ᵥ v) := by
  rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have : star c * c = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hc]; simp
  rw [← mul_assoc, this, one_mul]

/-- The `N` independent runs of the procedure of C3 (value measurement, Fourier transform of the second
register, measurement of the label), followed by the decoder: the probability of the outcome `(z, k)` is
`∏ᵢ P(value φ(zᵢ)) P(label kᵢ | zᵢ)` and the post-measurement state is the tensor product of the
normalised qubits. -/
noncomputable def processSuccess {p N : ℕ} [NeZero p] {V : Type*} [DecidableEq V] (φ : ZMod p → V)
    (D : Decoder p N) (t : ZMod p) : ℝ :=
  ∑ z : Fin N → ZMod p, ∑ k : Fin N → ZMod p,
    (∏ i, (valueProb φ t (φ (z i)) * labelProb φ t (z i) (k i))) *
      (star (fun β : Fin N → Bool => ∏ i, qubitState φ t (z i) (k i) (β i)) ⬝ᵥ
        (D.M k t *ᵥ fun β : Fin N → Bool => ∏ i, qubitState φ t (z i) (k i) (β i))).re

/-- The tensor product of the qubits left by the `N` runs is the tensor coset state up to a global phase. -/
lemma tensor_qubit_eq {p N : ℕ} [NeZero p] {V : Type*} [DecidableEq V] (φ : ZMod p → V)
    (hφ : Function.Injective φ) (t : ZMod p) (z k : Fin N → ZMod p) :
    (fun β : Fin N → Bool => ∏ i, qubitState φ t (z i) (k i) (β i)) =
      (∏ i, psi (k i * z i)) • tensorVec t k := by
  funext β
  simp only [qubitState_eq φ hφ, Finset.prod_mul_distrib, tensorVec, Pi.smul_apply, smul_eq_mul]

/-- C3 assembly: the success probability of any decoder applied to the states produced by the process is
exactly the success probability on dihedral coset states with independent, exactly uniform labels. -/
theorem process_success_eq {p N : ℕ} [NeZero p] {V : Type*} [DecidableEq V] (φ : ZMod p → V)
    (hφ : Function.Injective φ) (D : Decoder p N) (t : ZMod p) :
    processSuccess φ D t = dihedralSuccess D t := by
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  unfold processSuccess dihedralSuccess
  have hnorm : ∀ z k : Fin N → ZMod p, ‖∏ i, psi (k i * z i)‖ = 1 := by
    intro z k; rw [norm_prod]; simp [psi_norm]
  have hterm : ∀ z k : Fin N → ZMod p,
      (∏ i, (valueProb φ t (φ (z i)) * labelProb φ t (z i) (k i))) *
      (star (fun β : Fin N → Bool => ∏ i, qubitState φ t (z i) (k i) (β i)) ⬝ᵥ
        (D.M k t *ᵥ fun β : Fin N → Bool => ∏ i, qubitState φ t (z i) (k i) (β i))).re =
      (1 / (p : ℝ) ^ N) * (1 / (p : ℝ) ^ N) *
        (star (tensorVec t k) ⬝ᵥ (D.M k t *ᵥ tensorVec t k)).re := by
    intro z k
    rw [tensor_qubit_eq φ hφ t z k, star_smul_quadratic _ (hnorm z k)]
    simp only [valueProb_eq φ hφ, labelProb_eq φ hφ, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    congr 1
    rw [mul_pow, one_div_pow]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  push_cast
  field_simp

lemma tensorVec_norm {p N : ℕ} [NeZero p] (t : ZMod p) (k : Fin N → ZMod p) :
    star (tensorVec t k) ⬝ᵥ tensorVec t k = 1 := by
  have h1 : ∀ β, star (tensorVec t k β) * tensorVec t k β = ((∏ i, ‖coset t (k i) (β i)‖ ^ 2 : ℝ) : ℂ) := by
    intro β
    simp only [tensorVec, star_prod, ← Finset.prod_mul_distrib]
    push_cast
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
  simp only [dotProduct, Pi.star_apply, h1]
  rw [← Complex.ofReal_sum]
  have : ∑ β : Fin N → Bool, ∏ i, ‖coset t (k i) (β i)‖ ^ 2 = 1 := by
    rw [← Fintype.prod_sum (fun i b => ‖coset t (k i) b‖ ^ 2)]
    refine Finset.prod_eq_one fun i _ => ?_
    simpa [Fintype.sum_bool, add_comm] using coset_norm t (k i)
  rw [this]; simp

lemma quad_re_le_one {p N : ℕ} [NeZero p] (D : Decoder p N) (t : ZMod p) (k : Fin N → ZMod p) :
    (star (tensorVec t k) ⬝ᵥ (D.M k t *ᵥ tensorVec t k)).re ≤ 1 := by
  classical
  set v := tensorVec t k
  have hsum : ∑ t' : ZMod p, (star v ⬝ᵥ (D.M k t' *ᵥ v)).re = 1 := by
    have h := tensorVec_norm t k
    have h2 : star v ⬝ᵥ ((∑ t', D.M k t') *ᵥ v) = 1 := by rw [D.sum_one k, Matrix.one_mulVec]; exact h
    rw [Matrix.sum_mulVec, dotProduct_sum] at h2
    have := congrArg Complex.re h2
    rw [Complex.re_sum] at this
    simpa using this
  have hnn : ∀ t' ∈ (univ : Finset (ZMod p)), 0 ≤ (star v ⬝ᵥ (D.M k t' *ᵥ v)).re := fun t' _ =>
    (Complex.nonneg_iff.1 ((D.psd k t').dotProduct_mulVec_nonneg v)).1
  rw [← hsum]
  exact Finset.single_le_sum hnn (mem_univ t)

lemma dihedralSuccess_le_one {p N : ℕ} [NeZero p] (D : Decoder p N) (t : ZMod p) :
    dihedralSuccess D t ≤ 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  unfold dihedralSuccess
  have h : ∑ k : Fin N → ZMod p, (star (tensorVec t k) ⬝ᵥ (D.M k t *ᵥ tensorVec t k)).re ≤
      ∑ _k : Fin N → ZMod p, (1 : ℝ) := Finset.sum_le_sum fun k _ => quad_re_le_one D t k
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h
  simp only [nsmul_eq_mul, mul_one] at h
  push_cast at h
  calc _ ≤ (1 / (p : ℝ) ^ N) * (p : ℝ) ^ N := mul_le_mul_of_nonneg_left h (by positivity)
    _ = 1 := by field_simp

lemma dihedralSuccess_nonneg {p N : ℕ} [NeZero p] (D : Decoder p N) (t : ZMod p) :
    0 ≤ dihedralSuccess D t := by
  unfold dihedralSuccess
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => ?_)
  exact (Complex.nonneg_iff.1 ((D.psd k t).dotProduct_mulVec_nonneg (tensorVec t k))).1

/-- Expected number of rounds of the restart loop when each round succeeds with probability `ρ`:
the loop runs for more than `R` rounds with probability `(1 - ρ)^R`, so the expectation is the sum of the
tail probabilities `∑_{R ≥ 0} (1 - ρ)^R`. -/
noncomputable def expectedRounds (ρ : ℝ) : ℝ := ∑' R : ℕ, (1 - ρ) ^ R

lemma expectedRounds_eq {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) : expectedRounds ρ = 1 / ρ := by
  unfold expectedRounds
  rw [tsum_geometric_of_lt_one (by linarith) (by linarith)]
  simp

/-- After `R` rounds all have failed with probability `(1-ρ)^R ≤ exp(-ρ R)`. -/
lemma fail_prob_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (R : ℕ) :
    (1 - ρ) ^ R ≤ Real.exp (-(ρ * R)) := by
  have : 1 - ρ ≤ Real.exp (-ρ) := by have := Real.add_one_le_exp (-ρ); linarith
  calc (1 - ρ) ^ R ≤ (Real.exp (-ρ)) ^ R := pow_le_pow_left₀ (by linarith) this R
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- C1 in the model: the value map of the process is built from the two oracle functions
`f₀` and `f₁`, `f₁(x) = f₀(x - 2s)`. -/
lemma valueMap_eq_f {p : ℕ} [NeZero p] {β ι : Type*} (g : ZMod p → β) (s D : ZMod p) (a : ι → ZMod p)
    (b : Bool) (x : ZMod p) :
    valueMap (LegendreRecon.f0 g s D a) (2 * s) (b, x) =
      if b then LegendreRecon.f1 g s D a x else LegendreRecon.f0 g s D a x := by
  cases b
  · rfl
  · simp [valueMap, LegendreRecon.f1_eq_shift]

/-- One round of the algorithm of Theorem 2: random offsets `A`, then (if `f₀` is injective) the
`N` coset-state runs and the decoder, then the Theorem 1 step with success probability `θ`. -/
noncomputable def roundSuccess {p N : ℕ} [Fact p.Prime] (s D : ZMod p) (m : ℕ) (Dec : Decoder p N)
    (θ : ℝ) : ℝ :=
  (1 / (p : ℝ) ^ m) * ∑ A ∈ (univ : Finset (Fin m → ZMod p)).filter fun A =>
      Function.Injective (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A),
    processSuccess (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A) Dec (2 * s) * θ

lemma roundSuccess_ge {p N : ℕ} [Fact p.Prime] (s D : ZMod p) (m : ℕ) (Dec : Decoder p N) (θ : ℝ)
    (hθ : 0 ≤ θ)
    (hbad : 2 * ((univ : Finset (Fin m → ZMod p)).filter fun A =>
        ¬ Function.Injective (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A)).card ≤ p ^ m)
    (hgood : ∀ A : Fin m → ZMod p,
        Function.Injective (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A) →
        1 / 2 ≤ processSuccess (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A) Dec (2 * s)) :
    θ / 4 ≤ roundSuccess s D m Dec θ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  unfold roundSuccess
  have hcard := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m → ZMod p)))
    (fun A => Function.Injective (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A))
  rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard
  have hge : ∑ A ∈ (univ : Finset (Fin m → ZMod p)).filter (fun A =>
        Function.Injective (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A)), θ / 2 ≤
      ∑ A ∈ (univ : Finset (Fin m → ZMod p)).filter (fun A =>
        Function.Injective (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A)),
      processSuccess (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A) Dec (2 * s) * θ := by
    refine Finset.sum_le_sum fun A hA => ?_
    have := hgood A (Finset.mem_filter.1 hA).2
    nlinarith
  rw [Finset.sum_const, nsmul_eq_mul] at hge
  have hc : (p : ℝ) ^ m ≤ 2 * (((univ : Finset (Fin m → ZMod p)).filter (fun A =>
        Function.Injective (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A))).card : ℝ) := by
    have h1 : (p ^ m : ℕ) ≤ 2 * ((univ : Finset (Fin m → ZMod p)).filter (fun A =>
        Function.Injective (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A))).card := by
      omega
    exact_mod_cast h1
  have hpm : (0 : ℝ) < (p : ℝ) ^ m := by positivity
  calc θ / 4 = (1 / (p : ℝ) ^ m) * ((p : ℝ) ^ m * (θ / 4)) := by field_simp
    _ ≤ (1 / (p : ℝ) ^ m) * ((((univ : Finset (Fin m → ZMod p)).filter (fun A =>
        Function.Injective (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A))).card : ℝ) *
          (θ / 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hge (by positivity)

lemma roundSuccess_le_one {p N : ℕ} [Fact p.Prime] (s D : ZMod p) (m : ℕ) (Dec : Decoder p N) (θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : roundSuccess s D m Dec θ ≤ 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  unfold roundSuccess
  have hle : ∀ A ∈ (univ : Finset (Fin m → ZMod p)).filter (fun A =>
        Function.Injective (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A)),
      processSuccess (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A) Dec (2 * s) * θ ≤ 1 := by
    intro A hA
    rw [process_success_eq _ (Finset.mem_filter.1 hA).2]
    have := dihedralSuccess_le_one Dec (2 * s)
    have h0 := dihedralSuccess_nonneg Dec (2 * s)
    nlinarith
  have h := Finset.sum_le_sum hle
  have h2 : ∑ A ∈ (univ : Finset (Fin m → ZMod p)).filter (fun A =>
        Function.Injective (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A)), (1 : ℝ) ≤
      (p : ℝ) ^ m := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have := Finset.card_filter_le (univ : Finset (Fin m → ZMod p))
      (fun A => Function.Injective (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A))
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
    exact_mod_cast this
  calc _ ≤ (1 / (p : ℝ) ^ m) * (p : ℝ) ^ m :=
        mul_le_mul_of_nonneg_left (h.trans h2) (by positivity)
    _ = 1 := by field_simp

/-- `L ≤ 2^(4 √L)` for `L ≥ 0`. -/
lemma le_two_rpow_four_sqrt (L : ℝ) (hL : 0 ≤ L) : L ≤ (2 : ℝ) ^ (4 * Real.sqrt L) := by
  have hy := Real.sqrt_nonneg L
  have hsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL
  have hlog := Real.log_two_gt_d9
  rw [Real.rpow_def_of_pos (by norm_num)]
  have hz : 0 ≤ Real.log 2 * (4 * Real.sqrt L) := by positivity
  have h1 := Real.quadratic_le_exp_of_nonneg hz
  have h2 : 2.7 * Real.sqrt L ≤ Real.log 2 * (4 * Real.sqrt L) := by nlinarith
  nlinarith [sq_nonneg (Real.log 2 * (4 * Real.sqrt L) - 2.7 * Real.sqrt L)]

/-- `4 ≤ log₂ p` for `p ≥ 16`, and `log p ≤ log₂ p`. -/
lemma logb_facts (p : ℕ) (hp : 16 ≤ p) :
    4 ≤ Real.logb 2 p ∧ Real.log p ≤ Real.logb 2 p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have h16 : (16 : ℝ) ≤ p := by exact_mod_cast hp
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  refine ⟨?_, ?_⟩
  · rw [Real.le_logb_iff_rpow_le (by norm_num) hp0]; norm_num; exact hp
  · rw [Real.logb]
    have hlp : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    rw [le_div_iff₀ hl2]; nlinarith

/-- Cost arithmetic: for `L = log₂ p ≥ 4` and `m ≤ 200 (log p + 1) + 1`,
`16 (2m + 2) ≤ 2^(11 √L)`. -/
lemma cost_poly_le (p : ℕ) (hp : 16 ≤ p) (m : ℕ) (hm : (m : ℝ) ≤ 200 * (Real.log p + 1) + 1) :
    16 * (2 * (m : ℝ) + 2) ≤ (2 : ℝ) ^ (11 * Real.sqrt (Real.logb 2 p)) := by
  obtain ⟨hL4, hlogL⟩ := logb_facts p hp
  set L := Real.logb 2 p
  have hsL : 2 ≤ Real.sqrt L := by
    apply Real.le_sqrt_of_sq_le; linarith
  have h1 : 16 * (2 * (m : ℝ) + 2) ≤ 2 ^ (13 : ℕ) * L := by nlinarith
  have h2 : L ≤ (2 : ℝ) ^ (4 * Real.sqrt L) := le_two_rpow_four_sqrt L (by linarith)
  have h3 : ((2 : ℝ) ^ (13 : ℕ)) = (2 : ℝ) ^ ((13 : ℝ)) := by norm_num
  calc 16 * (2 * (m : ℝ) + 2) ≤ 2 ^ (13 : ℕ) * L := h1
    _ ≤ (2 : ℝ) ^ (13 : ℝ) * (2 : ℝ) ^ (4 * Real.sqrt L) := by
        rw [← h3]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (2 : ℝ) ^ (13 + 4 * Real.sqrt L) := by rw [Real.rpow_add (by norm_num)]
    _ ≤ (2 : ℝ) ^ (11 * Real.sqrt L) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- **Theorem 2 (cost, assembly).** Assume the Weil bound and Kuperberg's algorithm. Then there is a
constant `C'` such that for every prime `p ≥ 17`, every `s` and every `D ≠ 0`: with `m ≤ 200 (log p + 1) + 1`
random offsets the map `f₀` is injective for at least half of the offset tuples; for every injective `f₀`
the `N` coset-state runs of C3 feed the decoder exactly as in Kuperberg's hypothesis (success `≥ 1/2`);
one round (offsets, coset states, decoder, Theorem 1 step of success probability `θ ≥ (1 - 2/p)²/2`) succeeds
with probability at least `1/16`; and the expected number of oracle calls and running time of the restart
loop, `E[rounds] · (2 m N + Q₁ + T)`, is at most `2^{C' √(log₂ p)}`. Here `Q₁` is the number of oracle calls
of one Theorem 1 step with its candidate test, `≤ 2^{C₁ √(log₂ p)}`. -/
theorem theorem2_cost (hW : WeilBound) (hK : KuperbergDHSP) (C1 : ℝ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (p : ℕ) [Fact p.Prime], 17 ≤ p → ∀ (s D : ZMod p), D ≠ 0 →
      ∀ (Q1 : ℕ) (θ : ℝ), (Q1 : ℝ) ≤ (2 : ℝ) ^ (C1 * Real.sqrt (Real.logb 2 p)) →
        (1 - 2 / (p : ℝ)) ^ 2 / 2 ≤ θ → θ ≤ 1 →
        ∃ (m N T : ℕ) (Dec : Decoder p N),
          (m : ℝ) ≤ 200 * (Real.log p + 1) + 1 ∧
          2 * ((univ : Finset (Fin m → ZMod p)).filter fun A =>
            ¬ Function.Injective (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A)).card ≤ p ^ m ∧
          (∀ A : Fin m → ZMod p,
            Function.Injective (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A) →
            1 / 2 ≤ processSuccess (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A) Dec (2 * s)) ∧
          1 / 16 ≤ roundSuccess s D m Dec θ ∧ roundSuccess s D m Dec θ ≤ 1 ∧
          expectedRounds (roundSuccess s D m Dec θ) * (2 * m * N + Q1 + T) ≤
            (2 : ℝ) ^ (C' * Real.sqrt (Real.logb 2 p)) := by
  obtain ⟨C, hC, hKp⟩ := hK
  refine ⟨max C C1 + 11, by positivity, ?_⟩
  intro p _ hp17 s D hD Q1 θ hQ1 hθ hθ1
  obtain ⟨N, T, Dec, hN, hT, hsucc⟩ := hKp p (by omega)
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
    exact hsucc _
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
  refine ⟨m, N, T, Dec, hm_le, hbad, hgood, hρ1, hρ2, ?_⟩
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

/-- C1: the reflection symmetry of `f` turns into the shift by `t = 2 s`. -/
theorem reflect_eq_shift {R : Type*} [CommRing R] (s D x a : R) :
    LegendreRecon.quad s D (-x - a) = LegendreRecon.quad s D (x - 2 * s + a) := by
  unfold LegendreRecon.quad; ring

/-- Content of `WeilBound`, degree one: the conclusion holds for `f = X + c` (`m = 1`, bound `0`). -/
theorem weil_linear {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (c : ZMod p) :
    |∑ a : ZMod p, (quadraticChar (ZMod p) ((X + C c : (ZMod p)[X]).eval a) : ℝ)| ≤
      ((1 : ℝ) - 1) * Real.sqrt p := by
  have hring : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have h0 : ∑ a : ZMod p, quadraticChar (ZMod p) a = 0 := quadraticChar_sum_zero hring
  have h1 : ∑ a : ZMod p, quadraticChar (ZMod p) (a + c) = 0 := by
    rw [← h0]; exact Fintype.sum_equiv (Equiv.addRight c) _ _ (fun a => rfl)
  have h2 : ∑ a : ZMod p, (quadraticChar (ZMod p) ((X + C c : (ZMod p)[X]).eval a) : ℝ) = 0 := by
    simp only [eval_add, eval_X, eval_C]
    have := congrArg (fun z : ℤ => (z : ℝ)) h1
    simpa using this
  rw [h2]; simp

/-- The hypothesis "`f` is not `c g²`" of `WeilBound` cannot be dropped: for `f = X²` (`m = 1`) the
sum is `p - 1 > 0 = (m - 1) √p`. -/
theorem weil_square_fails {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ¬ |∑ a : ZMod p, (quadraticChar (ZMod p) ((X ^ 2 : (ZMod p)[X]).eval a) : ℝ)| ≤
      ((1 : ℝ) - 1) * Real.sqrt p := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h : ∑ a : ZMod p, (quadraticChar (ZMod p) ((X ^ 2 : (ZMod p)[X]).eval a) : ℝ) =
      ∑ a : ZMod p, (if a = 0 then (0 : ℝ) else 1) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [eval_pow, eval_X]
    by_cases ha : a = 0
    · simp [ha]
    · rw [if_neg ha, quadraticChar_sq_one' ha]; norm_num
  rw [h]
  have h3 : ∑ a : ZMod p, (if a = 0 then (0 : ℝ) else 1) = (p : ℝ) - 1 := by
    have : ∀ a : ZMod p, (if a = 0 then (0 : ℝ) else 1) = 1 - (if a = 0 then 1 else 0) := by
      intro a; split_ifs <;> norm_num
    simp only [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one, Finset.sum_ite_eq', mem_univ, ite_true]
  rw [h3, sub_self, zero_mul, abs_of_nonneg (by linarith)]
  linarith

/-- The decoder that ignores its input and guesses `t'` uniformly. -/
noncomputable def guessDecoder (p N : ℕ) [NeZero p] : Decoder p N where
  M := fun _ _ => ((1 / (p : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
  psd := fun _ _ => Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 (by positivity))
  sum_one := fun _ => by
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    have : (p : ℂ) * ((1 / (p : ℝ) : ℝ) : ℂ) = 1 := by
      have : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
      push_cast; field_simp
    rw [this, one_smul]

/-- Guessing gives success probability exactly `1/p`. -/
theorem dihedralSuccess_guess {p : ℕ} [NeZero p] (N : ℕ) (t : ZMod p) :
    dihedralSuccess (guessDecoder p N) t = 1 / p := by
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  unfold dihedralSuccess
  have : ∀ k : Fin N → ZMod p, (star (tensorVec t k) ⬝ᵥ ((guessDecoder p N).M k t *ᵥ tensorVec t k)).re
      = 1 / p := by
    intro k
    simp only [guessDecoder, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      tensorVec_norm, smul_eq_mul, mul_one]
    simp
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  field_simp

/-- The threshold `1/2` of `KuperbergAt` is not met by guessing when `p ≥ 3`: the property is a real
restriction. -/
theorem guess_fails {p : ℕ} [NeZero p] (hp : 3 ≤ p) (N : ℕ) (t : ZMod p) :
    ¬ (1 / 2 : ℝ) ≤ dihedralSuccess (guessDecoder p N) t := by
  rw [dihedralSuccess_guess]
  have : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have h3 : 1 / (p : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) this
  intro h
  linarith

/-- Non-vacuity of the shape of `KuperbergAt`: it holds at `p = 2` (with `N = T = 0`). -/
theorem kuperbergAt_two : KuperbergAt 1 2 := by
  have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (1 * Real.sqrt (Real.logb 2 (2 : ℕ))) := (Real.rpow_pos_of_pos (by norm_num) _).le
  refine ⟨0, 0, guessDecoder 2 0, by simpa using h0, by simpa using h0, fun t => ?_⟩
  rw [dihedralSuccess_guess]; norm_num

/-- With `m = 0` offsets the conclusion of `injective_offsets` fails: the hypothesis `m ≥ 200 (log p + 1)`
is needed. -/
theorem injective_offsets_fails_m0 {p : ℕ} [Fact p.Prime] (s D : ZMod p) :
    ¬ 2 * ((univ : Finset (Fin 0 → ZMod p)).filter fun A =>
        ¬ Function.Injective (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A)).card ≤ p ^ 0 := by
  have hne : (0 : ZMod p) ≠ 1 := zero_ne_one
  have hall : ((univ : Finset (Fin 0 → ZMod p)).filter fun A =>
        ¬ Function.Injective (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A)) = univ := by
    refine Finset.filter_true_of_mem fun A _ h => ?_
    exact hne (h (Subsingleton.elim (α := Fin 0 → ℤ) _ _))
  rw [hall]
  simp

/-- One qubit: the amplitudes of `tensorVec` for `N = 1`. -/
lemma tensorVec_one {p : ℕ} [NeZero p] (t : ZMod p) (k : Fin 1 → ZMod p) (β : Fin 1 → Bool) :
    tensorVec t k β = coset t (k 0) (β 0) := by
  simp [tensorVec]

lemma r_sq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
  have : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  rw [← Complex.ofReal_mul, this]; push_cast; rfl

lemma sum_vv_tf (k0 : ZMod 3) (hk : k0 ≠ 0) :
    ∑ t' : ZMod 3, coset t' k0 true * star (coset t' k0 false) = 0 := by
  have hprim := ZMod.isPrimitive_stdAddChar 3
  have h := AddChar.sum_mulShift (R := ZMod 3) (R' := ℂ) (ψ := psi) k0 hprim
  rw [if_neg hk] at h
  have : ∀ t' : ZMod 3, coset t' k0 true * star (coset t' k0 false) = psi (t' * k0) * (1 / 2) := by
    intro t'
    simp only [coset, mul_comm k0 t']
    rw [show star (((1 / Real.sqrt 2 : ℝ) : ℂ)) = ((1 / Real.sqrt 2 : ℝ) : ℂ) from by
      simp [Complex.star_def]]
    rw [mul_assoc, r_sq]
  simp only [this, ← Finset.sum_mul, h, Nat.cast_zero, zero_mul]

lemma sum_vv_diag (k0 : ZMod 3) (b : Bool) :
    ∑ t' : ZMod 3, coset t' k0 b * star (coset t' k0 b) = 3 / 2 := by
  have : ∀ t' : ZMod 3, coset t' k0 b * star (coset t' k0 b) = 1 / 2 := by
    intro t'
    cases b
    · simp only [coset]
      rw [show star (((1 / Real.sqrt 2 : ℝ) : ℂ)) = ((1 / Real.sqrt 2 : ℝ) : ℂ) from by
        simp [Complex.star_def]]
      exact r_sq
    · simp only [coset, star_mul']
      have h1 : psi (k0 * t') * star (psi (k0 * t')) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, psi_norm]; simp
      rw [show star (((1 / Real.sqrt 2 : ℝ) : ℂ)) = ((1 / Real.sqrt 2 : ℝ) : ℂ) from by
        simp [Complex.star_def]]
      calc psi (k0 * t') * ((1 / Real.sqrt 2 : ℝ) : ℂ) * (star (psi (k0 * t') ) * ((1 / Real.sqrt 2 : ℝ) : ℂ))
          = (psi (k0 * t') * star (psi (k0 * t'))) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) := by ring
        _ = 1 / 2 := by rw [h1, r_sq, one_mul]
  simp only [this, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  push_cast; ring

lemma fin1_eq_iff (β γ : Fin 1 → Bool) : β = γ ↔ β 0 = γ 0 := by
  constructor
  · intro h; rw [h]
  · intro h; funext i; rw [Subsingleton.elim i 0]; exact h

/-- The trine measurement for `p = 3`, `N = 1`. -/
noncomputable def trineDecoder : Decoder 3 1 where
  M := fun k t' => if k 0 = 0 then ((1 / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
    else ((2 / 3 : ℝ) : ℂ) • Matrix.vecMulVec (tensorVec t' k) (star (tensorVec t' k))
  psd := fun k t' => by
    split_ifs
    · exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 (by norm_num))
    · exact (Matrix.posSemidef_vecMulVec_self_star _).smul (Complex.zero_le_real.2 (by norm_num))
  sum_one := fun k => by
    by_cases hk : k 0 = 0
    · simp only [hk, if_true]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      have : ((3 : ℕ) : ℂ) * ((1 / 3 : ℝ) : ℂ) = 1 := by push_cast; norm_num
      rw [this, one_smul]
    · simp only [hk, if_false]
      ext β γ
      rw [Matrix.sum_apply]
      simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, tensorVec_one, Pi.star_apply, smul_eq_mul]
      rw [← Finset.mul_sum, Matrix.one_apply]
      by_cases h : β 0 = γ 0
      · rw [if_pos ((fin1_eq_iff β γ).2 h), h, sum_vv_diag]
        push_cast; norm_num
      · rw [if_neg (fun h' => h ((fin1_eq_iff β γ).1 h'))]
        have key : ∀ b c : Bool, b ≠ c →
            ∑ t' : ZMod 3, coset t' (k 0) b * star (coset t' (k 0) c) = 0 := by
          intro b c hbc
          cases b <;> cases c
          · exact absurd rfl hbc
          · have h0 := congrArg star (sum_vv_tf (k 0) hk)
            simp only [star_sum, star_mul', star_star, star_zero] at h0
            simpa [mul_comm] using h0
          · exact sum_vv_tf (k 0) hk
          · exact absurd rfl hbc
        rw [key _ _ h]; simp

lemma trine_quad (t : ZMod 3) (k : Fin 1 → ZMod 3) :
    (star (tensorVec t k) ⬝ᵥ (trineDecoder.M k t *ᵥ tensorVec t k)).re =
      if k 0 = 0 then 1 / 3 else 2 / 3 := by
  have hn := tensorVec_norm t k
  by_cases hk : k 0 = 0
  · simp only [trineDecoder, hk, if_true, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, hn,
      smul_eq_mul, mul_one]
    simp
  · simp only [trineDecoder, hk, if_false, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [Matrix.vecMulVec_mulVec, dotProduct_smul, hn]
    simp [hn]

/-- Non-vacuity of `KuperbergAt` at a prime `p ≥ 3`: for `p = 3` the trine measurement on `N = 1` coset
state recovers the hidden shift with probability `5/9 ≥ 1/2`. -/
theorem trine_success (t : ZMod 3) : 1 / 2 ≤ dihedralSuccess trineDecoder t := by
  unfold dihedralSuccess
  simp only [trine_quad]
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod 3)) _ (fun x => if x = 0 then (1 / 3 : ℝ) else 2 / 3)
    (fun k => by simp [Equiv.funUnique])]
  have : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [this]
  have h1 : (1 : ZMod 3) ≠ 0 := by decide
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  have h01 : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3)) := by decide
  rw [Finset.sum_insert h01, Finset.sum_pair h12]
  simp only [h1, h2, if_true, if_false]
  norm_num

theorem kuperbergAt_three : KuperbergAt 1 3 := by
  have h0 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 * Real.sqrt (Real.logb 2 (3 : ℕ))) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  exact ⟨1, 1, trineDecoder, by simpa using h0, by simpa using h0, trine_success⟩

/-- The side hypotheses of `theorem2_cost` are satisfiable (`Q₁ = 0`, `θ = 1`). -/
theorem theorem2_cost_side_hyps (C1 : ℝ) (p : ℕ) (hp : 17 ≤ p) :
    ((0 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (C1 * Real.sqrt (Real.logb 2 p)) ∧
      (1 - 2 / (p : ℝ)) ^ 2 / 2 ≤ 1 ∧ (1 : ℝ) ≤ 1 := by
  have hpR : (17 : ℝ) ≤ p := by exact_mod_cast hp
  refine ⟨by simpa using (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le, ?_, le_rfl⟩
  have h0 : 0 < 2 / (p : ℝ) := by positivity
  have h1 : 2 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  nlinarith

#print axioms WeilBound
#print axioms KuperbergDHSP
#print axioms reflect_eq_shift
#print axioms agree_card_le
#print axioms injective_offsets
#print axioms label_marginal
#print axioms qubitState_eq
#print axioms process_success_eq
#print axioms theorem2_cost
#print axioms weil_linear
#print axioms weil_square_fails
#print axioms injective_offsets_fails_m0
#print axioms guess_fails
#print axioms kuperbergAt_two
#print axioms kuperbergAt_three
#print axioms theorem2_cost_side_hyps

end LegG
