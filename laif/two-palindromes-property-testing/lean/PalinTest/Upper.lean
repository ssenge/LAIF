import PalinTest.Tail

/-!
# The testers for concatenations of two palindromes and for cyclic shifts

A tester is a program in `QueryModel.Prog` over three kinds of requests: one quantum Fourier sample (one query,
its outcome law is the Born rule of `PalinTest.Model`), a uniform position (no query) and the reading of one
letter (one query). Theorem 1 and Theorem 2 are `two_palindrome_tester` and `cyclic_shift_tester`.
-/

namespace PalinTest

open Finset QueryModel Complex
open scoped ENNReal ComplexConjugate

variable {n : ℕ} [NeZero n] {α : Type} [Fintype α] [DecidableEq α]

local notation "ψ" => (ZMod.stdAddChar : AddChar (ZMod n) ℂ)

/-! ## The query interface -/

/-- Requests of a tester. `read b i` is the letter at position `i` of the string number `b`. -/
inductive Qr (n : ℕ) : Type
  | sample : Qr n
  | rand : Qr n
  | read : Bool → ZMod n → Qr n

/-- Answer types. -/
@[reducible] def Ans (n : ℕ) (α : Type) : Qr n → Type
  | .sample => ZMod n × Fin 4
  | .rand => ZMod n
  | .read _ _ => α

/-- Number of quantum queries of a request. -/
def qcost : Qr n → ℕ
  | .sample => 1
  | .rand => 0
  | .read _ _ => 1

/-- Uniform position. -/
noncomputable def unif (n : ℕ) [NeZero n] : PMF (ZMod n) :=
  PMF.ofFintype (fun _ => (n : ℝ≥0∞)⁻¹) (by
    rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (by exact_mod_cast NeZero.ne n) (ENNReal.natCast_ne_top n)])

/-- Answer laws: the sample follows the Born rule for the oracle `f`, positions are uniform, and a reading
returns the letter of the string `r`. -/
noncomputable def ans (f : ZMod n → Bool → α) (r : Bool → ZMod n → α) : (q : Qr n) → PMF (Ans n α q)
  | .sample => sampleLaw f
  | .rand => unif n
  | .read b i => PMF.pure (r b i)

/-! ## Programs -/

/-- Output law of a program. -/
noncomputable def out {β : Type} (f : ZMod n → Bool → α) (r : Bool → ZMod n → α)
    (p : Prog (Qr n) (Ans n α) β) : PMF β :=
  (p.eval (ans f r) qcost).map Prod.fst

lemma out_pure {β : Type} (f : ZMod n → Bool → α) (r : Bool → ZMod n → α) (b : β) :
    out f r (Prog.pure b) = PMF.pure b := by
  simp [out, Prog.eval, PMF.pure_map]

lemma out_query {β : Type} (f : ZMod n → Bool → α) (r : Bool → ZMod n → α) (q : Qr n)
    (k : Ans n α q → Prog (Qr n) (Ans n α) β) :
    out f r (Prog.query q k) = (ans f r q).bind fun a => out f r (k a) := by
  unfold out
  rw [Prog.eval, PMF.map_bind]
  congr 1
  funext a
  rw [PMF.map_comp]
  rfl

lemma out_bind {β γ : Type} (f : ZMod n → Bool → α) (r : Bool → ZMod n → α)
    (p : Prog (Qr n) (Ans n α) β) (g : β → Prog (Qr n) (Ans n α) γ) :
    out f r (p.bind g) = (out f r p).bind fun b => out f r (g b) := by
  induction p with
  | pure a => simp [Prog.bind, out_pure, PMF.pure_bind]
  | query q k ih =>
    simp only [Prog.bind, out_query, PMF.bind_bind, ih]

lemma CostLE_bind {β γ : Type} {p : Prog (Qr n) (Ans n α) β} {g : β → Prog (Qr n) (Ans n α) γ} {a b : ℕ}
    (hp : Prog.CostLE qcost p a) (hg : ∀ x, Prog.CostLE qcost (g x) b) :
    Prog.CostLE qcost (p.bind g) (a + b) := by
  induction hp with
  | pure x m => exact (hg x).mono _ (by omega)
  | query q k m hq hk ih =>
    refine Prog.CostLE.query q _ _ (by omega) fun x => ?_
    exact (ih x).mono _ (by omega)

/-- `T` quantum samples; the result is the list of outcomes. -/
def samples : (T : ℕ) → Prog (Qr n) (Ans n α) (List (ZMod n × Fin 4))
  | 0 => .pure []
  | T + 1 => .query .sample fun o => (samples T).bind fun l => .pure (o :: l)

/-- `m` checks: draw a position, read the two letters at `pr i` and count the mismatches. -/
def checks [DecidableEq α] (pr : ZMod n → (Bool × ZMod n) × (Bool × ZMod n)) :
    (m : ℕ) → Prog (Qr n) (Ans n α) ℕ
  | 0 => .pure 0
  | m + 1 => .query .rand fun (i : ZMod n) =>
      .query (.read (pr i).1.1 (pr i).1.2) fun (a : α) =>
        .query (.read (pr i).2.1 (pr i).2.2) fun (b : α) =>
          (checks pr m).bind fun M => .pure (M + if a = b then 0 else 1)

lemma samples_cost (T : ℕ) : Prog.CostLE qcost (samples T : Prog (Qr n) (Ans n α) _) T := by
  induction T with
  | zero => exact Prog.CostLE.pure _ _
  | succ T ih =>
    refine Prog.CostLE.query _ _ _ (by simp [qcost]) fun (o : ZMod n × Fin 4) => ?_
    have := CostLE_bind (g := fun l => Prog.pure (o :: l)) (b := 0) ih fun _ => Prog.CostLE.pure _ _
    simpa [qcost] using this

lemma checks_cost (pr : ZMod n → (Bool × ZMod n) × (Bool × ZMod n)) (m : ℕ) :
    Prog.CostLE qcost (checks pr m : Prog (Qr n) (Ans n α) _) (2 * m) := by
  induction m with
  | zero => exact Prog.CostLE.pure _ _
  | succ m ih =>
    refine Prog.CostLE.query _ _ _ (by simp [qcost]) fun (i : ZMod n) => ?_
    refine Prog.CostLE.query _ _ _ (by simp [qcost]; omega) fun (a : α) => ?_
    refine Prog.CostLE.query _ _ _ (by simp [qcost]; omega) fun (b : α) => ?_
    have := CostLE_bind (g := fun M => Prog.pure (M + if a = b then 0 else 1)) (b := 0) ih
      fun _ => Prog.CostLE.pure _ _
    exact this.mono _ (by simp [qcost]; omega)

/-! ## Scores -/

/-- The value `Re(ψ(k c) Z)` of one sample for the candidate `c`, with `Z = 2 · phase j`. -/
noncomputable def term (c : ZMod n) (o : ZMod n × Fin 4) : ℝ := (ψ (o.1 * c) * (2 * phase o.2)).re

/-- Sum of the values over the samples (the score times the number of samples). -/
noncomputable def score (l : List (ZMod n × Fin 4)) (c : ZMod n) : ℝ := (l.map (term c)).sum

open Classical in
/-- A candidate of maximal score. -/
noncomputable def best (C : Finset (ZMod n)) (hC : C.Nonempty) (l : List (ZMod n × Fin 4)) : ZMod n :=
  (C.exists_max_image (score l) hC).choose

lemma best_spec (C : Finset (ZMod n)) (hC : C.Nonempty) (l : List (ZMod n × Fin 4)) :
    best C hC l ∈ C ∧ ∀ c ∈ C, score l c ≤ score l (best C hC l) := by
  classical
  exact (C.exists_max_image (score l) hC).choose_spec

/-- Sample, choose the best candidate `c*`, check `m` pairs of `pr c*`, accept below the threshold. -/
noncomputable def core (C : Finset (ZMod n)) (hC : C.Nonempty)
    (pr : ZMod n → ZMod n → (Bool × ZMod n) × (Bool × ZMod n)) (T m : ℕ) (thr : ℝ) :
    Prog (Qr n) (Ans n α) Bool :=
  (samples T).bind fun l => (checks (pr (best C hC l)) m).bind fun M => .pure (decide ((M : ℝ) < thr))

lemma core_cost (C : Finset (ZMod n)) (hC : C.Nonempty)
    (pr : ZMod n → ZMod n → (Bool × ZMod n) × (Bool × ZMod n)) (T m : ℕ) (thr : ℝ) :
    Prog.CostLE qcost (core C hC pr T m thr : Prog (Qr n) (Ans n α) _) (T + 2 * m) := by
  refine CostLE_bind (samples_cost T) fun l => ?_
  have := CostLE_bind (g := fun M : ℕ => Prog.pure (decide ((M : ℝ) < thr))) (b := 0)
    (checks_cost (α := α) (pr (best C hC l)) m) fun _ => Prog.CostLE.pure _ _
  simpa using this

/-! ## The classical check -/

/-- Fraction of positions where the pair `pr i` mismatches in `r`. -/
noncomputable def rate (r : Bool → ZMod n → α) (pr : ZMod n → (Bool × ZMod n) × (Bool × ZMod n)) : ℝ :=
  (univ.filter fun i => r (pr i).1.1 (pr i).1.2 ≠ r (pr i).2.1 (pr i).2.2).card / n

lemma rate_nonneg (r : Bool → ZMod n → α) (pr : ZMod n → (Bool × ZMod n) × (Bool × ZMod n)) :
    0 ≤ rate r pr := by unfold rate; positivity

lemma rate_le_one (r : Bool → ZMod n → α) (pr : ZMod n → (Bool × ZMod n) × (Bool × ZMod n)) :
    rate r pr ≤ 1 := by
  have hn : (0:ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne n))
  unfold rate
  rw [div_le_one hn]
  have := card_filter_le (univ : Finset (ZMod n))
    (fun i => r (pr i).1.1 (pr i).1.2 ≠ r (pr i).2.1 (pr i).2.2)
  rw [card_univ, ZMod.card] at this
  exact_mod_cast this

lemma uniform_mgf (P : ZMod n → Prop) [DecidablePred P] (t : ℝ) :
    Ex (unif n) (fun i => ENNReal.ofReal (Real.exp (if P i then t else 0))) =
      ENNReal.ofReal (1 + ((univ.filter P).card / n) * (Real.exp t - 1)) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [Ex_fintype _ (fun _ => (n:ℝ)⁻¹) _ (fun a => by
    rw [unif, PMF.ofFintype_apply, ENNReal.ofReal_inv_of_pos hn, ENNReal.ofReal_natCast])
    (fun _ => by positivity) (fun _ => (Real.exp_pos _).le)]
  congr 1
  have : ∀ i, (n:ℝ)⁻¹ * Real.exp (if P i then t else 0) =
      (n:ℝ)⁻¹ + (n:ℝ)⁻¹ * (if P i then Real.exp t - 1 else 0) := by
    intro i; split_ifs <;> (try simp) <;> ring
  rw [sum_congr rfl fun i _ => this i, sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, sum_const,
    card_univ, ZMod.card]
  simp only [nsmul_eq_mul]
  field_simp

/-- Exponential moment of the number of mismatches. -/
lemma checks_mgf (f : ZMod n → Bool → α) (r : Bool → ZMod n → α)
    (pr : ZMod n → (Bool × ZMod n) × (Bool × ZMod n)) (t : ℝ) (m : ℕ) :
    Ex (out f r (checks pr m)) (fun M => ENNReal.ofReal (Real.exp (t * M))) =
      ENNReal.ofReal (1 + rate r pr * (Real.exp t - 1)) ^ m := by
  induction m with
  | zero => simp [checks, out_pure, Ex_pure]
  | succ m ih =>
    have step : Ex (out f r (checks pr (m + 1))) (fun M => ENNReal.ofReal (Real.exp (t * M))) =
        Ex (unif n) (fun i => ENNReal.ofReal (Real.exp
          (if r (pr i).1.1 (pr i).1.2 ≠ r (pr i).2.1 (pr i).2.2 then t else 0)) *
          Ex (out f r (checks pr m)) (fun M => ENNReal.ofReal (Real.exp (t * M)))) := by
      simp only [checks, out_query]
      erw [Ex_bind]
      refine congrArg _ (funext fun i => ?_)
      simp only [ans]
      erw [PMF.pure_bind, PMF.pure_bind, out_bind, Ex_bind]
      rw [← Ex_const_mul]
      refine congrArg _ (funext fun M => ?_)
      rw [out_pure, Ex_pure, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      by_cases h : r (pr i).1.1 (pr i).1.2 = r (pr i).2.1 (pr i).2.2
      · simp [h]
      · simp [h]; ring
    rw [step, ih]
    have h2 : ∀ (c : ℝ≥0∞) (g : ZMod n → ℝ≥0∞),
        Ex (unif n) (fun i => g i * c) =
          Ex (unif n) g * c := by
      intro c g
      rw [mul_comm, ← Ex_const_mul]
      simp only [mul_comm]
    rw [h2, uniform_mgf, pow_succ, mul_comm]
    rfl

lemma checks_mgf_le (f : ZMod n → Bool → α) (r : Bool → ZMod n → α)
    (pr : ZMod n → (Bool × ZMod n) × (Bool × ZMod n)) (t : ℝ) (m : ℕ) :
    Ex (out f r (checks pr m)) (fun M => ENNReal.ofReal (Real.exp (t * M))) ≤
      ENNReal.ofReal (Real.exp (m * (rate r pr * (Real.exp t - 1)))) := by
  rw [checks_mgf, Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_pos _).le]
  gcongr
  rw [add_comm]
  exact Real.add_one_le_exp _

/-- Chernoff tail for a rate below `q`: at least `3qm/2` mismatches with probability at most `e^{-qm/12}`. -/
lemma checks_upper (f : ZMod n → Bool → α) (r : Bool → ZMod n → α)
    (pr : ZMod n → (Bool × ZMod n) × (Bool × ZMod n)) (m : ℕ) (q : ℝ) (hq : rate r pr ≤ q) :
    (out f r (checks pr m)).toOuterMeasure {M : ℕ | ¬ (M : ℝ) < 3 / 2 * q * m} ≤
      ENNReal.ofReal (Real.exp (-(q * m / 12))) := by
  set c : ℝ := Real.exp (-(2 / 5 * (3 / 2 * q * m))) with hc
  refine le_trans (prob_le_Ex (out f r (checks pr m)) _ (fun M : ℕ => ENNReal.ofReal c *
    ENNReal.ofReal (Real.exp (2 / 5 * M))) fun M hM => ?_) ?_
  · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ENNReal.one_le_ofReal]
    apply Real.one_le_exp
    have : 3 / 2 * q * m ≤ M := not_lt.1 hM
    linarith
  · rw [Ex_const_mul]
    refine le_trans (mul_le_mul' le_rfl (checks_mgf_le f r pr _ m)) ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.2
    have h1 := exp_two_fifths
    have h0 : 0 ≤ Real.exp (2 / 5) - 1 := by
      have := Real.one_le_exp (show (0:ℝ) ≤ 2 / 5 by norm_num); linarith
    have hq0 : 0 ≤ q := le_trans (rate_nonneg r pr) hq
    have h2 : rate r pr * (Real.exp (2 / 5) - 1) ≤ q * (Real.exp (2 / 5) - 1) :=
      mul_le_mul_of_nonneg_right hq h0
    have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) m)
    have h4 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hq0 (Nat.cast_nonneg (α := ℝ) m))
    nlinarith

/-- Chernoff tail for a rate at least `2q`: fewer than `3qm/2` mismatches with probability at most
`e^{-qm/16}`. -/
lemma checks_lower (f : ZMod n → Bool → α) (r : Bool → ZMod n → α)
    (pr : ZMod n → (Bool × ZMod n) × (Bool × ZMod n)) (m : ℕ) (q : ℝ) (hq0 : 0 ≤ q)
    (hq : 2 * q ≤ rate r pr) :
    (out f r (checks pr m)).toOuterMeasure {M : ℕ | (M : ℝ) < 3 / 2 * q * m} ≤
      ENNReal.ofReal (Real.exp (-(q * m / 16))) := by
  set c : ℝ := Real.exp (1 / 4 * (3 / 2 * q * m)) with hc
  refine le_trans (prob_le_Ex (out f r (checks pr m)) _ (fun M : ℕ => ENNReal.ofReal c *
    ENNReal.ofReal (Real.exp (-(1 / 4) * M))) fun M hM => ?_) ?_
  · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ENNReal.one_le_ofReal]
    apply Real.one_le_exp
    have : (M:ℝ) < 3 / 2 * q * m := hM
    linarith
  · rw [Ex_const_mul]
    refine le_trans (mul_le_mul' le_rfl (checks_mgf_le f r pr _ m)) ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.2
    have h1 := exp_neg_quarter
    have h0 : Real.exp (-(1 / 4)) - 1 ≤ 0 := by
      have := Real.exp_le_one_iff.2 (show -(1/4 : ℝ) ≤ 0 by norm_num); linarith
    have h2 : rate r pr * (Real.exp (-(1 / 4)) - 1) ≤ 2 * q * (Real.exp (-(1 / 4)) - 1) :=
      mul_le_mul_of_nonpos_right hq h0
    have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) m)
    have h4 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hq0 (Nat.cast_nonneg (α := ℝ) m))
    nlinarith

/-! ## The sampling stage -/

/-- `T` independent samples: the exponential of a sum has the product expectation. -/
lemma samples_mgf (f : ZMod n → Bool → α) (r : Bool → ZMod n → α) (g : ZMod n × Fin 4 → ℝ) (T : ℕ) :
    Ex (out f r (samples T)) (fun l => ENNReal.ofReal (Real.exp (l.map g).sum)) =
      Ex (sampleLaw f) (fun o => ENNReal.ofReal (Real.exp (g o))) ^ T := by
  induction T with
  | zero => simp [samples, out_pure, Ex_pure]
  | succ T ih =>
    simp only [samples, out_query]
    erw [Ex_bind]
    rw [pow_succ, ← ih, mul_comm]
    have : ∀ o : ZMod n × Fin 4,
        Ex (out f r ((samples T).bind fun l => Prog.pure (o :: l)))
          (fun l => ENNReal.ofReal (Real.exp (l.map g).sum)) =
        Ex (out f r (samples T)) (fun l => ENNReal.ofReal (Real.exp (l.map g).sum)) *
          ENNReal.ofReal (Real.exp (g o)) := by
      intro o
      rw [out_bind, Ex_bind, mul_comm, ← Ex_const_mul]
      refine congrArg _ (funext fun l => ?_)
      rw [out_pure, Ex_pure, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      simp
    refine (congrArg (Ex (sampleLaw f)) (funext this)).trans ?_
    rw [Ex_const_mul]
    exact mul_comm _ _

lemma norm_phase (j : Fin 4) : ‖phase j‖ = 1 := by simp [phase]

lemma norm_psi (t : ZMod n) : ‖ψ t‖ = 1 := by
  rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _

/-- One sample of the difference of the scores of `c` and `c'`: values in `[-4, 4]`, mean `η = 1 - R (c - c')`
and second moment at most `8 η`; hence the exponential moment bound. -/
lemma diff_mgf (f : ZMod n → Bool → α) (c c' : ZMod n) (hf : Hidden f c) :
    ∑ o, bornProb f o * Real.exp (-(9 / 100) * (term c o - term c' o)) ≤
      Real.exp (-(3 / 58 * (1 - R (fun i => f i false) (c - c')))) := by
  set x := fun i => f i false with hx
  set X : ZMod n × Fin 4 → ℝ := fun o => term c o - term c' o with hX
  have hXre : ∀ o, X o = ((ψ (o.1 * c) - ψ (o.1 * c')) * (2 * phase o.2)).re := by
    intro o; simp only [hX, term, sub_mul, sub_re]
  have hbound : ∀ o, |X o| ≤ 4 := by
    intro o
    rw [hXre]
    refine le_trans (abs_re_le_norm _) ?_
    rw [norm_mul, norm_mul, norm_phase]
    have := norm_sub_le (ψ (o.1 * c)) (ψ (o.1 * c'))
    rw [norm_psi, norm_psi] at this
    norm_num; linarith
  have hReven : ∀ d, ∑ o, (bornProb f o : ℂ) * ψ (-(o.1 * d)) = R x d := by
    intro d
    have h := congrArg conj (sample_char f c hf d)
    rw [map_sum, conj_ofReal] at h
    rw [← h]
    refine sum_congr rfl fun o _ => ?_
    rw [map_mul, conj_ofReal, conj_psi]
  have hchar : ∀ d, ∑ o, (bornProb f o : ℂ) * ψ (o.1 * d) = R x d := sample_char f c hf
  have htot : ∑ o, (bornProb f o : ℂ) = 1 := by exact_mod_cast sum_bornProb f
  have key : ∀ a : ZMod n, ∑ o, (bornProb f o : ℂ) * (ψ (o.1 * a) * (2 * phase o.2)) =
      R x (c - a) := by
    intro a
    rw [sample_phase f c hf (fun k => ψ (k * a)), ← hReven (c - a)]
    refine sum_congr rfl fun o _ => ?_
    simp only [← AddChar.map_add_eq_mul]
    congr 2
    ring
  have hmean : ∑ o, bornProb f o * X o = 1 - R x (c - c') := by
    have h : ∑ o, (bornProb f o : ℂ) * ((ψ (o.1 * c) - ψ (o.1 * c')) * (2 * phase o.2)) =
        ((1 - R x (c - c') : ℝ) : ℂ) := by
      simp only [sub_mul, mul_sub, sum_sub_distrib, key, sub_self, R_zero]
      push_cast; ring
    have h' := congrArg Complex.re h
    rw [re_sum, ofReal_re] at h'
    rw [← h']
    refine sum_congr rfl fun o _ => ?_
    rw [re_ofReal_mul, hXre]
  have hsq : ∑ o, bornProb f o * X o ^ 2 ≤ 8 * (1 - R x (c - c')) := by
    have hle : ∀ o, X o ^ 2 ≤ 4 * normSq (ψ (o.1 * c) - ψ (o.1 * c')) := by
      intro o
      have h1 : X o ^ 2 ≤ normSq ((ψ (o.1 * c) - ψ (o.1 * c')) * (2 * phase o.2)) := by
        rw [hXre, normSq_apply, sq]
        exact le_add_of_nonneg_right (mul_self_nonneg _)
      refine h1.trans (le_of_eq ?_)
      rw [normSq_mul, normSq_mul, show normSq (phase o.2) = 1 by
        rw [normSq_eq_norm_sq, norm_phase, one_pow]]
      norm_num; ring
    have hns : ∑ o, bornProb f o * normSq (ψ (o.1 * c) - ψ (o.1 * c')) = 2 - 2 * R x (c - c') := by
      have h : ∑ o, (bornProb f o : ℂ) * ((normSq (ψ (o.1 * c) - ψ (o.1 * c')) : ℝ) : ℂ) =
          ((2 - 2 * R x (c - c') : ℝ) : ℂ) := by
        have e : ∀ o : ZMod n × Fin 4, ((normSq (ψ (o.1 * c) - ψ (o.1 * c')) : ℝ) : ℂ) =
            2 - ψ (o.1 * (c - c')) - ψ (-(o.1 * (c - c'))) := by
          intro o
          rw [← mul_conj, map_sub, conj_psi, conj_psi]
          have h1 := psi_mul_neg (o.1 * c)
          have h2 := psi_mul_neg (o.1 * c')
          have h3 : ψ (o.1 * (c - c')) = ψ (o.1 * c) * ψ (-(o.1 * c')) := by
            rw [← AddChar.map_add_eq_mul]; congr 1; ring
          have h4 : ψ (-(o.1 * (c - c'))) = ψ (o.1 * c') * ψ (-(o.1 * c)) := by
            rw [← AddChar.map_add_eq_mul]; congr 1; ring
          rw [h3, h4]
          linear_combination h1 + h2
        have e2 : ∀ b A B : ℂ, b * (2 - A - B) = 2 * b - b * A - b * B := fun b A B => by ring
        simp only [e, e2, sum_sub_distrib, hchar, hReven, ← mul_sum, htot]
        push_cast; ring
      exact_mod_cast h
    calc ∑ o, bornProb f o * X o ^ 2
        ≤ ∑ o, 4 * (bornProb f o * normSq (ψ (o.1 * c) - ψ (o.1 * c'))) := by
          refine sum_le_sum fun o _ => ?_
          have := mul_le_mul_of_nonneg_left (hle o) (bornProb_nonneg f o)
          linarith
      _ = 8 * (1 - R x (c - c')) := by rw [← mul_sum, hns]; ring
  have hη : 0 ≤ 1 - R x (c - c') := by
    have h0 : 0 ≤ ∑ o, bornProb f o * X o ^ 2 :=
      sum_nonneg fun o _ => mul_nonneg (bornProb_nonneg f o) (sq_nonneg _)
    linarith
  have hpt : ∀ o, bornProb f o * Real.exp (-(9 / 100) * X o) ≤
      bornProb f o - 9 / 100 * (bornProb f o * X o) + 29 / 50 * (9 / 100) ^ 2 * (bornProb f o * X o ^ 2) := by
    intro o
    have h := exp_quad (-(9 / 100) * X o) (by
      rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 9 / 100)]
      have := hbound o; linarith)
    have := mul_le_mul_of_nonneg_left h (bornProb_nonneg f o)
    linarith
  refine le_trans (sum_le_sum fun o _ => hpt o) ?_
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_bornProb, hmean]
  refine le_trans ?_ (Real.add_one_le_exp _)
  nlinarith

/-- A candidate `c'` with `1 - R (c - c') ≥ q` reaches the score of `c` with probability at most
`e^{-3Tq/58}`. -/
lemma score_tail (f : ZMod n → Bool → α) (r : Bool → ZMod n → α) (c c' : ZMod n) (hf : Hidden f c)
    (T : ℕ) (q : ℝ) (hq : q ≤ 1 - R (fun i => f i false) (c - c')) :
    (out f r (samples T)).toOuterMeasure {l | score l c ≤ score l c'} ≤
      ENNReal.ofReal (Real.exp (-(3 * T * q / 58))) := by
  set g : ZMod n × Fin 4 → ℝ := fun o => -(9 / 100) * (term c o - term c' o) with hg
  refine le_trans (prob_le_Ex _ _ (fun l => ENNReal.ofReal (Real.exp (l.map g).sum)) fun l hl => ?_) ?_
  · rw [ENNReal.one_le_ofReal]
    apply Real.one_le_exp
    have e : (l.map g).sum = -(9 / 100) * (score l c - score l c') := by
      unfold score
      clear hl
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [ih]; simp only [hg]; ring
    rw [e]
    have : score l c ≤ score l c' := hl
    linarith
  · rw [samples_mgf]
    have h1 : Ex (sampleLaw f) (fun o => ENNReal.ofReal (Real.exp (g o))) ≤
        ENNReal.ofReal (Real.exp (-(3 * q / 58))) := by
      rw [Ex_fintype (sampleLaw f) (bornProb f) _ (fun _ => by simp [sampleLaw])
        (bornProb_nonneg f) (fun _ => (Real.exp_pos _).le)]
      apply ENNReal.ofReal_le_ofReal
      refine (diff_mgf f c c' hf).trans (Real.exp_le_exp.2 ?_)
      linarith
    refine le_trans (pow_le_pow_left' h1 T) ?_
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_of_eq (by ring)))

/-! ## The two error bounds of the generic tester -/

lemma accept_ge_of_reject_le (p : PMF Bool) (b : Bool) (h : p.toOuterMeasure {x | x ≠ b} ≤ 1 / 3) :
    (2 / 3 : ℝ≥0∞) ≤ p b := by
  have hs : p.toOuterMeasure {x | x ≠ b} = p (!b) := by
    rw [show {x : Bool | x ≠ b} = {!b} by ext x; cases x <;> cases b <;> simp,
      PMF.toOuterMeasure_apply_singleton]
  rw [hs] at h
  have htot : p b + p (!b) = 1 := by
    have := p.tsum_coe
    rw [tsum_bool] at this
    cases b
    · exact this
    · rw [add_comm]; exact this
  have h13 : (1 / 3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have : (2 / 3 : ℝ≥0∞) + 1 / 3 = 1 := by
    rw [ENNReal.div_add_div_same, show (2:ℝ≥0∞) + 1 = 3 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]
  have h2 : (2 / 3 : ℝ≥0∞) + 1 / 3 ≤ p b + 1 / 3 := by
    calc (2 / 3 : ℝ≥0∞) + 1 / 3 = p b + p (!b) := by rw [this, htot]
      _ ≤ p b + 1 / 3 := add_le_add le_rfl h
  exact (ENNReal.add_le_add_iff_right h13).1 h2

/-- Failure of a two stage program: a bad first stage, or a bad second stage after a good first stage. -/
lemma bind_fail_le {β γ : Type} (p : PMF β) (k : β → PMF γ) (B : Set β) (S : Set γ) (e : ℝ≥0∞)
    (h : ∀ a, a ∉ B → (k a).toOuterMeasure S ≤ e) :
    (p.bind k).toOuterMeasure S ≤ p.toOuterMeasure B + e := by
  classical
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
  calc ∑' a, p a * (k a).toOuterMeasure S ≤ ∑' a, (B.indicator p a + p a * e) := by
        refine ENNReal.tsum_le_tsum fun a => ?_
        by_cases ha : a ∈ B
        · rw [Set.indicator_of_mem ha]
          refine le_add_right ?_
          calc p a * (k a).toOuterMeasure S ≤ p a * 1 := by
                refine mul_le_mul' le_rfl ?_
                calc (k a).toOuterMeasure S ≤ (k a).toOuterMeasure Set.univ :=
                      MeasureTheory.measure_mono (Set.subset_univ _)
                  _ = 1 := (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)
            _ = p a := mul_one _
        · rw [Set.indicator_of_notMem ha, zero_add]
          exact mul_le_mul' le_rfl (h a ha)
    _ = ∑' a, B.indicator p a + e := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

lemma out_core (f : ZMod n → Bool → α) (r : Bool → ZMod n → α) (C : Finset (ZMod n)) (hC : C.Nonempty)
    (pr : ZMod n → ZMod n → (Bool × ZMod n) × (Bool × ZMod n)) (T m : ℕ) (thr : ℝ) :
    out f r (core C hC pr T m thr) = (out f r (samples T)).bind fun l =>
      (out f r (checks (pr (best C hC l)) m)).map fun M : ℕ => decide ((M : ℝ) < thr) := by
  unfold core
  rw [out_bind]
  refine congrArg _ (funext fun l => ?_)
  rw [out_bind]
  simp only [out_pure]
  rfl

/-- Members are accepted: some candidate `c ∈ C` is the hidden one. -/
lemma core_accept (f : ZMod n → Bool → α) (r : Bool → ZMod n → α) (C : Finset (ZMod n)) (hC : C.Nonempty)
    (pr : ZMod n → ZMod n → (Bool × ZMod n) × (Bool × ZMod n)) (T m : ℕ) (q : ℝ) (c : ZMod n) (hc : c ∈ C)
    (hf : Hidden f c) (hrate : ∀ c', rate r (pr c') = 1 - R (fun i => f i false) (c - c'))
    (hunion : (C.card : ℝ) * Real.exp (-(3 * T * q / 58)) ≤ 1 / 6) (hm : 32 ≤ q * m) :
    (2 / 3 : ℝ≥0∞) ≤ out f r (core C hC pr T m (3 / 2 * q * m)) true := by
  classical
  apply accept_ge_of_reject_le
  rw [out_core]
  set bad := C.filter fun c' => q ≤ 1 - R (fun i => f i false) (c - c') with hbad
  set B : Set (List (ZMod n × Fin 4)) := ⋃ c' ∈ bad, {l | score l c ≤ score l c'}
  have hB : (out f r (samples T)).toOuterMeasure B ≤ ENNReal.ofReal (1 / 6) := by
    refine le_trans (MeasureTheory.measure_biUnion_finset_le _ _) ?_
    refine le_trans (sum_le_sum fun c' hc' =>
      score_tail f r c c' hf T q (mem_filter.1 hc').2) ?_
    rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hunion
    exact_mod_cast card_filter_le _ _
  refine le_trans (bind_fail_le _ _ B _ (ENNReal.ofReal (1 / 10)) fun l hl => ?_) ?_
  · have hbest := best_spec C hC l
    have hr : rate r (pr (best C hC l)) ≤ q := by
      rw [hrate]
      by_contra hcon
      apply hl
      simp only [B, Set.mem_iUnion]
      exact ⟨best C hC l, mem_filter.2 ⟨hbest.1, (not_le.1 hcon).le⟩, hbest.2 c hc⟩
    rw [PMF.toOuterMeasure_map_apply]
    refine le_trans (le_of_eq (congrArg _ ?_)) (le_trans (checks_upper f r _ m q hr)
      (ENNReal.ofReal_le_ofReal ?_))
    · ext M; simp
    · refine le_trans (Real.exp_le_exp.2 ?_) check_consts.1.le
      linarith
  · refine le_trans (add_le_add hB le_rfl) ?_
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      show (1 / 3 : ℝ≥0∞) = ENNReal.ofReal (1 / 3) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- Far inputs are rejected: every candidate has mismatch rate at least `2q`. -/
lemma core_reject (f : ZMod n → Bool → α) (r : Bool → ZMod n → α) (C : Finset (ZMod n)) (hC : C.Nonempty)
    (pr : ZMod n → ZMod n → (Bool × ZMod n) × (Bool × ZMod n)) (T m : ℕ) (q : ℝ) (hq : 0 ≤ q)
    (hrate : ∀ c' ∈ C, 2 * q ≤ rate r (pr c')) (hm : 32 ≤ q * m) :
    (2 / 3 : ℝ≥0∞) ≤ out f r (core C hC pr T m (3 / 2 * q * m)) false := by
  apply accept_ge_of_reject_le
  rw [out_core]
  refine le_trans (bind_fail_le _ _ ∅ _ (ENNReal.ofReal (1 / 6)) fun l _ => ?_) ?_
  · rw [PMF.toOuterMeasure_map_apply]
    refine le_trans (le_of_eq (congrArg _ ?_)) (le_trans
      (checks_lower f r _ m q hq (hrate _ (best_spec C hC l).1)) (ENNReal.ofReal_le_ofReal ?_))
    · ext M; simp
    · refine le_trans (Real.exp_le_exp.2 ?_) check_consts.2.le
      linarith
  · rw [MeasureTheory.measure_empty, zero_add,
      show (1 / 3 : ℝ≥0∞) = ENNReal.ofReal (1 / 3) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

/-! ## Theorem 1: two palindromes -/

/-- The candidate axes: odd `c` with `c + 3 ≤ n`. -/
def axes (n : ℕ) : Finset (ZMod n) :=
  ((range n).filter fun c => c % 2 = 1 ∧ c + 3 ≤ n).image (Nat.cast : ℕ → ZMod n)

/-- Number of samples of Theorem 1. -/
noncomputable def T1 (n : ℕ) (ε : ℝ) : ℕ := ⌈58 * Real.log (3 * n) / (3 * ε)⌉₊

/-- Number of checked positions of Theorem 1. -/
noncomputable def m1 (ε : ℝ) : ℕ := ⌈32 / ε⌉₊

/-- The tester of Theorem 1. It depends on `n` and `ε` only. It rejects if `n` is odd or `n < 4`. -/
noncomputable def palTester (α : Type) [DecidableEq α] (n : ℕ) [NeZero n] (ε : ℝ) :
    Prog (Qr n) (Ans n α) Bool :=
  if h : (axes n).Nonempty ∧ Even n then
    core (axes n) h.1 (fun c i => ((false, i), (false, c - i))) (T1 n ε) (m1 ε) (3 / 2 * ε * m1 ε)
  else .pure false

/-- The oracle of Theorem 1: `f(i, 0) = x i` and `f(i, 1) = x (-i)`. -/
def oracle1 (x : ZMod n → α) (i : ZMod n) (b : Bool) : α := x (if b then -i else i)

/-- Output law of the tester of Theorem 1 on the input `x`. -/
noncomputable def palLaw (x : ZMod n → α) (ε : ℝ) : PMF Bool :=
  out (oracle1 x) (fun _ => x) (palTester α n ε)

/-- `x` belongs to `L_REV`. -/
def Member (x : ZMod n → α) : Prop := LRev n fun i => x (i : ZMod n)

/-- `x` differs from every word of `L_REV` of length `n` in at least `εn` positions. -/
def Far (ε : ℝ) (x : ZMod n → α) : Prop :=
  ∀ y : ZMod n → α, Member y → ε * n ≤ (univ.filter fun i => x i ≠ y i).card

lemma axes_card (n : ℕ) : ((axes n).card : ℝ) ≤ n / 2 := by
  have h1 : (axes n).card ≤ ((range n).filter fun c => c % 2 = 1 ∧ c + 3 ≤ n).card := card_image_le
  have h2 : ((range n).filter fun c => c % 2 = 1 ∧ c + 3 ≤ n).card ≤ n / 2 := by
    have : ((range n).filter fun c => c % 2 = 1 ∧ c + 3 ≤ n) ⊆ (range (n / 2)).image fun j => 2 * j + 1 := by
      intro c hc
      rw [mem_filter] at hc
      exact mem_image.2 ⟨c / 2, mem_range.2 (by omega), by omega⟩
    exact (card_le_card this).trans (card_image_le.trans (card_range _).le)
  have h3 : 2 * (axes n).card ≤ n := by omega
  rw [le_div_iff₀ (by norm_num)]
  exact_mod_cast (by omega : (axes n).card * 2 ≤ n)

/-- Member inputs are symmetric about a candidate axis (Lemma 1(a)). -/
lemma member_iff (x : ZMod n → α) (hn : Even n) :
    Member x ↔ ∃ c, c % 2 = 1 ∧ c + 3 ≤ n ∧ ∀ i : ZMod n, x i = x ((c : ZMod n) - i) := by
  unfold Member
  rw [lrev_iff_axis n hn]
  refine exists_congr fun c => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [axisSym_iff_zmod]
  simp only [ZMod.natCast_zmod_val]

lemma mem_axes {c : ℕ} (h1 : c % 2 = 1) (h2 : c + 3 ≤ n) : (c : ZMod n) ∈ axes n :=
  mem_image.2 ⟨c, mem_filter.2 ⟨mem_range.2 (by omega), h1, h2⟩, rfl⟩

lemma hidden_reflect (x : ZMod n → α) (c : ZMod n) (hx : ∀ i, x i = x (c - i)) : Hidden (oracle1 x) c := by
  intro v k
  have := dft_reflect c k x hx v
  simpa [coef, oracle1] using this

lemma rate_reflect (x : ZMod n → α) (c c' : ZMod n) (hx : ∀ i, x i = x (c - i)) :
    rate (fun _ => x) (fun i => ((false, i), (false, c' - i))) = 1 - R x (c - c') := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  unfold rate R
  simp only
  rw [mismatch_shift_axis c c' x hx]
  have := card_filter_add_card_filter_not (s := (univ : Finset (ZMod n)))
    (p := fun a => x a = x (a + (c - c')))
  rw [card_univ, ZMod.card] at this
  have h : ((univ.filter fun a => x a = x (a + (c - c'))).card : ℝ) +
      (univ.filter fun a => x a ≠ x (a + (c - c'))).card = n := by exact_mod_cast this
  field_simp
  linarith

lemma m1_spec (ε : ℝ) (hε : 0 < ε) : 32 ≤ ε * m1 ε := by
  have h : 32 / ε ≤ m1 ε := Nat.le_ceil _
  rw [div_le_iff₀ hε] at h
  linarith

/-- Lemma 1(b) as a distance: some word symmetric about `c` differs from `x` in at most half of the
mismatched positions. -/
lemma exists_sym_near (x : ZMod n → α) (c : ZMod n) :
    ∃ y : ZMod n → α, (∀ i, y i = y (c - i)) ∧
      2 * (univ.filter fun i => x i ≠ y i).card ≤ (univ.filter fun i => x i ≠ x (c - i)).card := by
  refine ⟨fun i => if i.val ≤ (c - i).val then x i else x (c - i), fun i => ?_, ?_⟩
  · simp only [sub_sub_cancel]
    rcases lt_trichotomy i.val (c - i).val with h | h | h
    · rw [if_pos h.le, if_neg (by omega)]
    · have e : c - i = i := (ZMod.val_injective n h).symm
      rw [e]
    · rw [if_neg (by omega), if_pos h.le]
  · set D := univ.filter fun i => x i ≠ if i.val ≤ (c - i).val then x i else x (c - i) with hD
    have hmem : ∀ i ∈ D, (c - i).val < i.val ∧ x i ≠ x (c - i) := by
      intro i hi
      rw [hD, mem_filter] at hi
      by_cases h : i.val ≤ (c - i).val
      · exact absurd (by rw [if_pos h]) hi.2
      · exact ⟨not_le.1 h, by rw [if_neg h] at hi; exact hi.2⟩
    have hdisj : Disjoint D (D.image fun i => c - i) := by
      rw [disjoint_left]
      intro a ha ha'
      obtain ⟨b, hb, rfl⟩ := mem_image.1 ha'
      have h1 := (hmem _ ha).1
      have h2 := (hmem _ hb).1
      rw [sub_sub_cancel] at h1
      omega
    have hsub : D ∪ D.image (fun i => c - i) ⊆ univ.filter fun i => x i ≠ x (c - i) := by
      intro a ha
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rcases mem_union.1 ha with h | h
      · exact (hmem a h).2
      · obtain ⟨b, hb, rfl⟩ := mem_image.1 h
        rw [sub_sub_cancel]
        exact (hmem b hb).2.symm
    have hcard := card_le_card hsub
    rw [card_union_of_disjoint hdisj,
      card_image_of_injective _ (fun a b h => sub_right_injective h)] at hcard
    omega

/-- **Theorem 1.** For every finite alphabet, every `n` and every `ε > 0`, the program `palTester α n ε`
accepts every word of `L_REV` with probability at least `2/3`, rejects every word that is `ε`-far from
`L_REV` with probability at least `2/3`, and makes at most `T + 2m` quantum queries on every run, where
`T = ⌈58 ln(3n) / (3ε)⌉` and `m = ⌈32/ε⌉`. -/
theorem two_palindrome_tester (ε : ℝ) (hε : 0 < ε) :
    (∀ x : ZMod n → α, Member x → (2 / 3 : ℝ≥0∞) ≤ palLaw x ε true) ∧
    (∀ x : ZMod n → α, Far ε x → (2 / 3 : ℝ≥0∞) ≤ palLaw x ε false) ∧
    Prog.CostLE qcost (palTester α n ε) (T1 n ε + 2 * m1 ε) := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_⟩
  · have hev : Even n := by
      obtain ⟨p, q, -, -, h, -⟩ := hx
      exact ⟨p + q, by omega⟩
    obtain ⟨c, hc1, hc2, hs⟩ := (member_iff x hev).1 hx
    have h : (axes n).Nonempty ∧ Even n := ⟨⟨_, mem_axes hc1 hc2⟩, hev⟩
    unfold palLaw palTester
    rw [dif_pos h]
    refine core_accept _ _ _ _ _ _ _ ε c (mem_axes hc1 hc2) (hidden_reflect x _ hs)
      (fun c' => ?_) ?_ (m1_spec ε hε)
    · rw [rate_reflect x _ c' hs]
      rfl
    · refine le_trans (mul_le_mul_of_nonneg_right (axes_card n) (Real.exp_pos _).le) ?_
      exact union_const n hn0 ε _ hε (Nat.le_ceil _)
  · unfold palLaw palTester
    split_ifs with h
    · refine core_reject _ _ _ _ _ _ _ ε hε.le (fun c' hc' => ?_) (m1_spec ε hε)
      obtain ⟨c, hc, rfl⟩ := mem_image.1 hc'
      rw [mem_filter] at hc
      obtain ⟨y, hy, hcard⟩ := exists_sym_near x (c : ZMod n)
      have hmem : Member y := (member_iff y h.2).2 ⟨c, hc.2.1, hc.2.2, hy⟩
      have h1 := hx y hmem
      have h2 : (2 : ℝ) * (univ.filter fun i => x i ≠ y i).card ≤
          (univ.filter fun i => x i ≠ x ((c : ZMod n) - i)).card := by exact_mod_cast hcard
      unfold rate
      rw [le_div_iff₀ (by exact_mod_cast hn0)]
      simp only
      linarith
    · rw [out_pure]
      simp only [PMF.pure_apply_self]
      exact ENNReal.div_le_of_le_mul (by norm_num)
  · unfold palTester
    split_ifs
    · exact core_cost _ _ _ _ _ _
    · exact Prog.CostLE.pure _ _

/-! ## Theorem 2: cyclic shifts -/

/-- Number of samples of Theorem 2. -/
noncomputable def T2 (n : ℕ) (ε : ℝ) : ℕ := ⌈116 * Real.log (6 * n) / (3 * ε)⌉₊

/-- Number of checked positions of Theorem 2. -/
noncomputable def m2 (ε : ℝ) : ℕ := ⌈64 / ε⌉₊

/-- The tester of Theorem 2; string `false` is `x`, string `true` is `y`. It depends on `n` and `ε` only. -/
noncomputable def shiftTester (α : Type) [DecidableEq α] (n : ℕ) [NeZero n] (ε : ℝ) :
    Prog (Qr n) (Ans n α) Bool :=
  core univ univ_nonempty (fun s i => ((true, i), (false, i + s))) (T2 n ε) (m2 ε) (3 / 4 * ε * m2 ε)

/-- The oracle of Theorem 2: `f(i, 0) = x i` and `f(i, 1) = y i`. -/
def oracle2 (x y : ZMod n → α) (i : ZMod n) (b : Bool) : α := if b then y i else x i

/-- Output law of the tester of Theorem 2 on the inputs `x`, `y`. -/
noncomputable def shiftLaw (x y : ZMod n → α) (ε : ℝ) : PMF Bool :=
  out (oracle2 x y) (fun b i => oracle2 x y i b) (shiftTester α n ε)

/-- **Theorem 2.** For every finite alphabet, every `n` and every `ε > 0`, the program `shiftTester α n ε`
accepts, with probability at least `2/3`, every pair with `y i = x (i + s)` for some `s`; rejects, with
probability at least `2/3`, every pair where `y` differs from each cyclic shift of `x` in at least `εn`
positions; and makes at most `T + 2m` quantum queries on every run, where `T = ⌈116 ln(6n) / (3ε)⌉` and
`m = ⌈64/ε⌉`. -/
theorem cyclic_shift_tester (ε : ℝ) (hε : 0 < ε) :
    (∀ x y : ZMod n → α, (∃ s, ∀ i, y i = x (i + s)) → (2 / 3 : ℝ≥0∞) ≤ shiftLaw x y ε true) ∧
    (∀ x y : ZMod n → α, (∀ s, ε * n ≤ (univ.filter fun i => y i ≠ x (i + s)).card) →
      (2 / 3 : ℝ≥0∞) ≤ shiftLaw x y ε false) ∧
    Prog.CostLE qcost (shiftTester α n ε) (T2 n ε + 2 * m2 ε) := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  have hm : 32 ≤ ε / 2 * m2 ε := by
    have h : 64 / ε ≤ m2 ε := Nat.le_ceil _
    rw [div_le_iff₀ hε] at h
    linarith
  have hthr : (3 / 4 * ε * m2 ε : ℝ) = 3 / 2 * (ε / 2) * m2 ε := by ring
  refine ⟨fun x y ⟨s, hs⟩ => ?_, fun x y hfar => ?_, core_cost _ _ _ _ _ _⟩
  · unfold shiftLaw shiftTester
    rw [hthr]
    refine core_accept _ _ _ _ _ _ _ (ε / 2) s (mem_univ _) (fun v k => ?_) (fun s' => ?_) ?_ hm
    · have := dft_shift s k x y hs v
      simpa [coef, oracle2] using this
    · unfold rate R
      simp only [oracle2, if_true, Bool.false_eq_true, if_false]
      rw [mismatch_shift_cyclic s s' x y hs]
      have e : (univ.filter fun i => x (i + s) ≠ x (i + s')).card =
          (univ.filter fun a => ¬ x a = x (a + (s' - s))).card := by
        refine card_equiv (Equiv.addRight s) fun i => ?_
        simp only [mem_filter, mem_univ, true_and, Equiv.coe_addRight]
        rw [show i + s + (s' - s) = i + s' by ring]
      have hR : (univ.filter fun a => x a = x (a + (s - s'))).card =
          (univ.filter fun a => x a = x (a + (s' - s))).card := by
        refine card_equiv (Equiv.addRight (s - s')) fun i => ?_
        simp only [mem_filter, mem_univ, true_and, Equiv.coe_addRight]
        rw [show i + (s - s') + (s' - s) = i by ring, eq_comm]
      have := card_filter_add_card_filter_not (s := (univ : Finset (ZMod n)))
        (p := fun a => x a = x (a + (s' - s)))
      rw [card_univ, ZMod.card] at this
      rw [e, hR]
      have h : ((univ.filter fun a => x a = x (a + (s' - s))).card : ℝ) +
          (univ.filter fun a => ¬ x a = x (a + (s' - s))).card = n := by exact_mod_cast this
      field_simp
      linarith
    · rw [card_univ, ZMod.card]
      have h := union_const_shift n hn0 ε (T2 n ε) hε (Nat.le_ceil _)
      rwa [show (3 * (T2 n ε : ℝ) * (ε / 2) / 58) = 3 * T2 n ε * ε / 116 by ring]
  · unfold shiftLaw shiftTester
    rw [hthr]
    refine core_reject _ _ _ _ _ _ _ (ε / 2) (by positivity) (fun s _ => ?_) hm
    unfold rate
    rw [le_div_iff₀ (by exact_mod_cast hn0)]
    simp only [oracle2, if_true, Bool.false_eq_true, if_false]
    have := hfar s
    linarith

/-- Every run of the tester of Theorem 1 makes at most `T + 2m` queries. -/
theorem two_palindrome_queries (x : ZMod n → α) (ε : ℝ) (hε : 0 < ε) :
    ∀ o ∈ ((palTester α n ε).eval (ans (oracle1 x) fun _ => x) qcost).support, o.2 ≤ T1 n ε + 2 * m1 ε :=
  Prog.cost_le_of_mem_support _ _ (two_palindrome_tester ε hε).2.2

/-- Every run of the tester of Theorem 2 makes at most `T + 2m` queries. -/
theorem cyclic_shift_queries (x y : ZMod n → α) (ε : ℝ) (hε : 0 < ε) :
    ∀ o ∈ ((shiftTester α n ε).eval (ans (oracle2 x y) fun b i => oracle2 x y i b) qcost).support,
      o.2 ≤ T2 n ε + 2 * m2 ε :=
  Prog.cost_le_of_mem_support _ _ (cyclic_shift_tester ε hε).2.2

end PalinTest
