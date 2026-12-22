import Mathlib
import Targets.QModel
import Units.T12_Circ

/-!
# Norm preservation of well-formed circuits

Every well-formed instruction preserves the sum of squared moduli of the amplitudes, hence so does
the run of a well-formed circuit, and the outcome probabilities of any register sum to one.
-/

namespace U03W3
open Targets
open scoped Classical

variable {n m l : ℕ}

theorem flip_invol (i : Fin n) : Function.Involutive (fun b : Bits n => Function.update b i (!b i)) := by
  intro b
  funext q
  by_cases h : q = i
  · subst h; simp
  · simp [Function.update_of_ne h]

/-- Sums over bit strings split along one qubit. -/
theorem sum_split (i : Fin n) (F : Bits n → ℝ) :
    ∑ b, F b = ∑ b, (if b i = false then F b + F (Function.update b i true) else 0) := by
  let e := (flip_invol i).toPerm
  have h1 : ∑ b : Bits n, (if b i = true then F b else 0) =
      ∑ b : Bits n, (if b i = false then F (Function.update b i true) else 0) := by
    rw [← Equiv.sum_comp e (fun b : Bits n => if b i = true then F b else 0)]
    refine Finset.sum_congr rfl fun b _ => ?_
    have : e b = Function.update b i (!b i) := rfl
    rw [this]
    by_cases hb : b i = true
    · simp [hb]
    · have hb' : b i = false := by simpa using hb
      simp [hb']
  calc ∑ b, F b = ∑ b : Bits n, ((if b i = false then F b else 0) + (if b i = true then F b else 0)) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : b i = true <;> simp [hb]
    _ = _ := by
        rw [Finset.sum_add_distrib, h1, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : b i = false <;> simp [hb]

theorem sq_norm_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

theorem normSq_perm (e : Equiv.Perm (Bits n)) (ψ : Bits n → ℂ) :
    normSq (fun b => ψ (e b)) = normSq ψ := by
  unfold normSq
  exact Equiv.sum_comp e (fun b => ‖ψ b‖ ^ 2)

theorem normSq_apply_perm (O : Bits m → Bits l) (i : Instr n m l) (hi : i.IsPerm) (hw : i.WF)
    (ψ : Bits n → ℂ) : normSq (i.apply O ψ) = normSq ψ := by
  rw [Instr.apply_perm O i hi]
  exact normSq_perm (Function.Involutive.toPerm (i.eff O) (fun b => Instr.eff_eff O i hi hw b)) ψ

theorem normSq_apply_t (O : Bits m → Bits l) (i : Fin n) (ψ : Bits n → ℂ) :
    normSq ((Instr.t i : Instr n m l).apply O ψ) = normSq ψ := by
  unfold normSq
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Instr.apply]
  split_ifs
  · rw [norm_mul, mul_pow]
    have : ‖Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [this]; ring
  · simp

theorem sq_pair_h (a b : ℂ) :
    ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (a + b)‖ ^ 2 + ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (a + (-1) * b)‖ ^ 2 =
      ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have h2 : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [norm_mul, norm_mul, mul_pow, mul_pow, h2, sq_norm_re_im, sq_norm_re_im, sq_norm_re_im, sq_norm_re_im]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.one_re, Complex.one_im]
  ring

theorem sq_pair_ry (θ : ℝ) (a b : ℂ) :
    ‖(Real.cos θ : ℂ) * a + (Real.sin θ : ℂ) * b‖ ^ 2 +
      ‖(-(Real.sin θ : ℝ) : ℂ) * a + (Real.cos θ : ℂ) * b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [sq_norm_re_im, sq_norm_re_im, sq_norm_re_im, sq_norm_re_im]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.neg_re, Complex.neg_im]
  have := Real.sin_sq_add_cos_sq θ
  linear_combination (a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2) * this

theorem normSq_apply_h (O : Bits m → Bits l) (i : Fin n) (ψ : Bits n → ℂ) :
    normSq ((Instr.h i : Instr n m l).apply O ψ) = normSq ψ := by
  unfold normSq
  rw [sum_split i (fun b => ‖(Instr.h i : Instr n m l).apply O ψ b‖ ^ 2),
    sum_split i (fun b => ‖ψ b‖ ^ 2)]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : b i = false
  · simp only [hb, if_true]
    have e1 : Function.update b i false = b := by
      funext q; by_cases h : q = i
      · subst h; simp [hb]
      · simp [Function.update_of_ne h]
    have e3 : Function.update (Function.update b i true) i false = b := by
      rw [Function.update_idem]; exact e1
    simp only [Instr.apply, hb, e1, e3, Function.update_idem, Function.update_self, ite_true,
      Bool.false_eq_true, ite_false, Bool.true_eq_false]
    have := sq_pair_h (ψ b) (ψ (Function.update b i true))
    simp only [one_mul] at this ⊢
    simpa using this
  · simp [hb]

theorem normSq_apply_ry (O : Bits m → Bits l) (i : Fin n) (θ : ℝ) (ψ : Bits n → ℂ) :
    normSq ((Instr.ry i θ : Instr n m l).apply O ψ) = normSq ψ := by
  unfold normSq
  rw [sum_split i (fun b => ‖(Instr.ry i θ : Instr n m l).apply O ψ b‖ ^ 2),
    sum_split i (fun b => ‖ψ b‖ ^ 2)]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : b i = false
  · simp only [hb, if_true]
    have e1 : Function.update b i false = b := by
      funext q; by_cases h : q = i
      · subst h; simp [hb]
      · simp [Function.update_of_ne h]
    have e3 : Function.update (Function.update b i true) i false = b := by
      rw [Function.update_idem]; exact e1
    simp only [Instr.apply, hb, e1, e3, Function.update_idem, Function.update_self, Bool.false_eq_true,
      ite_false, ite_true]
    exact sq_pair_ry θ (ψ b) (ψ (Function.update b i true))
  · simp [hb]

theorem normSq_apply_cry (O : Bits m → Bits l) (c i : Fin n) (hci : c ≠ i) (θ : ℝ) (ψ : Bits n → ℂ) :
    normSq ((Instr.cry c i θ : Instr n m l).apply O ψ) = normSq ψ := by
  unfold normSq
  rw [sum_split i (fun b => ‖(Instr.cry c i θ : Instr n m l).apply O ψ b‖ ^ 2),
    sum_split i (fun b => ‖ψ b‖ ^ 2)]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : b i = false
  · simp only [hb, ite_true]
    have e1 : Function.update b i false = b := by
      funext q; by_cases h : q = i
      · subst h; simp [hb]
      · simp [Function.update_of_ne h]
    have e2 : Function.update b i true c = b c := Function.update_of_ne hci _ _
    have e3 : Function.update (Function.update b i true) i false = b := by
      rw [Function.update_idem]; exact e1
    by_cases hc : b c = true
    · simp only [Instr.apply, hb, e1, e2, e3, hc, Function.update_idem, Function.update_self,
        Bool.false_eq_true, ite_false, ite_true]
      exact sq_pair_ry θ (ψ b) (ψ (Function.update b i true))
    · simp only [Instr.apply, hb, e1, e2, e3, hc, Function.update_idem, Function.update_self,
        Bool.false_eq_true, ite_false, ite_true]
  · simp [hb]

theorem normSq_apply (O : Bits m → Bits l) (i : Instr n m l) (hw : i.WF) (ψ : Bits n → ℂ) :
    normSq (i.apply O ψ) = normSq ψ := by
  cases i with
  | x j => exact normSq_apply_perm O (Instr.x j) trivial hw ψ
  | h j => exact normSq_apply_h O j ψ
  | t j => exact normSq_apply_t O j ψ
  | cnot j k => exact normSq_apply_perm O (Instr.cnot j k) trivial hw ψ
  | ccx j k q => exact normSq_apply_perm O (Instr.ccx j k q) trivial hw ψ
  | ry j θ => exact normSq_apply_ry O j θ ψ
  | cry c j θ => exact normSq_apply_cry O c j hw θ ψ
  | query inp out => exact normSq_apply_perm O (Instr.query inp out) trivial hw ψ

theorem normSq_run (O : Bits m → Bits l) (C : Circ n m l) (hC : ∀ i ∈ C, i.WF) (ψ : Bits n → ℂ) :
    normSq (run O C ψ) = normSq ψ := by
  induction C generalizing ψ with
  | nil => rfl
  | cons i C ih =>
    show normSq (run O C (i.apply O ψ)) = _
    rw [ih (fun j hj => hC j (List.mem_cons_of_mem _ hj)), normSq_apply O i (hC i (List.mem_cons_self))]

theorem normSq_basis (b : Bits n) : normSq (basis b) = 1 := by
  unfold normSq basis
  rw [Finset.sum_eq_single b]
  · simp
  · intro c _ hc; simp [hc]
  · intro h; exact absurd (Finset.mem_univ b) h

theorem sum_outProb {k : ℕ} (O : Bits m → Bits l) (C : Circ n m l) (hC : ∀ i ∈ C, i.WF)
    (out : Fin k → Fin n) : ∑ w : Bits k, outProb O C out w = 1 := by
  have h := normSq_run O C hC (basis (fun _ => false))
  rw [normSq_basis] at h
  unfold outProb
  rw [Finset.sum_comm]
  rw [← h]
  unfold normSq
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single (fun j => b (out j))]
  · simp
  · intro w _ hw
    have : ¬ ∀ j, b (out j) = w j := fun hh => hw (funext fun j => (hh j).symm)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

end U03W3
