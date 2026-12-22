import Mathlib
import U08W2_Model
import U08W2_Arith
import U08W2_Ts

/-!
# Main results: a classical program with computed cost for square roots modulo a prime

The program `tonelliShanks p z` of `U08W2_Ts` computes, in register `5`, a square root modulo the odd
prime `p` of the residue in register `0`, given a quadratic nonresidue `z`. Its cost in bit operations is
at most `1300 * (size p)^4`. The quadratic nonresidues make up exactly half of the nonzero residues.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace U08W2

open Classical in
/-- Among the residues `1, ..., p - 1` modulo an odd prime `p`, exactly `(p - 1) / 2` are not squares. -/
theorem nonresidues_count {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ((Finset.Ico 1 p).filter (fun z : ℕ => ¬ IsSquare (z : ZMod p))).card = (p - 1) / 2 := by
  haveI := Fact.mk hp
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hsum := quadraticChar_sum_zero hchar
  have h1 : ∑ x : ZMod p, (quadraticChar (ZMod p) x : ℤ) =
      ((Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ IsSquare x)).card : ℤ) -
      ((Finset.univ.filter (fun x : ZMod p => ¬ IsSquare x)).card : ℤ) := by
    rw [Finset.card_filter, Finset.card_filter]
    push_cast
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h0 : x = 0
    · subst h0; simp
    · by_cases hs : IsSquare x
      · simp [h0, hs, (quadraticChar_one_iff_isSquare h0).2 hs]
      · simp [h0, hs, quadraticChar_neg_one_iff_not_isSquare.2 hs]
  have h2 : (Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ IsSquare x)).card +
      (Finset.univ.filter (fun x : ZMod p => ¬ IsSquare x)).card + 1 = p := by
    suffices h : (Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ IsSquare x)).card +
        (Finset.univ.filter (fun x : ZMod p => ¬ IsSquare x)).card + 1 =
        (Finset.univ : Finset (ZMod p)).card from h.trans ((Finset.card_univ).trans (ZMod.card p))
    rw [Finset.card_filter, Finset.card_filter, Finset.card_eq_sum_ones]
    have : ∀ x : ZMod p, (1 : ℕ) = (if x ≠ 0 ∧ IsSquare x then 1 else 0) + (if ¬ IsSquare x then 1 else 0) +
        (if x = 0 then 1 else 0) := by
      intro x
      by_cases h0 : x = 0
      · subst h0; simp
      · by_cases hs : IsSquare x <;> simp [h0, hs]
    rw [Finset.sum_congr rfl (fun x _ => this x), Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp
  have hcard : ((Finset.Ico 1 p).filter (fun z : ℕ => ¬ IsSquare (z : ZMod p))).card =
      (Finset.univ.filter (fun x : ZMod p => ¬ IsSquare x)).card := by
    refine Finset.card_bij (fun z _ => (z : ZMod p)) ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_univ, true_and] at hz ⊢
      exact hz.2
    · intro z1 hz1 z2 hz2 h
      simp only [Finset.mem_filter, Finset.mem_Ico] at hz1 hz2
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hz1.1.2, Nat.mod_eq_of_lt hz2.1.2] at h
      exact h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hx0 : x ≠ 0 := by rintro rfl; exact hx ⟨0, by simp⟩
      refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
      simp only [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨?_, ZMod.val_lt x⟩, by rw [ZMod.natCast_zmod_val]; exact hx⟩
      exact Nat.pos_of_ne_zero (fun h => hx0 ((ZMod.val_eq_zero x).1 h))
  rw [hsum] at h1
  have key : (Finset.univ.filter (fun x : ZMod p => ¬ IsSquare x)).card = (p - 1) / 2 := by omega
  convert hcard.trans key


/-- The step price `K p` is at most `32 * (size p)^2` for `p ≥ 3`. -/
theorem K_le {p : ℕ} (hp : 3 ≤ p) : K p ≤ 32 * Nat.size p ^ 2 := by
  have h2 : 2 ≤ Nat.size p := by
    by_contra h
    have : Nat.size p ≤ 1 := by omega
    have := Nat.size_le.1 this
    omega
  unfold K
  nlinarith

/-- Correctness of the program: the register `5` holds a square root of `a` modulo `p`. -/
theorem tonelliShanks_correct {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (a z : ℕ)
    (ha : IsSquare (a : ZMod p)) (ha0 : (a : ZMod p) ≠ 0) (hz : ¬ IsSquare (z : ZMod p)) :
    (((tonelliShanks p z).exec (initStore a) 5 : ℕ) : ZMod p) ^ 2 = a := by
  haveI := Fact.mk hp
  exact (tonelliShanks_spec hp2 a z ha ha0 hz).1

/-- Cost of the program: at most `1300 * (size p)^4` bit operations, for a residue `a < p`. -/
theorem tonelliShanks_cost {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (a z : ℕ) (halt : a < p)
    (ha : IsSquare (a : ZMod p)) (ha0 : (a : ZMod p) ≠ 0) (hz : ¬ IsSquare (z : ZMod p)) :
    (tonelliShanks p z).cost (initStore a) ≤ 1300 * Nat.size p ^ 4 := by
  haveI := Fact.mk hp
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have h := (tonelliShanks_spec hp2 a z ha ha0 hz).2 halt
  have hk := K_le hp3
  have h2 : 2 ≤ Nat.size p := by
    by_contra h
    have : Nat.size p ≤ 1 := by omega
    have := Nat.size_le.1 this
    omega
  set l := Nat.size p with hl
  set k := K p with hk'
  have e1 : l ^ 2 * k ≤ l ^ 2 * (32 * l ^ 2) := Nat.mul_le_mul_left _ hk
  have e2 : l * k ≤ l * (32 * l ^ 2) := Nat.mul_le_mul_left _ hk
  have e3 : l ^ 3 ≤ l ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have e4 : l ^ 2 ≤ l ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have e5 : l ≤ l ^ 4 := by calc l = l ^ 1 := (pow_one l).symm
      _ ≤ l ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have e6 : 1 ≤ l ^ 4 := Nat.one_le_pow _ _ (by omega)
  nlinarith [h, e1, e2, e3, e4, e5, e6, hk]

/-! ### Non-vacuity and a failing case -/

theorem prime_13 : Nat.Prime 13 := by norm_num

/-- `10` is a nonzero square modulo `13` and `2` is a nonresidue. -/
theorem hyps_13 : IsSquare ((10 : ℕ) : ZMod 13) ∧ ((10 : ℕ) : ZMod 13) ≠ 0 ∧
    ¬ IsSquare ((2 : ℕ) : ZMod 13) := by
  refine ⟨⟨6, by decide⟩, by decide, ?_⟩
  rw [isSquare_iff_exists_sq]
  decide

/-- `4` is a square modulo `13`: the coin used in the failing case is a residue. -/
theorem square_4_13 : IsSquare ((4 : ℕ) : ZMod 13) := ⟨2, by decide⟩

/-- Evaluation of the program for `p = 13`, `a = 10`, coin `z = 2`: the root register holds `7`. -/
theorem eval_13 : (tonelliShanks 13 2).exec (initStore 10) 5 = 7 := by decide +kernel

/-- Instance of correctness: `7^2 = 10` modulo `13`, obtained from the theorem. -/
theorem nonvac_correct :
    (((tonelliShanks 13 2).exec (initStore 10) 5 : ℕ) : ZMod 13) ^ 2 = ((10 : ℕ) : ZMod 13) :=
  tonelliShanks_correct prime_13 (by norm_num) 10 2 hyps_13.1 hyps_13.2.1 hyps_13.2.2

/-- Direct evaluation: the output squared is `10` modulo `13`. -/
theorem nonvac_eval : ((tonelliShanks 13 2).exec (initStore 10) 5) ^ 2 % 13 = 10 := by decide +kernel

/-- Failing case: with the residue `4` as coin the output does not square to `10` modulo `13`. -/
theorem fail_case : ((tonelliShanks 13 4).exec (initStore 10) 5) ^ 2 % 13 ≠ 10 := by decide +kernel

/-- The failing case in the form of the statement: the conclusion fails when the coin is a residue. -/
theorem fail_case_zmod :
    ¬ ((((tonelliShanks 13 4).exec (initStore 10) 5 : ℕ) : ZMod 13) ^ 2 = ((10 : ℕ) : ZMod 13)) := by
  intro h
  have h2 : ((((tonelliShanks 13 4).exec (initStore 10) 5) ^ 2 : ℕ) : ZMod 13) = ((10 : ℕ) : ZMod 13) := by
    push_cast; exact h
  rw [ZMod.natCast_eq_natCast_iff'] at h2
  exact fail_case h2

/-- The run is not free: its cost is positive (it is `1185`). -/
theorem cost_pos_13 : 0 < (tonelliShanks 13 2).cost (initStore 10) := by decide +kernel

/-- The cost of the concrete run is `1185`, within the bound `1300 * (size 13)^4`. -/
theorem cost_13 : (tonelliShanks 13 2).cost (initStore 10) = 1185 := by decide +kernel

/-- Instance of the cost theorem. -/
theorem nonvac_cost : (tonelliShanks 13 2).cost (initStore 10) ≤ 1300 * Nat.size 13 ^ 4 :=
  tonelliShanks_cost prime_13 (by norm_num) 10 2 (by norm_num) hyps_13.1 hyps_13.2.1 hyps_13.2.2

open Classical in
/-- Instance of the count: among `1, ..., 12` exactly `6` are nonresidues modulo `13`. -/
theorem nonvac_count : ((Finset.Ico 1 13).filter (fun z : ℕ => ¬ IsSquare (z : ZMod 13))).card = 6 := by
  have h := nonresidues_count prime_13 (by norm_num)
  have h6 : (13 - 1) / 2 = 6 := by norm_num
  rw [h6] at h
  convert h

/-- Concrete instance for `powMod`: `3^5 mod 13 = 9`. -/
theorem nonvac_powMod : (powMod 13 13 14 5).exec (Function.update (Function.update (initStore 0) 13 3) 14 5) 5 = 9 := by
  decide +kernel

end U08W2
