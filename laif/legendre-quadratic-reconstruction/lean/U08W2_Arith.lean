import Mathlib
import U08W2_Model

/-!
# Modular arithmetic programs and their costs

Generic cost bound for expressions whose operands stay small, the primitive modular multiplication,
and the square-and-multiply program `powMod` with its correctness and cost.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace U08W2

/-- Number of nodes of an expression. -/
def Expr.nodes : Expr → ℕ
  | .var _ => 1
  | .const _ => 1
  | .add e f => e.nodes + f.nodes + 1
  | .sub e f => e.nodes + f.nodes + 1
  | .mul e f => e.nodes + f.nodes + 1
  | .div e f => e.nodes + f.nodes + 1
  | .mod e f => e.nodes + f.nodes + 1
  | .lt e f => e.nodes + f.nodes + 1
  | .eqz e => e.nodes + 1

/-- All operands of all operations of `e` on the store `s` are below `2^L`. -/
def Expr.Small (L : ℕ) : Expr → Store → Prop
  | .var _, _ => True
  | .const _, _ => True
  | .add e f, s => e.Small L s ∧ f.Small L s ∧ e.eval s < 2 ^ L ∧ f.eval s < 2 ^ L
  | .sub e f, s => e.Small L s ∧ f.Small L s ∧ e.eval s < 2 ^ L ∧ f.eval s < 2 ^ L
  | .mul e f, s => e.Small L s ∧ f.Small L s ∧ e.eval s < 2 ^ L ∧ f.eval s < 2 ^ L
  | .div e f, s => e.Small L s ∧ f.Small L s ∧ e.eval s < 2 ^ L ∧ f.eval s < 2 ^ L
  | .mod e f, s => e.Small L s ∧ f.Small L s ∧ e.eval s < 2 ^ L ∧ f.eval s < 2 ^ L
  | .lt e f, s => e.Small L s ∧ f.Small L s ∧ e.eval s < 2 ^ L ∧ f.eval s < 2 ^ L
  | .eqz e, s => e.Small L s ∧ e.eval s < 2 ^ L

/-- An expression with small operands costs at most `nodes * (L+1)^2`. -/
theorem Expr.cost_le {L : ℕ} (e : Expr) (s : Store) (h : e.Small L s) :
    e.cost s ≤ e.nodes * (L + 1) ^ 2 := by
  have hpos : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  induction e with
  | var i => simp [Expr.cost, Expr.nodes, hpos]
  | const n => simp [Expr.cost, Expr.nodes, hpos]
  | eqz e ih =>
    obtain ⟨h1, h2⟩ := h
    have := ih h1
    have h3 : Nat.size (e.eval s) ≤ L := Nat.size_le.2 h2
    simp only [Expr.cost, Expr.nodes]
    nlinarith
  | add e f ihe ihf =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    have := ihe h1; have := ihf h2; have := (cost_modmul_le h3 h4).1
    simp only [Expr.cost, Expr.nodes]; nlinarith
  | sub e f ihe ihf =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    have := ihe h1; have := ihf h2; have := (cost_modmul_le h3 h4).1
    simp only [Expr.cost, Expr.nodes]; nlinarith
  | lt e f ihe ihf =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    have := ihe h1; have := ihf h2; have := (cost_modmul_le h3 h4).1
    simp only [Expr.cost, Expr.nodes]; nlinarith
  | mul e f ihe ihf =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    have := ihe h1; have := ihf h2; have := (cost_modmul_le h3 h4).2
    simp only [Expr.cost, Expr.nodes]; nlinarith
  | div e f ihe ihf =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    have := ihe h1; have := ihf h2; have := (cost_modmul_le h3 h4).2
    simp only [Expr.cost, Expr.nodes]; nlinarith
  | mod e f ihe ihf =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    have := ihe h1; have := ihf h2; have := (cost_modmul_le h3 h4).2
    simp only [Expr.cost, Expr.nodes]; nlinarith

/-- Price bound of a primitive step with at most five nodes on residues modulo `p`. -/
def K (p : ℕ) : ℕ := 5 * (2 * Nat.size p + 1) ^ 2

theorem K_pos (p : ℕ) : 1 ≤ K p := by unfold K; have := Nat.one_le_pow 2 (2 * Nat.size p + 1) (by omega); omega

theorem set_cost_le {p : ℕ} (i : ℕ) (e : Expr) (s : Store) (hn : e.nodes ≤ 5)
    (h : e.Small (2 * Nat.size p) s) : (Cmd.set i e).cost s ≤ K p := by
  have := e.cost_le s h
  simp only [cost_set, K]
  calc e.cost s ≤ e.nodes * (2 * Nat.size p + 1) ^ 2 := this
    _ ≤ 5 * (2 * Nat.size p + 1) ^ 2 := Nat.mul_le_mul_right _ hn

theorem expr_cost_le {p : ℕ} (e : Expr) (s : Store) (hn : e.nodes ≤ 5)
    (h : e.Small (2 * Nat.size p) s) : e.cost s ≤ K p := by
  have := e.cost_le s h
  simp only [K]
  calc e.cost s ≤ e.nodes * (2 * Nat.size p + 1) ^ 2 := this
    _ ≤ 5 * (2 * Nat.size p + 1) ^ 2 := Nat.mul_le_mul_right _ hn

theorem lt_L {p x : ℕ} (h : x ≤ p) : x < 2 ^ (2 * Nat.size p) := by
  have := Nat.lt_size_self p
  have h2 : 2 ^ Nat.size p ≤ 2 ^ (2 * Nat.size p) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

theorem lt_L2 {p x : ℕ} (h : x ≤ p ^ 2) : x < 2 ^ (2 * Nat.size p) := by
  have := Nat.lt_size_self p
  calc x ≤ p ^ 2 := h
    _ < (2 ^ Nat.size p) ^ 2 := Nat.pow_lt_pow_left this (by omega)
    _ = 2 ^ (2 * Nat.size p) := by rw [← pow_mul, mul_comm]

/-- All registers below `32` hold residues. -/
def G (p : ℕ) (s : Store) : Prop := ∀ i, i < 32 → s i < p

theorem G_update {p : ℕ} {s : Store} (h : G p s) (i v : ℕ) (hv : v < p) :
    G p (Function.update s i v) := by
  intro j hj
  by_cases e : j = i
  · subst e; simpa using hv
  · simpa [Function.update_of_ne e] using h j hj

/-- Modular multiplication `t := x * y mod p`. -/
def mulmod (p x y t : ℕ) : Cmd := .set t (.mod (.mul (.var x) (.var y)) (.const p))

theorem exec_mulmod (p x y t : ℕ) (s : Store) :
    (mulmod p x y t).exec s = Function.update s t (s x * s y % p) := rfl

theorem cost_mulmod_le {p x y t : ℕ} {s : Store} (hp : 2 ≤ p) (hx : s x < p) (hy : s y < p) :
    (mulmod p x y t).cost s ≤ K p := by
  apply set_cost_le
  · simp [Expr.nodes]
  · simp only [Expr.Small, Expr.eval, true_and]
    refine ⟨⟨lt_L hx.le, lt_L hy.le⟩, lt_L2 ?_, lt_L (by omega)⟩
    nlinarith


theorem size_div_two_lt {n : ℕ} (h : 0 < n) : Nat.size (n / 2) < Nat.size n := by
  have hn := Nat.lt_size_self n
  have hs : 0 < Nat.size n := Nat.size_pos.2 h
  rw [← Nat.succ_le_iff, Nat.succ_le_iff.symm.symm]
  have : n / 2 < 2 ^ (Nat.size n - 1) := by
    have : 2 ^ Nat.size n = 2 * 2 ^ (Nat.size n - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  have := Nat.size_le.2 this
  omega

/-- One pass of square and multiply. -/
def powBody (p B E R : ℕ) : Cmd :=
  .seq (.ite (.mod (.var E) (.const 2)) (mulmod p R B R) .skip)
    (.seq (mulmod p B B B) (.set E (.div (.var E) (.const 2))))

/-- Square and multiply with a given fuel: `R := B ^ E mod p`. -/
def powModF (F p B E R : ℕ) : Cmd :=
  .seq (.set R (.const 1)) (.loop F (.lt (.const 0) (.var E)) (powBody p B E R))

theorem powBody_exec (p B E R : ℕ) (hBE : B ≠ E) (hBR : B ≠ R) (hER : E ≠ R) (s : Store) :
    (powBody p B E R).exec s R = (if s E % 2 ≠ 0 then s R * s B % p else s R) ∧
    (powBody p B E R).exec s B = s B * s B % p ∧
    (powBody p B E R).exec s E = s E / 2 ∧
    ∀ j, j ≠ B → j ≠ E → j ≠ R → (powBody p B E R).exec s j = s j := by
  by_cases h : s E % 2 = 0
  · have hg : (Expr.mod (.var E) (.const 2)).eval s = 0 := by simpa [Expr.eval] using h
    simp [powBody, exec_seq, exec_ite_neg hg, exec_mulmod, hBE, hBR, hER, hBE.symm, hBR.symm,
      hER.symm, h, Function.update_apply, Expr.eval]
    intro j h1 h2 h3; simp [h1, h2, h3]
  · have hg : (Expr.mod (.var E) (.const 2)).eval s ≠ 0 := by simpa [Expr.eval] using h
    simp [powBody, exec_seq, exec_ite_pos hg, exec_mulmod, hBE, hBR, hER, hBE.symm, hBR.symm,
      hER.symm, h, Function.update_apply, Expr.eval]
    intro j h1 h2 h3; simp [h1, h2, h3]

theorem powBody_cost_le {p B E R : ℕ} (hp : 2 ≤ p) (hBE : B ≠ E) (hBR : B ≠ R) (hER : E ≠ R)
    {s : Store} (hB : s B < p) (hE : s E < p) (hR : s R < p) :
    (powBody p B E R).cost s ≤ 4 * K p := by
  have hg : (Expr.mod (.var E) (.const 2)).cost s ≤ K p := by
    apply expr_cost_le
    · simp [Expr.nodes]
    · simp only [Expr.Small, Expr.eval, true_and]
      exact ⟨lt_L hE.le, lt_L (by omega)⟩
  have hdiv : ∀ s' : Store, s' E < p → (Cmd.set E (.div (.var E) (.const 2))).cost s' ≤ K p := by
    intro s' h'
    apply set_cost_le
    · simp [Expr.nodes]
    · simp only [Expr.Small, Expr.eval, true_and]
      exact ⟨lt_L h'.le, lt_L (by omega)⟩
  have hmid : ∀ s1 : Store, s1 B < p → s1 E < p →
      (Cmd.seq (mulmod p B B B) (.set E (.div (.var E) (.const 2)))).cost s1 ≤ 2 * K p := by
    intro s1 h1 h2
    rw [cost_seq]
    have a := cost_mulmod_le (t := B) hp h1 h1
    have b := hdiv ((mulmod p B B B).exec s1) (by simpa [exec_mulmod, hBE.symm] using h2)
    omega
  unfold powBody
  rw [cost_seq]
  by_cases h : s E % 2 = 0
  · have hg0 : (Expr.mod (.var E) (.const 2)).eval s = 0 := by simpa [Expr.eval] using h
    rw [cost_ite_neg hg0]
    have := hmid s hB hE
    have e1 : (Cmd.ite (.mod (.var E) (.const 2)) (mulmod p R B R) .skip).exec s = s := by
      rw [exec_ite_neg hg0]; rfl
    rw [e1]
    simp only [cost_skip]
    omega
  · have hg0 : (Expr.mod (.var E) (.const 2)).eval s ≠ 0 := by simpa [Expr.eval] using h
    rw [cost_ite_pos hg0]
    have e1 : (Cmd.ite (.mod (.var E) (.const 2)) (mulmod p R B R) .skip).exec s
        = Function.update s R (s R * s B % p) := by
      rw [exec_ite_pos hg0]; rfl
    rw [e1]
    have := hmid (Function.update s R (s R * s B % p)) (by simpa [hBR] using hB)
      (by simpa [hER] using hE)
    have := cost_mulmod_le (t := R) (y := B) hp hR hB (s := s)
    omega

theorem powModF_spec {F p B E R : ℕ} (hp : 2 ≤ p) (hBE : B ≠ E) (hBR : B ≠ R) (hER : E ≠ R)
    (hB32 : B < 32) (hE32 : E < 32) (hR32 : R < 32) {s : Store} (hG : G p s)
    (hF : Nat.size (s E) ≤ F) :
    (powModF F p B E R).exec s R = s B ^ s E % p ∧ G p ((powModF F p B E R).exec s) ∧
    (∀ j, j ≠ B → j ≠ E → j ≠ R → (powModF F p B E R).exec s j = s j) ∧
    (powModF F p B E R).cost s ≤ Nat.size (s E) * (5 * K p) + K p + 1 := by
  have hB := hG B hB32
  have hE := hG E hE32
  set I : Store → Prop := fun s' => s' R < p ∧ s' B < p ∧ s' E < p ∧
    s' R * s' B ^ s' E ≡ s B ^ s E [MOD p] ∧ ∀ j, j ≠ B → j ≠ E → j ≠ R → s' j = s j with hI
  have hs1 : I (Function.update s R 1) := by
    refine ⟨by simpa using (by omega : 1 < p), by simpa [hBR] using hB, by simpa [hER] using hE,
      by simp [hBR, hER]; exact Nat.ModEq.refl _, ?_⟩
    intro j h1 h2 h3; simp [h3]
  have key := loop_spec F (.lt (.const 0) (.var E)) (powBody p B E R) (K p) (4 * K p) I
    (fun s' => Nat.size (s' E))
    (by
      intro s' h
      apply expr_cost_le
      · simp [Expr.nodes]
      · simp only [Expr.Small, Expr.eval, true_and]
        exact ⟨lt_L (by omega), lt_L h.2.2.1.le⟩)
    (by
      intro s' h hg
      have hpos : 0 < s' E := by
        apply Nat.pos_of_ne_zero; intro h0; apply hg; simp [Expr.eval, h0]
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      obtain ⟨e1, e2, e3, e4⟩ := powBody_exec p B E R hBE hBR hER s'
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, powBody_cost_le hp hBE hBR hER h2 h3 h1⟩
      · rw [e1]; split_ifs
        · exact Nat.mod_lt _ (by omega)
        · exact h1
      · rw [e2]; exact Nat.mod_lt _ (by omega)
      · rw [e3]; exact lt_of_le_of_lt (Nat.div_le_self _ _) h3
      · rw [e1, e2, e3]
        have hb2 : s' B * s' B % p ≡ s' B * s' B [MOD p] := Nat.mod_modEq _ _
        have hb3 : (s' B * s' B % p) ^ (s' E / 2) ≡ (s' B * s' B) ^ (s' E / 2) [MOD p] := hb2.pow _
        have hdecomp := Nat.div_add_mod (s' E) 2
        have hpow : s' B ^ s' E = (s' B * s' B) ^ (s' E / 2) * s' B ^ (s' E % 2) := by
          rw [← sq, ← pow_mul, ← pow_add]; congr 1; omega
        refine Nat.ModEq.trans ?_ h4
        split_ifs with hodd
        · have h1' : s' E % 2 = 1 := by omega
          calc s' R * s' B % p * (s' B * s' B % p) ^ (s' E / 2)
              ≡ s' R * s' B * (s' B * s' B) ^ (s' E / 2) [MOD p] := (Nat.mod_modEq _ _).mul hb3
            _ = s' R * s' B ^ s' E := by rw [hpow, h1']; ring
        · have h1' : s' E % 2 = 0 := by omega
          calc s' R * (s' B * s' B % p) ^ (s' E / 2)
              ≡ s' R * (s' B * s' B) ^ (s' E / 2) [MOD p] := Nat.ModEq.refl _ |>.mul hb3
            _ = s' R * s' B ^ s' E := by rw [hpow, h1']; ring
      · intro j hj1 hj2 hj3; rw [e4 j hj1 hj2 hj3]; exact h5 j hj1 hj2 hj3
      · show Nat.size ((powBody p B E R).exec s' E) < Nat.size (s' E)
        rw [e3]; exact size_div_two_lt hpos)
    (Function.update s R 1) hs1 (by simp [hER]; exact hF)
  obtain ⟨⟨f1, f2, f3, f4, f5⟩, f6, f7⟩ := key
  have hex : (powModF F p B E R).exec s =
      (Cmd.loop F (.lt (.const 0) (.var E)) (powBody p B E R)).exec (Function.update s R 1) := by
    rfl
  have hco : (powModF F p B E R).cost s =
      1 + (Cmd.loop F (.lt (.const 0) (.var E)) (powBody p B E R)).cost (Function.update s R 1) := by
    rfl
  have hE0 : (Cmd.loop F (.lt (.const 0) (.var E)) (powBody p B E R)).exec (Function.update s R 1) E
      = 0 := by
    by_contra hne
    apply absurd f6
    have : 0 < (Cmd.loop F (.lt (.const 0) (.var E)) (powBody p B E R)).exec (Function.update s R 1) E :=
      Nat.pos_of_ne_zero hne
    simp [Expr.eval, this]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hex]
    have h4 := f4
    rw [hE0] at h4
    simp only [pow_zero, mul_one] at h4
    have : (Cmd.loop F (.lt (.const 0) (.var E)) (powBody p B E R)).exec (Function.update s R 1) R % p
        = s B ^ s E % p := h4
    rwa [Nat.mod_eq_of_lt f1] at this
  · rw [hex]
    intro i hi
    by_cases h1 : i = B
    · subst h1; exact f2
    by_cases h2 : i = E
    · subst h2; exact f3
    by_cases h3 : i = R
    · subst h3; exact f1
    rw [f5 i h1 h2 h3]; exact hG i hi
  · intro j h1 h2 h3; rw [hex]; exact f5 j h1 h2 h3
  · rw [hco]
    have : Nat.size (Function.update s R 1 E) = Nat.size (s E) := by simp [hER]
    simp only [this] at f7
    nlinarith [f7]

/-- Square and multiply with fuel `Nat.size p`: `R := B ^ E mod p`, for exponents below `p`. -/
def powMod (p B E R : ℕ) : Cmd := powModF (Nat.size p) p B E R

/-- Correctness of `powMod`: the register `R` receives `B ^ E mod p`. -/
theorem powMod_correct {p B E R : ℕ} (hp : 2 ≤ p) (hBE : B ≠ E) (hBR : B ≠ R) (hER : E ≠ R)
    (hB32 : B < 32) (hE32 : E < 32) (hR32 : R < 32) {s : Store} (hG : G p s) :
    (powMod p B E R).exec s R = s B ^ s E % p ∧ G p ((powMod p B E R).exec s) := by
  have hF : Nat.size (s E) ≤ Nat.size p := Nat.size_le_size (hG E hE32).le
  obtain ⟨h1, h2, h3, h4⟩ := powModF_spec hp hBE hBR hER hB32 hE32 hR32 hG hF
  exact ⟨h1, h2⟩

/-- Cost of `powMod`: at most `100 * (size e + 1) * (size p + 1)^2` bit operations. -/
theorem powMod_cost {p B E R : ℕ} (hp : 2 ≤ p) (hBE : B ≠ E) (hBR : B ≠ R) (hER : E ≠ R)
    (hB32 : B < 32) (hE32 : E < 32) (hR32 : R < 32) {s : Store} (hG : G p s) :
    (powMod p B E R).cost s ≤ 100 * (Nat.size (s E) + 1) * (Nat.size p + 1) ^ 2 := by
  have hF : Nat.size (s E) ≤ Nat.size p := Nat.size_le_size (hG E hE32).le
  obtain ⟨h1, h2, h3, h4⟩ := powModF_spec hp hBE hBR hER hB32 hE32 hR32 hG hF
  have hK : K p ≤ 20 * (Nat.size p + 1) ^ 2 := by unfold K; nlinarith
  have hX : 1 ≤ (Nat.size p + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have := Nat.mul_le_mul_left (Nat.size (s E)) (Nat.mul_le_mul_left 5 hK)
  show (powModF (Nat.size p) p B E R).cost s ≤ _
  nlinarith [h4, this, hK, hX]

end U08W2
