import Mathlib
import U08W2_Model
import U08W2_Arith

/-!
# Square roots modulo a prime: the program and its analysis

Registers: `a = 0`, `z = 1`, `q = 2`, `s = 3`, `c = 4`, `r = 5`, `t = 6`, `m = 7`, `i = 8`, `u = 9`,
`b = 10`, `k = 11`, `e1 = 12`, scratch `13, 14`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace U08W2

local notation "rA" => (0 : ℕ)
local notation "rZ" => (1 : ℕ)
local notation "rQ" => (2 : ℕ)
local notation "rS" => (3 : ℕ)
local notation "rC" => (4 : ℕ)
local notation "rR" => (5 : ℕ)
local notation "rT" => (6 : ℕ)
local notation "rM" => (7 : ℕ)
local notation "rI" => (8 : ℕ)
local notation "rU" => (9 : ℕ)
local notation "rB" => (10 : ℕ)
local notation "rK" => (11 : ℕ)
local notation "rE" => (12 : ℕ)
local notation "rPB" => (13 : ℕ)
local notation "rPE" => (14 : ℕ)

/-- Fuel of every loop. -/
def fuel (p : ℕ) : ℕ := 2 * Nat.size p + 2

section Basic
variable {p : ℕ}

theorem natCast_ne_zero {x : ℕ} (h0 : 0 < x) (h : x < p) : (x : ZMod p) ≠ 0 := by
  intro h'
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact absurd (Nat.le_of_dvd h0 h') (by omega)

theorem natCast_eq_one_iff {x : ℕ} (hp : 2 ≤ p) (h : x < p) : (x : ZMod p) = 1 ↔ x = 1 := by
  have : (x : ZMod p) = 1 ↔ (x : ZMod p) = ((1 : ℕ) : ZMod p) := by simp
  rw [this, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]

/-- Increment of a register. -/
def incr (i : ℕ) : Cmd := .set i (.add (.var i) (.const 1))
/-- Decrement of a register (truncated). -/
def decr (i : ℕ) : Cmd := .set i (.sub (.var i) (.const 1))

theorem exec_incr (i : ℕ) (s : Store) : (incr i).exec s = Function.update s i (s i + 1) := rfl
theorem exec_decr (i : ℕ) (s : Store) : (decr i).exec s = Function.update s i (s i - 1) := rfl

theorem cost_incr_le (hp : 2 ≤ p) {i : ℕ} {s : Store} (h : s i < p) : (incr i).cost s ≤ K p := by
  apply set_cost_le
  · simp [Expr.nodes]
  · simp only [Expr.Small, Expr.eval, true_and]
    exact ⟨lt_L h.le, lt_L (by omega)⟩

theorem cost_decr_le (hp : 2 ≤ p) {i : ℕ} {s : Store} (h : s i < p) : (decr i).cost s ≤ K p := by
  apply set_cost_le
  · simp [Expr.nodes]
  · simp only [Expr.Small, Expr.eval, true_and]
    exact ⟨lt_L h.le, lt_L (by omega)⟩

theorem cost_copy_le (hp : 2 ≤ p) (i j : ℕ) (s : Store) : (Cmd.set i (.var j)).cost s ≤ K p := by
  have := K_pos p
  simp [Expr.cost]; omega

end Basic

section Search
variable {p : ℕ} [Fact p.Prime]

theorem two_le_p : 2 ≤ p := (Fact.out : p.Prime).two_le

/-- Squaring of `u` until it equals `1`, counting in `i`. -/
def searchBody (p : ℕ) : Cmd := .seq (mulmod p rU rU rU) (incr rI)

/-- Least `i` with `t^(2^i) = 1`, found by repeated squaring. -/
def searchPhase (p : ℕ) : Cmd :=
  .seq (.set rI (.const 0)) (.seq (.set rU (.var rT))
    (.loop (fuel p) (.lt (.const 1) (.var rU)) (searchBody p)))

theorem searchBody_exec (s : Store) :
    (searchBody p).exec s = Function.update (Function.update s rU (s rU * s rU % p)) rI (s rI + 1) := by
  simp [searchBody, exec_seq, exec_mulmod, exec_incr, Function.update_apply]

theorem searchBody_cost_le (hp : 2 ≤ p) {s : Store} (hU : s rU < p) (hI : s rI + 1 < p) :
    (searchBody p).cost s ≤ 2 * K p := by
  unfold searchBody
  rw [cost_seq]
  have a := cost_mulmod_le (t := rU) hp hU hU (x := rU) (y := rU) (s := s)
  have b := cost_incr_le hp (i := rI) (s := (mulmod p rU rU rU).exec s)
    (by simp [exec_mulmod, Function.update_apply]; omega)
  omega

theorem searchPhase_spec (hp : 2 ≤ p) {s : Store} (hG : G p s) (hT : 0 < s rT)
    (hM1 : 1 ≤ s rM) (hM : s rM ≤ Nat.size p)
    (hTm : ((s rT : ℕ) : ZMod p) ^ (2 ^ (s rM - 1)) = 1) :
    G p ((searchPhase p).exec s) ∧ (searchPhase p).exec s rI < s rM ∧
    ((s rT : ℕ) : ZMod p) ^ (2 ^ ((searchPhase p).exec s rI)) = 1 ∧
    (∀ j, j < (searchPhase p).exec s rI → ((s rT : ℕ) : ZMod p) ^ (2 ^ j) ≠ 1) ∧
    (∀ j, j ≠ rI → j ≠ rU → (searchPhase p).exec s j = s j) ∧
    (searchPhase p).cost s ≤ Nat.size p * (3 * K p) + K p + 2 := by
  have hTp : s rT < p := hG _ (by norm_num)
  have hMp : s rM < p := hG _ (by norm_num)
  have ht0 : ((s rT : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero hT hTp
  set t : ZMod p := ((s rT : ℕ) : ZMod p) with ht
  set J : Store → Prop := fun s' => G p s' ∧ s' rU < p ∧ 0 < s' rU ∧
    ((s' rU : ℕ) : ZMod p) = t ^ (2 ^ s' rI) ∧ s' rI < s rM ∧
    (∀ j, j < s' rI → t ^ (2 ^ j) ≠ 1) ∧ (∀ j, j ≠ rI → j ≠ rU → s' j = s j) with hJ
  have hs1 : J (Function.update (Function.update s rI 0) rU (s rT)) := by
    refine ⟨G_update (G_update hG _ _ (by omega)) _ _ hTp, by simpa using hTp, by simpa using hT,
      by simp [ht], by simp [Function.update_apply]; omega, by simp, ?_⟩
    intro j h1 h2; simp [h1, h2]
  have key := loop_spec (fuel p) (.lt (.const 1) (.var rU)) (searchBody p) (K p) (2 * K p) J
    (fun s' => s rM - s' rI)
    (by
      intro s' h
      apply expr_cost_le
      · simp [Expr.nodes]
      · simp only [Expr.Small, Expr.eval, true_and]
        exact ⟨lt_L (by omega), lt_L h.2.1.le⟩)
    (by
      intro s' h hg
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      have hU1 : 1 < s' rU := by
        by_contra h0; apply hg; simp [Expr.eval, h0]
      have hne : t ^ (2 ^ s' rI) ≠ 1 := by
        rw [← h4, Ne, natCast_eq_one_iff hp h2]; omega
      have hlt : s' rI + 1 < s rM := by
        by_contra h0
        apply hne
        have : s' rI = s rM - 1 := by omega
        rw [this]; exact hTm
      have hex := searchBody_exec (p := p) s'
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, searchBody_cost_le hp h2 (by omega)⟩
      · rw [hex]; exact G_update (G_update h1 _ _ (Nat.mod_lt _ (by omega))) _ _ (by omega)
      · rw [hex]; simpa [Function.update_apply] using Nat.mod_lt (s' rU * s' rU) (by omega : 0 < p)
      · rw [hex]
        simp only [Function.update_apply]; simp
        have : ((s' rU * s' rU % p : ℕ) : ZMod p) ≠ 0 := by
          rw [ZMod.natCast_mod]; push_cast; rw [h4]
          exact mul_ne_zero (pow_ne_zero _ ht0) (pow_ne_zero _ ht0)
        exact Nat.pos_of_ne_zero (fun h0 => this (by rw [h0]; simp))
      · rw [hex]; simp [Function.update_apply]
        rw [h4, ← pow_two, ← pow_mul, pow_succ]
      · rw [hex]; simpa using hlt
      · rw [hex]; intro j hj
        simp only [Function.update_apply] at hj ⊢; simp at hj
        by_cases hj' : j < s' rI
        · exact h6 j hj'
        · have : j = s' rI := by omega
          rw [this]; exact hne
      · intro j hj1 hj2; rw [hex]; simp [Function.update_apply, hj1, hj2]; exact h7 j hj1 hj2
      · show s rM - ((searchBody p).exec s') rI < s rM - s' rI
        rw [hex]; simp [Function.update_apply]; omega)
    _ hs1 (by simp; have := two_le_p (p := p); unfold fuel; omega)
  obtain ⟨⟨f1, f2, f3, f4, f5, f6, f7⟩, f8, f9⟩ := key
  have hex : (searchPhase p).exec s = (Cmd.loop (fuel p) (.lt (.const 1) (.var rU)) (searchBody p)).exec
      (Function.update (Function.update s rI 0) rU (s rT)) := rfl
  have hco : (searchPhase p).cost s = 1 + (1 + (Cmd.loop (fuel p) (.lt (.const 1) (.var rU)) (searchBody p)).cost
      (Function.update (Function.update s rI 0) rU (s rT))) := rfl
  rw [hex, hco]
  have hU1 : (Cmd.loop (fuel p) (.lt (.const 1) (.var rU)) (searchBody p)).exec
      (Function.update (Function.update s rI 0) rU (s rT)) rU = 1 := by
    by_contra hne
    have : 1 < (Cmd.loop (fuel p) (.lt (.const 1) (.var rU)) (searchBody p)).exec
        (Function.update (Function.update s rI 0) rU (s rT)) rU := by omega
    simp [Expr.eval, this] at f8
  refine ⟨f1, f5, ?_, f6, f7, ?_⟩
  · rw [← f4 ]; rw [hU1]; simp
  · simp at f9
    have := Nat.mul_le_mul_right (3 * K p) hM
    nlinarith [f9, this]

end Search

section Square
variable {p : ℕ} [Fact p.Prime]

/-- Squaring of `b` while the counter `k` is positive. -/
def squareBody (p : ℕ) : Cmd := .seq (mulmod p rB rB rB) (decr rK)

/-- `b := c^(2^(m - i - 1))`. -/
def squarePhase (p : ℕ) : Cmd :=
  .seq (.set rB (.var rC)) (.seq (.set rK (.sub (.sub (.var rM) (.var rI)) (.const 1)))
    (.loop (fuel p) (.lt (.const 0) (.var rK)) (squareBody p)))

theorem squareBody_exec (s : Store) :
    (squareBody p).exec s = Function.update (Function.update s rB (s rB * s rB % p)) rK (s rK - 1) := by
  simp [squareBody, exec_seq, exec_mulmod, exec_decr, Function.update_apply]

theorem squareBody_cost_le (hp : 2 ≤ p) {s : Store} (hB : s rB < p) (hK : s rK < p) :
    (squareBody p).cost s ≤ 2 * K p := by
  unfold squareBody
  rw [cost_seq]
  have a := cost_mulmod_le (t := rB) hp hB hB (x := rB) (y := rB) (s := s)
  have b := cost_decr_le hp (i := rK) (s := (mulmod p rB rB rB).exec s)
    (by simp [exec_mulmod, Function.update_apply]; omega)
  omega

theorem squarePhase_spec (hp : 2 ≤ p) {s : Store} (hG : G p s) (hIM : s rI < s rM)
    (hM : s rM ≤ Nat.size p) :
    G p ((squarePhase p).exec s) ∧
    (((squarePhase p).exec s rB : ℕ) : ZMod p) = ((s rC : ℕ) : ZMod p) ^ (2 ^ (s rM - s rI - 1)) ∧
    (∀ j, j ≠ rB → j ≠ rK → (squarePhase p).exec s j = s j) ∧
    (squarePhase p).cost s ≤ Nat.size p * (3 * K p) + 2 * K p + 1 := by
  have hCp : s rC < p := hG _ (by norm_num)
  have hMp : s rM < p := hG _ (by norm_num)
  set k0 := s rM - s rI - 1 with hk0
  set J : Store → Prop := fun s' => G p s' ∧ s' rB < p ∧
    ((s' rB : ℕ) : ZMod p) = ((s rC : ℕ) : ZMod p) ^ (2 ^ (k0 - s' rK)) ∧ s' rK ≤ k0 ∧
    (∀ j, j ≠ rB → j ≠ rK → s' j = s j) with hJ
  have hs1 : J (Function.update (Function.update s rB (s rC)) rK k0) := by
    refine ⟨G_update (G_update hG _ _ hCp) _ _ (by omega), by simpa using hCp, by simp, by simp, ?_⟩
    intro j h1 h2; simp [h1, h2]
  have hcost1 : (Cmd.set rK (.sub (.sub (.var rM) (.var rI)) (.const 1))).cost
      (Function.update s rB (s rC)) ≤ K p := by
    apply set_cost_le
    · simp [Expr.nodes]
    · simp only [Expr.Small, Expr.eval, true_and]
      simp only [Function.update_apply]
      norm_num
      exact ⟨⟨lt_L hMp.le, lt_L (by omega)⟩, lt_L (by omega), (Nat.size_pos.2 (by omega)).ne'⟩
  have key := loop_spec (fuel p) (.lt (.const 0) (.var rK)) (squareBody p) (K p) (2 * K p) J
    (fun s' => s' rK)
    (by
      intro s' h
      apply expr_cost_le
      · simp [Expr.nodes]
      · simp only [Expr.Small, Expr.eval, true_and]
        exact ⟨lt_L (by omega), lt_L (h.1 _ (by norm_num) |>.le)⟩)
    (by
      intro s' h hg
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      have hK1 : 0 < s' rK := by
        apply Nat.pos_of_ne_zero; intro h0; apply hg; simp [Expr.eval, h0]
      have hex := squareBody_exec (p := p) s'
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, squareBody_cost_le hp h2 (h1 _ (by norm_num))⟩
      · rw [hex]; exact G_update (G_update h1 _ _ (Nat.mod_lt _ (by omega))) _ _
          (lt_of_le_of_lt (Nat.sub_le _ _) (h1 _ (by norm_num)))
      · rw [hex]; simpa [Function.update_apply] using Nat.mod_lt (s' rB * s' rB) (by omega : 0 < p)
      · rw [hex]; simp [Function.update_apply]
        rw [h3, ← pow_two, ← pow_mul, ← pow_succ]
        congr 2; omega
      · rw [hex]; simp [Function.update_apply]; omega
      · intro j hj1 hj2; rw [hex]; simp [Function.update_apply, hj1, hj2]; exact h5 j hj1 hj2
      · show ((squareBody p).exec s') rK < s' rK
        rw [hex]; simp [Function.update_apply]; omega)
    _ hs1 (by
      simp only [Function.update_apply]; simp
      have := two_le_p (p := p); unfold fuel; omega)
  obtain ⟨⟨f1, f2, f3, f4, f5⟩, f8, f9⟩ := key
  have hex : (squarePhase p).exec s = (Cmd.loop (fuel p) (.lt (.const 0) (.var rK)) (squareBody p)).exec
      (Function.update (Function.update s rB (s rC)) rK k0) := rfl
  have hco : (squarePhase p).cost s = 1 + ((Cmd.set rK (.sub (.sub (.var rM) (.var rI)) (.const 1))).cost
      (Function.update s rB (s rC)) + (Cmd.loop (fuel p) (.lt (.const 0) (.var rK)) (squareBody p)).cost
      (Function.update (Function.update s rB (s rC)) rK k0)) := rfl
  rw [hex, hco]
  have hK0 : (Cmd.loop (fuel p) (.lt (.const 0) (.var rK)) (squareBody p)).exec
      (Function.update (Function.update s rB (s rC)) rK k0) rK = 0 := by
    by_contra hne
    have : 0 < (Cmd.loop (fuel p) (.lt (.const 0) (.var rK)) (squareBody p)).exec
        (Function.update (Function.update s rB (s rC)) rK k0) rK := Nat.pos_of_ne_zero hne
    simp [Expr.eval, this] at f8
  refine ⟨f1, ?_, f5, ?_⟩
  · rw [f3, hK0]; simp
  · simp at f9
    have hk : k0 ≤ Nat.size p := by omega
    have := Nat.mul_le_mul_right (3 * K p) hk
    have := K_pos p
    nlinarith [f9, this]

end Square

section Outer
variable {p : ℕ} [Fact p.Prime]

/-- Invariant of the outer loop. -/
def OInv (p : ℕ) (a0 : ZMod p) (s : Store) : Prop :=
  G p s ∧ 1 ≤ s rM ∧ s rM ≤ Nat.size p ∧ 0 < s rT ∧
  ((s rC : ℕ) : ZMod p) ^ (2 ^ (s rM - 1)) = -1 ∧
  ((s rT : ℕ) : ZMod p) ^ (2 ^ (s rM - 1)) = 1 ∧
  ((s rR : ℕ) : ZMod p) ^ 2 = a0 * ((s rT : ℕ) : ZMod p)

/-- One pass of the outer loop. -/
def outerBody (p : ℕ) : Cmd :=
  .seq (searchPhase p) (.seq (squarePhase p) (.seq (mulmod p rR rB rR) (.seq (mulmod p rB rB rC)
    (.seq (mulmod p rT rC rT) (.set rM (.var rI))))))

theorem outerBody_spec (hp2 : p ≠ 2) {a0 : ZMod p} {s : Store} (h : OInv p a0 s)
    (hT1 : 1 < s rT) :
    OInv p a0 ((outerBody p).exec s) ∧ (outerBody p).exec s rM < s rM ∧
    (outerBody p).cost s ≤ Nat.size p * (6 * K p) + 7 * K p + 3 := by
  have hp : 2 ≤ p := two_le_p
  obtain ⟨hG, hM1, hM, hT0, hC, hTm, hR⟩ := h
  have hTp : s rT < p := hG _ (by norm_num)
  have hMp : s rM < p := hG _ (by norm_num)
  have ht0 : ((s rT : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero hT0 hTp
  have ht1 : ((s rT : ℕ) : ZMod p) ≠ 1 := by rw [Ne, natCast_eq_one_iff hp hTp]; omega
  obtain ⟨g1, i1, e1, n1, f1, c1⟩ := searchPhase_spec hp hG hT0 hM1 hM hTm
  set s1 := (searchPhase p).exec s with hs1
  have fT : s1 rT = s rT := f1 _ (by norm_num) (by norm_num)
  have fM : s1 rM = s rM := f1 _ (by norm_num) (by norm_num)
  have fC : s1 rC = s rC := f1 _ (by norm_num) (by norm_num)
  have fR : s1 rR = s rR := f1 _ (by norm_num) (by norm_num)
  obtain ⟨g2, b2, f2, c2⟩ := squarePhase_spec hp g1 (by omega) (by omega)
  set s2 := (squarePhase p).exec s1 with hs2
  have gT : s2 rT = s rT := by rw [f2 _ (by norm_num) (by norm_num), fT]
  have gC : s2 rC = s rC := by rw [f2 _ (by norm_num) (by norm_num), fC]
  have gR : s2 rR = s rR := by rw [f2 _ (by norm_num) (by norm_num), fR]
  have gI : s2 rI = s1 rI := f2 _ (by norm_num) (by norm_num)
  have gM : s2 rM = s rM := by rw [f2 _ (by norm_num) (by norm_num), fM]
  set i := s1 rI with hi
  set t : ZMod p := ((s rT : ℕ) : ZMod p) with ht
  have hi1 : 1 ≤ i := by
    by_contra h0
    have : i = 0 := by omega
    rw [this] at e1; simp at e1; exact ht1 e1
  -- the value b
  obtain ⟨b, hb⟩ : ∃ b : ZMod p, b = ((s2 rB : ℕ) : ZMod p) := ⟨_, rfl⟩
  have hbval : b = ((s rC : ℕ) : ZMod p) ^ (2 ^ (s rM - i - 1)) := by
    rw [hb, b2, fC, fM]
  have hbneg : b ^ (2 ^ i) = -1 := by
    rw [hbval, ← pow_mul, ← pow_add]
    have : s rM - i - 1 + i = s rM - 1 := by omega
    rw [this, hC]
  have hb0 : b ≠ 0 := by
    intro h0; rw [h0, zero_pow (by positivity)] at hbneg
    have : (1 : ZMod p) = 0 := by linear_combination hbneg
    exact one_ne_zero this
  have e2 : 2 * 2 ^ (i - 1) = 2 ^ i := by rw [← pow_succ']; congr 1; omega
  have htneg : t ^ (2 ^ (i - 1)) = -1 := by
    have hsq : (t ^ (2 ^ (i - 1))) * (t ^ (2 ^ (i - 1))) = 1 := by
      rw [← pow_add, ← two_mul, e2]; exact e1
    rcases mul_self_eq_one_iff.1 hsq with h1 | h1
    · exact absurd h1 (n1 (i - 1) (by omega))
    · exact h1
  have hCneg : (b * b) ^ (2 ^ (i - 1)) = -1 := by
    rw [← sq, ← pow_mul, e2]; exact hbneg
  have hRb : s2 rB < p := g2 _ (by norm_num)
  have hRR : s2 rR < p := g2 _ (by norm_num)
  have hRT : s2 rT < p := g2 _ (by norm_num)
  have hRC : s2 rC < p := g2 _ (by norm_num)
  set s3 := Function.update s2 rR (s2 rR * s2 rB % p) with hs3
  set s4 := Function.update s3 rC (s3 rB * s3 rB % p) with hs4
  set s5 := Function.update s4 rT (s4 rT * s4 rC % p) with hs5
  set s6 := Function.update s5 rM (s5 rI) with hs6
  have hex : (outerBody p).exec s = s6 := rfl
  have h6M : s6 rM = i := by simp [hs6, hs5, hs4, hs3, Function.update_apply, gI]
  have h6T : s6 rT = s rT * (s2 rB * s2 rB % p) % p := by
    simp [hs6, hs5, hs4, hs3, Function.update_apply, gT]
  have h6C : s6 rC = s2 rB * s2 rB % p := by
    simp [hs6, hs5, hs4, hs3, Function.update_apply]
  have h6R : s6 rR = s rR * s2 rB % p := by
    simp [hs6, hs5, hs4, hs3, Function.update_apply, gR]
  have hG3 : G p s3 := G_update g2 _ _ (Nat.mod_lt _ (by omega))
  have hG4 : G p s4 := G_update hG3 _ _ (Nat.mod_lt _ (by omega))
  have hG5 : G p s5 := G_update hG4 _ _ (Nat.mod_lt _ (by omega))
  have hi_lt : i < s rM := by simpa [hi] using i1
  have hG6 : G p s6 := G_update hG5 _ _ (hG5 _ (by norm_num))
  have hcT : ((s6 rT : ℕ) : ZMod p) = t * (b * b) := by
    rw [h6T, ZMod.natCast_mod]; push_cast; rw [ZMod.natCast_mod]; push_cast; rw [hb]
  have hcC : ((s6 rC : ℕ) : ZMod p) = b * b := by
    rw [h6C, ZMod.natCast_mod]; push_cast; rw [hb]
  have hcR : ((s6 rR : ℕ) : ZMod p) = ((s rR : ℕ) : ZMod p) * b := by
    rw [h6R, ZMod.natCast_mod]; push_cast; rw [hb]
  have hT6 : 0 < s6 rT := by
    apply Nat.pos_of_ne_zero; intro h0
    have : ((s6 rT : ℕ) : ZMod p) = 0 := by rw [h0]; simp
    rw [hcT] at this
    exact mul_ne_zero ht0 (mul_ne_zero hb0 hb0) this
  have hlt : s6 rM < s rM := by rw [h6M]; exact hi_lt
  have hcost : (outerBody p).cost s = (searchPhase p).cost s + ((squarePhase p).cost s1 +
      ((mulmod p rR rB rR).cost s2 + ((mulmod p rB rB rC).cost s3 +
      ((mulmod p rT rC rT).cost s4 + (Cmd.set rM (.var rI)).cost s5)))) := rfl
  have m1 := cost_mulmod_le (t := rR) (x := rR) (y := rB) hp (g2 rR (by norm_num)) (g2 rB (by norm_num)) (s := s2)
  have m2 := cost_mulmod_le (t := rC) (x := rB) (y := rB) hp (hG3 rB (by norm_num)) (hG3 rB (by norm_num)) (s := s3)
  have m3 := cost_mulmod_le (t := rT) (x := rT) (y := rC) hp (hG4 rT (by norm_num)) (hG4 rC (by norm_num)) (s := s4)
  have m4 := cost_copy_le hp rM rI s5
  rw [hex]
  refine ⟨⟨hG6, by omega, by omega, hT6, ?_, ?_, ?_⟩, hlt, ?_⟩
  · rw [hcC, h6M]; exact hCneg
  · rw [hcT, h6M, mul_pow, htneg, hCneg]; norm_num
  · rw [hcR, hcT, mul_pow, hR]; ring
  · rw [hcost]
    have := K_pos p
    linarith [c1, c2, m1, m2, m3, m4]

end Outer

section OuterLoop
variable {p : ℕ} [Fact p.Prime]

/-- The outer loop: while `t ≠ 1`. -/
def outerLoop (p : ℕ) : Cmd := .loop (fuel p) (.lt (.const 1) (.var rT)) (outerBody p)

theorem outerLoop_spec (hp2 : p ≠ 2) {a0 : ZMod p} {s : Store} (h : OInv p a0 s) :
    ((((outerLoop p).exec s rR : ℕ) : ZMod p)) ^ 2 = a0 ∧
    (outerLoop p).cost s ≤ Nat.size p * (K p + (Nat.size p * (6 * K p) + 7 * K p + 3)) + K p := by
  have hp : 2 ≤ p := two_le_p
  have key := loop_spec (fuel p) (.lt (.const 1) (.var rT)) (outerBody p) (K p)
    (Nat.size p * (6 * K p) + 7 * K p + 3) (OInv p a0) (fun s' => s' rM)
    (by
      intro s' h'
      apply expr_cost_le
      · simp [Expr.nodes]
      · simp only [Expr.Small, Expr.eval, true_and]
        exact ⟨lt_L (by omega), lt_L (h'.1 _ (by norm_num)).le⟩)
    (by
      intro s' h' hg
      have hT1 : 1 < s' rT := by
        by_contra h0; apply hg; simp [Expr.eval, h0]
      exact outerBody_spec hp2 h' hT1)
    s h (by have := h.2.2.1; unfold fuel; omega)
  obtain ⟨f1, f2, f3⟩ := key
  unfold outerLoop
  refine ⟨?_, ?_⟩
  · obtain ⟨g, m1, m2, t0, hC, hT, hR⟩ := f1
    have hTp := g rT (by norm_num)
    have hT1 : (Cmd.loop (fuel p) (.lt (.const 1) (.var rT)) (outerBody p)).exec s rT = 1 := by
      by_contra hne
      have : 1 < (Cmd.loop (fuel p) (.lt (.const 1) (.var rT)) (outerBody p)).exec s rT := by omega
      simp [Expr.eval, this] at f2
    rw [hT1] at hR; simpa using hR
  · have hs : s rM ≤ Nat.size p := h.2.2.1
    have := Nat.mul_le_mul_right (K p + (Nat.size p * (6 * K p) + 7 * K p + 3)) hs
    calc _ ≤ s rM * (K p + (Nat.size p * (6 * K p) + 7 * K p + 3)) + K p := f3
      _ ≤ _ := by linarith

end OuterLoop

section QS
variable {p : ℕ}

/-- Halve `q` and count in `s`. -/
def qsBody : Cmd := .seq (.set rQ (.div (.var rQ) (.const 2))) (incr rS)

/-- `p - 1 = q * 2^s` with `q` odd. -/
def qsPhase (p : ℕ) : Cmd :=
  .seq (.set rQ (.const (p - 1))) (.seq (.set rS (.const 0))
    (.loop (fuel p) (.eqz (.mod (.var rQ) (.const 2))) qsBody))

theorem qsBody_exec (s : Store) :
    qsBody.exec s = Function.update (Function.update s rQ (s rQ / 2)) rS (s rS + 1) := by
  simp [qsBody, exec_seq, exec_incr, Function.update_apply, Expr.eval]

theorem qsBody_cost_le (hp : 2 ≤ p) {s : Store} (hQ : s rQ < p) (hS : s rS + 1 < p) :
    qsBody.cost s ≤ 2 * K p := by
  unfold qsBody
  rw [cost_seq]
  have a : (Cmd.set rQ (.div (.var rQ) (.const 2))).cost s ≤ K p := by
    apply set_cost_le
    · simp [Expr.nodes]
    · simp only [Expr.Small, Expr.eval, true_and]
      exact ⟨lt_L hQ.le, lt_L (by omega)⟩
  have b := cost_incr_le hp (i := rS) (s := (Cmd.set rQ (.div (.var rQ) (.const 2))).exec s)
    (by simp [Function.update_apply]; omega)
  omega

theorem qsPhase_spec (hp : 2 ≤ p) {s : Store} (hG : G p s) :
    G p ((qsPhase p).exec s) ∧ (qsPhase p).exec s rQ % 2 = 1 ∧
    (qsPhase p).exec s rQ * 2 ^ ((qsPhase p).exec s rS) = p - 1 ∧
    (∀ j, j ≠ rQ → j ≠ rS → (qsPhase p).exec s j = s j) ∧
    (qsPhase p).cost s ≤ Nat.size p * (3 * K p) + K p + 2 := by
  set J : Store → Prop := fun s' => G p s' ∧ 0 < s' rQ ∧ s' rQ * 2 ^ (s' rS) = p - 1 ∧
    (∀ j, j ≠ rQ → j ≠ rS → s' j = s j) with hJ
  have hs1 : J (Function.update (Function.update s rQ (p - 1)) rS 0) := by
    refine ⟨G_update (G_update hG _ _ (by omega)) _ _ (by omega), by simp; omega, by simp, ?_⟩
    intro j h1 h2; simp [h1, h2]
  have key := loop_spec (fuel p) (.eqz (.mod (.var rQ) (.const 2))) qsBody (K p) (2 * K p) J
    (fun s' => Nat.size (s' rQ))
    (by
      intro s' h
      apply expr_cost_le
      · simp [Expr.nodes]
      · simp only [Expr.Small, Expr.eval, true_and]
        refine ⟨⟨lt_L (h.1 _ (by norm_num)).le, lt_L (by omega)⟩, ?_⟩
        exact lt_L (le_trans (Nat.mod_lt _ (by omega : 0 < 2)).le (by omega)))
    (by
      intro s' h hg
      obtain ⟨h1, h2, h3, h4⟩ := h
      have hev : s' rQ % 2 = 0 := by
        by_contra h0; apply hg; simp [Expr.eval, h0]
      have hQ2 : 0 < s' rQ / 2 := by omega
      have hex := qsBody_exec s'
      have hpow : s' rQ / 2 * 2 ^ (s' rS + 1) = p - 1 := by
        rw [← h3, pow_succ]
        have : s' rQ = s' rQ / 2 * 2 := by omega
        calc s' rQ / 2 * (2 ^ s' rS * 2) = (s' rQ / 2 * 2) * 2 ^ s' rS := by ring
          _ = s' rQ * 2 ^ s' rS := by rw [← this]
      have hSlt : s' rS + 1 < p := by
        have h5 : 2 ^ (s' rS + 1) ≤ p - 1 := by
          calc 2 ^ (s' rS + 1) = 1 * 2 ^ (s' rS + 1) := by ring
            _ ≤ s' rQ / 2 * 2 ^ (s' rS + 1) := Nat.mul_le_mul_right _ hQ2
            _ = p - 1 := hpow
        have := Nat.lt_two_pow_self (n := s' rS + 1)
        omega
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, qsBody_cost_le hp (h1 _ (by norm_num)) hSlt⟩
      · rw [hex]; exact G_update (G_update h1 _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) (h1 _ (by norm_num)))) _ _ hSlt
      · rw [hex]; simpa [Function.update_apply] using hQ2
      · rw [hex]; simpa [Function.update_apply] using hpow
      · intro j hj1 hj2; rw [hex]; simp [Function.update_apply, hj1, hj2]; exact h4 j hj1 hj2
      · show Nat.size (qsBody.exec s' rQ) < Nat.size (s' rQ)
        rw [hex]; simpa [Function.update_apply] using size_div_two_lt h2)
    _ hs1 (by
      simp only [Function.update_apply]; simp
      have : Nat.size (p - 1) ≤ Nat.size p := Nat.size_le_size (by omega)
      unfold fuel; omega)
  obtain ⟨⟨f1, f2, f3, f4⟩, f5, f6⟩ := key
  have hex : (qsPhase p).exec s = (Cmd.loop (fuel p) (.eqz (.mod (.var rQ) (.const 2))) qsBody).exec
      (Function.update (Function.update s rQ (p - 1)) rS 0) := rfl
  have hco : (qsPhase p).cost s = 1 + (1 + (Cmd.loop (fuel p) (.eqz (.mod (.var rQ) (.const 2))) qsBody).cost
      (Function.update (Function.update s rQ (p - 1)) rS 0)) := rfl
  rw [hex, hco]
  refine ⟨f1, ?_, f3, f4, ?_⟩
  · by_contra hne
    have : (Cmd.loop (fuel p) (.eqz (.mod (.var rQ) (.const 2))) qsBody).exec
        (Function.update (Function.update s rQ (p - 1)) rS 0) rQ % 2 = 0 := by omega
    simp [Expr.eval, this] at f5
  · simp at f6
    have hs : Nat.size (p - 1) ≤ Nat.size p := Nat.size_le_size (by omega)
    have := Nat.mul_le_mul_right (3 * K p) hs
    nlinarith [f6, this]

end QS

section Pow
variable {p : ℕ}

/-- `dst := x ^ e mod p`, working on copies in the scratch registers. -/
def pw (p x e dst : ℕ) : Cmd :=
  .seq (.set rPB (.var x)) (.seq (.set rPE (.var e)) (powModF (Nat.size p) p rPB rPE dst))

theorem pw_spec (hp : 2 ≤ p) {x e dst : ℕ} (hx : x < 32) (he : e < 32) (hd : dst < 32)
    (hd1 : dst ≠ 13) (hd2 : dst ≠ 14) (he1 : e ≠ 13) {s : Store} (hG : G p s) :
    (pw p x e dst).exec s dst = s x ^ s e % p ∧ G p ((pw p x e dst).exec s) ∧
    (∀ j, j ≠ 13 → j ≠ 14 → j ≠ dst → (pw p x e dst).exec s j = s j) ∧
    (pw p x e dst).cost s ≤ Nat.size p * (5 * K p) + K p + 3 := by
  have hG1 : G p (Function.update (Function.update s rPB (s x)) rPE (s e)) :=
    G_update (G_update hG _ _ (hG x hx)) _ _ (hG e he)
  have hsz : Nat.size (Function.update (Function.update s rPB (s x)) rPE (s e) rPE) ≤ Nat.size p := by
    simp only [Function.update_apply]; simp
    exact Nat.size_le_size (hG e he).le
  obtain ⟨h1, h2, h3, h4⟩ := powModF_spec (F := Nat.size p) (p := p) (B := rPB) (E := rPE) (R := dst)
    hp (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) hd hG1 hsz
  have hex : (pw p x e dst).exec s = (powModF (Nat.size p) p rPB rPE dst).exec
      (Function.update (Function.update s rPB (s x)) rPE (s e)) := by
    unfold pw; rw [exec_seq, exec_seq]; simp [Function.update_apply, he1, Expr.eval]
  have hco : (pw p x e dst).cost s = 1 + (1 + (powModF (Nat.size p) p rPB rPE dst).cost
      (Function.update (Function.update s rPB (s x)) rPE (s e))) := by
    unfold pw; rw [cost_seq, cost_seq]; simp [Function.update_apply, he1, Expr.eval, Expr.cost]
  rw [hex, hco]
  refine ⟨?_, h2, ?_, ?_⟩
  · rw [h1]; simp [Function.update_apply]
  · intro j hj1 hj2 hj3
    rw [h3 j hj1 hj2 hj3]; simp [Function.update_apply, hj1, hj2]
  · simp only [Function.update_apply] at h4; simp at h4
    have hs : Nat.size (s e) ≤ Nat.size p := Nat.size_le_size (hG e he).le
    have := Nat.mul_le_mul_right (5 * K p) hs
    nlinarith [h4, this]

end Pow

section PowPhase
variable {p : ℕ}

/-- `c := z^q`, `r := a^((q+1)/2)`, `t := a^q`, `m := s`. -/
def powPhase (p : ℕ) : Cmd :=
  .seq (pw p rZ rQ rC) (.seq (.set rE (.div (.add (.var rQ) (.const 1)) (.const 2)))
    (.seq (pw p rA rE rR) (.seq (pw p rA rQ rT) (.set rM (.var rS)))))

theorem powPhase_spec (hp : 2 ≤ p) {s : Store} (hG : G p s) (hQ : s rQ % 2 = 1) :
    G p ((powPhase p).exec s) ∧ (powPhase p).exec s rC = s rZ ^ s rQ % p ∧
    (powPhase p).exec s rR = s rA ^ ((s rQ + 1) / 2) % p ∧
    (powPhase p).exec s rT = s rA ^ s rQ % p ∧ (powPhase p).exec s rM = s rS ∧
    (powPhase p).cost s ≤ 3 * (Nat.size p * (5 * K p) + K p + 3) + 2 * K p := by
  have hQp : s rQ < p := hG _ (by norm_num)
  obtain ⟨a1, a2, a3, a4⟩ := pw_spec hp (x := rZ) (e := rQ) (dst := rC) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hG
  set t1 := (pw p rZ rQ rC).exec s with ht1
  have hE : (s rQ + 1) / 2 < p := by omega
  have hQ1 : t1 rQ = s rQ := a3 _ (by norm_num) (by norm_num) (by norm_num)
  have hA1 : t1 rA = s rA := a3 _ (by norm_num) (by norm_num) (by norm_num)
  have hS1 : t1 rS = s rS := a3 _ (by norm_num) (by norm_num) (by norm_num)
  have hG2 : G p (Function.update t1 rE ((t1 rQ + 1) / 2)) := G_update a2 _ _ (by rw [hQ1]; exact hE)
  set t2 := Function.update t1 rE ((t1 rQ + 1) / 2) with ht2
  obtain ⟨b1, b2, b3, b4⟩ := pw_spec hp (x := rA) (e := rE) (dst := rR) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hG2
  set t3 := (pw p rA rE rR).exec t2 with ht3
  have hQ3 : t3 rQ = s rQ := by rw [b3 _ (by norm_num) (by norm_num) (by norm_num)]; simp [ht2, hQ1]
  have hA3 : t3 rA = s rA := by rw [b3 _ (by norm_num) (by norm_num) (by norm_num)]; simp [ht2, hA1]
  have hS3 : t3 rS = s rS := by rw [b3 _ (by norm_num) (by norm_num) (by norm_num)]; simp [ht2, hS1]
  obtain ⟨c1, c2, c3, c4⟩ := pw_spec hp (x := rA) (e := rQ) (dst := rT) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) b2
  set t4 := (pw p rA rQ rT).exec t3 with ht4
  have hS4 : t4 rS = s rS := by rw [c3 _ (by norm_num) (by norm_num) (by norm_num), hS3]
  have hC4 : t4 rC = s rZ ^ s rQ % p := by
    rw [c3 _ (by norm_num) (by norm_num) (by norm_num), b3 _ (by norm_num) (by norm_num) (by norm_num)]
    simp [ht2]; rw [a1]
  have hR4 : t4 rR = s rA ^ ((s rQ + 1) / 2) % p := by
    rw [c3 _ (by norm_num) (by norm_num) (by norm_num), b1]
    simp [ht2, hA1, hQ1, Function.update_apply]
  have hT4 : t4 rT = s rA ^ s rQ % p := by rw [c1, hA3, hQ3]
  have hGm : G p (Function.update t4 rM (t4 rS)) := G_update c2 _ _ (c2 _ (by norm_num))
  have hex : (powPhase p).exec s = Function.update t4 rM (t4 rS) := rfl
  have hcost : (powPhase p).cost s = (pw p rZ rQ rC).cost s + ((Cmd.set rE (.div (.add (.var rQ) (.const 1)) (.const 2))).cost t1 +
      ((pw p rA rE rR).cost t2 + ((pw p rA rQ rT).cost t3 + (Cmd.set rM (.var rS)).cost t4))) := rfl
  have e1 : (Cmd.set rE (.div (.add (.var rQ) (.const 1)) (.const 2))).cost t1 ≤ K p := by
    apply set_cost_le
    · simp [Expr.nodes]
    · simp only [Expr.Small, Expr.eval, true_and]
      have : t1 rQ < p := by rw [hQ1]; exact hQp
      exact ⟨⟨lt_L this.le, lt_L (by omega)⟩, lt_L (by omega), lt_L (by omega)⟩
  have e2 := cost_copy_le hp rM rS t4
  rw [hex]
  refine ⟨hGm, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Function.update_apply, hC4]
  · simp [Function.update_apply, hR4]
  · simp [Function.update_apply, hT4]
  · simp [Function.update_apply, hS4]
  · rw [hcost]; linarith [a4, b4, c4, e1, e2]

end PowPhase

section Main
variable {p : ℕ} [Fact p.Prime]

/-- Store with the input `a` in register `0` and zeros elsewhere. -/
def initStore (a : ℕ) : Store := fun i => if i = 0 then a else 0

/-- The Tonelli-Shanks program for the prime `p`; `z` is the quadratic nonresidue, loaded into
register `1`; the input `a` is read from register `0` and the root is left in register `5`. -/
def tonelliShanks (p z : ℕ) : Cmd :=
  .seq (.set rZ (.const (z % p))) (.seq (.set rA (.mod (.var rA) (.const p)))
    (.seq (qsPhase p) (.seq (powPhase p) (outerLoop p))))

theorem tonelliShanks_spec (hp2 : p ≠ 2) (a z : ℕ) (ha : IsSquare (a : ZMod p))
    (ha0 : (a : ZMod p) ≠ 0) (hz : ¬ IsSquare (z : ZMod p)) :
    ((((tonelliShanks p z).exec (initStore a) rR : ℕ) : ZMod p)) ^ 2 = a ∧
    (a < p → (tonelliShanks p z).cost (initStore a) ≤
      1 + K p + (Nat.size p * (3 * K p) + K p + 2) + (3 * (Nat.size p * (5 * K p) + K p + 3) + 2 * K p) +
      (Nat.size p * (K p + (Nat.size p * (6 * K p) + 7 * K p + 3)) + K p)) := by
  have hp : 2 ≤ p := two_le_p
  have hpodd : p % 2 = 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  set sn := Function.update (Function.update (initStore a) rZ (z % p)) rA (a % p) with hsn
  have hexn : ((Cmd.seq (.set rZ (.const (z % p))) (.set rA (.mod (.var rA) (.const p)))).exec (initStore a)) = sn := by
    simp [exec_seq, hsn, Function.update_apply, Expr.eval, initStore]
  have hGn : G p sn := by
    intro i hi
    simp only [hsn, Function.update_apply, initStore]
    split_ifs <;> first | exact Nat.mod_lt _ (by omega) | omega
  obtain ⟨q1, q2, q3, q4, q5⟩ := qsPhase_spec hp hGn
  set sq := (qsPhase p).exec sn with hsq
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := powPhase_spec hp q1 q2
  set sp := (powPhase p).exec sq with hsp
  have hZ : sq rZ = z % p := by
    rw [q4 _ (by norm_num) (by norm_num)]; simp [hsn, Function.update_apply]
  have hA : sq rA = a % p := by
    rw [q4 _ (by norm_num) (by norm_num)]; simp [hsn, Function.update_apply]
  have hSpos : 1 ≤ sq rS := by
    by_contra h0
    have : sq rS = 0 := by omega
    rw [this] at q3; simp at q3; omega
  have hS : sq rS < Nat.size p := by
    have h1 : 2 ^ (sq rS) ≤ p - 1 := by
      calc 2 ^ (sq rS) = 1 * 2 ^ (sq rS) := by ring
        _ ≤ sq rQ * 2 ^ (sq rS) := Nat.mul_le_mul_right _ (by omega)
        _ = p - 1 := q3
    have h2 := Nat.lt_size_self p
    have h3 : sq rS < 2 ^ (sq rS) := Nat.lt_two_pow_self
    by_contra h4
    have : 2 ^ Nat.size p ≤ 2 ^ (sq rS) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  -- exponent arithmetic
  have hQh : sq rQ * 2 ^ (sq rS - 1) = p / 2 := by
    have : 2 ^ (sq rS) = 2 * 2 ^ (sq rS - 1) := by rw [← pow_succ']; congr 1; omega
    rw [this] at q3
    have : 2 * (sq rQ * 2 ^ (sq rS - 1)) = p - 1 := by rw [← q3]; ring
    omega
  have hzne : (z : ZMod p) ≠ 0 := by
    intro h0; apply hz; rw [h0]; exact ⟨0, by simp⟩
  have hzneg : (z : ZMod p) ^ (p / 2) = -1 := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one p hzne with h | h
    · exact absurd ((ZMod.euler_criterion p hzne).2 h) hz
    · exact h
  have hapow : (a : ZMod p) ^ (p / 2) = 1 := (ZMod.euler_criterion p ha0).1 ha
  have hacast : ((a % p : ℕ) : ZMod p) = a := ZMod.natCast_mod a p
  have hzcast : ((z % p : ℕ) : ZMod p) = z := ZMod.natCast_mod z p
  have hC' : ((sp rC : ℕ) : ZMod p) = (z : ZMod p) ^ (sq rQ) := by
    rw [r2, ZMod.natCast_mod]; push_cast
    rw [hZ, hzcast]
  have hT' : ((sp rT : ℕ) : ZMod p) = (a : ZMod p) ^ (sq rQ) := by
    rw [r4, ZMod.natCast_mod]; push_cast
    rw [hA, hacast]
  have hR' : ((sp rR : ℕ) : ZMod p) = (a : ZMod p) ^ ((sq rQ + 1) / 2) := by
    rw [r3, ZMod.natCast_mod]; push_cast
    rw [hA, hacast]
  have hTlt : sp rT < p := by rw [r4]; exact Nat.mod_lt _ (by omega)
  have hInv : OInv p (a : ZMod p) sp := by
    refine ⟨r1, by rw [r5]; exact hSpos, by rw [r5]; exact hS.le, ?_, ?_, ?_, ?_⟩
    · apply Nat.pos_of_ne_zero; intro h0
      have : ((sp rT : ℕ) : ZMod p) = 0 := by rw [h0]; simp
      rw [hT'] at this
      exact pow_ne_zero _ ha0 this
    · rw [hC', ← pow_mul, r5, hQh]; exact hzneg
    · rw [hT', ← pow_mul, r5, hQh]; exact hapow
    · rw [hR', hT', ← pow_mul]
      have : (sq rQ + 1) / 2 * 2 = sq rQ + 1 := by omega
      rw [this, pow_succ, mul_comm]
  have hmain : (Cmd.seq (qsPhase p) (.seq (powPhase p) (outerLoop p))).exec sn = (outerLoop p).exec sp := rfl
  obtain ⟨o1, o2⟩ := outerLoop_spec hp2 hInv
  have hex : (tonelliShanks p z).exec (initStore a) = (outerLoop p).exec sp := by
    calc (tonelliShanks p z).exec (initStore a)
        = (Cmd.seq (qsPhase p) (.seq (powPhase p) (outerLoop p))).exec
            ((Cmd.seq (.set rZ (.const (z % p))) (.set rA (.mod (.var rA) (.const p)))).exec (initStore a)) := rfl
      _ = _ := by rw [hexn]; exact hmain
  refine ⟨?_, ?_⟩
  · rw [hex]; exact o1
  · intro halt
    have hco : (tonelliShanks p z).cost (initStore a) = 1 + ((Cmd.set rA (.mod (.var rA) (.const p))).cost
        (Function.update (initStore a) rZ (z % p)) + ((qsPhase p).cost sn + ((powPhase p).cost sq +
        (outerLoop p).cost sp))) := rfl
    have e1 : (Cmd.set rA (.mod (.var rA) (.const p))).cost (Function.update (initStore a) rZ (z % p)) ≤ K p := by
      apply set_cost_le
      · simp [Expr.nodes]
      · simp only [Expr.Small, Expr.eval, true_and]
        simp [Function.update_apply, initStore]
        exact ⟨lt_L halt.le, lt_L (by omega)⟩
    rw [hco]
    linarith [e1, q5, r6, o2]

end Main

end U08W2
