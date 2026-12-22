import Mathlib
import U08W2_Arith
import U08V2_Arith

/-!
# Compiling unit-cost field programs over `ZMod p` to bit-cost register programs

Every instruction of a straight-line program over `ZMod p` becomes one command of the bit-cost register
machine. Data registers `q` live in the machine registers `enc q`, an injective map into the naturals at
least `32`; the machine registers below `32` are scratch registers used by the modular exponentiation.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace U08V2

open U08W2

/-- The absolute constant of the cost bound. -/
def Cbit : ℕ := 100

theorem Cbit_eq : Cbit = 100 := rfl

/-- `d := (a + b) mod p`. -/
def addCmd (p a b d : ℕ) : Cmd := .set d (.mod (.add (.var a) (.var b)) (.const p))

/-- `d := (a + (p - b)) mod p`. -/
def subCmd (p a b d : ℕ) : Cmd :=
  .set d (.mod (.add (.var a) (.sub (.const p) (.var b))) (.const p))

/-- `d := src ^ e mod p`, computed in the scratch registers `0, 1, 2`. -/
def powCmd (p src dst e : ℕ) : Cmd :=
  .seq (.set 0 (.var src)) (.seq (.set 1 (.const e)) (.seq (powMod p 0 1 2) (.set dst (.var 2))))

/-- One command per instruction. The Legendre symbol is `a ^ ((p-1)/2)`, whose residue already lies in
`{0, 1, p - 1}`, so the final map `1 ↦ 1, p - 1 ↦ p - 1, 0 ↦ 0` is the identity. -/
def compileInstr (p : ℕ) (enc : LegH.Reg → ℕ) (x : LegH.Instr (ZMod p)) : Cmd :=
  match x.op with
  | .const c => .set (enc x.dst) (.const c.val)
  | .add i j => addCmd p (enc i) (enc j) (enc x.dst)
  | .sub i j => subCmd p (enc i) (enc j) (enc x.dst)
  | .mul i j => mulmod p (enc i) (enc j) (enc x.dst)
  | .inv i => powCmd p (enc i) (enc x.dst) (p - 2)
  | .leg i => powCmd p (enc i) (enc x.dst) ((p - 1) / 2)

/-- The compiled program: the commands of the instructions, concatenated with `Cmd.seq`. -/
def compile (p : ℕ) (enc : LegH.Reg → ℕ) : LegH.Prog (ZMod p) → Cmd
  | [] => .skip
  | x :: P => .seq (compileInstr p enc x) (compile p enc P)

/-- The data registers hold residues, and so do all scratch registers. -/
def Inv (p : ℕ) (enc : LegH.Reg → ℕ) (s : Store) : Prop := G p s ∧ ∀ q, s (enc q) < p

/-- Machine store `s` represents the field assignment `r`. -/
def Rel (p : ℕ) (enc : LegH.Reg → ℕ) (r : LegH.Reg → ZMod p) (s : Store) : Prop :=
  ∀ q, s (enc q) = (r q).val

theorem G_update_far {p : ℕ} {s : Store} (h : G p s) {d : ℕ} (hd : 32 ≤ d) (v : ℕ) :
    G p (Function.update s d v) := by
  intro j hj
  rw [Function.update_of_ne (by omega)]
  exact h j hj

theorem sq_le_cube (X : ℕ) (hX : 1 ≤ X) : X ^ 2 ≤ X ^ 3 := Nat.pow_le_pow_right hX (by omega)

variable {p : ℕ} [Fact p.Prime]

theorem two_le_p : 2 ≤ p := (Fact.out : p.Prime).two_le

theorem powMod_spec {p B E R : ℕ} (hp : 2 ≤ p) (hBE : B ≠ E) (hBR : B ≠ R) (hER : E ≠ R)
    (hB32 : B < 32) (hE32 : E < 32) (hR32 : R < 32) {s : Store} (hG : G p s) :
    (powMod p B E R).exec s R = s B ^ s E % p ∧ G p ((powMod p B E R).exec s) ∧
    (∀ j, j ≠ B → j ≠ E → j ≠ R → (powMod p B E R).exec s j = s j) := by
  have hF : Nat.size (s E) ≤ Nat.size p := Nat.size_le_size (hG E hE32).le
  obtain ⟨h1, h2, h3, h4⟩ := powModF_spec hp hBE hBR hER hB32 hE32 hR32 hG hF
  exact ⟨h1, h2, h3⟩

theorem powCmd_spec {p src dst e : ℕ} (hp : 2 ≤ p) (hdst : 32 ≤ dst) {s : Store} (hG : G p s)
    (hsrc : s src < p) (he : e < p) :
    (powCmd p src dst e).exec s dst = s src ^ e % p ∧ G p ((powCmd p src dst e).exec s) ∧
    (∀ j, 32 ≤ j → j ≠ dst → (powCmd p src dst e).exec s j = s j) ∧
    (powCmd p src dst e).cost s ≤ 3 + 100 * (Nat.size p + 1) ^ 3 := by
  set s1 : Store := Function.update (Function.update s 0 (s src)) 1 e with hs1
  have hG1 : G p s1 := G_update (G_update hG 0 _ hsrc) 1 _ he
  have e0 : s1 0 = s src := by simp [hs1]
  have e1 : s1 1 = e := by simp [hs1]
  have hex : (powCmd p src dst e).exec s =
      Function.update ((powMod p 0 1 2).exec s1) dst ((powMod p 0 1 2).exec s1 2) := by
    simp [powCmd, exec_seq, hs1, Expr.eval]
  obtain ⟨p1, p2, p3⟩ := powMod_spec hp (B := 0) (E := 1) (R := 2) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hG1
  have hd2 : dst ≠ 2 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hex]; simp [p1, e0, e1]
  · rw [hex]
    exact G_update_far p2 hdst _
  · intro j hj hjd
    rw [hex, Function.update_of_ne hjd, p3 j (by omega) (by omega) (by omega)]
    simp [hs1, Function.update_of_ne (show j ≠ 0 by omega), Function.update_of_ne (show j ≠ 1 by omega)]
  · have hc : (powMod p 0 1 2).cost s1 ≤ 100 * (Nat.size (s1 1) + 1) * (Nat.size p + 1) ^ 2 :=
      powMod_cost hp (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hG1
    rw [e1] at hc
    have hsz : Nat.size e ≤ Nat.size p := Nat.size_le_size he.le
    have hX : 100 * (Nat.size e + 1) * (Nat.size p + 1) ^ 2 ≤ 100 * (Nat.size p + 1) ^ 3 := by
      calc 100 * (Nat.size e + 1) * (Nat.size p + 1) ^ 2
          ≤ 100 * (Nat.size p + 1) * (Nat.size p + 1) ^ 2 := by gcongr
        _ = 100 * (Nat.size p + 1) ^ 3 := by ring
    have hcs : (powCmd p src dst e).cost s = 1 + (1 + ((powMod p 0 1 2).cost s1 + 1)) := by
      simp [powCmd, cost_seq, exec_seq, hs1, Expr.cost, Expr.eval]
    rw [hcs]
    omega


theorem addCmd_cost_le {p a b d : ℕ} (hp : 2 ≤ p) {s : Store} (ha : s a < p) (hb : s b < p) :
    (addCmd p a b d).cost s ≤ K p := by
  apply set_cost_le
  · simp [Expr.nodes]
  · simp only [Expr.Small, Expr.eval, true_and]
    refine ⟨⟨lt_L ha.le, lt_L hb.le⟩, lt_L2 ?_, lt_L (le_refl p)⟩
    nlinarith

theorem subCmd_cost_le {p a b d : ℕ} (hp : 2 ≤ p) {s : Store} (ha : s a < p) (hb : s b < p) :
    (subCmd p a b d).cost s ≤ 7 * (2 * Nat.size p + 1) ^ 2 := by
  have h := Expr.cost_le (L := 2 * Nat.size p)
    (.mod (.add (.var a) (.sub (.const p) (.var b))) (.const p)) s (by
      simp only [Expr.Small, Expr.eval, true_and]
      have h2 : s a + (p - s b) ≤ 2 * p := by omega
      refine ⟨⟨⟨lt_L (le_refl p), lt_L hb.le⟩, lt_L ha.le, lt_L (by omega)⟩,
        lt_L2 ?_, lt_L (le_refl p)⟩
      nlinarith)
  simpa [subCmd, Expr.nodes] using h

theorem K_le (p : ℕ) : K p ≤ 20 * (Nat.size p + 1) ^ 2 := by
  unfold K; generalize Nat.size p = x; nlinarith [Nat.zero_le x]

theorem seven_le (p : ℕ) : 7 * (2 * Nat.size p + 1) ^ 2 ≤ 28 * (Nat.size p + 1) ^ 2 := by
  generalize Nat.size p = x; nlinarith [Nat.zero_le x]

theorem Rel_lt {enc : LegH.Reg → ℕ} {r : LegH.Reg → ZMod p} {s : Store} (hR : Rel p enc r s)
    (q : LegH.Reg) : s (enc q) < p := by
  rw [hR q]; exact ZMod.val_lt _

theorem compileInstr_spec (hp2 : p ≠ 2) (enc : LegH.Reg → ℕ) (h32 : ∀ q, 32 ≤ enc q)
    (x : LegH.Instr (ZMod p)) (r : LegH.Reg → ZMod p) {s : Store} (hG : G p s)
    (hR : Rel p enc r s) :
    G p ((compileInstr p enc x).exec s) ∧
    (compileInstr p enc x).exec s (enc x.dst) = (x.op.eval r).val ∧
    (∀ j, 32 ≤ j → j ≠ enc x.dst → (compileInstr p enc x).exec s j = s j) ∧
    (compileInstr p enc x).cost s ≤ Cbit * (Nat.size p + 1) ^ 3 + Cbit := by
  have hp : 2 ≤ p := two_le_p
  have hX : (Nat.size p + 1) ^ 2 ≤ (Nat.size p + 1) ^ 3 := sq_le_cube _ (by omega)
  have hKb := K_le p
  have h7 := seven_le p
  have hR' : ∀ q, s (enc q) = (r q).val := hR
  obtain ⟨d, op⟩ := x
  have hdd := h32 d
  cases op with
  | const c =>
    simp only [compileInstr, exec_set, cost_set]
    refine ⟨G_update_far hG hdd _, by simp [LegH.Op.eval, Expr.eval], ?_, ?_⟩
    · intro j _ hj; exact Function.update_of_ne hj _ _
    · simp [Expr.cost, Cbit] <;> nlinarith
  | add i j =>
    have hi := Rel_lt hR i
    have hj := Rel_lt hR j
    have hv : (LegH.Op.add i j).eval r = r i + r j := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [compileInstr, addCmd, exec_set]
      exact G_update_far hG hdd _
    · simp [compileInstr, addCmd, Expr.eval, hv, val_add_eq, hR']
    · intro j' _ hj'; simp [compileInstr, addCmd, Function.update_of_ne hj']
    · have := addCmd_cost_le (d := enc d) hp hi hj
      simp only [compileInstr]
      rw [Cbit_eq]; linarith
  | sub i j =>
    have hi := Rel_lt hR i
    have hj := Rel_lt hR j
    have hv : (LegH.Op.sub i j).eval r = r i - r j := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [compileInstr, subCmd, exec_set]
      exact G_update_far hG hdd _
    · simp [compileInstr, subCmd, Expr.eval, hv, val_sub_eq, hR']
    · intro j' _ hj'; simp [compileInstr, subCmd, Function.update_of_ne hj']
    · have := subCmd_cost_le (d := enc d) hp hi hj
      simp only [compileInstr]
      rw [Cbit_eq]; linarith
  | mul i j =>
    have hi := Rel_lt hR i
    have hj := Rel_lt hR j
    have hv : (LegH.Op.mul i j).eval r = r i * r j := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [compileInstr, exec_mulmod]
      exact G_update_far hG hdd _
    · simp [compileInstr, exec_mulmod, hv, val_mul_eq, hR']
    · intro j' _ hj'; simp [compileInstr, exec_mulmod, Function.update_of_ne hj']
    · have := cost_mulmod_le (t := enc d) hp hi hj
      simp only [compileInstr]
      rw [Cbit_eq]; linarith
  | inv i =>
    have hi := Rel_lt hR i
    obtain ⟨a1, a2, a3, a4⟩ := powCmd_spec (dst := enc d) hp hdd hG hi (show p - 2 < p by omega)
    have hv : (LegH.Op.inv i).eval r = (r i)⁻¹ := rfl
    refine ⟨a2, ?_, a3, ?_⟩
    · simp only [compileInstr]
      rw [a1, hv, val_inv_eq hp2, hR]
    · simp only [compileInstr]; rw [Cbit_eq]; linarith
  | leg i =>
    have hi := Rel_lt hR i
    obtain ⟨a1, a2, a3, a4⟩ := powCmd_spec (dst := enc d) hp hdd hG hi
      (show (p - 1) / 2 < p by omega)
    have hv : (LegH.Op.leg i).eval r = LegH.legVal (r i) := rfl
    refine ⟨a2, ?_, a3, ?_⟩
    · simp only [compileInstr]
      rw [a1, hv, val_legVal_eq hp2, hR]
    · simp only [compileInstr]; rw [Cbit_eq]; linarith

/-- **Correctness of the compiled program.** If the data registers hold the residues of the field
assignment `r` and the registers below `32` hold residues, then afterwards the data registers hold the
residues of `run P r`, every register that is neither a data register nor a scratch register is unchanged,
and the scratch registers still hold residues. -/
theorem compile_correct (hp2 : p ≠ 2) (enc : LegH.Reg → ℕ) (hinj : Function.Injective enc)
    (h32 : ∀ q, 32 ≤ enc q) (P : LegH.Prog (ZMod p)) (r : LegH.Reg → ZMod p) (s : Store)
    (hR : ∀ q, s (enc q) = (r q).val) (hG : ∀ j, j < 32 → s j < p) :
    (∀ q, ((compile p enc P).exec s) (enc q) = ((LegH.run P r) q).val) ∧
    (∀ j, (∀ q, enc q ≠ j) → 32 ≤ j → (compile p enc P).exec s j = s j) ∧
    G p ((compile p enc P).exec s) := by
  induction P generalizing r s with
  | nil => exact ⟨hR, fun _ _ _ => rfl, hG⟩
  | cons x P ih =>
    obtain ⟨b1, b2, b3, b4⟩ := compileInstr_spec hp2 enc h32 x r hG hR
    set s1 := (compileInstr p enc x).exec s with hs1
    have hR1 : Rel p enc (x.exec r) s1 := by
      intro q
      by_cases hq : q = x.dst
      · subst hq; rw [b2]; simp [LegH.Instr.exec]
      · have hne : enc q ≠ enc x.dst := fun h => hq (hinj h)
        rw [b3 _ (h32 q) hne, hR q]
        simp [LegH.Instr.exec, Function.update_of_ne hq]
    obtain ⟨c1, c2, c3⟩ := ih (x.exec r) s1 hR1 b1
    have e : (compile p enc (x :: P)).exec s = (compile p enc P).exec s1 := rfl
    rw [e]
    refine ⟨c1, ?_, c3⟩
    intro j hj h32j
    rw [c2 j hj h32j]
    exact b3 j h32j (fun h => hj x.dst h.symm)

/-- The invariant yields a field assignment represented by the store. -/
theorem exists_rel {enc : LegH.Reg → ℕ} {s : Store} (h : ∀ q, s (enc q) < p) :
    ∃ r : LegH.Reg → ZMod p, Rel p enc r s := by
  refine ⟨fun q => (s (enc q) : ZMod p), fun q => ?_⟩
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (h q)]

/-- **Cost of the compiled program**: at most `Cbit * (size p + 1) ^ 3 + Cbit` bit operations per
instruction. -/
theorem compile_cost (hp2 : p ≠ 2) (enc : LegH.Reg → ℕ) (hinj : Function.Injective enc)
    (h32 : ∀ q, 32 ≤ enc q) (P : LegH.Prog (ZMod p)) (s : Store) (hI : Inv p enc s) :
    (compile p enc P).cost s ≤ P.length * (Cbit * (Nat.size p + 1) ^ 3 + Cbit) := by
  obtain ⟨hG, hd⟩ := hI
  obtain ⟨r, hR⟩ := exists_rel (enc := enc) hd
  induction P generalizing r s with
  | nil => simp [compile]
  | cons x P ih =>
    obtain ⟨b1, b2, b3, b4⟩ := compileInstr_spec hp2 enc h32 x r hG hR
    set s1 := (compileInstr p enc x).exec s with hs1
    have hR1 : Rel p enc (x.exec r) s1 := by
      intro q
      by_cases hq : q = x.dst
      · subst hq; rw [b2]; simp [LegH.Instr.exec]
      · have hne : enc q ≠ enc x.dst := fun h => hq (hinj h)
        rw [b3 _ (h32 q) hne, hR q]
        simp [LegH.Instr.exec, Function.update_of_ne hq]
    have := ih s1 b1 (fun q => Rel_lt hR1 q) (x.exec r) hR1
    have e : (compile p enc (x :: P)).cost s =
        (compileInstr p enc x).cost s + (compile p enc P).cost s1 := rfl
    rw [e, List.length_cons]
    nlinarith

end U08V2
