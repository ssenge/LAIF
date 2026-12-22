import Mathlib
import U03W5_Slp

/-!
# Binary numbers of wires and the ripple-carry adder

`nb f n` is the value of the first `n` bits of `f`. The adder program `addS` adds two `n`-bit registers with a
carry in, using five steps per bit.
-/

namespace U03W5
open Targets U03M3

/-- Value of the first `n` bits of `f`, least significant bit first. -/
def nb (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => nb f n + 2 ^ n * (f n).toNat

theorem nb_zero (f : ℕ → Bool) : nb f 0 = 0 := rfl
theorem nb_succ (f : ℕ → Bool) (n : ℕ) : nb f (n + 1) = nb f n + 2 ^ n * (f n).toNat := rfl

theorem nb_lt (f : ℕ → Bool) (n : ℕ) : nb f n < 2 ^ n := by
  induction n with
  | zero => simp [nb]
  | succ n ih =>
    rw [nb_succ, pow_succ]
    cases f n <;> simp <;> omega

theorem nb_congr {f g : ℕ → Bool} {n : ℕ} (h : ∀ j, j < n → f j = g j) : nb f n = nb g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [nb_succ, nb_succ, ih (fun j hj => h j (by omega)), h n (by omega)]

theorem nb_false (n : ℕ) : nb (fun _ => false) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [nb_succ, ih]; simp

theorem nb_not (f : ℕ → Bool) (n : ℕ) : nb (fun j => !f j) n + nb f n + 1 = 2 ^ n := by
  induction n with
  | zero => simp [nb]
  | succ n ih =>
    rw [nb_succ, nb_succ, pow_succ]
    cases h : f n <;> simp [h] <;> omega

theorem nb_ite (c : Bool) (f g : ℕ → Bool) (n : ℕ) :
    nb (fun j => if c then f j else g j) n = if c then nb f n else nb g n := by
  cases c <;> simp

theorem nb_succ' (f : ℕ → Bool) (n : ℕ) :
    nb f (n + 1) = (f 0).toNat + 2 * nb (fun j => f (j + 1)) n := by
  induction n with
  | zero => simp [nb]
  | succ n ih => rw [nb_succ, ih, nb_succ (fun j => f (j + 1)) n]; ring

theorem nb_testBit (f : ℕ → Bool) (n : ℕ) : ∀ k, k < n → (nb f n).testBit k = f k := by
  induction n generalizing f with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    rw [nb_succ']
    cases k with
    | zero =>
      cases h : f 0 <;> simp [h, Nat.testBit_zero]
    | succ k =>
      rw [Nat.testBit_succ]
      have : ((f 0).toNat + 2 * nb (fun j => f (j + 1)) n) / 2 = nb (fun j => f (j + 1)) n := by
        cases f 0 <;> simp <;> omega
      rw [this]
      exact ih (fun j => f (j + 1)) k (by omega)

/-! ### The adder -/

/-- Carry sequence of the addition of two bit sequences with carry in `c0`. -/
def carry (a b : ℕ → Bool) (c0 : Bool) : ℕ → Bool
  | 0 => c0
  | j + 1 => xor (a j && b j) (xor (a j) (b j) && carry a b c0 j)

/-- Sum bit `j`. -/
def sumb (a b : ℕ → Bool) (c0 : Bool) (j : ℕ) : Bool := xor (xor (a j) (b j)) (carry a b c0 j)

theorem bit_add (a b c : Bool) :
    (xor (xor a b) c).toNat + 2 * (xor (a && b) (xor a b && c)).toNat = a.toNat + b.toNat + c.toNat := by
  cases a <;> cases b <;> cases c <;> decide

theorem add_nb (a b : ℕ → Bool) (c0 : Bool) (n : ℕ) :
    nb (sumb a b c0) n + 2 ^ n * (carry a b c0 n).toNat = nb a n + nb b n + c0.toNat := by
  induction n with
  | zero => simp [nb, carry]
  | succ n ih =>
    rw [nb_succ, nb_succ, nb_succ, pow_succ]
    have := bit_add (a n) (b n) (carry a b c0 n)
    have e : (carry a b c0 (n + 1)) = xor (a n && b n) (xor (a n) (b n) && carry a b c0 n) := rfl
    rw [e]
    have h2 : (sumb a b c0 n).toNat = (xor (xor (a n) (b n)) (carry a b c0 n)).toNat := rfl
    rw [h2]
    have h3 : 2 ^ n * ((xor (xor (a n) (b n)) (carry a b c0 n)).toNat +
        2 * (xor (a n && b n) (xor (a n) (b n) && carry a b c0 n)).toNat) =
        2 ^ n * ((a n).toNat + (b n).toNat + (carry a b c0 n).toNat) := by rw [this]
    nlinarith [h3, ih]

/-- Carry wire of the adder before bit `n`. -/
def carryRef (cin t0 : ℕ) : ℕ → ℕ
  | 0 => cin
  | n + 1 => t0 + 5 * n + 4

/-- One bit of the adder, written at wires `t .. t+4`. -/
def blk (a b c t : ℕ) : List St :=
  [St.xor a b, St.xor t c, St.and a b, St.and t c, St.xor (t + 2) (t + 3)]

/-- Ripple-carry adder program on `n` bits. -/
def addS (A B : ℕ → ℕ) (cin t0 : ℕ) : ℕ → List St
  | 0 => []
  | n + 1 => addS A B cin t0 n ++ blk (A n) (B n) (carryRef cin t0 n) (t0 + 5 * n)

theorem addS_length (A B : ℕ → ℕ) (cin t0 n : ℕ) : (addS A B cin t0 n).length = 5 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [addS, ih, blk]; ring

theorem blk_ok {a b c t : ℕ} (ha : a < t) (hb : b < t) (hc : c < t) : OkS t (blk a b c t) := by
  simp [blk, OkS, St.Ok]; omega

theorem blk_eval (ev : ℕ → Bool) {a b c t : ℕ} (ha : a < t) (hb : b < t) (hc : c < t) :
    (∀ q, q < t → evalS ev t (blk a b c t) q = ev q) ∧
    evalS ev t (blk a b c t) (t + 1) = xor (xor (ev a) (ev b)) (ev c) ∧
    evalS ev t (blk a b c t) (t + 4) = xor (ev a && ev b) (xor (ev a) (ev b) && ev c) := by
  have h1 : a ≠ t := by omega
  have h2 : b ≠ t := by omega
  have h3 : c ≠ t := by omega
  have h1' : a ≠ t + 1 := by omega
  have h2' : b ≠ t + 1 := by omega
  have h1'' : a ≠ t + 2 := by omega
  have h2'' : b ≠ t + 2 := by omega
  have h3' : c ≠ t + 1 := by omega
  have h3'' : c ≠ t + 3 := by omega
  have h3''' : c ≠ t + 2 := by omega
  refine ⟨fun q hq => evalS_lt ev t _ hq, ?_, ?_⟩
  · simp [blk, evalS, St.val, Function.update_apply, h1, h2, h3, h1', h2', h3']
  · have e1 : t ≠ t + 1 + 1 := by omega
    have e2 : t + 1 ≠ t + 1 + 1 := by omega
    have e3 : t ≠ t + 1 + 1 + 1 := by omega
    have e4 : t + 1 ≠ t + 1 + 1 + 1 := by omega
    have e5 : t + 2 ≠ t + 3 := by omega
    have e6 : t + 3 ≠ t + 4 := by omega
    simp [blk, evalS, St.val, Function.update_apply, h1, h2, h3, h1', h2', h3', h1'', h2'', h3'', h3''',
      e1, e2, e3, e4, e5, e6]

theorem carryRef_lt (cin t0 n : ℕ) (hc : cin < t0) : carryRef cin t0 n < t0 + 5 * n ∨ n = 0 ∧ carryRef cin t0 n < t0 := by
  cases n with
  | zero => right; exact ⟨rfl, hc⟩
  | succ n => left; simp [carryRef]; omega

theorem addS_ok (A B : ℕ → ℕ) (cin t0 n : ℕ) (hA : ∀ j, j < n → A j < t0) (hB : ∀ j, j < n → B j < t0)
    (hc : cin < t0) : OkS t0 (addS A B cin t0 n) := by
  induction n with
  | zero => simp [addS, OkS]
  | succ n ih =>
    rw [addS, OkS_append, addS_length]
    refine ⟨ih (fun j hj => hA j (by omega)) (fun j hj => hB j (by omega)), ?_⟩
    have := hA n (by omega)
    have := hB n (by omega)
    apply blk_ok (by omega) (by omega)
    rcases carryRef_lt cin t0 n hc with h | ⟨_, h⟩ <;> omega

theorem addS_eval (A B : ℕ → ℕ) (cin t0 : ℕ) (ev0 : ℕ → Bool) (n : ℕ) (hA : ∀ j, j < n → A j < t0)
    (hB : ∀ j, j < n → B j < t0) (hc : cin < t0) :
    let ev := evalS ev0 t0 (addS A B cin t0 n)
    (∀ q, q < t0 → ev q = ev0 q) ∧
    (∀ j, j < n → ev (t0 + 5 * j + 1) = sumb (fun j => ev0 (A j)) (fun j => ev0 (B j)) (ev0 cin) j) ∧
    ev (carryRef cin t0 n) = carry (fun j => ev0 (A j)) (fun j => ev0 (B j)) (ev0 cin) n := by
  induction n with
  | zero => simp [addS, evalS, carryRef, carry]
  | succ n ih =>
    obtain ⟨i1, i2, i3⟩ := ih (fun j hj => hA j (by omega)) (fun j hj => hB j (by omega))
    have hAn := hA n (by omega)
    have hBn := hB n (by omega)
    have hcn : carryRef cin t0 n < t0 + 5 * n := by
      rcases carryRef_lt cin t0 n hc with h | ⟨h1, h⟩
      · exact h
      · subst h1; simp [carryRef]; omega
    simp only [addS, evalS_append, addS_length]
    set evn := evalS ev0 t0 (addS A B cin t0 n) with hevn
    obtain ⟨b1, b2, b3⟩ := blk_eval evn (a := A n) (b := B n) (c := carryRef cin t0 n) (t := t0 + 5 * n)
      (by omega) (by omega) hcn
    refine ⟨fun q hq => ?_, fun j hj => ?_, ?_⟩
    · rw [b1 q (by omega), i1 q hq]
    · by_cases hjn : j = n
      · subst hjn
        rw [b2, i3, i1 _ hAn, i1 _ hBn]; rfl
      · rw [show t0 + 5 * j + 1 = t0 + 5 * j + 1 from rfl, b1 _ (by omega)]
        exact i2 j (by omega)
    · have : carryRef cin t0 (n + 1) = t0 + 5 * n + 4 := rfl
      rw [this, b3, i1 _ hAn, i1 _ hBn, i3]; rfl

/-! ### Multiplexer, constants -/

/-- One bit of a multiplexer, at wires `t .. t+2`: the wire `t+2` is `d` if `c` holds and `a` otherwise. -/
def mblk (a d c t : ℕ) : List St := [St.xor a d, St.and c t, St.xor a (t + 1)]

theorem mblk_ok {a d c t : ℕ} (ha : a < t) (hd : d < t) (hc : c < t) : OkS t (mblk a d c t) := by
  simp [mblk, OkS, St.Ok]; omega

theorem mblk_eval (ev : ℕ → Bool) {a d c t : ℕ} (ha : a < t) (hd : d < t) (hc : c < t) :
    (∀ q, q < t → evalS ev t (mblk a d c t) q = ev q) ∧
    evalS ev t (mblk a d c t) (t + 2) = if ev c then ev d else ev a := by
  have h1 : a ≠ t := by omega
  have h2 : d ≠ t := by omega
  have h3 : c ≠ t := by omega
  have h1' : a ≠ t + 1 := by omega
  have h2' : d ≠ t + 1 := by omega
  have h3' : c ≠ t + 1 := by omega
  have e1 : t ≠ t + 1 + 1 := by omega
  have e2 : t + 1 ≠ t + 1 + 1 := by omega
  have h1'' : a ≠ t + 1 + 1 := by omega
  refine ⟨fun q hq => evalS_lt ev t _ hq, ?_⟩
  simp [mblk, evalS, St.val, Function.update_apply, h1, h2, h3, h1', h2', h3', e1, e2, h1'']
  cases ev c <;> cases ev a <;> cases ev d <;> simp

/-- Multiplexer on `n` bits. -/
def muxS (T D : ℕ → ℕ) (c t0 : ℕ) : ℕ → List St
  | 0 => []
  | n + 1 => muxS T D c t0 n ++ mblk (T n) (D n) c (t0 + 3 * n)

theorem muxS_length (T D : ℕ → ℕ) (c t0 n : ℕ) : (muxS T D c t0 n).length = 3 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [muxS, ih, mblk]; ring

theorem muxS_ok (T D : ℕ → ℕ) (c t0 n : ℕ) (hT : ∀ j, j < n → T j < t0) (hD : ∀ j, j < n → D j < t0)
    (hc : c < t0) : OkS t0 (muxS T D c t0 n) := by
  induction n with
  | zero => simp [muxS, OkS]
  | succ n ih =>
    rw [muxS, OkS_append, muxS_length]
    refine ⟨ih (fun j hj => hT j (by omega)) (fun j hj => hD j (by omega)), ?_⟩
    have := hT n (by omega)
    have := hD n (by omega)
    exact mblk_ok (by omega) (by omega) (by omega)

theorem muxS_eval (T D : ℕ → ℕ) (c t0 : ℕ) (ev0 : ℕ → Bool) (n : ℕ) (hT : ∀ j, j < n → T j < t0)
    (hD : ∀ j, j < n → D j < t0) (hc : c < t0) :
    let ev := evalS ev0 t0 (muxS T D c t0 n)
    (∀ q, q < t0 → ev q = ev0 q) ∧
    (∀ j, j < n → ev (t0 + 3 * j + 2) = if ev0 c then ev0 (D j) else ev0 (T j)) := by
  induction n with
  | zero => simp [muxS, evalS]
  | succ n ih =>
    obtain ⟨i1, i2⟩ := ih (fun j hj => hT j (by omega)) (fun j hj => hD j (by omega))
    have hTn := hT n (by omega)
    have hDn := hD n (by omega)
    simp only [muxS, evalS_append, muxS_length]
    set evn := evalS ev0 t0 (muxS T D c t0 n) with hevn
    obtain ⟨b1, b2⟩ := mblk_eval evn (a := T n) (d := D n) (c := c) (t := t0 + 3 * n)
      (by omega) (by omega) (by omega)
    refine ⟨fun q hq => ?_, fun j hj => ?_⟩
    · rw [b1 q (by omega), i1 q hq]
    · by_cases hjn : j = n
      · subst hjn
        rw [b2, i1 _ hTn, i1 _ hDn, i1 _ hc]
      · rw [b1 _ (by omega)]
        exact i2 j (by omega)

/-- Constant wires with prescribed values. -/
def constS (f : ℕ → Bool) : ℕ → List St
  | 0 => []
  | n + 1 => constS f n ++ [if f n then St.one else St.zero]

theorem constS_length (f : ℕ → Bool) (n : ℕ) : (constS f n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [constS, ih]

theorem constS_ok (f : ℕ → Bool) (t0 n : ℕ) : OkS t0 (constS f n) := by
  induction n with
  | zero => simp [constS, OkS]
  | succ n ih =>
    rw [constS, OkS_append, constS_length]
    refine ⟨ih, ?_⟩
    cases f n <;> simp [OkS, St.Ok]

theorem constS_eval (f : ℕ → Bool) (t0 : ℕ) (ev0 : ℕ → Bool) (n : ℕ) :
    let ev := evalS ev0 t0 (constS f n)
    (∀ q, q < t0 → ev q = ev0 q) ∧ (∀ j, j < n → ev (t0 + j) = f j) := by
  induction n with
  | zero => simp [constS, evalS]
  | succ n ih =>
    obtain ⟨i1, i2⟩ := ih
    simp only [constS, evalS_append, constS_length]
    set evn := evalS ev0 t0 (constS f n) with hevn
    have key : evalS evn (t0 + n) [if f n then St.one else St.zero] = Function.update evn (t0 + n)
        (f n) := by
      cases f n <;> simp [evalS, St.val]
    rw [key]
    refine ⟨fun q hq => ?_, fun j hj => ?_⟩
    · rw [Function.update_of_ne (by omega), i1 q hq]
    · by_cases hjn : j = n
      · subst hjn; simp
      · rw [Function.update_of_ne (by omega)]; exact i2 j (by omega)

end U03W5
