import Mathlib
import U03M3_Main
import U03W5_Mul

/-!
# The product modulo a prime by a reversible circuit

The program `mulProg p w` multiplies two `w`-bit numbers modulo `p`, where `2 ^ (w - 1) ≤ p < 2 ^ w`, with
`O(w ^ 2)` steps. The compute-copy-uncompute construction turns it into a gate list.
-/

namespace U03W5
open Targets U03M3

/-! ### The Horner recurrence -/

/-- Number formed by the top `i` bits of the first `w` bits of `xs`. -/
def top (xs : ℕ → Bool) (w i : ℕ) : ℕ := nb (fun j => xs (w - i + j)) i

theorem top_succ (xs : ℕ → Bool) (w i : ℕ) (hi : i < w) :
    top xs w (i + 1) = (xs (w - 1 - i)).toNat + 2 * top xs w i := by
  unfold top
  rw [nb_succ']
  congr 2
  · congr 2; omega
  · apply nb_congr; intro j hj; congr 1; omega

theorem iterV_top (p Y w : ℕ) (xs : ℕ → Bool) (cnt : ℕ) : ∀ i, i + cnt ≤ w →
    iterV p Y w xs i cnt ((top xs w i * Y) % p) = (top xs w (i + cnt) * Y) % p := by
  induction cnt with
  | zero => intro i _; rfl
  | succ cnt ih =>
    intro i hi
    simp only [iterV]
    have h1 : stepV p Y (xs (w - 1 - i)) ((top xs w i * Y) % p) = (top xs w (i + 1) * Y) % p := by
      unfold stepV
      rw [top_succ xs w i (by omega)]
      have : 2 * (top xs w i * Y % p) + (xs (w - 1 - i)).toNat * Y ≡
          2 * (top xs w i * Y) + (xs (w - 1 - i)).toNat * Y [MOD p] :=
        Nat.ModEq.add_right _ (Nat.ModEq.mul_left 2 (Nat.mod_modEq _ _))
      unfold Nat.ModEq at this
      rw [this]; congr 1; ring
    rw [h1, ih (i + 1) (by omega)]
    congr 3; omega

theorem iterV_all (p Y w : ℕ) (xs : ℕ → Bool) :
    iterV p Y w xs 0 w 0 = (nb (fun j => xs j) w * Y) % p := by
  have := iterV_top p Y w xs w 0 (by omega)
  simp only [top, Nat.zero_add, Nat.sub_zero, nb, Nat.zero_mul, Nat.zero_mod, Nat.sub_self, Nat.zero_add] at this ⊢
  exact this

/-! ### The program -/

/-- Wires and constants, then `w` rounds. Inputs: `x` on wires `0 .. w-1`, `y` on wires `w .. 2w-1`. -/
def mulProg (p w : ℕ) : List St :=
  [St.zero] ++ constS (fun j => !(2 * p).testBit j) (w + 2) ++ constS (fun j => !p.testBit j) (w + 2) ++
    [St.one] ++
    roundsS (w + w) (w + w + 1 + 2 * (w + 2)) (fun j => w + w + 1 + j) (fun j => w + w + 1 + (w + 2) + j) w
      (fun j => w + j) 0 w (fun _ => w + w) (w + w + 2 * (w + 2) + 2)

/-- Wires holding the result. -/
def mulOut (w : ℕ) : ℕ → ℕ :=
  roundsOut w 0 w (fun _ => w + w) (w + w + 2 * (w + 2) + 2)

theorem mulProg_length (p w : ℕ) : (mulProg p w).length = 2 * (w + 2) + 2 + 22 * (w + 2) * w := by
  simp only [mulProg, List.length_append, constS_length, roundsS_length, List.length_singleton]; ring

/-- The constant part of the program. -/
def preS (p w : ℕ) : List St :=
  [St.zero] ++ constS (fun j => !(2 * p).testBit j) (w + 2) ++ constS (fun j => !p.testBit j) (w + 2) ++ [St.one]

theorem preS_length (p w : ℕ) : (preS p w).length = 2 * (w + 2) + 2 := by
  simp only [preS, List.length_append, constS_length, List.length_singleton]; ring

theorem preS_ok (p w : ℕ) (t : ℕ) : OkS t (preS p w) := by
  unfold preS
  simp only [OkS_append, List.length_append, constS_length, List.length_singleton]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> first | exact constS_ok _ _ _ | simp [OkS, St.Ok]

theorem preS_eval (p w : ℕ) (ev0 : ℕ → Bool) :
    let ev := evalS ev0 (w + w) (preS p w)
    (∀ q, q < w + w → ev q = ev0 q) ∧ ev (w + w) = false ∧
    (∀ j, j < w + 2 → ev (w + w + 1 + j) = !(2 * p).testBit j) ∧
    (∀ j, j < w + 2 → ev (w + w + 1 + (w + 2) + j) = !p.testBit j) ∧
    ev (w + w + 1 + 2 * (w + 2)) = true := by
  intro ev
  have hev0 : ev = evalS ev0 (w + w) (preS p w) := rfl
  have h0 : evalS ev0 (w + w) [St.zero] = Function.update ev0 (w + w) false := by simp [evalS, St.val]
  obtain ⟨c1, c2⟩ := constS_eval (fun j => !(2 * p).testBit j) (w + w + 1) (Function.update ev0 (w + w) false) (w + 2)
  set e1 := evalS (Function.update ev0 (w + w) false) (w + w + 1) (constS (fun j => !(2 * p).testBit j) (w + 2))
    with he1
  obtain ⟨d1, d2⟩ := constS_eval (fun j => !p.testBit j) (w + w + 1 + (w + 2)) e1 (w + 2)
  set e2 := evalS e1 (w + w + 1 + (w + 2)) (constS (fun j => !p.testBit j) (w + 2)) with he2
  have h3 : evalS e2 (w + w + 1 + (w + 2) + (w + 2)) [St.one] =
      Function.update e2 (w + w + 1 + (w + 2) + (w + 2)) true := by simp [evalS, St.val]
  have hev : ev = Function.update e2 (w + w + 1 + (w + 2) + (w + 2)) true := by
    rw [hev0]
    unfold preS
    simp only [evalS_append, List.length_append, constS_length, List.length_singleton]
    rw [h0]
    rw [show w + w + (1 + (w + 2)) = w + w + 1 + (w + 2) by omega,
      show w + w + (1 + (w + 2) + (w + 2)) = w + w + 1 + (w + 2) + (w + 2) by omega]
    rw [← he1, ← he2, h3]
  rw [hev]
  refine ⟨fun q hq => ?_, ?_, fun j hj => ?_, fun j hj => ?_, ?_⟩
  · rw [Function.update_of_ne (by omega), d1 q (by omega), c1 q (by omega), Function.update_of_ne (by omega)]
  · rw [Function.update_of_ne (by omega), d1 _ (by omega), c1 _ (by omega)]; simp
  · rw [Function.update_of_ne (by omega), d1 _ (by omega)]; exact c2 j hj
  · rw [Function.update_of_ne (by omega)]; exact d2 j hj
  · rw [show w + w + 1 + 2 * (w + 2) = w + w + 1 + (w + 2) + (w + 2) by ring]; simp

theorem mulProg_eq (p w : ℕ) : mulProg p w = preS p w ++
    roundsS (w + w) (w + w + 1 + 2 * (w + 2)) (fun j => w + w + 1 + j) (fun j => w + w + 1 + (w + 2) + j) w
      (fun j => w + j) 0 w (fun _ => w + w) (w + w + 2 * (w + 2) + 2) := rfl

theorem mulProg_spec (p w : ℕ) (hp0 : 0 < p) (hp1 : p < 2 ^ w) (hp2 : 2 ^ w ≤ 2 * p) (hw : 0 < w)
    (ev0 : ℕ → Bool) :
    OkS (w + w) (mulProg p w) ∧
    ∀ k, k < w → evalS ev0 (w + w) (mulProg p w) (mulOut w k) =
      ((nb (fun j => ev0 j) w * nb (fun j => ev0 (w + j)) w) % p).testBit k := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := preS_eval p w ev0
  set ev1 := evalS ev0 (w + w) (preS p w) with hev1
  have hlen := preS_length p w
  have hW2 : 2 ^ (w + 2) = 4 * 2 ^ w := by ring
  have hK2 : nb (fun j => ev1 (w + w + 1 + j)) (w + 2) + 2 * p + 1 = 2 ^ (w + 2) := by
    have e : nb (fun j => ev1 (w + w + 1 + j)) (w + 2) = nb (fun j => !(2 * p).testBit j) (w + 2) := by
      apply nb_congr; intro j hj; exact p3 j hj
    have h1 := nb_not (fun j => (2 * p).testBit j) (w + 2)
    rw [nb_testBit_val, Nat.mod_eq_of_lt (by omega)] at h1
    rw [e]; exact h1
  have hK1 : nb (fun j => ev1 (w + w + 1 + (w + 2) + j)) (w + 2) + p + 1 = 2 ^ (w + 2) := by
    have e : nb (fun j => ev1 (w + w + 1 + (w + 2) + j)) (w + 2) = nb (fun j => !p.testBit j) (w + 2) := by
      apply nb_congr; intro j hj; exact p4 j hj
    have h1 := nb_not (fun j => p.testBit j) (w + 2)
    rw [nb_testBit_val, Nat.mod_eq_of_lt (by omega)] at h1
    rw [e]; exact h1
  have hR : nb (fun j => ev1 ((fun _ => w + w) j)) (w + 2) < p := by
    simp only [p2, nb_false]; exact hp0
  obtain ⟨r1, r2, r3⟩ := roundsS_spec (Z0 := w + w) (one := w + w + 1 + 2 * (w + 2))
    (K2 := fun j => w + w + 1 + j) (K1 := fun j => w + w + 1 + (w + 2) + j) (w := w) (yr := fun j => w + j)
    p hp0 hp1 hp2 w 0 (fun _ => w + w) (w + w + 2 * (w + 2) + 2) ev1 (by omega) (by omega) (by omega)
    (fun j hj => by omega) (fun j hj => by omega) (by omega) (fun j hj => by omega) (fun j hj => by omega)
    p2 p5 hK2 hK1 hR
  have hall : evalS ev0 (w + w) (mulProg p w) = evalS ev1 (w + w + 2 * (w + 2) + 2)
      (roundsS (w + w) (w + w + 1 + 2 * (w + 2)) (fun j => w + w + 1 + j) (fun j => w + w + 1 + (w + 2) + j) w
        (fun j => w + j) 0 w (fun _ => w + w) (w + w + 2 * (w + 2) + 2)) := by
    rw [mulProg_eq, evalS_append, hlen]
    congr 1
  refine ⟨?_, fun k hk => ?_⟩
  · rw [mulProg_eq, OkS_append, hlen]
    refine ⟨preS_ok p w _, ?_⟩
    rw [show w + w + (2 * (w + 2) + 2) = w + w + 2 * (w + 2) + 2 by ring]
    exact r1
  · rw [hall]
    have hbit := nb_testBit (fun j => evalS ev1 (w + w + 2 * (w + 2) + 2)
      (roundsS (w + w) (w + w + 1 + 2 * (w + 2)) (fun j => w + w + 1 + j) (fun j => w + w + 1 + (w + 2) + j) w
        (fun j => w + j) 0 w (fun _ => w + w) (w + w + 2 * (w + 2) + 2)) (mulOut w j)) (w + 2) k (by omega)
    rw [← hbit]
    unfold mulOut
    rw [r3]
    have hy : nb (fun j => ev1 (w + j)) w = nb (fun j => ev0 (w + j)) w := by
      apply nb_congr; intro j hj; exact p1 _ (by omega)
    have h0 : nb (fun j => ev1 ((fun _ => w + w) j)) (w + 2) = 0 := by simp only [p2, nb_false]
    simp only [h0, hy]
    rw [iterV_congr p _ w w 0 0 (xs' := fun j => ev0 j) (by omega) (fun j hj => p1 j (by omega)), iterV_all]

/-! ### Bridge to bit strings and the final statement -/

theorem nb_eq_sum (f : ℕ → Bool) (n : ℕ) : nb f n = ∑ i ∈ Finset.range n, if f i then 2 ^ i else 0 := by
  induction n with
  | zero => simp [nb]
  | succ n ih => rw [nb_succ, ih, Finset.sum_range_succ]; cases f n <;> simp

theorem natOfBits_eq_nb {w : ℕ} (x : Bits w) :
    natOfBits x = nb (fun j => if h : j < w then x ⟨j, h⟩ else false) w := by
  rw [nb_eq_sum, natOfBits]
  rw [← Fin.sum_univ_eq_sum_range (fun i => if (if h : i < w then x ⟨i, h⟩ else false) then 2 ^ i else 0) w]
  apply Finset.sum_congr rfl
  intro i _
  simp

theorem wid_facts (p : ℕ) (hp : 0 < p) :
    0 < wid p ∧ p < 2 ^ wid p ∧ 2 ^ wid p ≤ 2 * p := by
  have h1 : p < 2 ^ wid p := Nat.lt_size_self p
  have h2 : 0 < wid p := Nat.size_pos.mpr hp
  refine ⟨h2, h1, ?_⟩
  have h3 : 2 ^ (wid p - 1) ≤ p := Nat.lt_size.mp (show wid p - 1 < wid p by omega)
  have : 2 ^ wid p = 2 * 2 ^ (wid p - 1) := by
    rw [← pow_succ']; congr 1; omega
  omega

theorem mulCap (p : ℕ) (hp : 0 < p) :
    Cap (ι := Fin (wid p + wid p)) (κ := Fin (wid p))
      (fun v => toBitsNat (wid p) ((natOfBits (fun j => v (Fin.castAdd _ j)) *
        natOfBits (fun j => v (Fin.natAdd _ j))) % p))
      (wid p + wid p + (mulProg p (wid p)).length + wid p + 1)
      (2 * (2 * (mulProg p (wid p)).length) + wid p) := by
  obtain ⟨hw, hp1, hp2⟩ := wid_facts p hp
  set w := wid p with hwdef
  have hr : ∀ j : Fin w, mulOut w j < w + w + (mulProg p w).length := by
    intro j
    have h := roundsOut_lt w w 0 (fun _ => w + w) (w + w + 2 * (w + 2) + 2) j (by omega) (fun j hj => by omega)
    rw [mulProg_length]
    unfold mulOut
    rcases h with h | h
    · nlinarith
    · omega
  refine slp_cap (mulProg p w) (mulProg_spec p w hp hp1 hp2 hw (fun _ => false)).1 (fun j => mulOut w j) hr _ ?_
  intro v j
  obtain ⟨_, hspec⟩ := mulProg_spec p w hp hp1 hp2 hw (fun q => if h : q < w + w then v ⟨q, h⟩ else false)
  rw [hspec j j.2]
  simp only [toBitsNat]
  congr 2
  rw [natOfBits_eq_nb, natOfBits_eq_nb]
  have e1 : nb (fun j => if h : j < w + w then v ⟨j, h⟩ else false) w =
      nb (fun j => if h : j < w then v (Fin.castAdd w ⟨j, h⟩) else false) w := by
    apply nb_congr; intro i hi; simp [show i < w + w by omega, hi]
  have e2 : nb (fun j => if h : w + j < w + w then v ⟨w + j, h⟩ else false) w =
      nb (fun j => if h : j < w then v (Fin.natAdd w ⟨j, h⟩) else false) w := by
    apply nb_congr; intro i hi; simp [show w + i < w + w by omega, hi, Nat.add_comm]
  rw [e1, e2]

/-- The product modulo a prime of two `ℓ`-bit numbers is computed by a reversible circuit of size `O(ℓ²)`. -/
theorem mulModCirc_proved : ∃ c0 : ℕ, U03M3.MulModCirc c0 := by
  refine ⟨300, ?_⟩
  intro p hpf hp5
  have hp0 : 0 < p := by omega
  have hw : 0 < wid p := (wid_facts p hp0).1
  have hcap := (mulCap p hp0).mono (n' := 300 * wid p ^ 2 + 300) (L' := 300 * wid p ^ 2 + 300)
    (by rw [mulProg_length]; nlinarith) (by rw [mulProg_length]; nlinarith)
  obtain ⟨m, cs, inp, out, hwf, hinj, hout, hd, hm, hl, hcomp⟩ := Cap.computes hcap
  have happ : Fin.append (fun i => inp (Fin.castAdd _ i)) (fun i => inp (Fin.natAdd _ i)) = inp := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp only [Fin.append_left, Fin.append_right]
  refine ⟨m, cs, fun i => inp (Fin.castAdd _ i), fun i => inp (Fin.natAdd _ i), out, hwf,
    fun a b h => Fin.castAdd_injective _ _ (hinj h), fun a b h => Fin.natAdd_injective _ _ (hinj h), hout,
    fun i j => ⟨fun h => ?_, hd _ _, hd _ _⟩, hm, hl, ?_⟩
  · have := hinj h
    have h1 := congrArg Fin.val this
    simp at h1
    have := i.2; have := j.2; omega
  · rw [happ]; exact hcomp

/-! ### Non-vacuity and a failing case -/

/-- Input `x = 3`, `y = 4`, three bits each, least significant bit first. -/
def inp34 : ℕ → Bool := fun q => [true, true, false, false, false, true].getD q false

/-- The explicit circuit program for `p = 5` on the input `3, 4` outputs the bits of `3 * 4 mod 5 = 2`. -/
theorem mulProg_nonvac :
    (List.range 3).map (fun k => evalS inp34 6 (mulProg 5 3) (mulOut 3 k)) = [false, true, false] := by
  set_option maxRecDepth 100000 in decide +kernel

/-- The width of the prime `5` is `3`. -/
theorem wid_five : wid 5 = 3 := by decide +kernel

/-- Without the reduction the product `3 * 4 = 12` would be output, with bits different from those of `2`. -/
theorem mulProg_unreduced_fails : toBitsNat 3 (3 * 4) ≠ toBitsNat 3 ((3 * 4) % 5) := by decide

/-- The statement holds for the prime `5` with an absolute constant. -/
theorem mulModCirc_five : ∃ c0 : ℕ, ∀ [Fact (Nat.Prime 5)], ∃ (n : ℕ) (cs : List (CG n)) (x y z : Fin (wid 5) → Fin n),
    (∀ g ∈ cs, g.WF) ∧ Function.Injective x ∧ Function.Injective y ∧ Function.Injective z ∧
    n ≤ c0 * wid 5 ^ 2 + c0 ∧ cs.length ≤ c0 * wid 5 ^ 2 + c0 := by
  obtain ⟨c0, h⟩ := mulModCirc_proved
  refine ⟨c0, fun [Fact (Nat.Prime 5)] => ?_⟩
  obtain ⟨n, cs, x, y, z, h1, h2, h3, h4, _, h6, h7, _⟩ := h 5 (by norm_num)
  exact ⟨n, cs, x, y, z, h1, h2, h3, h4, h6, h7⟩

end U03W5
