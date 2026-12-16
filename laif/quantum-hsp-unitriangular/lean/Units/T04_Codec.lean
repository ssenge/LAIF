import Mathlib
import UnitriHSPMain
import Targets.QModel

/-!
# T04_Codec: binary encoding of group elements

Decoding the encoding of a group element returns the element, the encoding is injective, the limb of an
encoding is the coordinate, and the bit oracle of a function agrees with the function on encodings.
bookkeeping for the gate model (Section 4).
-/

namespace Targets
open UnitriHSP
open scoped Classical

/-- The bits of `n` below position `w` sum back to `n` modulo `2 ^ w`. -/
theorem sum_testBit_eq_mod (n w : ℕ) :
    (∑ i : Fin w, if n.testBit i then 2 ^ (i : ℕ) else 0) = n % 2 ^ w := by
  induction w with
  | zero => simp [Nat.mod_one]
  | succ w ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last] at *
    rw [ih, Nat.mod_pow_succ]
    have : n.testBit w = decide (n / 2 ^ w % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
    rw [this]
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ w) with h | h <;> simp [h, mul_comm]

theorem val_lt_two_pow_wid (p : ℕ) [Fact p.Prime] (z : ZMod p) : z.val < 2 ^ wid p :=
  lt_trans (ZMod.val_lt z) (Nat.lt_size_self p)

/-- The sum of the bits of the residue of `z` recovers `z`. -/
theorem sum_bits_val (p : ℕ) [Fact p.Prime] (z : ZMod p) :
    ((∑ i : Fin (wid p), if z.val.testBit i then 2 ^ (i : ℕ) else 0 : ℕ) : ZMod p) = z := by
  rw [sum_testBit_eq_mod, Nat.mod_eq_of_lt (val_lt_two_pow_wid p z)]
  exact ZMod.natCast_zmod_val z

theorem getBit_encodeU (p : ℕ) [Fact p.Prime] (g : U4 p) (j : ℕ) (hj : j < 6) (k : ℕ)
    (hk : k < wid p) :
    getBit (encodeU g) (j * wid p + k) = ((coords g).getD j 0).val.testBit k := by
  have hw : 0 < wid p := lt_of_le_of_lt (Nat.zero_le _) hk
  have hq : j * wid p + k < 6 * wid p := by nlinarith
  simp only [getBit, hq, dite_true, encodeU]
  congr 2
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hk]; simp
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]

theorem limb_encodeU' (p : ℕ) [Fact p.Prime] (g : U4 p) (j : ℕ) (hj : j < 6) :
    limb p (getBit (encodeU g)) j = (coords g).getD j 0 := by
  unfold limb
  have : ∀ i : Fin (wid p), (if getBit (encodeU g) (j * wid p + i) = true then 2 ^ (i : ℕ) else 0)
      = (if ((coords g).getD j 0).val.testBit i then 2 ^ (i : ℕ) else 0) := by
    intro i; rw [getBit_encodeU p g j hj i i.2]
  simp only [this]
  exact sum_bits_val p _

theorem decodeU_encodeU (p : ℕ) [Fact p.Prime] (g : U4 p) :
    decodeU p (getBit (encodeU g)) = g := by
  have h := fun j (hj : j < 6) => limb_encodeU' p g j hj
  unfold decodeU
  have h0 := h 0 (by norm_num); have h1 := h 1 (by norm_num); have h2 := h 2 (by norm_num)
  have h3 := h 3 (by norm_num); have h4 := h 4 (by norm_num); have h5 := h 5 (by norm_num)
  simp only [limb, coords, List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2 h3 h4 h5
  ext <;> simp_all

theorem encodeU_injective (p : ℕ) [Fact p.Prime] : Function.Injective (encodeU (p := p)) := by
  intro g g' h
  rw [← decodeU_encodeU p g, ← decodeU_encodeU p g', h]

theorem limb_encodeU (p : ℕ) [Fact p.Prime] (g : U4 p) (j : Fin 6) :
    limb p (getBit (encodeU g)) j = (coords g).getD j 0 := by
  exact limb_encodeU' p g j j.2

theorem bitOracle_encodeU (p : ℕ) [Fact p.Prime] {l : ℕ} (f : U4 p → Bits l) (g : U4 p) :
    bitOracle f (encodeU g) = f g := by
  have hex : ∃ g', encodeU g' = encodeU g := ⟨g, rfl⟩
  unfold bitOracle
  rw [dif_pos hex, encodeU_injective p hex.choose_spec]

theorem toBitsZ_limb (p : ℕ) [Fact p.Prime] (z : ZMod p) : limb p (getBit (toBitsZ p z)) 0 = z := by
  unfold limb
  have : ∀ i : Fin (wid p), (if getBit (toBitsZ p z) (0 * wid p + i) = true then 2 ^ (i : ℕ) else 0)
      = (if z.val.testBit i then 2 ^ (i : ℕ) else 0) := by
    intro i; simp [getBit, toBitsZ, i.2]
  simp only [this]
  exact sum_bits_val p z

/-- Non-vacuity for `p = 5`: the identity element encodes to the zero string. -/
theorem encodeU_one_five : encodeU (1 : U4 5) = fun _ => false := by
  funext i
  have h1 : (1 : U4 5) = ⟨0, 0, 0, 0, 0, 0⟩ := rfl
  have hz : ∀ k : ℕ, (([0, 0, 0, 0, 0, 0] : List (ZMod 5))[k]?).getD 0 = 0 := by
    intro k
    by_cases hk : k < 6
    · interval_cases k <;> rfl
    · rw [List.getElem?_eq_none (by simp; omega)]; rfl
  simp [encodeU, coords, h1, hz]

/-- A string with an entry at least `p` decodes to the reduced element, so decoding is not injective. -/
theorem decodeU_not_injective_five :
    ¬ Function.Injective (fun x : Bits (6 * wid 5) => decodeU 5 (getBit x)) := by
  intro h
  have hw : wid 5 = 3 := by decide
  let x : Bits (6 * wid 5) := fun i => decide ((i : ℕ) = 0 ∨ (i : ℕ) = 2)
  have hx := @h x (fun _ => false) (by
    ext <;> simp [decodeU, getBit, x, hw] <;> decide)
  have := congrFun hx ⟨0, by omega⟩
  simp [x] at this
