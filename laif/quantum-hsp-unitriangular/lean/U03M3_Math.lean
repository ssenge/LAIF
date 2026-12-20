import Mathlib
import Units.T04_Codec
import Units.T09_a_VerifyLogic
import UnitriHSP
import Targets.QModel

/-!
# Arithmetic of the classical part of the verification step

Residues modulo `p` are stored as `wid p`-bit strings. `twist r` multiplies the coordinates `c2, c1, a` by `r`;
it is the conjugation `sigma r⁻¹`. Membership in the known subgroup is a rank-one condition, equivalent to the
vanishing of all `2 × 2` minors.
-/

namespace U03M3
open Targets UnitriHSP
open scoped Classical

/-- The bits of a natural number below position `w`. -/
def toBitsNat (w v : ℕ) : Bits w := fun i => v.testBit i

theorem natOfBits_toBitsNat (w v : ℕ) : natOfBits (toBitsNat w v) = v % 2 ^ w := by
  unfold natOfBits toBitsNat; exact sum_testBit_eq_mod v w

section
variable {p : ℕ} [Fact p.Prime]

/-- The twist of a group element by `r`: the coordinates `c2, c1, a` are multiplied by `r`. -/
def twist (r : ZMod p) (g : U4 p) : U4 p := ⟨g.b1, g.z, g.c2 * r, g.b2, g.c1 * r, g.a * r⟩

theorem twist_eq_sigma (r : ZMod p) (g : U4 p) : twist r g = sigma r⁻¹ g := by
  ext <;> simp [twist, sigma, div_inv_eq_mul]

/-- Value modulo `p` of a bit string. -/
def lmb (p : ℕ) {w : ℕ} (x : Bits w) : ZMod p := ((natOfBits x : ℕ) : ZMod p)

theorem lmb_toBitsZ (z : ZMod p) : lmb p (toBitsZ p z) = z := by
  unfold lmb
  have : natOfBits (toBitsZ p z) = z.val := by
    have h := natOfBits_toBitsNat (wid p) z.val
    rw [Nat.mod_eq_of_lt (val_lt_two_pow_wid p z)] at h
    exact h
  rw [this]; exact ZMod.natCast_zmod_val z

theorem toBitsZ_inj {z z' : ZMod p} (h : toBitsZ p z = toBitsZ p z') : z = z' := by
  rw [← lmb_toBitsZ z, h, lmb_toBitsZ]

theorem toBitsZ_eq_iff (z z' : ZMod p) : toBitsZ p z = toBitsZ p z' ↔ z = z' :=
  ⟨toBitsZ_inj, fun h => h ▸ rfl⟩

theorem lmb_zero (w : ℕ) : lmb p (fun _ : Fin w => false) = 0 := by simp [lmb, natOfBits]

theorem toBitsZ_zero : toBitsZ p (0 : ZMod p) = fun _ => false := by
  funext i; simp [toBitsZ]

theorem toBitsZ_eq_zero_iff (z : ZMod p) : toBitsZ p z = (fun _ => false) ↔ z = 0 := by
  rw [← toBitsZ_zero (p := p), toBitsZ_eq_iff]

/-- Product of two bit strings modulo `p`, as a reduced bit string. -/
def mulC (p : ℕ) [Fact p.Prime] (u w : Bits (wid p)) : Bits (wid p) := toBitsZ p (lmb p u * lmb p w)

theorem toBitsNat_mulmod (u w : Bits (wid p)) :
    toBitsNat (wid p) ((natOfBits u * natOfBits w) % p) = mulC p u w := by
  funext i
  simp only [toBitsNat, mulC, toBitsZ, lmb]
  rw [← Nat.cast_mul, ZMod.val_natCast]

/-! ### Coordinates of the six limbs -/

/-- The group element with the given six limbs. -/
def G6 (v : Fin 6 × Fin (wid p) → Bool) : U4 p :=
  ⟨lmb p (fun k => v (0, k)), lmb p (fun k => v (1, k)), lmb p (fun k => v (2, k)), lmb p (fun k => v (3, k)),
    lmb p (fun k => v (4, k)), lmb p (fun k => v (5, k))⟩

/-- Six limbs of a group element. -/
def E6 (g : U4 p) : Fin 6 × Fin (wid p) → Bool := fun jk => ((coords g).getD jk.1 0).val.testBit jk.2

theorem getBit_prod (gb : Bits (6 * wid p)) (j : Fin 6) (i : Fin (wid p)) :
    getBit gb ((j : ℕ) * wid p + i) = gb (finProdFinEquiv (j, i)) := by
  have hq : (j : ℕ) * wid p + i < 6 * wid p := by
    have := j.2; have := i.2; nlinarith
  simp only [getBit, hq, dite_true]
  congr 1
  apply Fin.ext
  simp [finProdFinEquiv_apply_val, add_comm, mul_comm]

theorem decodeU_eq_G6 (gb : Bits (6 * wid p)) :
    decodeU p (getBit gb) = G6 (fun jk => gb (finProdFinEquiv jk)) := by
  have key : ∀ j : Fin 6, ((∑ i : Fin (wid p), if getBit gb ((j : ℕ) * wid p + i) then 2 ^ (i : ℕ) else 0 : ℕ) :
      ZMod p) = lmb p (fun k => gb (finProdFinEquiv (j, k))) := by
    intro j; unfold lmb natOfBits
    congr 2; funext i; rw [getBit_prod]
  unfold decodeU G6
  ext
  · simpa using key 0
  · simpa using key 1
  · simpa using key 2
  · simpa using key 3
  · simpa using key 4
  · simpa using key 5

theorem encodeU_eq_E6 (g : U4 p) (jk : Fin 6 × Fin (wid p)) :
    encodeU g (finProdFinEquiv jk) = E6 g jk := by
  obtain ⟨j, k⟩ := jk
  have hw : 0 < wid p := lt_of_le_of_lt (Nat.zero_le _) k.2
  simp only [encodeU, E6, finProdFinEquiv_apply_val]
  congr 2
  · rw [Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt k.2]; simp
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.2]

/-- Rank-one test over a field. -/
theorem rank_one {K : Type*} [Field K] (x1 x2 x3 h1 h2 h3 : K) :
    (∃ k, x1 = k * h1 ∧ x2 = k * h2 ∧ x3 = k * h3) ↔
      (x1 * h2 = x2 * h1 ∧ x1 * h3 = x3 * h1 ∧ x2 * h3 = x3 * h2) ∧
        ((h1 = 0 ∧ h2 = 0 ∧ h3 = 0) → (x1 = 0 ∧ x2 = 0 ∧ x3 = 0)) := by
  constructor
  · rintro ⟨k, rfl, rfl, rfl⟩
    refine ⟨⟨by ring, by ring, by ring⟩, ?_⟩
    rintro ⟨rfl, rfl, rfl⟩; simp
  · rintro ⟨⟨m1, m2, m3⟩, hz⟩
    by_cases h : h1 = 0 ∧ h2 = 0 ∧ h3 = 0
    · obtain ⟨a, b, c⟩ := hz h
      exact ⟨0, by simp [a, h.1], by simp [b, h.2.1], by simp [c, h.2.2]⟩
    · by_cases e1 : h1 = 0
      · by_cases e2 : h2 = 0
        · have e3 : h3 ≠ 0 := fun e3 => h ⟨e1, e2, e3⟩
          subst e1; subst e2
          have a1 : x1 = 0 := mul_right_cancel₀ e3 (by simpa using m2)
          have a2 : x2 = 0 := mul_right_cancel₀ e3 (by simpa using m3)
          refine ⟨x3 / h3, ?_, ?_, ?_⟩
          · simp [a1]
          · simp [a2]
          · field_simp
        · refine ⟨x2 / h2, ?_, ?_, ?_⟩
          · rw [e1] at m1 ⊢; field_simp; simpa [e1] using m1
          · field_simp
          · field_simp; linear_combination -m3
      · refine ⟨x1 / h1, ?_, ?_, ?_⟩
        · field_simp
        · field_simp; linear_combination -m1
        · field_simp; linear_combination -m2

theorem inKnown_iff_minors (h x : U4 p) :
    inKnown h x ↔ x.b1 = 0 ∧ x.z = 0 ∧ x.c2 = 0 ∧
      (x.b2 * h.c1 = x.c1 * h.b2 ∧ x.b2 * h.a = x.a * h.b2 ∧ x.c1 * h.a = x.a * h.c1) ∧
      ((h.b2 = 0 ∧ h.c1 = 0 ∧ h.a = 0) → (x.b2 = 0 ∧ x.c1 = 0 ∧ x.a = 0)) := by
  unfold inKnown
  rw [rank_one x.b2 x.c1 x.a h.b2 h.c1 h.a]


/-- The classical part of the verification step: the ratio `r` is nonzero, the twisted generator lies in the
line over `r` and outside the known subgroup. -/
noncomputable def acceptBit (p : ℕ) [Fact p.Prime] (rb : Bits (wid p)) (gb hb : Bits (6 * wid p)) : Bool :=
  decide (let r : ZMod p := (natOfBits rb : ZMod p)
    let x := twist r (decodeU p (getBit gb))
    r ≠ 0 ∧ inF r x ∧ ¬ inKnown (decodeU p (getBit hb)) x)

theorem natOfBits_val (r : ZMod p) :
    ((natOfBits (toBitsNat (wid p) r.val) : ℕ) : ZMod p) = r := by
  rw [natOfBits_toBitsNat, Nat.mod_eq_of_lt (val_lt_two_pow_wid p r)]
  exact ZMod.natCast_zmod_val r

/-- Correctness of the acceptance bit: it is the classical part of `accept` for one generator. -/
theorem acceptBit_iff (r : (ZMod p)ˣ) (g h1 : U4 p) :
    acceptBit p (toBitsNat (wid p) (r : ZMod p).val) (encodeU g) (encodeU h1) = true ↔
      inF (r : ZMod p) (cand r g) ∧ ¬ inKnown h1 (cand r g) := by
  unfold acceptBit
  rw [decide_eq_true_iff]
  simp only [natOfBits_val, decodeU_encodeU, twist_eq_sigma, cand]
  exact ⟨fun h => h.2, fun h => ⟨r.ne_zero, h⟩⟩

/-- The acceptance test of a list of generators is the disjunction of the classical bits and the label test. -/
theorem accept_iff_bits {l : ℕ} (f' : U4 p → Bits l) (h1 : U4 p) (r : (ZMod p)ˣ) (gs : Fin 6 → U4 p) :
    accept f' h1 r gs ↔ ∃ i, acceptBit p (toBitsNat (wid p) (r : ZMod p).val) (encodeU (gs i)) (encodeU h1) = true ∧
      f' 1 = f' (cand r (gs i)) := by
  unfold accept
  refine exists_congr fun i => ?_
  rw [acceptBit_iff]; tauto

/-! ### Non-vacuity -/

/-- For `p = 5` the bit is `true` on the generator `(1, 0, 1, 0, 0, 0)` with `r = 1` and the identity as known part. -/
theorem acceptBit_true_five :
    acceptBit 5 (toBitsNat (wid 5) 1) (encodeU (⟨1, 0, 1, 0, 0, 0⟩ : U4 5)) (encodeU (⟨0, 0, 0, 0, 0, 0⟩ : U4 5))
      = true := by
  have h := (acceptBit_iff (p := 5) 1 ⟨1, 0, 1, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0, 0⟩).mpr (by
    refine ⟨?_, ?_⟩
    · simp [inF, cand, sigma]
    · intro h; have := h.1; simp [cand, sigma] at this)
  have e : (((1 : (ZMod 5)ˣ) : ZMod 5)).val = 1 := rfl
  rw [e] at h; exact h

/-- For `p = 5` the bit is `false` on the generator `(1, 0, 2, 0, 0, 0)` with `r = 1`. -/
theorem acceptBit_false_five :
    acceptBit 5 (toBitsNat (wid 5) 1) (encodeU (⟨1, 0, 2, 0, 0, 0⟩ : U4 5)) (encodeU (⟨0, 0, 0, 0, 0, 0⟩ : U4 5))
      = false := by
  have h : ¬ (acceptBit 5 (toBitsNat (wid 5) ((1 : (ZMod 5)ˣ) : ZMod 5).val) (encodeU (⟨1, 0, 2, 0, 0, 0⟩ : U4 5))
      (encodeU (⟨0, 0, 0, 0, 0, 0⟩ : U4 5)) = true) := by
    rw [acceptBit_iff]
    rintro ⟨h1, _⟩
    simp [inF, cand, sigma] at h1
    revert h1; decide
  have e : (((1 : (ZMod 5)ˣ) : ZMod 5)).val = 1 := rfl
  rw [e] at h; simpa using h

/-- Twisting by `2` changes an element (p = 5). -/
theorem twist_two_ne : twist (2 : ZMod 5) ⟨0, 0, 1, 0, 0, 0⟩ ≠ ⟨0, 0, 1, 0, 0, 0⟩ := by
  intro h
  have := congrArg U4.c2 h
  revert this; decide

/-- A variant that leaves `a` unmultiplied has a different encoding (p = 5, r = 2). -/
theorem twist_variant_ne :
    encodeU (⟨0, 0, 0, 0, 0, 1⟩ : U4 5) ≠ encodeU (twist (2 : ZMod 5) ⟨0, 0, 0, 0, 0, 1⟩) := by
  intro h
  have := congrArg U4.a (encodeU_injective 5 h)
  revert this; decide

end
end U03M3
