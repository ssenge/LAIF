import Mathlib
import U10C4_Circuit

/-!
# Multiplier circuits

A circuit with inputs `Fin n ⊕ Fin n` and `2n` designated output nodes computes the product of
two `n`-bit integers when the bit string of the outputs, read as a binary number, is the product
of the two input numbers.  The output nodes of such a circuit are pairwise distinct gates.
-/

set_option linter.unusedSectionVars false

namespace U10C4

/-- The value `∑ f_i 2^i` of a bit string. -/
def bitsVal {K : ℕ} (f : Fin K → Bool) : ℕ := ∑ i : Fin K, (f i).toNat * 2 ^ i.1

lemma bitsVal_eq_ofBits {K : ℕ} (f : Fin K → Bool) : bitsVal f = Nat.ofBits f := by
  induction K with
  | zero => simp [bitsVal, Nat.ofBits]
  | succ K ih =>
    rw [Nat.ofBits_succ, ← ih]
    unfold bitsVal
    rw [Fin.sum_univ_succ]
    simp only [Function.comp, Fin.val_succ, Fin.val_zero, pow_zero, mul_one, pow_succ]
    rw [Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring

lemma bitsVal_lt {K : ℕ} (f : Fin K → Bool) : bitsVal f < 2 ^ K := by
  rw [bitsVal_eq_ofBits]; exact Nat.ofBits_lt_two_pow f

lemma testBit_bitsVal {K : ℕ} (f : Fin K → Bool) (i : Fin K) : (bitsVal f).testBit i = f i := by
  rw [bitsVal_eq_ofBits]; simp [Nat.testBit_ofBits_lt]

lemma bitsVal_indicator {n : ℕ} (p : Fin n) :
    bitsVal (fun j : Fin n => decide (j = p)) = 2 ^ p.1 := by
  unfold bitsVal
  rw [Finset.sum_eq_single p]
  · simp
  · intro j _ hj; simp [hj]
  · simp

lemma bitsVal_false {n : ℕ} : bitsVal (fun _ : Fin n => false) = 0 := by simp [bitsVal]

section Mult
variable {n : ℕ} {G : Type}

/-- `z` lists `2n` output nodes of `M` whose bit string is the product of the two input numbers. -/
def ComputesMul (M : Circuit (Fin n ⊕ Fin n) G) (z : Fin (2 * n) → (Fin n ⊕ Fin n) ⊕ G) : Prop :=
  ∀ a b : Fin n → Bool,
    bitsVal (fun i => M.val (Sum.elim a b) (z i)) = bitsVal a * bitsVal b

variable {M : Circuit (Fin n ⊕ Fin n) G} {z : Fin (2 * n) → (Fin n ⊕ Fin n) ⊕ G}

/-- The output bits are the binary digits of the product. -/
lemma val_eq_testBit (h : ComputesMul M z) (a b : Fin n → Bool) (i : Fin (2 * n)) :
    M.val (Sum.elim a b) (z i) = (bitsVal a * bitsVal b).testBit i := by
  rw [← h a b, testBit_bitsVal]

lemma exists_one_product (hn : 1 ≤ n) (i : Fin (2 * n)) (hi : i.1 + 1 < 2 * n) :
    ∃ a b : Fin n → Bool, bitsVal a * bitsVal b = 2 ^ i.1 := by
  have hp : min i.1 (n - 1) < n := by omega
  have hq : i.1 - min i.1 (n - 1) < n := by omega
  refine ⟨fun j => decide (j = ⟨_, hp⟩), fun j => decide (j = ⟨_, hq⟩), ?_⟩
  rw [bitsVal_indicator, bitsVal_indicator, ← pow_add]
  congr 1
  show min i.1 (n - 1) + (i.1 - min i.1 (n - 1)) = i.1
  omega

/-- Two different outputs of a multiplier are different nodes. -/
theorem outputs_injective (h : ComputesMul M z) : Function.Injective z := by
  intro i i' heq
  by_contra hne
  have key : ∀ i i' : Fin (2 * n), i.1 + 1 < 2 * n → i ≠ i' → z i = z i' → False := by
    intro i i' hi hne heq
    have hn : 1 ≤ n := by omega
    obtain ⟨a, b, hab⟩ := exists_one_product hn i hi
    have h1 := val_eq_testBit h a b i
    have h2 := val_eq_testBit h a b i'
    rw [hab, heq] at h1
    rw [hab] at h2
    rw [h2] at h1
    simp [Nat.testBit_two_pow] at h1
    exact hne (Fin.ext h1)
  by_cases hi : i.1 + 1 < 2 * n
  · exact key i i' hi hne heq
  · have hi' : i'.1 + 1 < 2 * n := by
      have := i.2; have := i'.2
      have : i'.1 ≠ i.1 := fun h => hne (Fin.ext h.symm)
      omega
    exact key i' i hi' (Ne.symm hne) heq.symm

/-- An output of a multiplier is never an input node. -/
theorem outputs_not_input (h : ComputesMul M z) (i : Fin (2 * n)) (w : Fin n ⊕ Fin n) :
    z i ≠ Sum.inl w := by
  intro hz
  rcases w with j | j
  · have h1 := val_eq_testBit h (fun k => decide (k = j)) (fun _ => false) i
    rw [hz] at h1
    simp [bitsVal_false] at h1
  · have h1 := val_eq_testBit h (fun _ => false) (fun k => decide (k = j)) i
    rw [hz] at h1
    simp [bitsVal_false] at h1

/-- The outputs of a multiplier are gates. -/
theorem outputs_gate (h : ComputesMul M z) (i : Fin (2 * n)) : ∃ g, z i = Sum.inr g := by
  rcases hz : z i with w | g
  · exact absurd hz (outputs_not_input h i w)
  · exact ⟨g, rfl⟩

end Mult
end U10C4
