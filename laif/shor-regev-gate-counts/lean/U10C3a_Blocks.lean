import U10C3a_QFT

/-!
# Registers as blocks of qubits, and the state before the controlled multiplications

The register `x` occupies qubits `0, …, m-1`, the register `y` the qubits `m, …, m+n-1`, and every other
qubit (in particular the ancilla block) is zero.
-/

open Complex Finset

namespace U10C3a

open Classical

/-- Configuration with all qubits zero except the block `m, …, m+n-1` holding `v`. -/
def blk (m n v : ℕ) : ℕ → Bool := setNum (fun _ => false) m n v

/-- Configuration with `x` in qubits `0..m-1`, `v` in the block `m..m+n-1`, zero elsewhere. -/
def cfg (m n x v : ℕ) : ℕ → Bool := setNum (blk m n v) 0 m x

lemma setNum_of_not_mem (z : ℕ → Bool) {off len v k : ℕ} (hk : ¬ (off ≤ k ∧ k < off + len)) :
    setNum z off len v k = z k := by simp [setNum, hk]

lemma setNum_of_mem (z : ℕ → Bool) {off len v k : ℕ} (hk : off ≤ k ∧ k < off + len) :
    setNum z off len v k = v.testBit (k - off) := by simp [setNum, hk]

lemma setNum_num (z : ℕ → Bool) (off len : ℕ) : setNum z off len (num z off len) = z := by
  funext k
  by_cases hk : off ≤ k ∧ k < off + len
  · rw [setNum_of_mem z hk, testBit_num z off len _ (by omega)]
    congr 1; omega
  · exact setNum_of_not_mem z hk

lemma num_setNum_outside (z : ℕ → Bool) {off len v off' len' : ℕ}
    (h : off' + len' ≤ off ∨ off + len ≤ off') : num (setNum z off len v) off' len' = num z off' len' := by
  refine num_congr fun k hk1 hk2 => ?_
  exact setNum_of_not_mem z (by omega)

lemma num_setNum_of_lt (z : ℕ → Bool) (off len : ℕ) {v : ℕ} (hv : v < 2 ^ len) :
    num (setNum z off len v) off len = v := by
  rw [num_setNum, Nat.mod_eq_of_lt hv]

lemma blk_of_lt {m n v k : ℕ} (hk : k < m) : blk m n v k = false := by
  simp [blk, setNum, show ¬ (m ≤ k) by omega]

lemma blk_of_ge {m n v k : ℕ} (hk : m + n ≤ k) : blk m n v k = false := by
  simp [blk, setNum, show ¬ (k < m + n) by omega]

lemma cfg_of_ge {m n x v k : ℕ} (hk : m ≤ k) : cfg m n x v k = blk m n v k := by
  rw [cfg, setNum_of_not_mem _ (by omega)]

lemma num_cfg_low (m n x v : ℕ) : num (cfg m n x v) 0 m = x % 2 ^ m := by
  rw [cfg, num_setNum]

lemma num_cfg_blk (m n x v : ℕ) : num (cfg m n x v) m n = v % 2 ^ n := by
  rw [cfg, num_setNum_outside _ (Or.inr (by omega)), blk, num_setNum]

/-- A configuration agrees with the block pattern from qubit `m` on iff the higher qubits are zero and
the block holds `v`. -/
lemma agree_iff (m n v : ℕ) (hv : v < 2 ^ n) (z : ℕ → Bool) :
    (∀ k, m ≤ k → z k = blk m n v k) ↔
      ((∀ k, m + n ≤ k → z k = false) ∧ num z m n = v) := by
  constructor
  · intro h
    refine ⟨fun k hk => by rw [h k (by omega), blk_of_ge hk], ?_⟩
    have : num z m n = num (blk m n v) m n := num_congr fun k hk1 hk2 => h k hk1
    rw [this, blk, num_setNum, Nat.mod_eq_of_lt hv]
  · rintro ⟨h1, h2⟩ k hk
    by_cases hkn : k < m + n
    · have := testBit_num z m n (k - m) (by omega)
      rw [h2] at this
      rw [blk, setNum_of_mem _ (by omega), this, show m + (k - m) = k by omega]
    · rw [h1 k (by omega), blk_of_ge (by omega)]

end U10C3a
