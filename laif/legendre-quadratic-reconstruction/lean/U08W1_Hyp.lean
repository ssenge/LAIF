import U08W1_Povm

/-!
# The dihedral property in circuit form

`KuperbergCircAt C p` is the statement that `N ≤ 2^{C √(log₂ p)}` independent coset states with labels `k`
are decoded by a circuit chosen before the hidden shift, depending on the labels `k`, with at most
`2^{C √(log₂ p)}` instructions on at most `N + 2^{C √(log₂ p)}` qubits. The decoder time is therefore the
length of the circuit.
-/

namespace U08W1
open scoped Classical Matrix ComplexOrder

/-- The dihedral property at `p` with constant `C`, in circuit form: there are `N ≤ 2^{C √(log₂ p)}`
coset states with independent uniform labels `k`, placed on the qubits `inp` of an `n`-qubit register
with `n ≤ N + 2^{C √(log₂ p)}`, all other qubits in `|0⟩`, and for every label `k` a well-formed circuit
`circ k` of length at most `2^{C √(log₂ p)}` (chosen before the hidden shift `t`) such that measuring the
register `out` of `⌈log₂ p⌉` qubits after the circuit yields a pattern encoding `t` with average
probability at least `1/2`, for every `t`. -/
def KuperbergCircAt (C : ℝ) (p : ℕ) [NeZero p] : Prop :=
  ∃ (N n : ℕ) (circ : (Fin N → ZMod p) → Circ n 0 0) (inp : Fin N → Fin n)
    (out : Fin (Nat.clog 2 p) → Fin n),
    (N : ℝ) ≤ (2 : ℝ) ^ (C * Real.sqrt (Real.logb 2 p)) ∧
    (n : ℝ) ≤ N + (2 : ℝ) ^ (C * Real.sqrt (Real.logb 2 p)) ∧
    Function.Injective inp ∧ Function.Injective out ∧
    (∀ k, ∀ i ∈ circ k, i.WF) ∧
    (∀ k, ((circ k).length : ℝ) ≤ (2 : ℝ) ^ (C * Real.sqrt (Real.logb 2 p))) ∧
    ∀ t : ZMod p, 1 / 2 ≤ circSuccess p N n circ inp out t

/-- the dihedral hidden subgroup algorithm for the dihedral hidden subgroup problem ([5],
Thm. 1.1; with `O(log p)` quantum space: [10]), in circuit form: there is `C > 0` such that
for every prime `p ≥ 3` the property `KuperbergCircAt C p` holds. -/
def KuperbergCircDHSP : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → KuperbergCircAt C p

/-- A circuit family of `KuperbergCircAt C p` yields a decoder (a measurement depending on the labels) on
`N ≤ 2^{C √(log₂ p)}` coset qubits whose success probability is at least the success expression of the
circuit, with equality for every `t ≠ 0`. -/
theorem decoderOfCirc {C : ℝ} {p : ℕ} [NeZero p] (h : KuperbergCircAt C p) :
    ∃ (N n : ℕ) (circ : (Fin N → ZMod p) → Circ n 0 0) (inp : Fin N → Fin n)
      (out : Fin (Nat.clog 2 p) → Fin n),
      (∀ k, ∀ i ∈ circ k, i.WF) ∧ Function.Injective inp ∧
      ∃ D : LegG.Decoder p N, (N : ℝ) ≤ (2 : ℝ) ^ (C * Real.sqrt (Real.logb 2 p)) ∧
        ∀ t, circSuccess p N n circ inp out t ≤ LegG.dihedralSuccess D t ∧
          (t ≠ 0 → circSuccess p N n circ inp out t = LegG.dihedralSuccess D t) := by
  obtain ⟨N, n, circ, inp, out, hN, -, hinj, -, hwf, -, -⟩ := h
  exact ⟨N, n, circ, inp, out, hwf, hinj, circDecoder p circ hwf hinj out, hN, fun t =>
    ⟨circDecoder_success_ge p circ hwf hinj out t, circDecoder_success_eq p circ hwf hinj out t⟩⟩

/-- The circuit form implies the decoder form of the dihedral property at one prime, with the time bound
`T` the largest circuit length. -/
theorem kuperbergAt_of_circ {C : ℝ} {p : ℕ} [NeZero p] (h : KuperbergCircAt C p) :
    LegG.KuperbergAt C p := by
  obtain ⟨N, n, circ, inp, out, hN, -, hinj, -, hwf, hlen, hsucc⟩ := h
  refine ⟨N, Finset.univ.sup (fun k => (circ k).length), circDecoder p circ hwf hinj out, hN, ?_, fun t => ?_⟩
  · rcases (Finset.univ : Finset (Fin N → ZMod p)).eq_empty_or_nonempty with he | hne
    · simp [he]; positivity
    · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup _ hne (fun k => (circ k).length)
      rw [hk]; exact hlen k
  · exact (hsucc t).trans (circDecoder_success_ge p circ hwf hinj out t)

/-- The circuit form of the dihedral hidden subgroup algorithm implies the decoder form. -/
theorem kuperbergDHSP_of_circ (h : KuperbergCircDHSP) : LegG.KuperbergDHSP := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun p _ hp => kuperbergAt_of_circ (h p hp)⟩

end U08W1
