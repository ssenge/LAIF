import U08W1_Hyp
import U08M3_Main

/-!
# Theorem 2 with the decoder time taken from a circuit

The counters of the state-source decoder are read off the circuit family of `KuperbergCircDHSP`: draws
`N`, gates the length bound, classical bits `N ⌈log₂ p⌉`, qubits the width `n` of the circuit. The
time clause of the decoder cost then follows, and `theorem2_time_circ` is `U08M3.theorem2_time` with the
time clause replaced by `KuperbergCircDHSP`. The quantum space clause is not discharged: the width `n`
is that of a time-bounded circuit, not `O(log p)`.
-/

namespace U08W1
open scoped Classical

section counters

variable (hK : KuperbergCircDHSP)

/-- The constant of `KuperbergCircDHSP`. -/
noncomputable def circC : ℝ := Classical.choose hK

lemma circC_pos : 0 < circC hK := (Classical.choose_spec hK).1

lemma circC_spec {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) : KuperbergCircAt (circC hK) p :=
  (Classical.choose_spec hK).2 p hp

/-- Number of data qubits and width of the chosen circuit family at `p`, for primes `p ≥ 3`. -/
noncomputable def circNn (p : ℕ) : ℕ × ℕ :=
  if h : p.Prime ∧ 3 ≤ p then
    haveI : Fact p.Prime := ⟨h.1⟩
    (Classical.choose (circC_spec hK h.2),
      Classical.choose (Classical.choose_spec (circC_spec hK h.2)))
  else (0, 0)

lemma circNn_spec {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) :
    ((circNn hK p).1 : ℝ) ≤ (2 : ℝ) ^ (circC hK * Real.sqrt (Real.logb 2 p)) ∧
    ((circNn hK p).2 : ℝ) ≤ (circNn hK p).1 + (2 : ℝ) ^ (circC hK * Real.sqrt (Real.logb 2 p)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  unfold circNn
  rw [dif_pos ⟨hp, h3⟩]
  obtain ⟨circ, inp, out, h1, h2, -⟩ := Classical.choose_spec (Classical.choose_spec (circC_spec hK h3))
  exact ⟨h1, h2⟩

/-- Counters of the decoder read off the circuit family of `KuperbergCircDHSP`: draws `N p`, gates the
length bound rounded up, classical bits `N p * ⌈log₂ p⌉`, qubits `n p`. -/
noncomputable def decoderCountersOfCirc : ℕ → U08CM.DecoderCounters := fun p =>
  { draws := (circNn hK p).1
    gates := ⌈(2 : ℝ) ^ (circC hK * Real.sqrt (Real.logb 2 p))⌉₊
    bits := (circNn hK p).1 * Nat.clog 2 p
    qubits := (circNn hK p).2 }

end counters

lemma expBound_of_le {x C : ℝ} (hx : 1 ≤ x) (hC : 0 < C) {r : ℝ} (hr : r ≤ (2 : ℝ) ^ (C * x)) (r0 : 0 ≤ r) :
    U08CM.ExpBound x (⌈C⌉₊ + 1) ⌈r⌉₊ := by
  unfold U08CM.ExpBound
  have h1 : (⌈r⌉₊ : ℝ) ≤ r + 1 := (Nat.ceil_lt_add_one r0).le
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (C * x) := Real.one_le_rpow (by norm_num) (by positivity)
  have h3 : (2 : ℝ) ^ (C * x + 1) ≤ (2 : ℝ) ^ (((⌈C⌉₊ + 1 : ℕ) : ℝ) * x) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    have : C ≤ ⌈C⌉₊ := Nat.le_ceil C
    nlinarith
  calc (⌈r⌉₊ : ℝ) ≤ r + 1 := h1
    _ ≤ (2 : ℝ) ^ (C * x + 1) := by rw [Real.rpow_add (by norm_num), Real.rpow_one]; linarith
    _ ≤ _ := h3

lemma expBound_nat {x C : ℝ} (hx : 1 ≤ x) (hC : 0 < C) {N : ℕ} (hN : (N : ℝ) ≤ (2 : ℝ) ^ (C * x)) :
    U08CM.ExpBound x (⌈C⌉₊ + 1) N := by
  have := expBound_of_le hx hC hN (Nat.cast_nonneg N)
  simpa using this

/-- The time clause of the decoder cost for the counters of the circuit family. -/
theorem decoderTime_of_circ (hK : KuperbergCircDHSP) :
    ∃ K, U08Q.DecoderTime (decoderCountersOfCirc hK) K := by
  refine ⟨⌈circC hK⌉₊ + 1 + 5, fun p hp h17 => ?_⟩
  obtain ⟨hx, hL⟩ := U08CM.ExpBound.logScale (p := p) (by omega)
  obtain ⟨hN, -⟩ := circNn_spec hK hp (by omega)
  have hC := circC_pos hK
  have hd := expBound_nat hx hC hN
  have hg := expBound_of_le hx hC (le_refl ((2 : ℝ) ^ (circC hK * Real.sqrt (Real.logb 2 p)))) (by positivity)
  have hb := hd.mul hL
  refine ⟨hd.grow hx (by omega), hg.grow hx (by omega), hb.grow hx (by omega)⟩

/-- Theorem 2, time, queries and classical bits (the statement of `U08M3.theorem2_time`), with the
decoder time hypothesis replaced by the circuit form of the dihedral hidden subgroup algorithm; the
decoder counters are read off its circuits. The quantum space clause is not part of this statement. -/
theorem theorem2_time_circ (c : U08T1.Costs) (w o scratch : ℕ → ℕ) {A k : ℕ}
    (hR : U08T1.RootFindingCost c) (hF : U08T1.FourierCost c) (hP : U08T1.PhaseCost c)
    (hw : U08CM.FieldCost w A k) (ho : U08CM.OracleCost o A k) (hK : KuperbergCircDHSP) :
    ∃ E : ℕ, ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      U08M3.WithinT p E o (U08CM.reconstruction p c w scratch (decoderCountersOfCirc hK)) := by
  obtain ⟨K, hdt⟩ := decoderTime_of_circ hK
  exact U08M3.theorem2_time c w o scratch (decoderCountersOfCirc hK) hR hF hP hw ho hdt

end U08W1
