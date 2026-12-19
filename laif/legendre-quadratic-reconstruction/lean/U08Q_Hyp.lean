import U08CM_Main
import LegCirc

/-!
# Decoder cost clauses and idealised rank labelling

Splits `U08CM.DecoderCost` into its time clause (`DecoderTime`, [5, Theorem 1.1]) and its
quantum space clause (`DecoderSpace`, [6, Algorithm 4.4 and Proposition 4.5]), and states
`RankLabellingPrimitive` as the idealisation of coherent randomized root finding without
circuit cost.
-/

namespace U08Q

noncomputable section

/-! ### Splitting `DecoderCost` into time and space clauses -/

/-- State-source decoder draws, gates and classical bits bounded by `2^{O(sqrt(log p))}`
for primes `p >= 17` ([5, Theorem 1.1]). -/
def DecoderTime (D : ℕ → U08CM.DecoderCounters) (K : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → 17 ≤ p →
    U08CM.ExpBound (Real.sqrt (Real.logb 2 p)) K (D p).draws ∧
    U08CM.ExpBound (Real.sqrt (Real.logb 2 p)) K (D p).gates ∧
    U08CM.ExpBound (Real.sqrt (Real.logb 2 p)) K (D p).bits

/-- Quantum space `O(log p)` retained by the state-source decoder for primes `p >= 17`
([6, Algorithm 4.4 and Proposition 4.5]). -/
def DecoderSpace (D : ℕ → U08CM.DecoderCounters) (K : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → 17 ≤ p →
    (D p).qubits ≤ K * Nat.clog 2 p

/-- `U08CM.DecoderCost` is the conjunction of `DecoderTime` ([5, Theorem 1.1]) and
`DecoderSpace` ([6, Algorithm 4.4 and Proposition 4.5]). -/
theorem decoderCost_iff (D : ℕ → U08CM.DecoderCounters) (K : ℕ) :
    U08CM.DecoderCost D K ↔ DecoderTime D K ∧ DecoderSpace D K := by
  unfold U08CM.DecoderCost DecoderTime DecoderSpace
  constructor
  · intro h
    refine ⟨fun p hp h17 => ?_, fun p hp h17 => ?_⟩
    · obtain ⟨h1, h2, h3, -⟩ := h p hp h17
      exact ⟨h1, h2, h3⟩
    · obtain ⟨-, -, -, h4⟩ := h p hp h17
      exact h4
  · rintro ⟨ht, hs⟩ p hp h17
    obtain ⟨h1, h2, h3⟩ := ht p hp h17
    exact ⟨h1, h2, h3, hs p hp h17⟩

/-- Theorem 2 for every odd prime, taking the decoder time bound ([5, Theorem 1.1]) and
quantum space bound ([6, Algorithm 4.4 and Proposition 4.5]) as separate hypotheses. -/
theorem theorem2_split (c : U08T1.Costs) (w o scratch : ℕ → ℕ)
    (D : ℕ → U08CM.DecoderCounters) {A k K : ℕ}
    (hR : U08T1.RootFindingCost c) (hF : U08T1.FourierCost c) (hP : U08T1.PhaseCost c)
    (hw : U08CM.FieldCost w A k) (ho : U08CM.OracleCost o A k)
    (hs : U08CM.WorkspaceCost scratch K)
    (hdt : DecoderTime D K) (hds : DecoderSpace D K) :
    ∃ E : ℕ, ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      U08CM.Within p E K o (U08CM.reconstruction p c w scratch D) :=
  U08CM.theorem2 c w o scratch D hR hF hP hw ho hs ((decoderCost_iff D K).2 ⟨hdt, hds⟩)

/-- `U08CM.sampleDecoder` satisfies `DecoderTime` with constant `1`. -/
theorem sampleDecoder_time : DecoderTime U08CM.sampleDecoder 1 := by
  intro p _ hp
  have hu := U08CM.ExpBound.const (U08CM.ExpBound.logScale (p := p) (by omega)).1 1
  exact ⟨hu, hu, hu⟩

/-- `U08CM.sampleDecoder` satisfies `DecoderSpace` with constant `1`. -/
theorem sampleDecoder_space : DecoderSpace U08CM.sampleDecoder 1 := by
  intro p _ _
  simp [U08CM.sampleDecoder]

/-- A decoder with unit draws, gates and classical bits, retaining `p` qubits. -/
def badSpace (p : ℕ) : U08CM.DecoderCounters := ⟨1, 1, 1, p⟩

/-- `badSpace` satisfies `DecoderTime` for every `K`. -/
theorem badSpace_time (K : ℕ) : DecoderTime badSpace K := by
  intro p _ _
  have h1 : U08CM.ExpBound (Real.sqrt (Real.logb 2 p)) K 1 := by
    unfold U08CM.ExpBound
    simpa using Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2)
      (mul_nonneg (Nat.cast_nonneg K) (Real.sqrt_nonneg _))
  exact ⟨h1, h1, h1⟩

private theorem sq_le_two_pow : ∀ d : ℕ, 4 ≤ d → d * d ≤ 2 ^ d := by
  intro d hd
  induction d with
  | zero => omega
  | succ k ih =>
    by_cases hk : 4 ≤ k
    · have h1 := ih hk
      have h4k : 4 * k ≤ k * k := Nat.mul_le_mul_right k hk
      have h2 : 2 * k + 1 ≤ k * k := by omega
      calc
        (k + 1) * (k + 1) = k * k + (2 * k + 1) := by ring
        _ ≤ k * k + k * k := Nat.add_le_add_left h2 _
        _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add h1 h1
        _ = 2 ^ (k + 1) := by ring
    · have : k = 3 := by omega
      subst this
      decide

/-- `badSpace` fails `DecoderSpace` for every constant `K`. -/
theorem badSpace_not_space (K : ℕ) : ¬ DecoderSpace badSpace K := by
  intro h
  obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (max 17 (2 ^ (2 * K + 5)))
  have h17 : 17 ≤ p := (le_max_left _ _).trans hge
  have hpow : 2 ^ (2 * K + 5) ≤ p := (le_max_right _ _).trans hge
  have hq : p ≤ K * Nat.clog 2 p := h p hp h17
  have hc_ge : 2 * K + 5 ≤ Nat.clog 2 p := by
    have hmono := Nat.clog_mono_right 2 hpow
    rwa [Nat.clog_pow 2 (2 * K + 5) (by decide)] at hmono
  set c := Nat.clog 2 p
  set d := c - 1
  have hd : 4 ≤ d := by omega
  have hcd : c = d + 1 := by omega
  have hmul : K * d + K * d + 4 * d ≤ d * d := by
    calc
      K * d + K * d + 4 * d = (2 * K + 4) * d := by ring
      _ ≤ d * d := Nat.mul_le_mul_right d (by omega)
  have hKd : K * c ≤ d * d := by
    have hmul2 : K * 1 ≤ K * d := Nat.mul_le_mul_left K (by omega : 1 ≤ d)
    have heq : K * c = K * d + K * 1 := by rw [hcd]; ring
    omega
  have hlt : 2 ^ d < p := by
    have h1 := Nat.pow_pred_clog_lt_self (b := 2) (x := p) (by norm_num) (by omega)
    simpa [Nat.pred_eq_sub_one, c, d] using h1
  have hsq : d * d ≤ 2 ^ d := sq_le_two_pow d hd
  change p ≤ K * c at hq
  omega

/-- Independence of `DecoderSpace` from `DecoderTime`: `badSpace` satisfies `DecoderTime`
for every `K` and fails `DecoderSpace` for every `K`. -/
theorem decoderSpace_independent :
    (∀ K : ℕ, DecoderTime badSpace K) ∧ (∀ K : ℕ, ¬ DecoderSpace badSpace K) :=
  ⟨badSpace_time, badSpace_not_space⟩

/-- Non-vacuity of `theorem2_split` at `p = 17` with `U08CM.sampleDecoder`, together with
`badSpace` separating `DecoderTime` from `DecoderSpace`. -/
theorem theorem2_split_content :
    (U08T1.RootFindingCost U08T1.polyCosts ∧ U08T1.FourierCost U08T1.polyCosts ∧
     U08T1.PhaseCost U08T1.polyCosts ∧ U08CM.FieldCost U08CM.unitPrice 1 0 ∧
     U08CM.OracleCost U08CM.unitPrice 1 0 ∧ U08CM.WorkspaceCost id 1 ∧
     DecoderTime U08CM.sampleDecoder 1 ∧ DecoderSpace U08CM.sampleDecoder 1 ∧
     ∃ E, U08CM.Within 17 E 1 U08CM.unitPrice
       (U08CM.reconstruction 17 U08T1.polyCosts U08CM.unitPrice id U08CM.sampleDecoder)) ∧
    (∀ K : ℕ, DecoderTime badSpace K ∧ ¬ DecoderSpace badSpace K) := by
  obtain ⟨hr, hf, hp⟩ := U08T1.polyCosts_hyps
  have hw : U08CM.FieldCost U08CM.unitPrice 1 0 := by intro L; simp [U08CM.unitPrice]
  have ho : U08CM.OracleCost U08CM.unitPrice 1 0 := by intro L; simp [U08CM.unitPrice]
  have hs : U08CM.WorkspaceCost id 1 := by intro L; simp
  obtain ⟨E, hE⟩ := theorem2_split _ _ _ _ _ hr hf hp hw ho hs
    sampleDecoder_time sampleDecoder_space
  exact ⟨⟨hr, hf, hp, hw, ho, hs, sampleDecoder_time, sampleDecoder_space,
    E, hE 17 (by decide)⟩, fun K => ⟨badSpace_time K, badSpace_not_space K⟩⟩

/-! ### Idealised coherent root finding (`RankLabellingPrimitive`) -/

/-- Idealised rank labelling primitive for a polynomial `h` over a finite field `F`.
States only that `x ↦ (h.eval x, r x)` is a bijection of `F` onto the pairs `(y, j)`
with `j < m(y)`, where `m(y)` is the size of the fibre of `y` under `h`.
It is the idealisation of coherent randomized root finding (a quantum circuit of cost
polynomial in `d` and `log q`); the circuit cost does not enter this predicate and is
accounted through `U08CM.FieldCost` and `U08CM.OracleCost`. -/
def RankLabellingPrimitive {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}
    (h : Polynomial F) (r : F → Fin d) : Prop :=
  LegCirc.RankLabelling h r

/-- `RankLabellingPrimitive` coincides with `LegCirc.RankLabelling`. -/
theorem rankLabellingPrimitive_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}
    (h : Polynomial F) (r : F → Fin d) :
    RankLabellingPrimitive h r ↔ LegCirc.RankLabelling h r :=
  Iff.rfl

/-- Every polynomial of degree at least `1` over a finite field has a rank labelling. -/
theorem exists_rankLabellingPrimitive {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h : Polynomial F) (hd : 1 ≤ h.natDegree) :
    ∃ r : F → Fin h.natDegree, RankLabellingPrimitive h r :=
  LegCirc.exists_rankLabelling h hd

/-- Over `ZMod 5`, the constant labelling `fun _ => 0` is not a rank labelling for `X^2`,
since the fibre of `1` is `{1, 4}` of size `2`. -/
theorem const_zero_not_rankLabellingPrimitive :
    ¬ RankLabellingPrimitive (Polynomial.X ^ 2 : Polynomial (ZMod 5)) (fun _ => (0 : Fin 2)) := by
  intro hr
  have h1 : (Polynomial.X ^ 2 : Polynomial (ZMod 5)).eval (1 : ZMod 5) = 1 := by simp
  have h4 : (Polynomial.X ^ 2 : Polynomial (ZMod 5)).eval (4 : ZMod 5) = 1 := by
    simp only [Polynomial.eval_pow, Polynomial.eval_X]
    decide
  have heq : (1 : ZMod 5) = 4 := (hr 1).injOn h1 h4 rfl
  exact (by decide : (1 : ZMod 5) ≠ 4) heq

/-- Non-vacuity and failing case for `RankLabellingPrimitive`: over `ZMod 5`, `X^2` has
degree `2`, has a rank labelling, has fibre `{1, 4}` of size `2` at `1`, and is not
labelled by the constant map `fun _ => 0`. -/
theorem rankLabellingPrimitive_content :
    let h : Polynomial (ZMod 5) := Polynomial.X ^ 2
    h.natDegree = 2 ∧
    (∃ r : ZMod 5 → Fin h.natDegree, RankLabellingPrimitive h r) ∧
    LegF.fibre h 1 = {1, 4} ∧
    (LegF.fibre h 1).card = 2 ∧
    ¬ RankLabellingPrimitive h (fun _ => (0 : Fin 2)) := by
  have hdeg : (Polynomial.X ^ 2 : Polynomial (ZMod 5)).natDegree = 2 :=
    Polynomial.natDegree_X_pow 2
  have hfib : LegF.fibre (Polynomial.X ^ 2 : Polynomial (ZMod 5)) 1 = {1, 4} := by
    simp only [LegF.fibre, Polynomial.eval_pow, Polynomial.eval_X]
    decide
  refine ⟨hdeg, exists_rankLabellingPrimitive _ (by rw [hdeg]; norm_num), hfib, ?_,
    const_zero_not_rankLabellingPrimitive⟩
  rw [hfib]
  decide

end

end U08Q
