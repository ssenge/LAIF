import U08CM_Generic
import U08T1_Cost
import U08T2_Space
import LegH
import LegModel

/-!
Lean: cost model with named primitive costs.

* Coherent root finding and rank labelling, `RootFindingCost` (Theorem 1, §1 step 2).
* Uniform preparation, character phase and field Fourier transform, `PhaseCost` and
  `FourierCost` (Theorem 1, §1 steps 1 and 3, shifted character transform [1]).
* Character oracle, `OracleCost` (Theorems 1, 2 and 3).
* Field operations and one-register transforms, `FieldCost` (Theorems 2 and 3).
* Dihedral decoder, `DecoderCost` (Theorem 2, §2 step 4, [5, Theorem 1.1] and [6]).
* Clean quadratic rank map and ancillary registers, `WorkspaceCost` (Theorem 2, §2 steps 3 and 5).
-/

namespace U08CM

open U08T1

noncomputable section

/-- Theorems 1 to 3, §1 step 1 and §3 step 1. One call to the character oracle
on an input register costs at most `A (L+1)^k` time units at field bit length `L`.
The unit price includes the zero flag and the sign for the Legendre symbol. -/
def OracleCost (o : ℕ → ℕ) (A k : ℕ) : Prop :=
  ∀ L, o L ≤ A * (L + 1) ^ k

/-- Theorems 2 and 3, §2 steps 1, 3 and 5 and §3 steps 1 to 4.
A field instruction, uniform draw, one-register transform, measurement or
controlled field operation costs at most `w L` elementary operations. -/
def FieldCost (w : ℕ → ℕ) (A k : ℕ) : Prop :=
  ∀ L, w L ≤ A * (L + 1) ^ k

/-- Elapsed time, including calls, for the hidden constant circuit of Theorem 1. -/
def hiddenTime (c : Costs) (o : ℕ → ℕ) (real : Bool) (d L : ℕ) : ℕ :=
  totalCost c real d L + oracleCalls real * o L

theorem hidden_poly (c : Costs) (o : ℕ → ℕ) {A k : ℕ}
    (hR : RootFindingCost c) (hF : FourierCost c) (hP : PhaseCost c)
    (ho : OracleCost o A k) :
    ∃ B j : ℕ, ∀ b d L, hiddenTime c o b d L ≤ B * (d + L + 1) ^ j := by
  obtain ⟨C, i, hc⟩ := totalCost_poly c hR hF hP
  refine ⟨C + 2 * A, max i k, fun b d L => ?_⟩
  rw [hiddenTime, add_mul, mul_assoc 2 A]
  refine Nat.add_le_add ((hc b d L).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (le_max_left i k)))) ?_
  refine Nat.mul_le_mul (oracleCalls_le b) ((ho L).trans (Nat.mul_le_mul_left _ ?_))
  exact (Nat.pow_le_pow_left (by omega : L + 1 ≤ d + L + 1) k).trans
    (Nat.pow_le_pow_right (by omega) (le_max_right i k))

/-- Theorem 1 for both character types. The constants are uniform in the degree and field size. -/
def HiddenBound (c : Costs) (o : ℕ → ℕ) : Prop :=
  ∃ B j : ℕ, ∀ (q d : ℕ) (real : Bool), 1 ≤ d → d < q →
    oracleCalls real = (if real then 1 else 2) ∧
    totalCost c real d (Nat.clog 2 q) ≤ B * (d + Nat.clog 2 q + 1) ^ j ∧
    hiddenTime c o real d (Nat.clog 2 q) ≤ B * (d + Nat.clog 2 q + 1) ^ j

theorem theorem1 (c : Costs) (o : ℕ → ℕ) {A k : ℕ}
    (hR : RootFindingCost c) (hF : FourierCost c) (hP : PhaseCost c)
    (ho : OracleCost o A k) : HiddenBound c o := by
  obtain ⟨B, j, h⟩ := hidden_poly c o hR hF hP ho
  refine ⟨B, j, fun q d b _ _ => ⟨?_, ?_, h b d _⟩⟩
  · cases b
    · exact oracleCalls_nonreal
    · exact oracleCalls_real
  · exact (Nat.le_add_right (totalCost c b d (Nat.clog 2 q))
      (oracleCalls b * o (Nat.clog 2 q))).trans (h b d (Nat.clog 2 q))

def unitPrice : ℕ → ℕ := fun _ => 1

/-- A polynomial price table and an exponential price for coherent root finding. -/
theorem theorem1_content :
    (RootFindingCost polyCosts ∧ FourierCost polyCosts ∧ PhaseCost polyCosts ∧
     OracleCost unitPrice 1 0 ∧ HiddenBound polyCosts unitPrice ∧
     totalCost polyCosts true 2 3 = 74 ∧ oracleCalls true = 1 ∧ oracleCalls false = 2) ∧
    ∃ c : Costs, FourierCost c ∧ PhaseCost c ∧ ¬ RootFindingCost c ∧
      ¬ HiddenBound c unitPrice := by
  obtain ⟨hr, hf, hp⟩ := polyCosts_hyps
  have ho : OracleCost unitPrice 1 0 := by intro L; simp [unitPrice]
  let c : Costs := { polyCosts with rootMap := fun _ L => 2 ^ L }
  refine ⟨⟨hr, hf, hp, ho, theorem1 _ _ hr hf hp ho, by decide, oracleCalls_real, oracleCalls_nonreal⟩,
    c, hf, hp, not_polyBounded_exp, ?_⟩
  rintro ⟨B, j, h⟩
  apply not_polyBounded_exp
  refine ⟨B * 4 ^ j, j, fun d L => ?_⟩
  have hq : 1 < 2 ^ (L + 2) := by
    have := Nat.lt_two_pow_self (n := L + 2)
    omega
  have ht := (h (2 ^ (L + 2)) 1 true le_rfl hq).2.1
  rw [totalCost_eq, Nat.clog_pow 2 _ (by decide)] at ht
  have he : c.rootMap 1 (L + 2) = 2 ^ (L + 2) := rfl
  calc
    2 ^ L ≤ 2 ^ (L + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ B * (1 + (L + 2) + 1) ^ j := by omega
    _ ≤ B * 4 ^ j * (d + L + 1) ^ j := by
      rw [mul_assoc, ← mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

/-- Resource counters of the state-source decoder. -/
structure DecoderCounters where
  draws : ℕ
  gates : ℕ
  bits : ℕ
  qubits : ℕ

/-- Theorem 2, §2 step 4. The state-source cost of [5, Theorem 1.1] with
the space bound of [6, Algorithm 4.4 and Proposition 4.5] as a hypothesis
for prime orders. The decoder owns the qubits retained between draws. -/
def DecoderCost (D : ℕ → DecoderCounters) (K : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → 17 ≤ p →
    ExpBound (Real.sqrt (Real.logb 2 p)) K (D p).draws ∧
    ExpBound (Real.sqrt (Real.logb 2 p)) K (D p).gates ∧
    ExpBound (Real.sqrt (Real.logb 2 p)) K (D p).bits ∧
    (D p).qubits ≤ K * Nat.clog 2 p

/-- Theorem 2, §2 steps 3 and 5. The reusable workspace includes the address,
controlled arithmetic, oracle ancillas and the clean quadratic root and phase
circuits of Theorem 1. Linear space for the reversible square root is a hypothesis. -/
def WorkspaceCost (scratch : ℕ → ℕ) (K : ℕ) : Prop :=
  ∀ L, scratch L ≤ K * L

/-- The offset multiplicity in the injectivity bound of §2. -/
def offsets (p : ℕ) : ℕ := ⌈200 * (Real.log p + 1)⌉₊

/-- A cap of sixteen rounds per input bit, using fresh samples in each round. -/
def rounds (p : ℕ) : ℕ := 16 * Nat.clog 2 p

/-- Sixteen trials per bit cover the logarithmic repetition count at
per-round success at least one sixteenth. -/
theorem round_bounds (p : ℕ) (hp : 17 ≤ p) :
    16 * Real.log p ≤ (rounds p : ℝ) ∧ (rounds p : ℝ) ≤ 32 * Real.logb 2 p := by
  obtain ⟨hl, hu⟩ := LegG.logb_facts p (by omega)
  have hc := U08T2.clog_le p (by omega)
  have hlow : Real.logb 2 p ≤ (Nat.clog 2 p : ℝ) := by
    rw [← Real.natCeil_logb_natCast]
    simpa using Nat.le_ceil (Real.logb 2 p)
  unfold rounds
  push_cast
  constructor <;> linarith

/-- Sequential time excludes the oracle time in the gate counter. -/
structure Resources where
  queries : ℕ
  gates : ℕ
  bits : ℕ
  qubits : ℕ

def Resources.time (r : Resources) (price : ℕ) : ℕ := r.gates + r.queries * price

/-- A measured value register uses one query per offset. Each source call
has four preparation and measurement stages and eight field instructions
per offset for the controlled address, its inverse and the value register.
The test program includes division by two. The classical registers include
the offsets, labels, test data, decoder memory and arithmetic workspace. -/
def sieve (p : ℕ) [Fact p.Prime] (c : Costs) (w scratch : ℕ → ℕ) (D : DecoderCounters) :
    Resources :=
  let L := Nat.clog 2 p
  let m := offsets p
  let r := U08T2.numTests p
  let post := LegH.cost (LegH.thm2Post (F := ZMod p) r)
  let root := totalCost c true 2 L
  let source := 4 + 8 * m
  let slots := D.draws * source + (m + r + post)
  { queries := rounds p * (m * D.draws + oracleCalls true + r)
    gates := rounds p * (slots * w L + D.gates + root)
    bits := (m + D.draws + r + 3) * (L + 1) + D.bits + w L + root
    qubits := 1 + L + 2 * m + (D.qubits + scratch L) }

/-- Full table of ternary symbols, with a scan of all points for each
of the `p²` candidate pairs. -/
def exhaustive (p : ℕ) (w : ℕ → ℕ) : Resources :=
  { queries := p
    gates := (p + 8 * p ^ 3) * w (Nat.clog 2 p)
    bits := 2 * p + 8 * Nat.clog 2 p + w (Nat.clog 2 p)
    qubits := 0 }

def reconstruction (p : ℕ) [Fact p.Prime] (c : Costs) (w scratch : ℕ → ℕ)
    (D : ℕ → DecoderCounters) : Resources :=
  if 17 ≤ p then sieve p c w scratch (D p) else exhaustive p w

/-- Separate budgets for queries, further operations, elapsed time, bits and qubits. -/
def Within (p E K : ℕ) (o : ℕ → ℕ) (r : Resources) : Prop :=
  ExpBound (Real.sqrt (Real.logb 2 p)) E r.queries ∧
  ExpBound (Real.sqrt (Real.logb 2 p)) E r.gates ∧
  ExpBound (Real.sqrt (Real.logb 2 p)) E (r.time (o (Nat.clog 2 p))) ∧
  ExpBound (Real.sqrt (Real.logb 2 p)) E r.bits ∧
  (r.qubits : ℝ) ≤ (4 * (K : ℝ) + 503) * Real.logb 2 p

theorem offset_bounds (p : ℕ) :
    200 * (Real.log p + 1) ≤ (offsets p : ℝ) ∧
    (offsets p : ℝ) ≤ 200 * (Real.log p + 1) + 1 := by
  have := Real.log_natCast_nonneg p
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity : 0 ≤ 200 * (Real.log p + 1))).le⟩

/-- Exponent including the cap, testing, decoder and quadratic circuit. -/
def exponent (K A k B j : ℕ) : ℕ := 1000 + 10 * (K + A + B) + 100 * (k + j)

set_option maxHeartbeats 800000 in
theorem sieve_bound (p : ℕ) [Fact p.Prime] (hp : 17 ≤ p)
    (c : Costs) (w o scratch : ℕ → ℕ) (D : ℕ → DecoderCounters) {A k K B j : ℕ}
    (hw : FieldCost w A k) (ho : OracleCost o A k)
    (hs : WorkspaceCost scratch K) (hd : DecoderCost D K)
    (hc : ∀ b d L, totalCost c b d L ≤ B * (d + L + 1) ^ j) :
    Within p (exponent K A k B j) K o (sieve p c w scratch (D p)) := by
  let L := Nat.clog 2 p
  let x := Real.sqrt (Real.logb 2 p)
  obtain ⟨hx, hL⟩ := ExpBound.logScale (p := p) (by omega)
  obtain ⟨hN, hT, hbits, hS⟩ := hd p (Fact.out : p.Prime) hp
  have hm := (offset_bounds p).2
  have hm' : ExpBound x 11 (offsets p) := by
    have := LegG.cost_poly_le p (by omega) _ hm
    unfold ExpBound
    dsimp [x]
    push_cast
    linarith [show (0 : ℝ) ≤ offsets p by positivity]
  have hr : ExpBound x 9 (U08T2.numTests p) := by
    have ht := U08T2.two_add_numTests_le p (by omega)
    push_cast at ht
    unfold ExpBound
    dsimp [x]
    push_cast
    linarith
  have h1 := ExpBound.const hx 1
  have hL1 : ExpBound x 7 (L + 1) := hL.add h1 hx
  have hW := ((ExpBound.const hx A).mul (hL1.pow k)).smaller (hw L)
  have hO := ((ExpBound.const hx A).mul (hL1.pow k)).smaller (ho L)
  have hbase : ExpBound x 10 (2 + L + 1) := ((ExpBound.const hx 2).add hL hx).add h1 hx
  have hroot := ((ExpBound.const hx B).mul (hbase.pow j)).smaller (hc true 2 L)
  have hpost : ExpBound x (3 + (5 + 9) + 1)
      (LegH.cost (LegH.thm2Post (F := ZMod p) (U08T2.numTests p))) := by
    rw [LegH.cost_thm2Post]
    exact (ExpBound.const hx 3).add ((ExpBound.const hx 5).mul hr) hx
  have hsrc := (ExpBound.const hx 4).add ((ExpBound.const hx 8).mul hm') hx
  have hslots := (hN.mul hsrc).add ((hm'.add hr hx).add hpost hx) hx
  have hround := (ExpBound.const hx 16).mul hL
  have hcall : ExpBound x 1 (oracleCalls true) := by rw [oracleCalls_real]; exact h1
  have hq := hround.mul (((hm'.mul hN).add hcall hx).add hr hx)
  have hg := hround.mul (((hslots.mul hW).add hT hx).add hroot hx)
  have ht := hg.add (hq.mul hO) hx
  have hmem : ExpBound x (K + 14)
      ((offsets p + (D p).draws + U08T2.numTests p + 3) * (L + 1)) := by
    unfold ExpBound
    push_cast
    have hu := U08T2.cspace_le p (by omega) _ _ K (by positivity) hm hN
    push_cast at hu
    exact hu
  have hb := ((hmem.add hbits hx).add hW hx).add hroot hx
  refine ⟨hq.grow hx (by unfold exponent; omega), hg.grow hx (by unfold exponent; omega),
    ht.grow hx (by unfold exponent; omega), hb.grow hx (by unfold exponent; omega), ?_⟩
  refine U08T2.qspace_le p (by omega) (offsets p) ((D p).qubits + scratch L)
    (4 * (K : ℝ)) hm ?_ (by positivity)
  have hl := U08T2.clog_le p (by omega)
  have h4 := (LegG.logb_facts p (by omega)).1
  have hu : (L : ℝ) ≤ 2 * Real.logb 2 p := by dsimp [L]; linarith
  have hv : (D p).qubits + scratch L ≤ 2 * K * L := by
    have := hs L
    change (D p).qubits ≤ K * L at hS
    rw [mul_assoc]
    omega
  calc
    (((D p).qubits + scratch L : ℕ) : ℝ) ≤ ((2 * K * L : ℕ) : ℝ) := Nat.cast_le.mpr hv
    _ ≤ 4 * (K : ℝ) * Real.logb 2 p := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hu (show (0 : ℝ) ≤ K by positivity)]

theorem exhaustive_bound (p : ℕ) (hp : 2 ≤ p) (hsmall : p < 17)
    (w o : ℕ → ℕ) {A k : ℕ} (hw : FieldCost w A k) (ho : OracleCost o A k)
    (K B j : ℕ) : Within p (exponent K A k B j) K o (exhaustive p w) := by
  obtain ⟨hx, hL⟩ := ExpBound.logScale hp
  have hp' := (ExpBound.const hx 16).smaller (by omega : p ≤ 16)
  have hL1 : ExpBound (Real.sqrt (Real.logb 2 p)) 7 (Nat.clog 2 p + 1) :=
    hL.add (ExpBound.const hx 1) hx
  have hW := ((ExpBound.const hx A).mul (hL1.pow k)).smaller (hw (Nat.clog 2 p))
  have hO := ((ExpBound.const hx A).mul (hL1.pow k)).smaller (ho (Nat.clog 2 p))
  have h8 := ExpBound.const hx 8
  have hg := (hp'.add (h8.mul (hp'.pow 3)) hx).mul hW
  have ht := hg.add (hp'.mul hO) hx
  have hb := (((ExpBound.const hx 2).mul hp').add (h8.mul hL) hx).add hW hx
  refine ⟨hp'.grow hx (by unfold exponent; omega), hg.grow hx (by unfold exponent; omega),
    ht.grow hx (by unfold exponent; omega), hb.grow hx (by unfold exponent; omega), ?_⟩
  have hl := one_le_logb_two hp
  simp only [exhaustive, Nat.cast_zero]
  exact mul_nonneg (by positivity) (by linarith)

/-- Theorem 2 for every odd prime. Counters are independent of the two
coefficients of the monic squarefree quadratic. The round cap includes
the cost of all unsuccessful trials. -/
theorem theorem2 (c : Costs) (w o scratch : ℕ → ℕ) (D : ℕ → DecoderCounters) {A k K : ℕ}
    (hR : RootFindingCost c) (hF : FourierCost c) (hP : PhaseCost c)
    (hw : FieldCost w A k) (ho : OracleCost o A k)
    (hs : WorkspaceCost scratch K) (hd : DecoderCost D K) :
    ∃ E : ℕ, ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      Within p E K o (reconstruction p c w scratch D) := by
  obtain ⟨B, j, hc⟩ := totalCost_poly c hR hF hP
  refine ⟨exponent K A k B j, ?_⟩
  intro p inst _
  unfold reconstruction
  split
  · exact sieve_bound p (by assumption) c w o scratch D hw ho hs hd hc
  · exact exhaustive_bound p (Fact.out : p.Prime).two_le (by omega) w o hw ho K B j

def sampleDecoder (p : ℕ) : DecoderCounters := ⟨1, 1, 1, Nat.clog 2 p⟩

/-- A unit price table with one draw and a counterexample at the prime 17
when the decoder retains ten thousand qubits. -/
theorem theorem2_content :
    (RootFindingCost polyCosts ∧ FourierCost polyCosts ∧ PhaseCost polyCosts ∧
     FieldCost unitPrice 1 0 ∧ OracleCost unitPrice 1 0 ∧ WorkspaceCost id 1 ∧
     DecoderCost sampleDecoder 1 ∧
     ∃ E, Within 17 E 1 unitPrice (reconstruction 17 polyCosts unitPrice id sampleDecoder)) ∧
    ∃ D : ℕ → DecoderCounters, ¬ DecoderCost D 1 ∧
      ∀ E, ¬ Within 17 E 1 unitPrice (reconstruction 17 polyCosts unitPrice id D) := by
  obtain ⟨hr, hf, hp⟩ := polyCosts_hyps
  have hw : FieldCost unitPrice 1 0 := by intro L; simp [unitPrice]
  have ho : OracleCost unitPrice 1 0 := by intro L; simp [unitPrice]
  have hs : WorkspaceCost id 1 := by intro L; simp
  have hd : DecoderCost sampleDecoder 1 := by
    intro p _ h
    have hu := ExpBound.const (ExpBound.logScale (p := p) (by omega)).1 1
    exact ⟨hu, hu, hu, by simp [sampleDecoder]⟩
  obtain ⟨E, h⟩ := theorem2 _ _ _ _ _ hr hf hp hw ho hs hd
  let D : ℕ → DecoderCounters := fun p => { sampleDecoder p with qubits := 10000 }
  have hfail : ∀ e, ¬ Within 17 e 1 unitPrice (reconstruction 17 polyCosts unitPrice id D) := by
    intro e hh
    have hu := hh.2.2.2.2
    have hl : Real.logb 2 (17 : ℝ) ≤ 5 := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
      norm_num
    have hq : 10000 ≤ (reconstruction 17 polyCosts unitPrice id D).qubits := by
      rw [reconstruction, if_pos (by decide)]
      simp only [sieve, D]
      omega
    have hq' : (10000 : ℝ) ≤ (reconstruction 17 polyCosts unitPrice id D).qubits := by
      exact_mod_cast hq
    norm_num only [Nat.cast_one] at hu
    linarith only [hq', hu, hl]
  refine ⟨⟨hr, hf, hp, hw, ho, hs, hd, E, h 17 (by decide)⟩, D, ?_, hfail⟩
  intro hD
  obtain ⟨e, he⟩ := theorem2 _ _ _ _ _ hr hf hp hw ho hs hD
  exact hfail e (he 17 (by decide))

/-- Even dimension of the sampled problem. -/
def sectionDim (n : ℕ) := if Even n then n else n - 1

/-- Four sections for the centre and three through that centre for the form. -/
def sections (n : ℕ) := if Even n then 1 else 4 + 3

def logUnits (δ : ℝ) : ℕ := ⌈Real.log (1 / δ)⌉₊

/-- Rounding the logarithm upwards and allowing six extra units for `log 7`. -/
def samples (n : ℕ) (δ : ℝ) : ℕ :=
  8 * LegModel.numUnknowns (sectionDim n) +
    16 * (logUnits δ + if Even n then 0 else 6)

def sampleCap (n t : ℕ) : ℕ := 16 * (n ^ 2 + t + 6)

theorem sample_bounds (n : ℕ) (hn : 2 ≤ n) (δ : ℝ) (hδ : 0 < δ) :
    8 * (LegModel.numUnknowns (sectionDim n) : ℝ) +
      16 * Real.log ((sections n : ℝ) / δ) ≤ (samples n δ : ℝ) ∧
    samples n δ ≤ sampleCap n (logUnits δ) := by
  constructor
  · have hl : Real.log (1 / δ) ≤ (logUnits δ : ℝ) := Nat.le_ceil _
    have h7 : Real.log (7 / δ) ≤ (logUnits δ : ℝ) + 6 := by
      rw [Real.log_div (by norm_num) hδ.ne'] at hl
      rw [Real.log_div (by norm_num) hδ.ne']
      rw [Real.log_one] at hl
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7)]
    unfold samples sections
    by_cases he : Even n
    · rw [if_pos he, if_pos he]
      push_cast
      linarith
    · rw [if_neg he, if_neg he, show (4 + 3 : ℕ) = 7 by decide]
      push_cast
      linarith
  · have hm : sectionDim n ≤ n := by unfold sectionDim; split <;> omega
    have hu : sectionDim n * (sectionDim n + 1) ≤ n * (n + 1) :=
      Nat.mul_le_mul hm (Nat.add_le_add hm le_rfl)
    have hsq : n ≤ n * n := by nlinarith
    rw [mul_add n n 1, mul_one] at hu
    unfold samples sampleCap LegModel.numUnknowns
    rw [pow_two]
    split <;> omega

/-- One sign query or a compute and uncompute pair, followed after all
systems by one classical query at the reconstructed centre. -/
def quadricQueries (n : ℕ) (δ : ℝ) (sign : Bool) : ℕ :=
  sections n * samples n δ * oracleCalls sign + 1

theorem query_bounds (n : ℕ) (hn : 2 ≤ n) (δ : ℝ) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (sign : Bool) :
    quadricQueries n δ sign ≤ 2 * sections n * samples n δ + 1 ∧
    quadricQueries n δ sign ≤ 14 * sampleCap n (logUnits δ) + 1 ∧
    (quadricQueries n δ sign : ℝ) ≤ 700 * ((n : ℝ) ^ 2 + Real.log (1 / δ)) := by
  have hs : sections n ≤ 7 := by unfold sections; split <;> decide
  have hM := (sample_bounds n hn δ hδ).2
  have hq : quadricQueries n δ sign ≤ 2 * sections n * samples n δ + 1 := by
    unfold quadricQueries
    rw [mul_assoc 2, mul_comm 2]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (oracleCalls_le sign)) le_rfl
  have hu : quadricQueries n δ sign ≤ 14 * sampleCap n (logUnits δ) + 1 :=
    hq.trans (Nat.add_le_add (Nat.mul_le_mul (by omega : 2 * sections n ≤ 14) hM) le_rfl)
  refine ⟨hq, hu, ?_⟩
  have hl : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg ((le_div_iff₀ hδ).mpr (by simpa using hδ1))
  have ht : (logUnits δ : ℝ) < Real.log (1 / δ) + 1 := Nat.ceil_lt_add_one hl
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have huv : (quadricQueries n δ sign : ℝ) ≤
      ((14 * sampleCap n (logUnits δ) + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hu
  unfold sampleCap at huv
  push_cast at huv
  linarith

/-- Uniform preparation, forward and reverse affine addressing for up to two
queries, Fourier factors, normalization, line transform and measurements. -/
def runSlots (n m : ℕ) : ℕ :=
  m + 4 * (2 * n * m + n) + m + (3 * m + 1) + 1 + (m + 2)

/-- Odd-dimensional arithmetic. Three normals and one offset, seven bases
and centre maps, line intersection, three left inverses, changes of basis,
and one bilinear evaluation for each matrix entry. Each linear system
is padded to an elimination of size `n` with `n` right hand sides, of cost `e`. -/
def glueSlots (n e : ℕ) : ℕ :=
  (3 * n + 1) + 7 * (e + 4 * n ^ 2) + e +
    3 * (e + 2 * n ^ 3) + 2 * e + 4 * n ^ 3 + n ^ 2 * (2 * n ^ 2 + 2 * n)

def eliminationPoly (n : ℕ) : ℕ :=
  1 + n * (n * (5 + 4 * (n + n)) + 1 + (n + n))

/-- Row construction, elimination, assembly, inversion and final character arithmetic. -/
def systemPoly (N m t d : ℕ) : ℕ :=
  (1 + N * (2 * m + t + 3)) +
  (1 + d * (N * (5 + 4 * (d + 1)) + 1 + (d + 1))) +
  (3 * t + m * m) +
  eliminationPoly m + 3

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- Further operations, with classical instructions and quantum gates counted separately. -/
def quantumSlots (n : ℕ) (δ : ℝ) : ℕ :=
  sections n * samples n δ * runSlots n (sectionDim n)

def classicalSlots (n : ℕ) (δ : ℝ) : ℕ :=
  sections n * LegH.cost (LegH.thm3Post (F := F) (samples n δ) (sectionDim n)) +
    (if Even n then 0 else glueSlots n (LegH.cost (LegH.elimProg (F := F) n n n)))

def quantumPoly (n t : ℕ) : ℕ := 7 * sampleCap n t * runSlots n n

def classicalPoly (n t : ℕ) : ℕ :=
  7 * systemPoly (sampleCap n t) n (n * n) (n + n * n) + glueSlots n (eliminationPoly n)

set_option maxHeartbeats 600000 in
theorem slot_bounds (n : ℕ) (hn : 2 ≤ n) (δ : ℝ) (hδ : 0 < δ) :
    quantumSlots n δ ≤ quantumPoly n (logUnits δ) ∧
    classicalSlots F n δ ≤ classicalPoly n (logUnits δ) := by
  have hs : sections n ≤ 7 := by unfold sections; split <;> decide
  have hm : sectionDim n ≤ n := by unfold sectionDim; split <;> omega
  have hM := (sample_bounds n hn δ hδ).2
  have ht := (LegH.npairs_le (sectionDim n)).trans (Nat.mul_le_mul hm hm)
  have hd : LegH.dimU (sectionDim n) ≤ n + n * n := Nat.add_le_add hm ht
  have hp : LegH.cost (LegH.thm3Post (F := F) (samples n δ) (sectionDim n)) ≤
      systemPoly (sampleCap n (logUnits δ)) n (n * n) (n + n * n) := by
    refine (LegH.cost_thm3Post_le _ _).trans ?_
    unfold systemPoly eliminationPoly
    gcongr
  constructor
  · unfold quantumSlots quantumPoly runSlots
    gcongr
  · unfold classicalSlots classicalPoly
    refine Nat.add_le_add (Nat.mul_le_mul hs hp) ?_
    split
    · exact Nat.zero_le _
    · have he : LegH.cost (LegH.elimProg (F := F) n n n) ≤ eliminationPoly n :=
        LegH.cost_elimProg n n n
      unfold glueSlots
      gcongr

def quadricTime (w o : ℕ → ℕ) (n : ℕ) (δ : ℝ) (sign : Bool) : ℕ :=
  let L := Nat.clog 2 (Fintype.card F)
  (quantumSlots n δ + classicalSlots F n δ) * w L + quadricQueries n δ sign * o L

/-- A polynomial in dimension, bit length and rounded logarithmic precision. -/
def timePoly (A k n L t : ℕ) : ℕ :=
  (quantumPoly n t + classicalPoly n t + (14 * sampleCap n t + 1)) * (A * (L + 1) ^ k)

/-- Theorem 3. Both oracle conventions and both parities, including every
odd field size below 62. -/
theorem theorem3 (w o : ℕ → ℕ) {A k : ℕ} (hw : FieldCost w A k) (ho : OracleCost o A k)
    (_hq : Odd (Fintype.card F)) (n : ℕ) (hn : 2 ≤ n) (δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (sign : Bool) :
    8 * (LegModel.numUnknowns (sectionDim n) : ℝ) +
      16 * Real.log ((sections n : ℝ) / δ) ≤ (samples n δ : ℝ) ∧
    quadricQueries n δ sign ≤ 2 * sections n * samples n δ + 1 ∧
    (quadricQueries n δ sign : ℝ) ≤ 700 * ((n : ℝ) ^ 2 + Real.log (1 / δ)) ∧
    quantumSlots n δ ≤ quantumPoly n (logUnits δ) ∧
    classicalSlots F n δ ≤ classicalPoly n (logUnits δ) ∧
    quadricTime F w o n δ sign ≤ timePoly A k n (Nat.clog 2 (Fintype.card F)) (logUnits δ) := by
  obtain ⟨hq, hu, hr⟩ := query_bounds n hn δ hδ hδ1 sign
  obtain ⟨hQ, hC⟩ := slot_bounds F n hn δ hδ
  refine ⟨(sample_bounds n hn δ hδ).1, hq, hr, hQ, hC, ?_⟩
  unfold timePoly
  rw [add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add hQ hC) (hw _))
    (Nat.mul_le_mul hu (ho _))

/-- Dimension two over the field of three elements, with the unit oracle
and with a single call priced above the entire time budget. -/
theorem theorem3_content :
    (FieldCost unitPrice 1 0 ∧ OracleCost unitPrice 1 0 ∧ Odd (Fintype.card (ZMod 3)) ∧
     quadricQueries 2 1 true = 41 ∧
     quadricTime (ZMod 3) unitPrice unitPrice 2 1 true ≤
       timePoly 1 0 2 (Nat.clog 2 (Fintype.card (ZMod 3))) (logUnits 1)) ∧
    ∃ o, ¬ OracleCost o 1 0 ∧
      ¬ quadricTime (ZMod 3) unitPrice o 2 1 true ≤
        timePoly 1 0 2 (Nat.clog 2 (Fintype.card (ZMod 3))) (logUnits 1) := by
  have hw : FieldCost unitPrice 1 0 := by intro L; simp [unitPrice]
  have ho : OracleCost unitPrice 1 0 := by intro L; simp [unitPrice]
  have hq : Odd (Fintype.card (ZMod 3)) := by rw [ZMod.card]; exact ⟨1, rfl⟩
  have ht := (theorem3 (ZMod 3) _ _ hw ho hq 2 le_rfl 1 (by norm_num) le_rfl true).2.2.2.2.2
  have he : quadricQueries 2 1 true = 41 := by
    have h0 : logUnits 1 = 0 := by simp [logUnits]
    rw [quadricQueries, samples, h0, oracleCalls_real] <;> decide
  let L := Nat.clog 2 (Fintype.card (ZMod 3))
  let B := timePoly 1 0 2 L (logUnits 1)
  let o : ℕ → ℕ := fun _ => B + 1
  have hfail : ¬ quadricTime (ZMod 3) unitPrice o 2 1 true ≤ B := by
    unfold quadricTime
    simp only [he, o]
    omega
  refine ⟨⟨hw, ho, hq, he, ht⟩, o, ?_, hfail⟩
  intro h
  exact hfail (theorem3 (ZMod 3) _ _ hw h hq 2 le_rfl 1 (by norm_num) le_rfl true).2.2.2.2.2

end
end U08CM
