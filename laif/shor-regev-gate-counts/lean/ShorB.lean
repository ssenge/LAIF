import Mathlib
import ShorA
/-! Theorem 1: n(log n)^{1/2+o(1)} circuits with fan-in/out 2 from Assumption1


-- Statements (all below, in this order):
--   `Assumption1`            (hypothesis, source [1, Sections 2 to 6]; exponent-parametrised form `ObliviousMultiplier θ`)
--   `theorem1`               (Theorem 1 of the README: Assumption1 gives circuits of size n (log n)^(1/2+ε), fan-in/out ≤ 2)
--   `circuit_of_oblivious`   (general form: exponent θ gives exponent θ+δ for every δ>0; instance θ=1 is the [2] bound)
--   `unroll_content`, `admissible_content`, `theorem1_content`  (non-vacuity)

Circuit model.  A circuit is a list of instructions acting on a stack of wires (a list of bits).  Every
instruction consumes its input wires and produces fresh ones, so every wire is read exactly once; the only
instruction with two outputs is `cp` (copy gate).  Hence every gate has fan-in ≤ 2 and fan-out ≤ 2 by
construction; `wire` is free rewiring (a permutation of the top wires) and costs nothing; every other
instruction is one gate.  The size is the number of gates.

Scope.  The written proof replaces each record operation by a circuit of size O(k log k log log k) from [4]; in
this module that fact is part of `Assumption1` (field `sizeC s.op ≤ c₀ k log k log log k`).  The theorem of [8]
is not used: unrolling an oblivious program is the concatenation lemma `run_circ`. -/
namespace ShorB
open Real

/-! ### Circuits -/

/-- Instructions of a fan-in 2, fan-out 2 circuit acting on the stack of wires. -/
inductive Ins where
  | g2 (f : Bool → Bool → Bool)
  | g1 (f : Bool → Bool)
  | cp
  | cst (b : Bool)
  | wire (ix : List ℕ)

/-- Action of one instruction on the list of wire values (top first). -/
def Ins.step : Ins → List Bool → List Bool
  | .g2 f, a :: b :: r => f a b :: r
  | .g1 f, a :: r => f a :: r
  | .cp, a :: r => a :: a :: r
  | .cst b, l => b :: l
  | .wire ix, l => ix.map (fun i => l.getD i false) ++ l.drop ix.length
  | _, l => l

/-- Cost of an instruction: rewiring is free, every gate costs one. -/
def Ins.cost : Ins → ℕ
  | .wire _ => 0
  | _ => 1

/-- Number of wires after the instruction. -/
def Ins.outLen : Ins → ℕ → ℕ
  | .g2 _, n => n - 1
  | .g1 _, n => n
  | .cp, n => n + 1
  | .cst _, n => n + 1
  | .wire _, n => n

/-- Well-formedness of an instruction on `n` wires. -/
def Ins.ok : Ins → ℕ → Prop
  | .g2 _, n => 2 ≤ n
  | .g1 _, n => 1 ≤ n
  | .cp, n => 1 ≤ n
  | .cst _, _ => True
  | .wire ix, n => ix.length ≤ n ∧ ix.Perm (List.range ix.length)

/-- Run a circuit on an input wire list. -/
def runC (c : List Ins) (l : List Bool) : List Bool := c.foldl (fun l i => i.step l) l

/-- Size: number of gates. -/
def sizeC (c : List Ins) : ℕ := (c.map Ins.cost).sum

/-- Well-formedness of a circuit on `n` input wires. -/
def ValidC : List Ins → ℕ → Prop
  | [], _ => True
  | i :: c, n => i.ok n ∧ ValidC c (i.outLen n)

lemma runC_append (c d : List Ins) (l : List Bool) : runC (c ++ d) l = runC d (runC c l) := by
  simp [runC, List.foldl_append]

lemma sizeC_append (c d : List Ins) : sizeC (c ++ d) = sizeC c + sizeC d := by
  simp [sizeC]

/-- Little-endian bits of a natural number. -/
def bits (n x : ℕ) : List Bool := (List.range n).map (fun i => x.testBit i)

/-- `c` computes the product of two `n`-bit integers (first `2n` wires of the result). -/
def ComputesMul (n : ℕ) (c : List Ins) : Prop :=
  ∀ x y : ℕ, x < 2 ^ n → y < 2 ^ n → (runC c (bits n x ++ bits n y)).take (2 * n) = bits (2 * n) (x * y)

/-! ### Oblivious record programs -/

/-- One step of an oblivious record program: the addresses `ix` of the records read (fixed, independent of the
input), the circuit `op` applied to them, and the number `dur` of tape steps it takes. -/
structure RStep where
  ix : List ℕ
  op : List Ins
  dur : ℕ

/-- The circuit of one step: gather by the fixed address permutation, then the operation. -/
def RStep.circ (s : RStep) : List Ins := Ins.wire s.ix :: s.op

/-- Semantics of one step, as a function of the state. -/
def RStep.sem (s : RStep) (l : List Bool) : List Bool :=
  runC s.op (s.ix.map (fun i => l.getD i false) ++ l.drop s.ix.length)

/-- An oblivious record program: a list of steps fixed by `n`. -/
abbrev RProg := List RStep

/-- The unrolled circuit of a program. -/
def RProg.circ (P : RProg) : List Ins := P.flatMap RStep.circ

/-- Semantics of a program. -/
def RProg.sem (P : RProg) (l : List Bool) : List Bool := P.foldl (fun l s => s.sem l) l

/-- Total tape time. -/
def RProg.time (P : RProg) : ℕ := (P.map RStep.dur).sum

lemma run_circ (P : RProg) (l : List Bool) : runC P.circ l = P.sem l := by
  induction P generalizing l with
  | nil => rfl
  | cons s P ih =>
    simp only [RProg.circ, List.flatMap_cons] at ih ⊢
    rw [runC_append, ih]
    simp [RProg.sem, RStep.sem, RStep.circ, runC, Ins.step]

lemma sizeC_circ (P : RProg) : sizeC P.circ = (P.map (fun s => sizeC s.op)).sum := by
  induction P with
  | nil => rfl
  | cons s P ih =>
    simp only [RProg.circ, List.flatMap_cons] at ih ⊢
    rw [sizeC_append, ih]
    simp [RStep.circ, sizeC, Ins.cost]

/-! ### Hypotheses -/

/-- A program is admissible for `n`-bit multiplication with record width `k` and constant `c₀`:
well-formed, computes the product, every step takes at least `k` tape steps (it moves a record of `k` bits)
and its operation is a circuit of size at most `c₀ k log k log log k` (record arithmetic, [4]). -/
def Admissible (c₀ : ℝ) (n k : ℕ) (P : RProg) : Prop :=
  3 ≤ k ∧ ValidC P.circ (2 * n) ∧ ComputesMul n P.circ ∧
    ∀ s ∈ P, k ≤ s.dur ∧ (sizeC s.op : ℝ) ≤ c₀ * k * (Real.log k * Real.log (Real.log k))

/-- The multiplier of [1, Sections 2 to 6] with time `n (log n)^θ`, as an oblivious record program:
for all large `n`, an admissible program with record width `k ≤ c₀ log n` and total tape time
`≤ C n (log n)^θ`. -/
def ObliviousMultiplier (θ : ℝ) : Prop :=
  ∃ c₀ C : ℝ, ∃ N : ℕ, 0 < c₀ ∧ 0 ≤ C ∧ ∀ n ≥ N, ∃ (k : ℕ) (P : RProg),
    Admissible c₀ n k P ∧ (k : ℝ) ≤ c₀ * Real.log n ∧
      (P.time : ℝ) ≤ C * n * (Real.log n) ^ θ

/-- Assumption 1: [1, Sections 2 to 6, Theorem 5.1, Section 6.3]: an oblivious multiplier of time
`n (log n)^(1/2+ε)` for every `ε > 0`. -/
def Assumption1 : Prop := ∀ ε : ℝ, 0 < ε → ObliviousMultiplier (1 / 2 + ε)

/-! ### Arithmetic -/

lemma log_log_le {k : ℝ} (hk : 3 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    Real.log k * Real.log (Real.log k) ≤ Real.log k * Real.log k ∧
      Real.log k * Real.log k ≤ 4 / δ ^ 2 * k ^ δ := by
  have hk0 : 0 < k := by linarith
  have hlk : 0 ≤ Real.log k := Real.log_nonneg (by linarith)
  have h1 : Real.log (Real.log k) ≤ Real.log k := by
    rcases hlk.eq_or_lt with h | h
    · rw [← h]; simp
    · have := Real.log_le_sub_one_of_pos h; linarith
  have h2 : Real.log k ≤ k ^ (δ / 2) / (δ / 2) := Real.log_le_rpow_div hk0.le (by positivity)
  have h3 : Real.log k * Real.log (Real.log k) ≤ Real.log k * Real.log k :=
    mul_le_mul_of_nonneg_left h1 hlk
  have h4 : Real.log k * Real.log k ≤ (k ^ (δ / 2) / (δ / 2)) * (k ^ (δ / 2) / (δ / 2)) :=
    mul_le_mul h2 h2 hlk (by positivity)
  have h5 : (k ^ (δ / 2) / (δ / 2)) * (k ^ (δ / 2) / (δ / 2)) = 4 / δ ^ 2 * k ^ δ := by
    have : k ^ (δ / 2) * k ^ (δ / 2) = k ^ δ := by
      rw [← Real.rpow_add hk0]; congr 1; ring
    field_simp
    rw [← this]; ring
  exact ⟨h3, by linarith⟩

lemma size_le (P : RProg) (k : ℕ) (B : ℝ)
    (h : ∀ s ∈ P, k ≤ s.dur ∧ (sizeC s.op : ℝ) ≤ B) :
    (sizeC P.circ : ℝ) ≤ P.length * B ∧ (P.length * k : ℝ) ≤ P.time := by
  induction P with
  | nil => simp [sizeC_circ, RProg.time]
  | cons s P ih =>
    have hs := h s (by simp)
    have ih := ih (fun t ht => h t (by simp [ht]))
    rw [sizeC_circ] at *
    simp only [RProg.time, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_succ] at *
    have hk' := (Nat.cast_le (α := ℝ)).2 hs.1
    constructor <;> nlinarith [hs.1, hs.2, ih.1, ih.2, hk']

/-- General form of Theorem 1: an oblivious multiplier of exponent `θ` gives circuits of exponent `θ + δ`
for every `δ > 0`, with fan-in and fan-out at most 2 (by the circuit model). -/
theorem circuit_of_oblivious {θ : ℝ} (h : ObliviousMultiplier θ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∃ c : List Ins, ValidC c (2 * n) ∧ ComputesMul n c ∧
      (sizeC c : ℝ) ≤ K * n * (Real.log n) ^ (θ + δ) := by
  obtain ⟨c₀, C, N, hc₀, hC, H⟩ := h
  refine ⟨C * c₀ * (4 / δ ^ 2) * c₀ ^ δ, max N 2, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨k, P, ⟨hk3, hV, hM, hstep⟩, hk, hT⟩ := H n hnN
  refine ⟨P.circ, hV, hM, ?_⟩
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  set L := Real.log k * Real.log k with hL
  have hlk : 0 ≤ Real.log k := Real.log_nonneg (by linarith)
  have hL0 : 0 ≤ L := mul_self_nonneg _
  have hLle : L ≤ 4 / δ ^ 2 * (k : ℝ) ^ δ := (log_log_le hk3' hδ).2
  have hkδ : (k : ℝ) ^ δ ≤ c₀ ^ δ * (Real.log n) ^ δ := by
    rw [← Real.mul_rpow hc₀.le hlogn.le]
    exact Real.rpow_le_rpow (by linarith) hk hδ.le
  have hLn : L ≤ 4 / δ ^ 2 * (c₀ ^ δ * (Real.log n) ^ δ) :=
    hLle.trans (mul_le_mul_of_nonneg_left hkδ (by positivity))
  set B : ℝ := c₀ * k * L with hB
  have hstep' : ∀ s ∈ P, k ≤ s.dur ∧ (sizeC s.op : ℝ) ≤ B := by
    intro s hs
    refine ⟨(hstep s hs).1, (hstep s hs).2.trans ?_⟩
    have hkpos : 0 < c₀ * (k : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left (log_log_le hk3' one_pos).1 hkpos.le
  obtain ⟨h1, h2⟩ := size_le P k B hstep'
  have hlen : (P.length : ℝ) * B = (P.length * k : ℝ) * (c₀ * L) := by rw [hB]; ring
  have hcL : 0 ≤ c₀ * L := by positivity
  have hsz : (sizeC P.circ : ℝ) ≤ (P.time : ℝ) * (c₀ * L) := by
    calc (sizeC P.circ : ℝ) ≤ P.length * B := h1
      _ = (P.length * k : ℝ) * (c₀ * L) := hlen
      _ ≤ (P.time : ℝ) * (c₀ * L) := mul_le_mul_of_nonneg_right h2 hcL
  have hpow : (Real.log n) ^ (θ + δ) = (Real.log n) ^ θ * (Real.log n) ^ δ :=
    Real.rpow_add hlogn _ _
  have hθ : 0 ≤ (Real.log n) ^ θ := (Real.rpow_pos_of_pos hlogn _).le
  have hδ0 : 0 ≤ (Real.log n) ^ δ := (Real.rpow_pos_of_pos hlogn _).le
  calc (sizeC P.circ : ℝ) ≤ (P.time : ℝ) * (c₀ * L) := hsz
    _ ≤ (C * n * (Real.log n) ^ θ) * (c₀ * (4 / δ ^ 2 * (c₀ ^ δ * (Real.log n) ^ δ))) := by
        apply mul_le_mul hT (mul_le_mul_of_nonneg_left hLn hc₀.le) hcL (by positivity)
    _ = C * c₀ * (4 / δ ^ 2) * c₀ ^ δ * n * (Real.log n) ^ (θ + δ) := by rw [hpow]; ring

/-- Theorem 1 of the README: assuming the construction of [1], the product of two `n`-bit integers has
circuits of size `n (log n)^(1/2+o(1))`, i.e. at most `K n (log n)^(1/2+ε)` for every `ε > 0`, with fan-in and
fan-out at most 2. -/
theorem theorem1 (h : Assumption1) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∃ c : List Ins, ValidC c (2 * n) ∧ ComputesMul n c ∧
      (sizeC c : ℝ) ≤ K * n * (Real.log n) ^ (1 / 2 + ε) := by
  have := circuit_of_oblivious (h (ε / 2) (by linarith)) (δ := ε / 2) (by linarith)
  have e : (1 / 2 + ε / 2 + ε / 2 : ℝ) = 1 / 2 + ε := by ring
  rwa [e] at this

/-- Instance at the exponent of [2]: an oblivious record multiplier of time `n log n` (exponent 1) gives
circuits of size `n (log n)^(1+δ)`; the same theorem as `theorem1` with exponent 1 instead of 1/2. -/
theorem circuit_of_HvdH (h : ObliviousMultiplier 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∃ c : List Ins, ValidC c (2 * n) ∧ ComputesMul n c ∧
      (sizeC c : ℝ) ≤ K * n * (Real.log n) ^ (1 + δ) :=
  circuit_of_oblivious h hδ

/-! ### Non-vacuity -/

/-- Unrolling content: the circuit of a program has size the sum of the operation sizes (rewiring free),
computes the program semantics. -/
lemma unroll_content (P : RProg) (l : List Bool) :
    runC P.circ l = P.sem l ∧ sizeC P.circ = (P.map (fun s => sizeC s.op)).sum :=
  ⟨run_circ P l, sizeC_circ P⟩

/-- One-bit multiplier program: `x ∧ y`, then a zero, then swap. -/
def mul1 : RProg := [⟨[0, 1], [.g2 (· && ·), .cst false, .wire [1, 0]], 3⟩]

/-- The hypotheses of `Admissible` hold together: explicit admissible program for `n = 1` (`k = 3`,
`c₀ = 100`). -/
lemma admissible_content : Admissible 100 1 3 mul1 := by
  refine ⟨le_rfl, ?_, ?_, ?_⟩
  · simp [mul1, RProg.circ, RStep.circ, ValidC, Ins.ok, Ins.outLen]
    decide
  · intro x y hx hy
    have hx' : x < 2 := by simpa using hx
    have hy' : y < 2 := by simpa using hy
    interval_cases x <;> interval_cases y <;> decide
  · intro s hs
    simp only [mul1, List.mem_singleton] at hs
    subst hs
    refine ⟨le_rfl, ?_⟩
    have e : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have h32 : 1 - (3 / 2 : ℝ)⁻¹ ≤ Real.log (3 / 2) := Real.one_sub_inv_le_log_of_pos (by norm_num)
    have h2 := Real.log_two_gt_d9
    have h3 : (1.026 : ℝ) < Real.log 3 := by norm_num at h32; linarith
    have h4 : 1 - (Real.log 3)⁻¹ ≤ Real.log (Real.log 3) :=
      Real.one_sub_inv_le_log_of_pos (by linarith)
    have h5 : (0.025 : ℝ) ≤ 1 - (Real.log 3)⁻¹ := by
      have : (Real.log 3)⁻¹ ≤ (1.026 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h3.le
      norm_num at this ⊢; linarith
    simp [sizeC, Ins.cost]
    nlinarith

/-- A wire-only circuit maps an all-true list to an all-true list of the same length. -/
lemma wire_only_true (c : List Ins) (hw : ∀ i ∈ c, ∃ ix, i = Ins.wire ix) :
    ∀ l : List Bool, ValidC c l.length → (∀ b ∈ l, b = true) →
      (∀ b ∈ runC c l, b = true) ∧ (runC c l).length = l.length := by
  induction c with
  | nil => intro l _ h; exact ⟨h, rfl⟩
  | cons i c ih =>
    intro l hv ht
    obtain ⟨ix, rfl⟩ := hw i (by simp)
    obtain ⟨⟨hlen, hp⟩, hv'⟩ := hv
    have hm : ∀ j ∈ ix, j < ix.length := fun j hj => by
      have := hp.subset hj; simpa using this
    have hstep : Ins.step (Ins.wire ix) l = ix.map (fun j => l.getD j false) ++ l.drop ix.length := rfl
    have ht' : ∀ b ∈ Ins.step (Ins.wire ix) l, b = true := by
      intro b hb
      rw [hstep, List.mem_append] at hb
      rcases hb with hb | hb
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hb
        have := hm j hj
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact ht _ (List.getElem_mem _)
      · exact ht _ (List.mem_of_mem_drop hb)
    have hl : (Ins.step (Ins.wire ix) l).length = l.length := by
      rw [hstep]; simp; omega
    have := ih (fun j hj => hw j (by simp [hj])) _ (by simpa [hl, Ins.outLen] using hv') ht'
    simp only [runC, List.foldl_cons] at this ⊢
    exact ⟨this.1, this.2.trans hl⟩

/-- The conclusion can fail without the hypotheses: no valid circuit of size 0 multiplies one-bit integers. -/
lemma theorem1_content : ¬ ∃ c : List Ins, ValidC c 2 ∧ sizeC c ≤ 0 ∧ ComputesMul 1 c := by
  rintro ⟨c, hv, hs, hm⟩
  have hz : ∀ i ∈ c, ∃ ix, i = Ins.wire ix := by
    intro i hi
    have h0 : (c.map Ins.cost).sum = 0 := by simpa [sizeC] using hs
    have := (List.sum_eq_zero_iff.1 h0) _ (List.mem_map_of_mem hi)
    cases i <;> simp_all [Ins.cost]
  have := wire_only_true c hz (bits 1 1 ++ bits 1 1) (by simpa [bits] using hv) (by simp [bits])
  have h11 := hm 1 1 (by norm_num) (by norm_num)
  have hlen : (runC c (bits 1 1 ++ bits 1 1)).length = 2 := by simpa [bits] using this.2
  have hrep : runC c (bits 1 1 ++ bits 1 1) = List.replicate 2 true :=
    List.eq_replicate_iff.2 ⟨hlen, this.1⟩
  rw [hrep] at h11
  revert h11
  decide

#print axioms theorem1
#print axioms circuit_of_oblivious
#print axioms admissible_content
#print axioms theorem1_content
#print axioms unroll_content
#print axioms circuit_of_HvdH

end ShorB
