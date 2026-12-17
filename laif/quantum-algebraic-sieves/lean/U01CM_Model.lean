import U01C11_Main

/-!
A query is one invocation of the reversible predicate or a check of a measured
candidate. The accumulator, the decoded input and one scratch pool remain live.
The copies of a summand circuit act successively on the same wires.
-/

namespace U01CM

noncomputable section

/-- Elementary gate counts, register widths and the mean cost of sparse search
as a function of the lower bound on marked density. -/
structure Parts where
  mean : ℝ → ℝ
  compute : ℕ
  add : ℕ
  test : ℕ
  decode : ℕ
  reflect : ℕ
  input : ℕ
  work : ℕ
  counters : ℕ
  qram : ℕ

/-- [3, Lemma 2 and Theorem 3], with round checks as in C11, Lemma U.
At marked density at least x and at most 3/4 the mean number of iterations
plus checks is bounded by 10 / √x. The reflection includes preparation
and measurement in a round with a single check. -/
def BBHT (c : Parts) (B : ℕ) : Prop :=
  (∀ x : ℝ, 0 < x → x ≤ 1 / 4 → 0 ≤ c.mean x ∧ c.mean x ≤ 10 / Real.sqrt x) ∧
  c.reflect ≤ B ∧ c.input ≤ B

/-- Reversible arithmetic for one summand, field addition and the final
nonzero test. Sources are [1, Lemma 11, Sections 4 and 5], [2, Lemmas 8
and 13, Section 4.7] and C11, Lemmas R and Z. The work register includes
the accumulator and answer bit. Constants are wired into the gates. -/
def Reversible (c : Parts) (B : ℕ) : Prop :=
  c.compute ≤ B ∧ c.add ≤ B ∧ c.test ≤ B ∧ c.work ≤ B ∧ c.qram = 0

/-- Counting and decoding a partition or a start vertex, including the
index registers. The counts are [1, proof of Lemma 10] and [2, Lemmas 7
and 12, equation (15)]. The gate and wire budgets are for the decoder
of C11, Section 1. -/
def Counting (c : Parts) (B : ℕ) : Prop :=
  c.decode ≤ B ∧ c.counters ≤ B

/-- A polynomial allowance for fixed coefficient a and degree d. -/
def poly (a d size : ℕ) : ℕ := (a + 1) * (size + 2) ^ d

structure Bill where
  queries : ℕ
  gates : ℕ
  qubits : ℕ
  qram : ℕ

/-- D interpolation or threshold evaluations for each label subset.
The inverse of the accumulation clears its ancillas after the test. -/
def oracle (c : Parts) (L D : ℕ) : ℕ :=
  2 * (c.decode + ∑ _i ∈ Finset.range D,
    ∑ _j ∈ Finset.range (2 ^ L), (c.compute + c.add + c.compute)) + c.test

def wires (c : Parts) : ℕ := c.input + c.work + c.counters

def run (c : Parts) (L D : ℕ) : Bill :=
  ⟨1, oracle c L D, wires c, c.qram⟩

/-- One uniform sample and a cutoff at twice the sparse mean budget.
The factor four in the density accounts for the partition decoder and
the polynomial zero test. -/
def calls (c : Parts) (P : ℝ) (K : ℕ) : ℕ :=
  K * (⌈2 * c.mean (P / 4)⌉₊ + 1)

def search (c : Parts) (L D : ℕ) (P : ℝ) (K : ℕ) : Bill :=
  ⟨calls c P K, calls c P K * (oracle c L D + c.reflect), wires c, c.qram⟩

/-- The gate allowance X excludes the primitive cost and trial multiplicity. -/
def Fits (b : Bill) (B K : ℕ) (P X : ℝ) : Prop :=
  (b.queries : ℝ) ≤ 42 * K / Real.sqrt P ∧
  (b.gates : ℝ) ≤ 420 * B * K * X ∧ b.qubits ≤ 3 * B ∧ b.qram = 0

def Single (b : Bill) (B L D : ℕ) : Prop :=
  b.queries = 1 ∧ b.gates ≤ 10 * B * D * 2 ^ L ∧ b.qubits ≤ 3 * B ∧ b.qram = 0

variable {c : Parts} {B : ℕ}

theorem oracle_bound (hA : Reversible c B) (hC : Counting c B)
    (L D : ℕ) (hD : 1 ≤ D) :
    oracle c L D + B ≤ 10 * B * D * 2 ^ L := by
  obtain ⟨h₁, h₂, h₃, _, _⟩ := hA
  have hd := hC.1
  have hL : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hBD := Nat.mul_le_mul_left B (Nat.mul_le_mul hD hL)
  simp only [oracle, Finset.sum_const, Finset.card_range, smul_eq_mul]
  calc
    _ ≤ 2 * (B + D * (2 ^ L * (B + B + B))) + B + B := by gcongr
    _ ≤ _ := by linarith

theorem single_bound (hB : BBHT c B) (hA : Reversible c B) (hC : Counting c B)
    (L D : ℕ) (hD : 1 ≤ D) : Single (run c L D) B L D := by
  have ho := oracle_bound hA hC L D hD
  have hi := hB.2.2
  have hw := hA.2.2.2.1
  have hc := hC.2
  exact ⟨rfl, Nat.le_trans (Nat.le_add_right _ _) ho,
    show wires c ≤ 3 * B from by unfold wires; omega, hA.2.2.2.2⟩

theorem calls_bound (hB : BBHT c B) (K : ℕ) (P : ℝ) (hp : 0 < P) (hu : P ≤ 1) :
    (calls c P K : ℝ) ≤ 42 * K / Real.sqrt P := by
  have hm := (hB.1 (P / 4) (by positivity) (by linarith)).2
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Real.sqrt_div hp.le, h4] at hm
  have hs : 0 < Real.sqrt P := Real.sqrt_pos.mpr hp
  have hm' : 2 * c.mean (P / 4) ≤ 40 / Real.sqrt P := by
    calc
      _ ≤ 2 * (10 / (Real.sqrt P / 2)) := by gcongr
      _ = _ := by field_simp <;> ring
  have hceil := Nat.ceil_mono hm'
  have ht := U01C11.total_cost_le K P hp hu 1 (by norm_num)
  simp only [mul_one] at ht
  unfold calls
  push_cast
  refine le_trans ?_ ht
  exact mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_le.mpr hceil) le_rfl)
    (Nat.cast_nonneg K)

theorem compose (hB : BBHT c B) (hA : Reversible c B) (hC : Counting c B)
    (L D K : ℕ) (P X : ℝ) (hD : 1 ≤ D) (hp : 0 < P) (hu : P ≤ 1)
    (hx : (D : ℝ) * ((2 : ℝ) ^ L / Real.sqrt P) ≤ X) :
    Fits (search c L D P K) B K P X := by
  have hq := calls_bound hB K P hp hu
  have hs := single_bound hB hA hC L D hD
  refine ⟨hq, ?_, hs.2.2.1, hs.2.2.2⟩
  have ho : oracle c L D + c.reflect ≤ 10 * B * D * 2 ^ L :=
    (Nat.add_le_add le_rfl hB.2.1).trans (oracle_bound hA hC L D hD)
  have hor : ((oracle c L D + c.reflect : ℕ) : ℝ) ≤ 10 * B * D * (2 : ℝ) ^ L := by
    exact_mod_cast ho
  change ((calls c P K * (oracle c L D + c.reflect) : ℕ) : ℝ) ≤ _
  rw [Nat.cast_mul]
  calc
    _ ≤ 42 * K / Real.sqrt P * (10 * B * D * (2 : ℝ) ^ L) :=
      mul_le_mul hq hor (Nat.cast_nonneg _) (by positivity)
    _ = 420 * B * K * (D * ((2 : ℝ) ^ L / Real.sqrt P)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hx (by positivity)

/-- K trials with independent failure bound 1/2, for any target error δ. -/
theorem C11 (hB : BBHT c B) (hA : Reversible c B) (hC : Counting c B)
    (L : ℕ) (P δ : ℝ) (hp : 0 < P) (hu : P ≤ 1) (hδ : 0 < δ) :
    let K := ⌈Real.logb 2 (2 / δ)⌉₊
    (1 / 2 : ℝ) ^ K ≤ δ / 2 ∧ Single (run c L 1) B L 1 ∧
    Fits (search c L 1 P K) B K P (2 ^ L / Real.sqrt P) := by
  intro K
  exact ⟨U01C11.half_pow_le δ hδ, single_bound hB hA hC L 1 le_rfl,
    compose hB hA hC L 1 K P _ le_rfl hp hu (by simp)⟩

end
end U01CM
