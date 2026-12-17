import U01Y_Generic
import U01CM_Main

/-!
Lean: cost model with named primitive costs.
The primitives are summand computation, addition, testing, decoding,
reflection, input wires, work wires and counters.
-/

namespace U01Y
noncomputable section
open Finset U01CM
open scoped Classical

structure Test where
  b : ℕ
  marks : Finset (Bits b)

def sample (T : Test) := hit T.marks 0
def rounds (P : ℝ) := ⌈2 / Real.sqrt P⌉₊
def average (T : Test) (m : ℕ) :=
  (∑ j ∈ range m, hit T.marks j) / m

/-- [3, Lemma 2]. A uniform count below m gives probability at least
1/4 when m² sin²(2θ) ≥ 1 and sin² θ is the initial marked mass. -/
def BBHT (T : Test) (P : ℝ) : Prop :=
  0 < sample T → sample T < 1 →
    1 ≤ (rounds P : ℝ) ^ 2 * (4 * sample T * (1 - sample T)) →
    1 / 4 ≤ average T (rounds P)

theorem sparse_average {T : Test} {P : ℝ} (hb : BBHT T P) (hp : 0 < P)
    (hl : P / 4 ≤ sample T) (hu : sample T ≤ 3 / 4) :
    1 / 4 ≤ average T (rounds P) := by
  have hs : 0 < sample T := by linarith
  apply hb hs (by linarith)
  have hc : (2 : ℝ) / Real.sqrt P ≤ rounds P := Nat.le_ceil _
  have hsq := pow_le_pow_left₀ (by positivity) hc 2
  rw [div_pow, Real.sq_sqrt hp.le, div_le_iff₀ hp] at hsq
  have hd : P / 4 ≤ 4 * sample T * (1 - sample T) := by
    nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hu)]
  linarith [mul_le_mul_of_nonneg_left hd (sq_nonneg (rounds P : ℝ))]

/-- One direct measurement and three independent random iteration counts. -/
def miss (T : Test) (P : ℝ) :=
  (1 - sample T) * (1 - average T (rounds P)) ^ 3

def accept (T : Test) (P : ℝ) (K : ℕ) := 1 - miss T P ^ K

def Correct (T : Test) (P : ℝ) (K : ℕ) (sol : Prop) : Prop :=
  accept T P K ∈ Set.Icc (0 : ℝ) 1 ∧
  (¬ sol → accept T P K = 0) ∧ (sol → 1 - (1 / 2 : ℝ) ^ K ≤ accept T P K)

theorem average_range (T : Test) {m : ℕ} (hm : 0 < m) :
    average T m ∈ Set.Icc (0 : ℝ) 1 := by
  unfold average
  refine ⟨div_nonneg (sum_nonneg fun j _ => (hit_range T.marks j).1) (by positivity),
    (div_le_one (by positivity)).2 ?_⟩
  calc
    _ ≤ ∑ _j ∈ range m, (1 : ℝ) := sum_le_sum fun j _ => (hit_range T.marks j).2
    _ = _ := by simp

theorem limits (T : Test) {P : ℝ} (hp : 0 < P) :
    0 ≤ miss T P ∧ miss T P ≤ 1 ∧ miss T P ≤ 1 - sample T ∧
    miss T P ≤ (1 - average T (rounds P)) ^ 3 := by
  obtain ⟨hs, hs'⟩ : 0 ≤ sample T ∧ sample T ≤ 1 := hit_range T.marks 0
  obtain ⟨ha, ha'⟩ := average_range T (m := rounds P) (by unfold rounds; positivity)
  have hc := pow_nonneg (sub_nonneg.mpr ha') 3
  have hd := pow_le_one₀ (sub_nonneg.mpr ha') (show 1 - average T (rounds P) ≤ 1 by linarith) (n := 3)
  unfold miss
  exact ⟨mul_nonneg (by linarith) hc, mul_le_one₀ (by linarith) hc hd,
    mul_le_of_le_one_right (by linarith) hd, mul_le_of_le_one_left hc (by linarith)⟩

theorem empty_test (T : Test) (h : T.marks = ∅) :
    (∀ P, BBHT T P) ∧ ∀ P K, accept T P K = 0 := by
  have hs : sample T = 0 := by simp [sample, hit, h]
  refine ⟨fun P hp _ _ => by linarith, ?_⟩
  intro P K
  simp [accept, miss, hs, average, hit, h]

theorem decide_test (T : Test) (P : ℝ) (K : ℕ) (sol : Prop)
    (hp : 0 < P) (hu : P ≤ 1) (hB : BBHT T P)
    (hn : ¬ sol → T.marks = ∅) (hy : sol → P / 4 ≤ sample T) :
    Correct T P K sol := by
  obtain ⟨h0, h1, hd, hs⟩ := limits T hp
  refine ⟨⟨sub_nonneg.mpr (pow_le_one₀ h0 h1 (n := K)), sub_le_self _ (pow_nonneg h0 _)⟩,
    fun h => (empty_test T (hn h)).2 _ _, fun h => ?_⟩
  have hm : miss T P ≤ 1 / 2 := by
    rcases le_total (sample T) (3 / 4) with hsmall | hbig
    · have hq := sparse_average hB hp (hy h) hsmall
      exact hs.trans ((pow_le_pow_left₀
        (sub_nonneg.mpr (average_range T (m := rounds P) (by unfold rounds; positivity)).2)
        (show 1 - average T (rounds P) ≤ 3 / 4 by linarith) 3).trans (by norm_num))
    · linarith
  exact sub_le_sub_left (pow_le_pow_left₀ h0 hm K) _

/-- A direct sample, followed by three rounds of at most m queries
including the final verification in each round. -/
def queries (P : ℝ) (K : ℕ) := K * (1 + 3 * rounds P)

/-- The sparse search allowance at density x is 10/√x. -/
def allowance (c : Parts) : Parts := { c with mean := fun x => 10 / Real.sqrt x }

def Costs (c : Parts) (B : ℕ) : Prop :=
  c.reflect ≤ B ∧ c.input ≤ B ∧ Reversible c B ∧ Counting c B

theorem costs_spec {c : Parts} {B : ℕ} (h : Costs c B) :
    U01CM.BBHT (allowance c) B ∧ Reversible (allowance c) B ∧ Counting (allowance c) B :=
  ⟨⟨fun x _ _ => ⟨by change 0 ≤ 10 / Real.sqrt x; positivity, le_rfl⟩,
    h.1, h.2.1⟩, h.2.2⟩

theorem query_bound (c : Parts) (P : ℝ) (K : ℕ) (hp : 0 < P) (hu : P ≤ 1) :
    queries P K ≤ calls (allowance c) P K := by
  unfold queries calls
  apply Nat.mul_le_mul_left
  rw [Nat.add_comm 1]
  apply Nat.add_le_add_right
  have hs := Real.sqrt_pos.mpr hp
  have hs' : Real.sqrt P ≤ 1 := by simpa using Real.sqrt_le_sqrt hu
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have he : 2 * (allowance c).mean (P / 4) = 40 / Real.sqrt P := by
    change 2 * (10 / Real.sqrt (P / 4)) = _
    rw [Real.sqrt_div hp.le, h4]
    field_simp <;> ring
  rw [he]
  have hceil : (rounds P : ℝ) < 2 / Real.sqrt P + 1 := Nat.ceil_lt_add_one (by positivity)
  have hle : (3 : ℝ) * rounds P ≤ 40 / Real.sqrt P := by
    have := (lt_div_iff₀ hs).mp (show (rounds P : ℝ) - 1 < 2 / Real.sqrt P by linarith)
    rw [le_div_iff₀ hs]
    linarith
  exact_mod_cast hle.trans (Nat.le_ceil _)

variable {X : Type*}

def encode (D : Finset X) : D ↪ Bits (Nat.clog 2 D.card) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [Bits, Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.le_pow_clog (by norm_num) _))

def pack (D M : Finset X) : Test :=
  ⟨Nat.clog 2 D.card, (M.subtype (· ∈ D)).map (encode D)⟩

theorem pack_empty (D : Finset X) : (pack D ∅).marks = ∅ := by
  apply Finset.card_eq_zero.mp
  simp only [pack, card_map, card_subtype, filter_empty, card_empty]

theorem pack_density (D M : Finset X) (hD : 0 < D.card) (hM : M ⊆ D)
    {P : ℝ} (hp : 0 ≤ P) (h : P * D.card ≤ 2 * (M.card : ℝ)) :
    P / 4 ≤ sample (pack D M) := by
  have hc : (pack D M).marks.card = M.card := by
    rw [pack]
    simp only [card_map, card_subtype]
    exact congrArg Finset.card (filter_eq_self.mpr (fun x hx => hM hx))
  have he : (2 : ℝ) ^ Nat.clog 2 D.card ≤ 2 * D.card := by
    exact_mod_cast (show 2 ^ Nat.clog 2 D.card ≤ 2 * D.card by
      have := tree_angles _ hD
      omega)
  rw [sample, hit_zero, hc, le_div_iff₀ (by positivity)]
  change P / 4 * (2 : ℝ) ^ Nat.clog 2 D.card ≤ _
  linarith [mul_le_mul_of_nonneg_left he hp]

def direct (sol : Prop) : Test :=
  ⟨0, if sol then univ else ∅⟩

theorem direct_empty {sol : Prop} (h : ¬ sol) : (direct sol).marks = ∅ := by
  change (if sol then (univ : Finset (Bits 0)) else ∅) = ∅
  exact ite_eq_right h

theorem direct_correct (sol : Prop) (K : ℕ) : Correct (direct sol) 1 K sol := by
  have hy : sol → sample (direct sol) = 1 := by
    intro h
    simp [sample, hit_zero, direct, h, Bits]
  apply decide_test (direct sol) 1 K sol one_pos le_rfl
  · intro hl hu _
    by_cases h : sol
    · linarith [hy h]
    · simp [sample, hit_zero, direct, h] at hl
  · exact direct_empty
  · intro h; rw [hy h]; norm_num

end
end U01Y
