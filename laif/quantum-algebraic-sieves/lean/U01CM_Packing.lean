import U01CM_Graph
import U01C4_Main
import U01C5_Final
import U01C7_Main

/-!
For a packing of p disjoint q-sets the type (i,j) has i singleton
intersections and j double intersections. Its label count is qp - i - 2j.
The split size is chosen before the search. For bounded p, testing tuples
from the family uses at most (f+1)^(cutoff-1) successive checks.
-/

namespace U01CM
noncomputable section
open Finset U01C7

/-- Type counts are bounded by the size of the whole slice. -/
theorem type_le (q p i j : ℕ) (hq : 0 < q) :
    Fco q p i j ≤ (q * p).choose (i + 2 * j) := by
  classical
  let row : ℕ → Finset (ℕ × ℕ) := fun a => (range q).image (fun b => (a, b))
  let A := (range p).image row
  let X := range p ×ˢ range q
  have hr (a b : ℕ) : (a, b) ∈ row a ↔ b < q := by simp [row]
  have hinj : Function.Injective row := by
    intro a b hab
    have h := (hr a 0).2 hq
    rw [hab] at h
    obtain ⟨u, _, hu⟩ := mem_image.mp h
    exact (congrArg Prod.fst hu).symm
  have hcard : A.card = p := by
    unfold A
    rw [card_image_of_injective _ hinj, card_range]
  have hX : X.card = p * q := by simp [X]
  have hs : ∀ S ∈ A, S.card = q := by
    intro S h
    obtain ⟨a, _, rfl⟩ := mem_image.mp h
    unfold row
    rw [card_image_of_injective _ (fun b c hbc => by simpa using hbc), card_range]
  have hd : ∀ S ∈ A, ∀ T ∈ A, S ≠ T → Disjoint S T := by
    intro S hS T hT hn
    obtain ⟨a, _, rfl⟩ := mem_image.mp hS
    obtain ⟨b, _, rfl⟩ := mem_image.mp hT
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨u, _, rfl⟩ := mem_image.mp hx
    obtain ⟨v, _, h⟩ := mem_image.mp hy
    exact hn (congrArg row (congrArg Prod.fst h).symm)
  have hsub : ∀ S ∈ A, S ⊆ X := by
    intro S hS
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hS
    intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨ha, hu⟩
  have hc := count_type q A hs hd X hsub (i + 2 * j) i j
  rw [if_pos le_rfl, hcard, hX, Nat.sub_self, Nat.sub_self, Nat.choose_zero_right, mul_one] at hc
  rw [← hc, mul_comm q p, ← hX, ← card_powersetCard]
  exact card_filter_le _ _

/-- The gate and wire bound for a family of f sets. The second alternative
is the enumeration of tuples, including the empty tuple. An impossible
size is decided immediately within the same allowance. -/
def PackingBound (c : Parts) (B q n f p cutoff : ℕ) (base coeff : ℝ)
    (valid : Profile → Prop) : Prop :=
  let X := (((f + 1 : ℕ) : ℝ) ^ (cutoff - 1) + coeff) * base ^ p
  if cutoff ≤ p ∧ q * p ≤ n then
    ∃ s : Profile, valid s ∧ 0 < s.P ∧ s.P ≤ 1 ∧ Fits (search c s.L 1 s.P 3) B 3 s.P X
  else
    Fits (search c 0 ((f + 1) ^ (cutoff - 1)) 1 3) B 3 1 X

variable {c : Parts} {B : ℕ}

theorem packing_bound (hB : BBHT c B) (hA : Reversible c B) (hC : Counting c B)
    (q n f p cutoff : ℕ) (base coeff : ℝ) (valid : Profile → Prop)
    (hb : 1 ≤ base) (hc : 0 ≤ coeff)
    (h : cutoff ≤ p → q * p ≤ n → ∃ s, valid s ∧ Estimate s (coeff * base ^ p)) :
    PackingBound c B q n f p cutoff base coeff valid := by
  have hb' : 0 ≤ base := by linarith
  simp only [PackingBound]
  split
  next hh =>
    obtain ⟨s, hs, hp, hu, hx⟩ := h hh.1 hh.2
    refine ⟨s, hs, hp, hu, compose hB hA hC s.L 1 3 s.P _ le_rfl hp hu ?_⟩
    rw [Nat.cast_one, one_mul]
    exact hx.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
      (pow_nonneg hb' _))
  next =>
    refine compose hB hA hC 0 ((f + 1) ^ (cutoff - 1)) 3 1 _
      (Nat.succ_le_of_lt (by positivity)) one_pos le_rfl ?_
    rw [pow_zero, Real.sqrt_one, div_one, mul_one, Nat.cast_pow]
    exact (le_add_of_nonneg_right hc).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hb))

/-- Triangular multinomial maximum with an admissible split. -/
def triples (n p : ℕ) (s : Profile) : Prop :=
  ∃ a i j m : ℕ, a + i + j = p ∧ i + 2 * j ≤ m ∧ m - (i + 2 * j) ≤ n - 3 * p ∧
    s = ⟨U01C4.Lexp a i j, U01C4.Pprob n m a i j⟩

def tripleFactor (p : ℕ) : ℝ :=
  Real.sqrt ((3 * (p : ℝ) + 1) * (((p + 1) * (p + 2) : ℝ) / 2))

theorem C4 (a d n f p : ℕ)
    (hB : BBHT c (poly a d (n + f))) (hA : Reversible c (poly a d (n + f))) (hC : Counting c (poly a d (n + f))) :
    PackingBound c (poly a d (n + f)) 3 n f p 1 2.804 (tripleFactor p) (triples n p) := by
  refine packing_bound hB hA hC 3 n f p 1 2.804 (tripleFactor p) (triples n p)
    (by norm_num) (Real.sqrt_nonneg _) ?_
  intro hp hn
  obtain ⟨a, i, j, m, hs, hi, hj, hpos, hx, hb⟩ := U01C4.claim_C4.1 p n hp hn
  refine ⟨⟨U01C4.Lexp a i j, U01C4.Pprob n m a i j⟩,
    ⟨a, i, j, m, hs, hi, hj, rfl⟩, hpos, ?_,
    hx.trans (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _))⟩
  have hm : (0 : ℝ) < n.choose m := by exact_mod_cast Nat.choose_pos (by omega : m ≤ n)
  have h1 := type_le 3 p i j (by decide)
  have h2 := (U01C4.choose_mul_le n (3 * p) (i + 2 * j) m hn).resolve_right (by omega)
  have h3 := (Nat.mul_le_mul_right ((n - 3 * p).choose (m - (i + 2 * j))) h1).trans h2
  unfold Fco at h3
  rw [show (3 : ℕ).choose 2 = 3 by decide] at h3
  change U01C4.Pprob n m a i j ≤ 1
  unfold U01C4.Pprob U01C4.mult
  rw [div_le_one hm, hs]
  exact_mod_cast h3

/-- The dyadic partition bound with the rounded four-set parameters. -/
def four (p : ℕ) : Profile :=
  let i := ⌊(0.1658 : ℝ) * p⌋₊
  let j := ⌊(0.8216 : ℝ) * p⌋₊
  ⟨4 * (p - i - j) + 3 * i + 2 * j, U01C5.Plb p i j⟩

theorem four_prob (p i j : ℕ) (hij : i + j ≤ p) : U01C5.Plb p i j ≤ 1 := by
  have h1 := type_le 4 p i j (by decide)
  unfold Fco at h1
  rw [show (4 : ℕ).choose 2 = 6 by decide] at h1
  have h2 : (0 : ℝ) < (4 * p).choose (i + 2 * j) := by
    exact_mod_cast Nat.choose_pos (by omega : i + 2 * j ≤ 4 * p)
  unfold U01C5.Plb
  rw [div_le_one (by positivity)]
  calc
    _ ≤ ((4 * p).choose (i + 2 * j) : ℝ) := by exact_mod_cast h1
    _ ≤ _ := le_mul_of_one_le_left h2.le (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) p])

theorem C5 (a d n f p : ℕ)
    (hB : BBHT c (poly a d (n + f))) (hA : Reversible c (poly a d (n + f))) (hC : Counting c (poly a d (n + f))) :
    PackingBound c (poly a d (n + f)) 4 n f p 1300 5.976 (Real.sqrt (9 * (p : ℝ) ^ 3)) (· = four p) := by
  refine packing_bound hB hA hC 4 n f p 1300 5.976 (Real.sqrt (9 * (p : ℝ) ^ 3))
    (· = four p) (by norm_num) (Real.sqrt_nonneg _) ?_
  intro hp _
  obtain ⟨h1, h2, h3, h4⟩ := U01C5.floor_facts p hp
  let i := ⌊(0.1658 : ℝ) * p⌋₊
  let j := ⌊(0.8216 : ℝ) * p⌋₊
  have hsum := U01C5.sum_eq_p p (p - i - j) i j hp rfl rfl rfl
  have hij : i + j ≤ p := by omega
  exact ⟨four p, rfl, U01C5.Plb_pos p i j hij (by omega) (by omega),
    four_prob p i j hij, U01C5.cost_bound p i j hp h1 h2 h3 h4⟩

/-- A six-set split with the rounded numbers of single and double hits. -/
def six (n p : ℕ) (s : Profile) : Prop :=
  ∃ m : ℕ, Ss p ≤ m ∧ m ≤ n ∧ s = ⟨6 * p - Ss p, Pexact p n m⟩

theorem C7 (a d n f p : ℕ)
    (hB : BBHT c (poly a d (n + f))) (hA : Reversible c (poly a d (n + f))) (hC : Counting c (poly a d (n + f))) :
    PackingBound c (poly a d (n + f)) 6 n f p 100 25.08 (7000 * ((n : ℝ) + 1) ^ 2) (six n p) := by
  refine packing_bound hB hA hC 6 n f p 100 25.08 (7000 * ((n : ℝ) + 1) ^ 2)
    (six n p) (by norm_num) (by positivity) ?_
  intro hp hn
  obtain ⟨m, hs, hm, hP⟩ := exists_good_n1 p n hp hn
  have hS : Ss p ≤ 6 * p := by unfold Ss P1 P2; omega
  have hbin : (0 : ℝ) < (6 * p).choose (Ss p) := by exact_mod_cast Nat.choose_pos hS
  have hf := Pref_pos p hp
  have hpos : 0 < Pexact p n m := lt_of_lt_of_le (by positivity) hP
  refine ⟨⟨6 * p - Ss p, Pexact p n m⟩, ⟨m, hs, hm, rfl⟩, hpos,
    Pexact_le_one p n m hn hs, ?_⟩
  have hx := le_of_sq_le_sq (cost_sq p hp _ hpos hP) (by positivity)
  rw [show (2508 / 100 : ℝ) = 25.08 by norm_num] at hx
  calc
    (2 : ℝ) ^ (6 * p - Ss p) / Real.sqrt (Pexact p n m) ≤
        (2 : ℝ) ^ (6 * p - Ss p) * Real.sqrt (2 / Pexact p n m) := by
      rw [Real.sqrt_div (by norm_num), ← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (by rw [Real.one_le_sqrt]; norm_num))
        (Real.sqrt_nonneg _)
    _ ≤ _ := hx.trans (mul_le_mul_of_nonneg_right (poly_factor p n hn) (by positivity))

end
end U01CM
