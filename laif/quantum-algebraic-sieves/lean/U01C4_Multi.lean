import Mathlib

/-!
# Claim C4, the three-term multinomial and its largest term

For `a b c ≥ 0` and `p`, some triple `(p0,p1,p2)` with `p0+p1+p2 = p` has
`mult p0 p1 p2 * a^p0 * b^p1 * c^p2 ≥ (a+b+c)^p / ((p+1)(p+2)/2)`.
-/

namespace U01C4
open Finset

/-- The multinomial coefficient `p! / (p0! p1! p2!)` written as a product of two binomials. -/
def mult (p0 p1 p2 : ℕ) : ℕ := (p0 + p1 + p2).choose (p1 + p2) * (p1 + p2).choose p2

lemma mult_pos (p0 p1 p2 : ℕ) : 0 < mult p0 p1 p2 :=
  Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

/-- Index set of the triples. -/
def idx (p : ℕ) : Finset (Σ _ : ℕ, ℕ) := (range (p + 1)).sigma (fun s => range (s + 1))

lemma card_idx (p : ℕ) : (idx p).card * 2 = (p + 1) * (p + 2) := by
  unfold idx
  rw [card_sigma]
  simp only [card_range]
  induction p with
  | zero => simp
  | succ p ih => rw [sum_range_succ, add_mul, ih]; ring

/-- The term attached to an index `⟨s, t⟩`: `p0 = p - s`, `p1 = s - t`, `p2 = t`. -/
noncomputable def term (a b c : ℝ) (p : ℕ) (i : Σ _ : ℕ, ℕ) : ℝ :=
  (mult (p - i.1) (i.1 - i.2) i.2 : ℝ) * a ^ (p - i.1) * b ^ (i.1 - i.2) * c ^ i.2

theorem sum_term (a b c : ℝ) (p : ℕ) : ∑ i ∈ idx p, term a b c p i = (a + b + c) ^ p := by
  have h1 : (b + c + a) ^ p = ∑ s ∈ range (p + 1), (b + c) ^ s * a ^ (p - s) * (p.choose s : ℝ) :=
    add_pow _ _ _
  have h2 : ∀ s : ℕ, (b + c) ^ s = ∑ t ∈ range (s + 1), c ^ t * b ^ (s - t) * (s.choose t : ℝ) := by
    intro s; rw [add_comm]; exact add_pow _ _ _
  unfold idx
  rw [sum_sigma]
  rw [show a + b + c = b + c + a by ring, h1]
  apply sum_congr rfl
  intro s hs
  have hs' : s ≤ p := by simpa [Nat.lt_succ_iff] using hs
  rw [h2 s, sum_mul, sum_mul]
  apply sum_congr rfl
  intro t ht
  have ht' : t ≤ s := by simpa [Nat.lt_succ_iff] using ht
  simp only [term, mult]
  have e1 : p - s + (s - t) + t = p := by omega
  have e2 : s - t + t = s := by omega
  rw [e1, e2]
  push_cast
  ring

theorem exists_max_term {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (p : ℕ) :
    ∃ p0 p1 p2 : ℕ, p0 + p1 + p2 = p ∧
      (a + b + c) ^ p * 2 ≤ ((p + 1) * (p + 2) : ℝ) *
        ((mult p0 p1 p2 : ℝ) * a ^ p0 * b ^ p1 * c ^ p2) := by
  have hne : (idx p).Nonempty := ⟨⟨0, 0⟩, by simp [idx]⟩
  obtain ⟨i, hi, hmax⟩ := exists_max_image (idx p) (term a b c p) hne
  have hi' : i.1 ≤ p ∧ i.2 ≤ i.1 := by
    obtain ⟨s, t⟩ := i
    simp only [idx, mem_sigma, mem_range] at hi
    simp only; omega
  refine ⟨p - i.1, i.1 - i.2, i.2, by omega, ?_⟩
  have hs := sum_term a b c p
  have hle : ∑ j ∈ idx p, term a b c p j ≤ ∑ j ∈ idx p, term a b c p i :=
    sum_le_sum hmax
  rw [sum_const, nsmul_eq_mul] at hle
  have hc2 : ((idx p).card : ℝ) * 2 = (p + 1) * (p + 2) := by exact_mod_cast card_idx p
  have hterm : 0 ≤ term a b c p i := by unfold term; positivity
  rw [hs] at hle
  calc (a + b + c) ^ p * 2 ≤ ((idx p).card : ℝ) * term a b c p i * 2 := by linarith
    _ = ((p + 1) * (p + 2) : ℝ) * term a b c p i := by rw [mul_right_comm, hc2]
    _ = _ := rfl

end U01C4
