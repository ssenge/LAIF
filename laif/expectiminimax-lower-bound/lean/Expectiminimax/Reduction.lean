import Expectiminimax.Hard

/-!
# From an estimate to the partial Boolean function

An algorithm whose estimate of the root value has root mean square error at most `ε` on every input with
leaf values in `[0, 1]` gives, by comparison with the midpoint of the two root values, an algorithm that
computes the composed partial Boolean function with error probability at most `1/4`, once the gap is at
least `4ε`.
-/

namespace Expectiminimax

open Finset Matrix
open Classical

/-- Boolean leaf values as letters of the alphabet `[0, 1]`. -/
def boolLetter (b : Bool) : Set.Icc (0 : ℝ) 1 :=
  ⟨if b = true then 1 else 0, by split_ifs <;> simp⟩

theorem comap_state {ι Al Al' W A : Type} [Fintype ι] [Fintype W] [Fintype A]
    (alg : QAlg ι Al W A) (e : Al' → Al) (x : ι → Al') (k : ℕ) :
    (alg.comap e).state x k = alg.state (fun v => e (x v)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (alg.V (k + 1)) *ᵥ (oracle (fun σ => alg.U (e σ)) x *ᵥ (alg.comap e).state x k)
      = (alg.V (k + 1)) *ᵥ (oracle alg.U (fun v => e (x v)) *ᵥ alg.state (fun v => e (x v)) k)
    rw [ih]; rfl

/-- The estimate has root mean square error at most `ε` on every input with leaf values in `[0, 1]`. -/
def RMSEle {ι W A : Type} [Fintype ι] [Fintype W] [Fintype A] (alg : QAlg ι (Set.Icc (0 : ℝ) 1) W A)
    (out : St ι W A → ℝ) (T : ℕ) (value : (ι → Set.Icc (0 : ℝ) 1) → ℝ) (ε : ℝ) : Prop :=
  ∀ x : ι → Set.Icc (0 : ℝ) 1,
    ∑ s, ‖alg.state x T s‖ ^ 2 * (out s - value x) ^ 2 ≤ ε ^ 2

/-- The reduction: a good estimator gives a Boolean algorithm with error probability at most `1/4`. -/
theorem reduction (hLB : AdversaryLowerBound) (d : ℕ) (hd : 0 < d) (ks : List Kind) (ps : List (ℕ × ℕ))
    (hv : ValidKP d ks ps) {W A : Type} [Fintype W] [Fintype A]
    (alg : QAlg (Idx d ks) (Set.Icc (0 : ℝ) 1) W A) (out : St (Idx d ks) W A → ℝ) (T : ℕ) (ε : ℝ)
    (hε : 0 < ε) (hrmse : RMSEle alg out T (fun x => treeVal d ks (fun p => (x p : ℝ))) ε)
    (hgap : 4 * ε ≤ gapOf d ks ps) (r : ℝ) (hr : 0 < r) (hadv : AdvAtLeast (Fpf d ks ps) r) :
    r / 16 ≤ (T : ℝ) := by
  set lh := lohi d ks ps with hlh
  have hg : lh.2 - lh.1 = gapOf d ks ps := lohi_gap d hd ks ps
  refine hLB (Idx d ks) W A (Fpf d ks ps) (alg.comap boolLetter)
    (fun s => decide ((lh.1 + lh.2) / 2 ≤ out s)) T r hr hadv ?_
  intro x hx
  have hval := treeVal_hard d hd ks ps hv x hx
  have hst : (alg.comap boolLetter).state x T = alg.state (fun v => boolLetter (x v)) T :=
    comap_state alg boolLetter x T
  have hR := hrmse (fun v => boolLetter (x v))
  have hval' : treeVal d ks (fun p => ((fun v => boolLetter (x v)) p : ℝ))
      = if (Fpf d ks ps).f x = true then lh.2 else lh.1 := by
    rw [← hval]; rfl
  simp only at hR
  rw [hval'] at hR
  unfold QAlg.prob
  rw [hst]
  set v := if (Fpf d ks ps).f x = true then lh.2 else lh.1 with hv'
  have hbad : ∀ s ∈ univ.filter (fun s => decide ((lh.1 + lh.2) / 2 ≤ out s) ≠ (Fpf d ks ps).f x),
      4 * ε ^ 2 ≤ (out s - v) ^ 2 := by
    intro s hs
    have hs' := (Finset.mem_filter.1 hs).2
    have h2 : 2 * ε ≤ |out s - v| := by
      by_cases hF : (Fpf d ks ps).f x = true
      · have : ¬ ((lh.1 + lh.2) / 2 ≤ out s) := by
          intro hc; apply hs'; simp [hc, hF]
        have : out s < (lh.1 + lh.2) / 2 := not_le.1 this
        rw [hv', if_pos hF, abs_of_neg (by linarith)]; linarith
      · have hF' : (Fpf d ks ps).f x = false := by simpa using hF
        have : (lh.1 + lh.2) / 2 ≤ out s := by
          by_contra hc; apply hs'; simp [hc, hF']
        rw [hv', if_neg hF, abs_of_nonneg (by linarith)]; linarith
    calc 4 * ε ^ 2 = (2 * ε) ^ 2 := by ring
      _ ≤ |out s - v| ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
      _ = (out s - v) ^ 2 := sq_abs _
  have hsum : (∑ s ∈ univ.filter (fun s => decide ((lh.1 + lh.2) / 2 ≤ out s) ≠ (Fpf d ks ps).f x),
      ‖alg.state (fun v => boolLetter (x v)) T s‖ ^ 2) * (4 * ε ^ 2) ≤ ε ^ 2 := by
    calc _ = ∑ s ∈ univ.filter (fun s => decide ((lh.1 + lh.2) / 2 ≤ out s) ≠ (Fpf d ks ps).f x),
            ‖alg.state (fun v => boolLetter (x v)) T s‖ ^ 2 * (4 * ε ^ 2) := by rw [Finset.sum_mul]
      _ ≤ ∑ s ∈ univ.filter (fun s => decide ((lh.1 + lh.2) / 2 ≤ out s) ≠ (Fpf d ks ps).f x),
            ‖alg.state (fun v => boolLetter (x v)) T s‖ ^ 2 * (out s - v) ^ 2 :=
          Finset.sum_le_sum (fun s hs => mul_le_mul_of_nonneg_left (hbad s hs) (sq_nonneg _))
      _ ≤ ∑ s, ‖alg.state (fun v => boolLetter (x v)) T s‖ ^ 2 * (out s - v) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ ≤ ε ^ 2 := hR
  have h4 : 0 < 4 * ε ^ 2 := by positivity
  have := (le_div_iff₀ h4).2 hsum
  have h5 : ε ^ 2 / (4 * ε ^ 2) = 1 / 4 := by field_simp
  rw [h5] at this
  convert this using 3

end Expectiminimax
