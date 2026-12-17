import UnitriHSPMain

/-!
For a unique marked direction of conditional probability b among N directions,
the mean number of applications is at most C √(N / b). A cutoff at
⌈20 C √N⌉ gives error at most 1/10 when b ≥ 2/3.
-/

namespace U03CM
open UnitriHSP UnitriHSP.QueryModel
open scoped Classical
noncomputable section

variable {p : ℕ} [Fact p.Prime]

/-- The two coordinates record the marked direction and the number of applications
of the test or its inverse. The value none represents a search with no hit. -/
abbrev Search (p : ℕ) :=
  ((ZMod p)ˣ → Prog Bool) → Prog (Option (ZMod p)ˣ × ℕ)

/-- [4, Theorem 3], unknown success probability. With one possible hit r,
uniform sampling gives mass Pr[test r] / (p − 1). With zero mass there is no hit. -/
def SearchCost (s : Search p) (C : ℝ) : Prop :=
  ∀ (test : (ZMod p)ˣ → Prog Bool) (t : Option (ZMod p)ˣ), Reliable test t →
    1 ≤ (s test).prob (fun z => z.1 = t) ∧
    ∀ r, t = some r →
      (s test).avg (fun z => (z.2 : ℝ)) ≤
        C * Real.sqrt (((p - 1 : ℕ) : ℝ) / (test r).prob (· = true))

def cutoff (C : ℝ) (N : ℕ) : ℕ := ⌈20 * C * Real.sqrt N⌉₊

def calls (C : ℝ) (N M : ℕ) : ℝ :=
  (⌈20 * C * Real.sqrt ((N : ℝ) / M)⌉₊ : ℕ)

theorem calls_one (C : ℝ) (N : ℕ) : calls C N 1 = cutoff C N := by
  simp [calls, cutoff]

theorem calls_bound {C : ℝ} (hC : 0 ≤ C) (N M : ℕ) (hm : 1 ≤ M) (hn : M ≤ N) :
    calls C N M ≤ (20 * C + 1) * Real.sqrt ((N : ℝ) / M) := by
  have hm' : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have h : 1 ≤ Real.sqrt ((N : ℝ) / M) := by
    rw [Real.one_le_sqrt, le_div_iff₀ hm', one_mul]
    exact_mod_cast hn
  unfold calls
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  linarith

def stopAt {α : Type} (n : ℕ) (z : Option α × ℕ) : Option α :=
  if z.2 ≤ n then z.1 else none

/-- On a correct outcome the cutoff loses at most the runtime divided by n
in the indicator of success. -/
theorem timely {α : Type} (a : Prog (Option α × ℕ)) (t : Option α) (n : ℕ)
    (hn : 0 < (n : ℝ)) (h : 1 ≤ a.prob (fun z => z.1 = t))
    (ht : 10 * a.avg (fun z => (z.2 : ℝ)) ≤ n) :
    9 / 10 ≤ a.prob (fun z => stopAt n z = t) := by
  have loss : (n : ℝ) * a.prob (fun z => z.1 = t) ≤
      (n : ℝ) * a.prob (fun z => stopAt n z = t) + a.avg (fun z => (z.2 : ℝ)) := by
    unfold Prog.prob
    rw [← a.scale, ← a.scale, ← a.add]
    apply a.mono
    intro z
    by_cases hz : z.2 ≤ n
    · simp [stopAt, hz]
    · have hzn : (n : ℝ) ≤ z.2 := by exact_mod_cast (show n ≤ z.2 by omega)
      simp only [stopAt, ite_eq_right hz]
      split_ifs <;> linarith
  apply le_of_mul_le_mul_left _ hn
  linarith only [mul_le_mul_of_nonneg_left h hn.le, loss, ht]

/-- The scalar cost in the expectation model is the cutoff times the largest
test cost. Queries and further gates have their own counters. -/
def capped (s : Search p) (C : ℝ) : Amplifier p := fun test =>
  { (s test).post (stopAt (cutoff C (p - 1))) 0 with
    cost := (cutoff C (p - 1) : ℝ) *
      Finset.univ.sup' Finset.univ_nonempty (fun r => (test r).cost)
    nonneg := mul_nonneg (Nat.cast_nonneg _)
      ((test 1).nonneg.trans (Finset.le_sup' (fun r => (test r).cost) (Finset.mem_univ 1))) }

theorem capped_valid (hp : 5 ≤ p) {s : Search p} {C : ℝ} (hC : 0 < C)
    (hs : SearchCost s C) : BBHT_unknown (capped s C) (20 * C + 1) (calls C) := by
  refine ⟨calls_bound hC.le, ?_, ?_⟩
  · intro test D _ hd
    rw [candidate_count, calls_one]
    exact mul_le_mul_of_nonneg_left
      (Finset.sup'_le Finset.univ_nonempty (fun r => (test r).cost) (fun r _ => hd r))
      (Nat.cast_nonneg (cutoff C (p - 1)))
  intro test t ht
  obtain ⟨hok, hmean⟩ := hs test t ht
  change 9 / 10 ≤ (s test).prob (fun z => stopAt (cutoff C (p - 1)) z = t)
  cases t with
  | none =>
    refine (show (9 : ℝ) / 10 ≤ 1 by norm_num).trans (hok.trans ?_)
    exact Prog.prob_post (s test) (stopAt (cutoff C (p - 1))) 0
      (fun z => z.1 = none) (· = none) (by
        intro z hz
        simp [stopAt, hz])
  | some r =>
    have hn : 0 < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p - 1 by omega)
    have hceil : 20 * C * Real.sqrt ((p - 1 : ℕ) : ℝ) ≤ (cutoff C (p - 1) : ℝ) :=
      Nat.le_ceil _
    have hb := (ht r).1 rfl
    have hroot : Real.sqrt (((p - 1 : ℕ) : ℝ) / (test r).prob (· = true)) ≤
        2 * Real.sqrt ((p - 1 : ℕ) : ℝ) := by
      rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt hn.le]
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by linarith : 0 < (test r).prob (· = true))]
      nlinarith [mul_le_mul_of_nonneg_left hb hn.le]
    refine timely _ _ _ (lt_of_lt_of_le (by positivity) hceil) hok ?_
    have he := (hmean r rfl).trans (mul_le_mul_of_nonneg_left hroot hC.le)
    linarith only [he, hceil]

end
end U03CM
