import U10R6_Translate

/-!
# From Corollary 2 to the uniform gate-level form

The reversible circuit of Corollary 2 for the controlled multiplication has its control at address `0`,
the register `y` at addresses `1, …, n`, and the remaining addresses below the width `m'` are ancillas.
Relabelling the control to `p`, the register to `m, …, m+n-1` and the ancillas behind it gives a gate list
meeting the specification of the gate-level model, with the same length.
-/

namespace U10R6

open U10C2 U10C3a

/-- Position map: address `0` goes to the control qubit `p`, address `i ≥ 1` to `m + i - 1`. -/
def pos (m p : ℕ) (i : ℕ) : ℕ := if i = 0 then p else m + i - 1

lemma pos_injective {m p : ℕ} (hp : p < m) : Function.Injective (pos m p) := by
  intro a b h
  unfold pos at h
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb] at h <;> omega

/-- The translated circuit meets the specification of the controlled modular multiplication. -/
lemma multSpec_translate {n N a m p m' : ℕ} (hp : p < m) (hm' : 2 * n + 1 ≤ m') (hN : N < 2 ^ n)
    (C : List RG) (hC : ∀ g ∈ C, g.Wf m')
    (hrun : ∀ (c : Bool) (y : ℕ), y < N →
      runR C (regsB n c y 0) = regsB n c (bif c then a * y % N else y) 0) :
    MultSpec N a n m p (m' - (n + 1)) (translate (pos m p) C) := by
  intro w hz hwN
  have hσ := pos_injective hp
  obtain ⟨F1, F2⟩ := fwd_translate hσ C hC w
  set c := w p with hc
  set y := num w m n with hy
  have hs : ∀ i, i < m' → (w ∘ pos m p) i = regsB n c y 0 i := by
    intro i hi
    simp only [Function.comp, regsB, pos]
    by_cases h0 : i = 0
    · simp [h0, hc]
    by_cases h1 : i ≤ n
    · simp only [h0, if_false, h1, if_true]
      rw [hy, testBit_num w m n (i - 1) (by omega)]
      congr 1; omega
    · simp only [h0, if_false, h1]
      have := hz (m + i - 1) (by omega) (by omega)
      simp only [this]
      split_ifs <;> simp
  have hA : ∀ g ∈ C, g.In (fun i => i < m') := by
    intro g hg
    have := hC g hg
    cases g <;> simp_all [RG.In, RG.Wf]
  have hag := runR_agree hA (s1 := w ∘ pos m p) (s2 := regsB n c y 0) hs
  rw [hrun c y hwN] at hag
  have hval : (a ^ (if w p then 1 else 0) * num w m n) % N = (bif c then a * y % N else y) := by
    have hyN : y % N = y := Nat.mod_eq_of_lt hwN
    cases hcc : c <;> simp [hc] at hcc <;> simp [hcc] <;> first | rfl | exact hyN
  rw [hval]
  set T := (bif c then a * y % N else y) with hT
  funext k
  by_cases hk : ∃ i, pos m p i = k
  · obtain ⟨i, rfl⟩ := hk
    rw [F1 i]
    by_cases hi : i < m'
    · rw [hag i hi]
      by_cases h0 : i = 0
      · subst h0
        have : ¬ (m ≤ pos m p 0 ∧ pos m p 0 < m + n) := by simp [pos]; omega
        rw [setNum_of_not_mem _ this]
        simp [regsB, pos, hc]
      · by_cases h1 : i ≤ n
        · have hk : m ≤ pos m p i ∧ pos m p i < m + n := by simp only [pos, h0]; simp; omega
          rw [setNum_of_mem _ hk]
          have : pos m p i - m = i - 1 := by simp only [pos, h0]; simp; omega
          rw [this]
          simp [regsB, h0, h1]
        · have hk : ¬ (m ≤ pos m p i ∧ pos m p i < m + n) := by simp only [pos, h0]; simp; omega
          rw [setNum_of_not_mem _ hk]
          have hz' := hz (pos m p i) (by simp only [pos, h0]; simp; omega) (by simp only [pos, h0]; simp; omega)
          rw [hz']
          have : ¬ (i ≤ n) := h1
          simp only [regsB, h0, if_false, this]
          split_ifs <;> simp
    · have : runR C (w ∘ pos m p) i = (w ∘ pos m p) i :=
        runR_of_not hA (by simpa using hi) _
      rw [this]
      have h0 : i ≠ 0 := by omega
      have hk : ¬ (m ≤ pos m p i ∧ pos m p i < m + n) := by simp only [pos, h0]; simp; omega
      rw [setNum_of_not_mem _ hk]; rfl
  · push_neg at hk
    rw [F2 k hk]
    have : ¬ (m ≤ k ∧ k < m + n) := by
      rintro ⟨h1, h2⟩
      exact hk (k - m + 1) (by simp [pos]; omega)
    rw [setNum_of_not_mem _ this]

/-- Corollary 2 implies its uniform gate-level form: with `K' = 144 K + 487` and `N₀ = n0`, the
relabelled circuit has at most `K' n (log n)^(1/2+ε)` gates. -/
theorem cor2uniform_of_t1 (hT : U10C2.T1Stmt) : U10C3a.Cor2Uniform := by
  intro ε hε
  have hε' : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
  obtain ⟨K, hK1, n0, hn6, hall⟩ := corollary2 hT (min ε (1 / 2)) hε' (min_le_right _ _)
  refine ⟨144 * K + 487, n0, by positivity, ?_⟩
  intro n N b m p hn h1 h2 hcop hp
  have hn0 : n0 ≤ n := by exact_mod_cast hn
  obtain ⟨_, hB⟩ := hall n hn0
  obtain ⟨C, m', hw, hm0, _, hlen, hrun⟩ := hB N b h1 h2 hcop
  refine ⟨m' - (n + 1), translate (pos m p) C, translate_classical _ _, ?_,
    multSpec_translate hp hm0 h2 C hw hrun⟩
  rw [length_translate]
  have hlog : 1 ≤ Real.log n := one_le_log_nat (by omega)
  have hexp : Real.log n ^ (1 / 2 + min ε (1 / 2)) ≤ Real.log n ^ ((1 : ℝ) / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hlog (by linarith [min_le_left ε (1 / 2 : ℝ)])
  have hnr : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hK0 : (0 : ℝ) ≤ 144 * K + 487 := by positivity
  calc (C.length : ℝ) ≤ (144 * K + 487) * Lb n (min ε (1 / 2)) := hlen
    _ = (144 * K + 487) * (n * Real.log n ^ (1 / 2 + min ε (1 / 2))) := rfl
    _ ≤ (144 * K + 487) * (n * Real.log n ^ ((1 : ℝ) / 2 + ε)) := by gcongr
    _ = _ := by ring

end U10R6
