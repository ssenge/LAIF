import Mathlib
import Row.TreeGadget

/-!
# Theorem 3: shortest-path trees with `S`-bit registers

For every deterministic self-stabilizing algorithm whose output at `v ≠ s` is a neighbour on a shortest path to `s`
(weights in `{1, ..., √n}`, `288 (S + 1) ≤ n`), there are an instance of hop diameter at most `⌊log₂ n⌋ + 5`, a stabilized
configuration and one weight decrease after which the outputs are still wrong in some round `t` with
`t + 1 > √(n / (36 λ (S + 1)))`, `λ = ⌊log₂ n⌋`.
-/

namespace Row

/-- `Y = 2 ^ h` is the largest power of two with `h ≥ 2` and `9 h (S + 1) Y ^ 2 ≤ n`. -/
theorem exists_h3 (n S : ℕ) (hS : 288 * (S + 1) ≤ n) :
    ∃ h, 2 ≤ h ∧ 9 * h * (S + 1) * (2 ^ h) ^ 2 ≤ n ∧ n < 36 * (h + 1) * (S + 1) * (2 ^ h) ^ 2 := by
  have hex : ∃ m, n < 9 * m * (S + 1) * (2 ^ m) ^ 2 := by
    refine ⟨n + 1, ?_⟩
    have h1 : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
    have h2 : 1 ≤ (S + 1) * (2 ^ (n + 1)) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  obtain ⟨m, hm, hmin⟩ : ∃ m, n < 9 * m * (S + 1) * (2 ^ m) ^ 2 ∧
      ∀ k, k < m → ¬ n < 9 * k * (S + 1) * (2 ^ k) ^ 2 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  match m, hm, hmin with
  | 0, hm, _ => norm_num at hm
  | 1, hm, _ => norm_num at hm; omega
  | 2, hm, _ => norm_num at hm; omega
  | k + 3, hm, hmin =>
    have hk := hmin (k + 2) (by omega)
    have e : 9 * (k + 3) * (S + 1) * (2 ^ (k + 3)) ^ 2 = 36 * (k + 2 + 1) * (S + 1) * (2 ^ (k + 2)) ^ 2 := by ring
    exact ⟨k + 2, by omega, by omega, by rw [e] at hm; exact hm⟩

theorem theorem3 (n S : ℕ) (hn : 256 ≤ n) (hS : 288 * (S + 1) ≤ n)
    (A : Alg n S) (hA : A.SelfStab (Adm3 n) ParentGood) :
    ∃ (N0 N1 : Net n) (C : Cfg n S), Adm3 n N0 ∧ Adm3 n N1 ∧ HopLe N1 (Nat.log 2 n + 5) ∧
      DecOne N0 N1 ∧ A.Stab ParentGood N0 C ∧
      ∃ t : ℕ, ⌊Real.sqrt ((n : ℝ) / (36 * (Nat.log 2 n : ℝ) * ((S : ℝ) + 1)))⌋₊ ≤ t ∧
        n < 36 * Nat.log 2 n * (S + 1) * (t + 1) ^ 2 ∧ ¬ ∀ v, ParentGood N1 v (A.outs N1 (A.run N1 C t) v) := by
  obtain ⟨h, h2, hc, hlt⟩ := exists_h3 n S hS
  have hlog : 8 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by norm_num; exact hn)
  have hY1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  have h18 : 18 * (2 ^ h) ^ 2 ≤ n := by
    have : 2 ≤ h * (S + 1) := by nlinarith
    nlinarith [Nat.zero_le ((2 ^ h) ^ 2)]
  have h2h : 2 ^ (2 * h) ≤ n := by
    rw [pow_mul']
    nlinarith
  have hhl : 2 * h ≤ Nat.log 2 n := Nat.le_log_of_pow_le (b := 2) (by norm_num) h2h
  have hD : 2 * h + 9 ≤ Nat.log 2 n + 5 := by
    have : 2 ^ (2 * h + 4) ≤ n := by
      have e : 2 ^ (2 * h + 4) = 16 * (2 ^ h) ^ 2 := by ring
      rw [e]; omega
    have := Nat.le_log_of_pow_le (b := 2) (by norm_num) this
    omega
  have hlt' : n < 36 * Nat.log 2 n * (S + 1) * (2 ^ h) ^ 2 := by
    calc n < 36 * (h + 1) * (S + 1) * (2 ^ h) ^ 2 := hlt
      _ ≤ 36 * Nat.log 2 n * (S + 1) * (2 ^ h) ^ 2 := by gcongr; omega
  obtain ⟨G⟩ := gadget_exists3 n S h (n / (4 * 2 ^ h)) (4 * (S + 1) * 2 ^ h) (Nat.log 2 n + 5) h2 hc rfl rfl hD
  obtain ⟨C, hC, himp⟩ := core A hA G
  have hpc := param_choice_ss_bit n S h (2 ^ h) (n / (4 * 2 ^ h)) (4 * (S + 1) * 2 ^ h) (2 ^ h - 1)
    rfl h2 hc rfl rfl
  by_cases hall : ∀ M i j, ParentGood (G.net M i) (G.x j)
      (A.outs (G.net M i) (A.run (G.net M i) (C M) (2 ^ h - 1)) (G.x j))
  · exfalso
    have := hpc.2.2.1 (by have := himp hall; rwa [mul_one] at this)
    omega
  · push_neg at hall
    obtain ⟨M, i, j, hj⟩ := hall
    have hnlt : n < 36 * Nat.log 2 n * (S + 1) * (2 ^ h - 1 + 1) ^ 2 := by
      rw [Nat.sub_add_cancel hY1]; exact hlt'
    refine ⟨G.net0 M, G.net M i, C M, G.adm0 M, G.adm M i, G.hop M i, G.decOne M i, hC M,
      2 ^ h - 1, ?_, hnlt, fun hall => hj (hall _)⟩
    have hreal : Real.sqrt ((n : ℝ) / (36 * (Nat.log 2 n : ℝ) * ((S : ℝ) + 1))) < ((2 ^ h - 1 : ℕ) : ℝ) + 1 := by
      have hl : (0 : ℝ) < Nat.log 2 n := by exact_mod_cast (by omega : 0 < Nat.log 2 n)
      rw [Real.sqrt_lt' (by positivity), div_lt_iff₀ (by positivity)]
      have : (n : ℝ) < 36 * (Nat.log 2 n : ℝ) * ((S : ℝ) + 1) * (((2 ^ h - 1 : ℕ) : ℝ) + 1) ^ 2 := by
        exact_mod_cast hnlt
      linarith
    have : ⌊Real.sqrt ((n : ℝ) / (36 * (Nat.log 2 n : ℝ) * ((S : ℝ) + 1)))⌋₊ < 2 ^ h - 1 + 1 := by
      rw [Nat.floor_lt (Real.sqrt_nonneg _)]; exact_mod_cast hreal
    omega

/-- Quantitative form: an algorithm that stabilizes within `τ` rounds on all instances of the family has
`n < 36 λ (S + 1) τ ^ 2`. -/
theorem corollary3 (n S τ : ℕ) (hn : 256 ≤ n) (hS : 288 * (S + 1) ≤ n)
    (A : Alg n S) (hA : A.SelfStab (Adm3 n) ParentGood)
    (hτ : ∀ (N0 N1 : Net n) (C : Cfg n S), Adm3 n N0 → Adm3 n N1 → HopLe N1 (Nat.log 2 n + 5) →
      DecOne N0 N1 → A.Stab ParentGood N0 C → ∀ t, τ ≤ t → ∀ v, ParentGood N1 v (A.outs N1 (A.run N1 C t) v)) :
    n < 36 * Nat.log 2 n * (S + 1) * τ ^ 2 := by
  obtain ⟨N0, N1, C, h0, h1, hh, hd, hC, t, -, hnt, hbad⟩ := theorem3 n S hn hS A hA
  have htτ : t < τ := by
    by_contra hcon
    exact hbad (hτ N0 N1 C h0 h1 hh hd hC t (by omega))
  have : (t + 1) ^ 2 ≤ τ ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc n < 36 * Nat.log 2 n * (S + 1) * (t + 1) ^ 2 := hnt
    _ ≤ _ := Nat.mul_le_mul_left _ this

/-- Non-vacuity of the algorithm hypothesis: for `n = 1` there is a self-stabilizing algorithm. -/
theorem selfStab3_exists : ∃ A : Alg 1 0, A.SelfStab (Adm3 1) ParentGood := by
  refine ⟨⟨fun _ _ _ r _ => r, fun _ _ _ _ => 0⟩, fun N hN c => ⟨0, fun t _ v => ?_⟩⟩
  have hv : v = N.src := Subsingleton.elim _ _
  exact Or.inl hv

/-- Non-vacuity of the numeric hypotheses of `theorem3`. -/
theorem theorem3_params_nonvacuous : ∃ n S : ℕ, 256 ≤ n ∧ 288 * (S + 1) ≤ n :=
  ⟨2 ^ 40, 63, by norm_num, by norm_num⟩

/-- `ParentGood` is not trivial: at a non-source node of a two-node network it rejects every wrong output. -/
theorem parentGood_nontrivial : ∃ (N : Net 2) (v : Fin 2) (d : ℕ), ¬ ParentGood N v d := by
  refine ⟨⟨fun u v => if u = v then none else some 1, 0, fun u v => by
    by_cases h : u = v <;> simp [h, eq_comm]⟩, 1, 5, ?_⟩
  rintro (h | ⟨u, c, du, hu, hw, -, -⟩)
  · exact absurd h (by decide)
  · have : u.val < 2 := u.2
    omega

end Row
