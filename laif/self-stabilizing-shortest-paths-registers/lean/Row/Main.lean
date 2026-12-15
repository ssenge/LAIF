import Mathlib
import Row.Core
import Row.ParamsSS
import Row.Assemble

/-!
# Theorem 1: stabilization time with `S`-bit registers

The theorem is proved for every algorithm: the concrete instance family `G(M)` (`Row.Graph`, `Row.Dist`, `Row.Cut`,
`Row.Assemble`) is a `Gadget`, and `core` (the counting step) with `param_choice_ss` (the parameter choice) finish.
-/

namespace Row

/-- `Y = 2 ^ h` is the largest power of two with `18 (S + 1) Y ^ 2 ≤ n`. -/
theorem exists_h (n S : ℕ) (hS : 72 * (S + 1) ≤ n) :
    ∃ h, 1 ≤ h ∧ 18 * (S + 1) * (2 ^ h) ^ 2 ≤ n ∧ n < 72 * (S + 1) * (2 ^ h) ^ 2 := by
  have hex : ∃ m, n < 18 * (S + 1) * (2 ^ m) ^ 2 := by
    refine ⟨n + 1, ?_⟩
    have h1 : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (n + 1) ≤ (2 ^ (n + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
    nlinarith
  obtain ⟨m, hm, hmin⟩ : ∃ m, n < 18 * (S + 1) * (2 ^ m) ^ 2 ∧
      ∀ k, k < m → ¬ n < 18 * (S + 1) * (2 ^ k) ^ 2 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  match m, hm, hmin with
  | 0, hm, _ => norm_num at hm; omega
  | 1, hm, _ => norm_num at hm; omega
  | k + 2, hm, hmin =>
    have hk := hmin (k + 1) (by omega)
    have e : (2 ^ (k + 2)) ^ 2 = 4 * (2 ^ (k + 1)) ^ 2 := by ring
    refine ⟨k + 1, by omega, by omega, ?_⟩
    rw [e] at hm; nlinarith

theorem theorem1 (n S : ℕ) (hn : 256 ≤ n) (hS : 72 * (S + 1) ≤ n)
    (A : Alg n S) (hA : A.SelfStab (Adm1 n) IsDist) :
    ∃ (N0 N1 : Net n) (C : Cfg n S), Adm1 n N0 ∧ Adm1 n N1 ∧ HopLe N1 (Nat.log 2 n + 5) ∧
      DecOne N0 N1 ∧ A.Stab IsDist N0 C ∧
      ∃ t : ℕ, ⌊Real.sqrt ((n : ℝ) / (72 * ((S : ℝ) + 1)))⌋₊ ≤ t ∧
        n < 72 * (S + 1) * (t + 1) ^ 2 ∧ ¬ ∀ v, IsDist N1 v (A.outs N1 (A.run N1 C t) v) := by
  obtain ⟨h, h1, hc, hlt⟩ := exists_h n S hS
  have hlog : 8 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by norm_num; exact hn)
  set L := Nat.log 2 n - 2 with hLdef
  have hL : 2 ≤ L := by omega
  have hW : 4 * 2 ^ L ≤ n := by
    have : 4 * 2 ^ L = 2 ^ Nat.log 2 n := by
      rw [show Nat.log 2 n = L + 2 by omega, pow_add]; ring
    rw [this]; exact Nat.pow_log_le_self 2 (by omega)
  have hhL : h ≤ L + 2 := by
    have h2h : 2 ^ (2 * h) ≤ n := by
      rw [pow_mul']
      nlinarith [Nat.one_le_two_pow (n := 2 * h), pow_mul' (2:ℕ) 2 h]
    have := Nat.le_log_of_pow_le (b := 2) (by norm_num) h2h
    omega
  have hY1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  set a := 4 * (S + 1) * 2 ^ h with ha
  have ha1 : 1 ≤ a := by
    have : 0 < a := by rw [ha]; positivity
    omega
  set N := (a + L - 1) / L with hNdef
  have hN1 : a ≤ L * N := by
    have := Nat.div_add_mod (a + L - 1) L
    have := Nat.mod_lt (a + L - 1) (show 0 < L by omega)
    rw [← hNdef] at *
    omega
  have hN2 : N ≤ a := by
    rw [hNdef]
    apply Nat.div_le_of_le_mul
    have hLa : L * a = (L - 1) * a + a := by
      have : L = (L - 1) + 1 := by omega
      conv_lhs => rw [this]
      ring
    have hmul : (L - 1) * 1 ≤ (L - 1) * a := Nat.mul_le_mul_left _ ha1
    omega
  have hD : 2 * h + 9 ≤ Nat.log 2 n + 5 := by
    have : 2 ^ (2 * h + 4) ≤ n := by
      have e : 2 ^ (2 * h + 4) = 16 * (2 ^ h) ^ 2 := by ring
      rw [e]; nlinarith [Nat.one_le_two_pow (n := h)]
    have := Nat.le_log_of_pow_le (b := 2) (by norm_num) this
    omega
  obtain ⟨G⟩ := gadget_exists n S L h (n / (4 * 2 ^ h)) N (Nat.log 2 n + 5) hL hW h1 hhL hc rfl hN1 hN2 hD
  obtain ⟨C, hC, himp⟩ := core A hA G
  have hpc := param_choice_ss n S L h (2 ^ h) (n / (4 * 2 ^ h)) N (2 ^ h - 1) hL hW rfl h1 hhL hc rfl hN1 hN2
  by_cases hall : ∀ M i j, IsDist (G.net M i) (G.x j)
      (A.outs (G.net M i) (A.run (G.net M i) (C M) (2 ^ h - 1)) (G.x j))
  · exfalso
    have := hpc.2.2.1 (himp hall)
    omega
  · push_neg at hall
    obtain ⟨M, i, j, hj⟩ := hall
    have hnlt : n < 72 * (S + 1) * (2 ^ h - 1 + 1) ^ 2 := by
      rw [Nat.sub_add_cancel hY1]; exact hlt
    refine ⟨G.net0 M, G.net M i, C M, G.adm0 M, G.adm M i, G.hop M i, G.decOne M i, hC M,
      2 ^ h - 1, ?_, hnlt, fun hall => hj (hall _)⟩
    have hreal : Real.sqrt ((n : ℝ) / (72 * ((S : ℝ) + 1))) < ((2 ^ h - 1 : ℕ) : ℝ) + 1 := by
      rw [Real.sqrt_lt' (by positivity), div_lt_iff₀ (by positivity)]
      have : (n : ℝ) < 72 * ((S : ℝ) + 1) * (((2 ^ h - 1 : ℕ) : ℝ) + 1) ^ 2 := by exact_mod_cast hnlt
      linarith
    have : ⌊Real.sqrt ((n : ℝ) / (72 * ((S : ℝ) + 1)))⌋₊ < 2 ^ h - 1 + 1 := by
      rw [Nat.floor_lt (Real.sqrt_nonneg _)]; exact_mod_cast hreal
    omega

/-- Corollary 2 (second sentence): an algorithm that stabilizes within `τ` rounds on all instances of the family
(after one weight decrease from a stabilized configuration, hop diameter at most `log n + 5`) has
`n < 72 (S + 1) τ ^ 2`, that is `S + 1 > n / (72 τ ^ 2)`. -/
theorem corollary2 (n S τ : ℕ) (hn : 256 ≤ n) (hS : 72 * (S + 1) ≤ n)
    (A : Alg n S) (hA : A.SelfStab (Adm1 n) IsDist)
    (hτ : ∀ (N0 N1 : Net n) (C : Cfg n S), Adm1 n N0 → Adm1 n N1 → HopLe N1 (Nat.log 2 n + 5) →
      DecOne N0 N1 → A.Stab IsDist N0 C → ∀ t, τ ≤ t → ∀ v, IsDist N1 v (A.outs N1 (A.run N1 C t) v)) :
    n < 72 * (S + 1) * τ ^ 2 := by
  obtain ⟨N0, N1, C, h0, h1, hh, hd, hC, t, -, hnt, hbad⟩ := theorem1 n S hn hS A hA
  have htτ : t < τ := by
    by_contra hcon
    exact hbad (hτ N0 N1 C h0 h1 hh hd hC t (by omega))
  have : (t + 1) ^ 2 ≤ τ ^ 2 := Nat.pow_le_pow_left (by omega) 2
  nlinarith

/-- Non-vacuity of the algorithm hypothesis: for `n = 1` there is a self-stabilizing algorithm. -/
theorem selfStab_exists : ∃ A : Alg 1 0, A.SelfStab (Adm1 1) IsDist := by
  refine ⟨⟨fun _ _ _ r _ => r, fun _ _ _ _ => 0⟩, fun N hN c => ⟨0, fun t _ v => ?_⟩⟩
  have hv : v = N.src := Subsingleton.elim _ _
  subst hv
  exact ⟨Reach.start, fun k _ => Nat.zero_le _⟩

/-- Non-vacuity of the numeric hypotheses of `theorem1` (`256 ≤ n`, `72 (S + 1) ≤ n`). -/
theorem theorem1_params_nonvacuous : ∃ n S : ℕ, 256 ≤ n ∧ 72 * (S + 1) ≤ n :=
  ⟨2 ^ 40, 63, by norm_num, by norm_num⟩

/-- Non-vacuity of `Gadget`: its fields are consistent (degenerate instance with no rows, `n = 1`). -/
theorem gadget_nonvacuous : Nonempty (Gadget 1 0 0 0 0 0 0 0 (Adm1 1) IsDist) := by
  let N0 : Net 1 := ⟨fun _ _ => none, 0, fun _ _ => rfl⟩
  have hadm : Adm1 1 N0 :=
    ⟨fun u v c h => by simp [N0] at h,
     fun v => ⟨0, by
       have : v = N0.src := Subsingleton.elim _ _
       subst this; exact Reach.start⟩⟩
  refine ⟨{
    net0 := fun _ => N0
    net := fun _ i => Fin.elim0 i
    s := 0
    B := fun _ => (∅ : Finset (Fin 1))
    wP := fun _ _ => none
    bnd := fun _ r => Fin.elim0 r
    x := fun j => Fin.elim0 j
    dec := fun j => Fin.elim0 j
    adm0 := fun _ => hadm
    adm := fun _ i => Fin.elim0 i
    hop := fun _ i => Fin.elim0 i
    decOne := fun _ i => Fin.elim0 i
    src1 := fun _ i => Fin.elim0 i
    s_not := by simp
    mono := fun _ => Finset.Subset.refl _
    card_le := by simp
    inp1 := fun _ i => Fin.elim0 i
    nbr := fun _ _ v hv => by simp at hv
    x_mem := fun j => Fin.elim0 j
    reveal := fun _ i => Fin.elim0 i }⟩

end Row
