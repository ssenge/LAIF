import Mathlib
import CdsBcastFull

/-!
# Theorem 5: connected dominating sets in broadcast CONGEST

The algorithm `full` of `CdsBcastFull` with `K = 9 L d` slots per table, run on a class `P` of
graphs. Hypotheses: the dominating set algorithm of [1], the order algorithm of [2] with weak
`3L`-reachability sets of at most `d` vertices, and Euler's edge bound for the cluster graphs.
-/

namespace CdsTheorem5

open SimpleGraph Finset Cslib.Congest CongestTools CongestCode CdsConnect CdsLocal CdsCongest
  CdsTabRec CdsBcast CdsBcastFull CdsCompose CdsRatio
open Classical

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {I : Type}

/-- [2, Theorem 3 and Lemma 7]: after `r₂` rounds `A₂` gives every vertex a rank at most `R` such
that on every connected graph of `P` every weak `3L`-reachability set has at most `d` vertices. -/
def OrderAlg (P : SimpleGraph V → Prop) {σ₂ : Type} {B₂ : ℕ} (A₂ : Algorithm V I σ₂ B₂) (r₂ : ℕ)
    (rk₂ : V → σ₂ → ℕ) (L R d : ℕ) : Prop :=
  ∀ (G : SimpleGraph V) (inp : V → I), P G → G.Connected →
    (∀ v, rk₂ v (A₂.run G inp r₂ v) ≤ R) ∧
    ∀ w, (Finset.univ.filter (fun m => WReach G (fun u => rk₂ u (A₂.run G inp r₂ u))
      (3 * L) w m)).card ≤ d

/-- Theorem 5, ratio `12 + ε`: with the algorithm of [1, Theorem F.1]. -/
theorem cds_theorem5_twelve (P : SimpleGraph V → Prop) {σ₀ σ₂ : Type} {B₀ B₂ : ℕ}
    (A₀ : Algorithm V I σ₀ B₀) (r₀ : ℕ) (A₂ : Algorithm V I σ₂ B₂) (r₂ : ℕ) (rk₂ : V → σ₂ → ℕ)
    (id : V → ℕ) (hid : Function.Injective id) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (L R d : ℕ) (hL : 24 / ε + 1 ≤ L) (hK : 0 < 9 * L * d)
    (h₀ : IsBroadcast A₀) (h₂ : IsBroadcast A₂)
    (hA₀ : ∀ (G : SimpleGraph V) (inp : V → I), P G →
      IsTotalDom G (outT A₀ G inp r₀) ∧ ((outT A₀ G inp r₀).card : ℝ) ≤ 6 * gammaTF G)
    (hA₂ : OrderAlg P A₂ r₂ rk₂ L R d)
    (hEu : ∀ (G : SimpleGraph V) (inp : V → I), P G →
      GirthEdgeBound (clusterGraph G (outT A₀ G inp r₀) (ctrL G (outT A₀ G inp r₀))) (L + 1)) :
    IsBroadcast (full A₀ r₀ A₂ r₂ rk₂ id L R (9 * L * d) hK) ∧
    ∀ (G : SimpleGraph V) (inp : V → I), P G → G.Connected →
      IsCDS G (outT (full A₀ r₀ A₂ r₂ rk₂ id L R (9 * L * d) hK) G inp
        (r₀ + r₂ + 9 * L * d * (3 * L + 2))) ∧
      ((outT (full A₀ r₀ A₂ r₂ rk₂ id L R (9 * L * d) hK) G inp
        (r₀ + r₂ + 9 * L * d * (3 * L + 2))).card : ℝ) ≤ (12 + ε) * gammaTF G := by
  refine ⟨full_broadcast A₀ r₀ A₂ r₂ rk₂ id L R (9 * L * d) hK h₀ h₂, fun G inp hP hG => ?_⟩
  have hL' : 4 * 6 / ε + 1 ≤ L := by norm_num; exact hL
  have hL3 := three_le_of 6 ε (by norm_num) hε hε1 L hL'
  obtain ⟨htot, hT⟩ := hA₀ G inp hP
  obtain ⟨hR, hd⟩ := hA₂ G inp hP hG
  obtain ⟨-, hcds, hS⟩ := cds_bcast_total A₀ r₀ A₂ r₂ rk₂ id hid L R (9 * L * d) hK hL3 h₀ h₂
    G inp hG htot (hEu G inp hP) hR hd le_rfl
  have hr := ratio_le 6 2 ε (by norm_num) hε L hL'
  have hg := gammaTF_nonneg G
  have hc : 0 ≤ 2 + 4 / ((L : ℝ) - 1) := by
    have : (0 : ℝ) < (L : ℝ) - 1 := by
      have : (3 : ℝ) ≤ L := by exact_mod_cast hL3
      linarith
    positivity
  refine ⟨hcds, ?_⟩
  calc _ ≤ (2 + 4 / ((L : ℝ) - 1)) * ((outT A₀ G inp r₀).card : ℝ) := hS.le
    _ ≤ (2 + 4 / ((L : ℝ) - 1)) * (6 * gammaTF G) := mul_le_mul_of_nonneg_left hT hc
    _ = ((2 + 4 / ((L : ℝ) - 1)) * 6) * gammaTF G := by ring
    _ ≤ (6 * 2 + ε) * gammaTF G := mul_le_mul_of_nonneg_right hr hg
    _ = (12 + ε) * gammaTF G := by ring

/-- Theorem 5, ratio `2 + ε`: with the algorithm of [1, Theorem D (ii)] for `δ = ε / 6`. -/
theorem cds_theorem5_two (P : SimpleGraph V → Prop) {σ₀ σ₂ : Type} {B₀ B₂ : ℕ}
    (A₀ : Algorithm V I σ₀ B₀) (r₀ : ℕ) (A₂ : Algorithm V I σ₂ B₂) (r₂ : ℕ) (rk₂ : V → σ₂ → ℕ)
    (id : V → ℕ) (hid : Function.Injective id) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (L R d : ℕ) (hL : 12 / ε + 1 ≤ L) (hK : 0 < 9 * L * d)
    (h₀ : IsBroadcast A₀) (h₂ : IsBroadcast A₂)
    (hA₀ : ∀ (G : SimpleGraph V) (inp : V → I), P G →
      IsTotalDom G (outT A₀ G inp r₀) ∧
        ((outT A₀ G inp r₀).card : ℝ) ≤ (1 + ε / 6) * gammaT G)
    (hA₂ : OrderAlg P A₂ r₂ rk₂ L R d)
    (hEu : ∀ (G : SimpleGraph V) (inp : V → I), P G →
      GirthEdgeBound (clusterGraph G (outT A₀ G inp r₀) (ctrL G (outT A₀ G inp r₀))) (L + 1)) :
    IsBroadcast (full A₀ r₀ A₂ r₂ rk₂ id L R (9 * L * d) hK) ∧
    ∀ (G : SimpleGraph V) (inp : V → I), P G → G.Connected →
      IsCDS G (outT (full A₀ r₀ A₂ r₂ rk₂ id L R (9 * L * d) hK) G inp
        (r₀ + r₂ + 9 * L * d * (3 * L + 2))) ∧
      ((outT (full A₀ r₀ A₂ r₂ rk₂ id L R (9 * L * d) hK) G inp
        (r₀ + r₂ + 9 * L * d * (3 * L + 2))).card : ℝ) ≤ (2 + ε) * gammaT G := by
  refine ⟨full_broadcast A₀ r₀ A₂ r₂ rk₂ id L R (9 * L * d) hK h₀ h₂, fun G inp hP hG => ?_⟩
  have h12 : (12 : ℝ) ≤ 12 / ε := by
    rw [le_div_iff₀ hε]; nlinarith
  have hL3 : 3 ≤ L := by
    have : (3 : ℝ) ≤ L := by linarith
    exact_mod_cast this
  obtain ⟨htot, hT⟩ := hA₀ G inp hP
  obtain ⟨hR, hd⟩ := hA₂ G inp hP hG
  obtain ⟨-, hcds, hS⟩ := cds_bcast_total A₀ r₀ A₂ r₂ rk₂ id hid L R (9 * L * d) hK hL3 h₀ h₂
    G inp hG htot (hEu G inp hP) hR hd le_rfl
  have hc : 0 ≤ 2 + 4 / ((L : ℝ) - 1) := by
    have : (0 : ℝ) < (L : ℝ) - 1 := by
      have : (3 : ℝ) ≤ L := by exact_mod_cast hL3
      linarith
    positivity
  refine ⟨hcds, ?_⟩
  calc _ ≤ (2 + 4 / ((L : ℝ) - 1)) * ((outT A₀ G inp r₀).card : ℝ) := hS.le
    _ ≤ (2 + 4 / ((L : ℝ) - 1)) * ((1 + ε / 6) * gammaT G) :=
        mul_le_mul_of_nonneg_left hT hc
    _ = ((2 + 4 / ((L : ℝ) - 1)) * (1 + ε / 6)) * gammaT G := by ring
    _ ≤ (2 + ε) * gammaT G :=
        mul_le_mul_of_nonneg_right (two_add_le ε hε hε1 L hL) (Nat.cast_nonneg _)

/-- The bits per message are logarithmic: with `n = |V|`, `1 ≤ L ≤ n` and `R + 1 ≤ n ^ c`, every
message has at most `max B₀ B₂ + (c + 6) (log₂ n + 1) + 7` bits. -/
theorem bitsF_le (L R B₀ B₂ c : ℕ) (hL : 1 ≤ L) (hLn : L ≤ Fintype.card V)
    (hR : R + 1 ≤ Fintype.card V ^ c) :
    bitsF V L R B₀ B₂ ≤ max B₀ B₂ + (c + 6) * (Nat.log 2 (Fintype.card V) + 1) + 7 := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  set n := Fintype.card V with hn_def
  have hcard : Fintype.card (Option (Slot V L R)) ≤ 2 ^ (6 + (c + 6) * (Nat.log 2 n + 1)) := by
    rw [card_slot]
    have hpow : n ≤ 2 ^ (Nat.log 2 n + 1) := (Nat.lt_pow_succ_log_self (by norm_num) n).le
    have h2 : n ^ (c + 6) ≤ (2 ^ (Nat.log 2 n + 1)) ^ (c + 6) := Nat.pow_le_pow_left hpow _
    have h3 : 2 ^ (6 + (c + 6) * (Nat.log 2 n + 1)) = 64 * (2 ^ (Nat.log 2 n + 1)) ^ (c + 6) := by
      rw [pow_add, ← pow_mul, mul_comm (c + 6)]
      norm_num
    rw [h3]
    set s := R + 1 with hs
    have hs1 : 1 ≤ s := Nat.succ_pos R
    have ha : 1 ≤ n ^ c := Nat.one_le_pow _ _ hn
    have hx4 : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ hn
    have hx6 : 1 ≤ n ^ 6 := Nat.one_le_pow _ _ hn
    have hpc : n ^ (c + 6) = n ^ 6 * n ^ c := by rw [pow_add, mul_comm]
    have e1 : 2 * n * s ≤ 2 * (n ^ 6 * n ^ c) := by
      have : n * s ≤ n ^ 6 * n ^ c := Nat.mul_le_mul (by
        calc n = n ^ 1 := (pow_one n).symm
          _ ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)) hR
      linarith
    have e2 : 3 * n * 3 * L * s * (1 + 3 * n ^ 4) ≤ 36 * (n ^ 6 * n ^ c) := by
      have h1 : 1 + 3 * n ^ 4 ≤ 4 * n ^ 4 := by omega
      have h2 : n * L * s ≤ n * n * n ^ c := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hLn) hR
      calc 3 * n * 3 * L * s * (1 + 3 * n ^ 4) = 9 * (n * L * s) * (1 + 3 * n ^ 4) := by ring
        _ ≤ 9 * (n * n * n ^ c) * (4 * n ^ 4) :=
            Nat.mul_le_mul (Nat.mul_le_mul le_rfl h2) h1
        _ = 36 * (n ^ 6 * n ^ c) := by ring
    have e3 : 1 ≤ n ^ 6 * n ^ c := Nat.mul_le_mul hx6 ha
    calc 1 + (2 * n * s + 3 * n * 3 * L * s * (1 + 3 * n ^ 4)) ≤
          n ^ 6 * n ^ c + (2 * (n ^ 6 * n ^ c) + 36 * (n ^ 6 * n ^ c)) := by omega
      _ ≤ 64 * n ^ (c + 6) := by rw [hpc]; omega
      _ ≤ 64 * (2 ^ (Nat.log 2 n + 1)) ^ (c + 6) := Nat.mul_le_mul le_rfl h2
  have := nbits_le hcard
  unfold bitsF
  exact max_le (by omega) (by omega)

/-- Non-vacuity: on the class consisting of the edge on two vertices, all hypotheses of
`cds_theorem5_twelve` and `cds_theorem5_two` hold together for `ε = 1` and `L = 25`, with the
algorithm in which every vertex outputs `true` and no rounds, and equal ranks `0`. -/
theorem cds_theorem5_nonvacuous :
    IsBroadcast allTrue ∧ Function.Injective (fun v : Fin 2 => v.val) ∧
    (24 / (1 : ℝ) + 1 ≤ (25 : ℕ)) ∧ 0 < 9 * 25 * 2 ∧
    OrderAlg (fun G : SimpleGraph (Fin 2) => G = ⊤) allTrue 0 (fun _ _ => 0) 25 0 2 ∧
    (∀ (G : SimpleGraph (Fin 2)) (inp : Fin 2 → Bool), G = ⊤ →
      IsTotalDom G (outT allTrue G inp 0) ∧
        ((outT allTrue G inp 0).card : ℝ) ≤ 6 * gammaTF G ∧
        ((outT allTrue G inp 0).card : ℝ) ≤ (1 + 1 / 6) * gammaT G) ∧
    (∀ (G : SimpleGraph (Fin 2)) (inp : Fin 2 → Bool), G = ⊤ →
      GirthEdgeBound (clusterGraph G (outT allTrue G inp 0) (ctrL G (outT allTrue G inp 0)))
        (25 + 1)) := by
  obtain ⟨hv1, hv2⟩ := cds_theorems_nonvacuous
  obtain ⟨hr1, -, -⟩ := cds_ratio_nonvacuous
  refine ⟨fun _ _ _ _ => rfl, Fin.val_injective, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro G inp _ _
    refine ⟨fun _ => le_rfl, fun w => ?_⟩
    calc _ ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_filter_le _ _
      _ = 2 := by simp
  · intro G inp hG
    obtain ⟨h1, h2⟩ := hv1 G inp hG
    obtain ⟨h3, h4⟩ := hr1 G inp hG
    exact ⟨h1, h2, h4⟩

  · intro G inp _
    apply girthEdgeBound_of_card_lt
    rw [outT_allTrue]
    simp

end CdsTheorem5
