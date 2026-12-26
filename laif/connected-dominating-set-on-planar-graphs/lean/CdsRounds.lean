import Mathlib
import CdsBounded

/-!
# Theorem 5 with messages of `log₂ N + 1` bits and `C (log₂ N + 1)` rounds

`CdsBounded` composes the cited algorithms with the connection step; the messages are as long as
the longest messages of the parts. Here the composed algorithm sends its messages in pieces of
`log₂ N + 1` bits.

* `shorten`: every algorithm with messages of at most `(log₂ N + 1) M` bits and `t` rounds has the
  output of an algorithm with messages of `log₂ N + 1` bits and `M t` rounds.
* `bitsF_gen`: the message size of the composed algorithm for all `N` and `L`.
* `TotalDomLog`, `OrderLog`: the cited theorems of [1] and [2] with their rounds, message sizes
  and ranks.
* `cds_theorem5_twelve_log`, `cds_theorem5_two_log`: Theorem 5.
* `twelve_log_nonvacuous`, `two_log_nonvacuous`: the hypotheses can be met.
-/

namespace CdsRounds

open SimpleGraph Finset Cslib.Congest CongestTools CongestCode CdsConnect CdsLocal CdsCongest
  CdsTabRec CdsBcastCore CdsBcastMsg CdsBcast CdsBcastFull CdsCompose CdsRatio CdsPlanar CdsUniform CdsBounded
open Classical

/-! ## Short messages -/

/-- The bits per message: `log₂ N + 1`, with the logarithm rounded down. -/
def lg (N : ℕ) : ℕ := Nat.log 2 N + 1

theorem lg_pos (N : ℕ) : 1 ≤ lg N := Nat.succ_pos _

/-- If the bound on the identifiers is polynomial in the number `n` of vertices, `lg N` is at most
a constant times `lg n`. -/
theorem lg_poly {N n a : ℕ} (h : N ≤ n ^ a) : lg N ≤ (a + 1) * lg n := by
  have h1 : N ≤ 2 ^ (lg n * a) := by
    rw [pow_mul]
    exact h.trans (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by norm_num) n).le a)
  have h2 : Nat.log 2 N ≤ lg n * a := by
    calc Nat.log 2 N ≤ Nat.log 2 (2 ^ (lg n * a)) := Nat.log_mono_right h1
      _ = lg n * a := Nat.log_pow (by norm_num) _
  have h3 := lg_pos n
  calc lg N ≤ lg n * a + 1 := Nat.succ_le_succ h2
    _ ≤ (a + 1) * lg n := by nlinarith

theorem shorten {W I σ : Type} {B : ℕ} (A : Algorithm W (Option I) σ B) (b M : ℕ)
    (hM : 0 < M) (hB : B ≤ b * M) (hA : IsBroadcast A) :
    ∃ (σ' : Type) (A' : Algorithm W (Option I) σ' b), IsBroadcast A' ∧
      ∀ (V : Type) [Fintype V] (e : V ↪ W) (G : SimpleGraph V) (inp : V → I) (t : ℕ),
        outB A' e G inp (M * t) = outB A e G inp t := by
  refine ⟨_, split (pad A (b * M) hB) hM, split_broadcast _ hM (pad_broadcast A _ hB hA), ?_⟩
  intro V _ e G inp t
  ext v
  simp only [outB, Finset.mem_filter, Finset.mem_univ, true_and, split_out, pad_run]
  rfl

/-- The message size of the composed algorithm, for all `N` and `L`. -/
theorem bitsF_gen {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (L R B₀ B₂ c : ℕ)
    (hR : R + 1 ≤ Fintype.card V ^ c) :
    bitsF V L R B₀ B₂ ≤ max B₀ B₂ + (6 + L + (c + 6) * lg (Fintype.card V)) := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  have hcard : Fintype.card (Option (Slot V L R)) ≤
      2 ^ (6 + L + (c + 6) * lg (Fintype.card V)) := by
    rw [card_slot]
    set n := Fintype.card V
    set s := R + 1
    have hpow : n ≤ 2 ^ lg n := (Nat.lt_pow_succ_log_self (by norm_num) n).le
    have h2 : n ^ (c + 6) ≤ (2 ^ lg n) ^ (c + 6) := Nat.pow_le_pow_left hpow _
    have h3 : 2 ^ (6 + L + (c + 6) * lg n) = 64 * (2 ^ L * (2 ^ lg n) ^ (c + 6)) := by
      rw [pow_add, pow_add, ← pow_mul, mul_comm (c + 6), mul_assoc]
      norm_num
    have hL : L ≤ 2 ^ L := Nat.lt_two_pow_self.le
    have hl1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    have hx : ∀ k, 1 ≤ n ^ k := fun k => Nat.one_le_pow _ _ hn
    have hpc : n ^ (c + 6) = n ^ 6 * n ^ c := by rw [pow_add, mul_comm]
    have hP : 1 ≤ n ^ 6 * n ^ c := Nat.mul_le_mul (hx 6) (hx c)
    have e1 : n * s ≤ n ^ 6 * n ^ c := Nat.mul_le_mul (by
      calc n = n ^ 1 := (pow_one n).symm
        _ ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)) hR
    have e2 : n * L * s * (1 + 3 * n ^ 4) ≤ 4 * (2 ^ L * (n ^ 6 * n ^ c)) := by
      have h1 : 1 + 3 * n ^ 4 ≤ 4 * n ^ 4 := by have := hx 4; omega
      have h5 : n * n ^ 4 ≤ n ^ 6 := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right hn (by norm_num)
      calc n * L * s * (1 + 3 * n ^ 4) ≤ n * 2 ^ L * n ^ c * (4 * n ^ 4) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hL) hR) h1
        _ = 4 * (2 ^ L * ((n * n ^ 4) * n ^ c)) := by ring
        _ ≤ 4 * (2 ^ L * (n ^ 6 * n ^ c)) :=
            Nat.mul_le_mul le_rfl (Nat.mul_le_mul le_rfl (Nat.mul_le_mul h5 le_rfl))
    have e3 : n ^ 6 * n ^ c ≤ 2 ^ L * (n ^ 6 * n ^ c) := Nat.le_mul_of_pos_left _ hl1
    calc 1 + (2 * n * s + 3 * n * 3 * L * s * (1 + 3 * n ^ 4))
        = 1 + (2 * (n * s) + 9 * (n * L * s * (1 + 3 * n ^ 4))) := by ring
      _ ≤ 64 * (2 ^ L * (n ^ 6 * n ^ c)) := by omega
      _ = 64 * (2 ^ L * n ^ (c + 6)) := by rw [hpc]
      _ ≤ 64 * (2 ^ L * (2 ^ lg n) ^ (c + 6)) :=
          Nat.mul_le_mul le_rfl (Nat.mul_le_mul le_rfl h2)
      _ = _ := h3.symm
  have := nbits_le hcard
  unfold bitsF
  exact max_le (by omega) (by omega)

/-! ## The cited theorems -/

/-- A deterministic broadcast algorithm for total dominating sets with ratio `ρ` against `opt` on
connected planar networks with `n ≥ 2` vertices and identifiers below `N ≤ n ^ a`, for every bound
`N` in `S`, with at most `c (log₂ N + 1)` rounds and bits per message. With `S = Set.univ`, `ρ = 6`
and `opt = gammaTF` it follows from [1, Theorem F.1], and with `ρ = 1 + δ` and `opt = gammaT` from
[1, Theorem D (ii)], which have fewer rounds. -/
def TotalDomLog (I : Type) (S : Set ℕ) (a : ℕ) (ρ : ℝ)
    (opt : ∀ {V : Type} [Fintype V] [DecidableEq V], SimpleGraph V → ℝ) : Prop :=
  ∃ c : ℕ, ∀ (N : ℕ) [NeZero N], N ∈ S →
    ∃ (σ : Type) (B : ℕ) (A : Algorithm (Fin N) (Option I) σ B) (r : ℕ), IsBroadcast A ∧
      B ≤ c * lg N ∧ r ≤ c * lg N ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V] (e : V ↪ Fin N)
        (G : SimpleGraph V) (inp : V → I), N ≤ Fintype.card V ^ a → PlanarG G → G.Connected →
        IsTotalDom G (outB A e G inp r) ∧ ((outB A e G inp r).card : ℝ) ≤ ρ * opt G

/-- [2, Theorem 3 and Lemma 7] on connected planar networks with `n ≥ 2` vertices that know a bound
`N ≤ n ^ a` on `n` and on the identifiers, for every `N` in `S`: for every
`L` there are constants `d` and `c` and a deterministic broadcast algorithm with at most
`c (log₂ N + 1)` rounds and bits per message whose ranks are below `N ^ c` and give weak
`3L`-reachability sets of at most `d` vertices. -/
def OrderLog (I : Type) (S : Set ℕ) (a : ℕ) : Prop :=
  ∀ L : ℕ, ∃ d c : ℕ, 1 ≤ d ∧ ∀ (N : ℕ) [NeZero N], N ∈ S →
    ∃ (σ : Type) (B : ℕ) (A : Algorithm (Fin N) (Option I) σ B) (r : ℕ) (rk : Fin N → σ → ℕ)
      (R : ℕ), IsBroadcast A ∧ B ≤ c * lg N ∧ r ≤ c * lg N ∧ R + 1 ≤ N ^ c ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V] (e : V ↪ Fin N)
        (G : SimpleGraph V) (inp : V → I), N ≤ Fintype.card V ^ a → PlanarG G → G.Connected →
        (∀ v, rk (e v) (A.run (net e G) (inpE e inp) r (e v)) ≤ R) ∧
        ∀ v, (Finset.univ.filter (fun m => WReach G
          (fun u => rk (e u) (A.run (net e G) (inpE e inp) r (e u))) (3 * L) v m)).card ≤ d

/-! ## Theorem 5 -/

/-- The conclusion of Theorem 5 with ratio `ρ` against `opt`: there is a constant `C` such that for
every bound `N` in `S` one deterministic broadcast algorithm with messages of `log₂ N + 1` bits
computes, in at most `C (log₂ n + 1)` rounds, a connected dominating set of at most `ρ opt(G)`
vertices on every connected planar network with `n ≥ 2` vertices and identifiers below
`N ≤ n ^ a`. -/
def CdsLog (I : Type) (S : Set ℕ) (a : ℕ) (ρ : ℝ)
    (opt : ∀ {V : Type} [Fintype V] [DecidableEq V], SimpleGraph V → ℝ) : Prop :=
  ∃ C : ℕ, ∀ (N : ℕ) [NeZero N], N ∈ S →
    ∃ (σ : Type) (A : Algorithm (Fin N) (Option I) σ (lg N)) (t : ℕ), IsBroadcast A ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V] (e : V ↪ Fin N)
        (G : SimpleGraph V) (inp : V → I), N ≤ Fintype.card V ^ a → PlanarG G → G.Connected →
        t ≤ C * lg (Fintype.card V) ∧ IsCDS G (outB A e G inp t) ∧ ((outB A e G inp t).card : ℝ) ≤ ρ * opt G

/-- The size and round count of the composed algorithm after shortening its messages. -/
theorem size_rounds {I : Type} {N : ℕ} [NeZero N] {σ₀ σ₂ : Type} {B₀ B₂ : ℕ}
    (A₀ : Algorithm (Fin N) (Option I) σ₀ B₀) (r₀ : ℕ) (A₂ : Algorithm (Fin N) (Option I) σ₂ B₂)
    (r₂ : ℕ) (rk₂ : Fin N → σ₂ → ℕ) (L R d c₀ c₂ : ℕ) (hK : 0 < 9 * L * d)
    (h₀ : IsBroadcast A₀) (h₂ : IsBroadcast A₂) (hB₀ : B₀ ≤ c₀ * lg N) (hr₀ : r₀ ≤ c₀ * lg N)
    (hB₂ : B₂ ≤ c₂ * lg N) (hr₂ : r₂ ≤ c₂ * lg N) (hR : R + 1 ≤ N ^ c₂) :
    ∃ (σ : Type) (A : Algorithm (Fin N) (Option I) σ (lg N)) (t : ℕ), IsBroadcast A ∧
      t ≤ (c₀ + 2 * c₂ + L + 12) * (c₀ + c₂ + 9 * L * d * (3 * L + 2)) * lg N ∧
      ∀ (V : Type) [Fintype V] (e : V ↪ Fin N) (G : SimpleGraph V) (inp : V → I),
        outB A e G inp t = outB (fullB A₀ r₀ A₂ r₂ rk₂ Fin.val L R (9 * L * d) hK) e G inp
          (r₀ + r₂ + 9 * L * d * (3 * L + 2)) := by
  have hl := lg_pos N
  have hbits : bitsF (Fin N) L R B₀ B₂ ≤ lg N * (c₀ + 2 * c₂ + L + 12) := by
    have h := bitsF_gen (V := Fin N) L R B₀ B₂ c₂ (by simpa using hR)
    rw [Fintype.card_fin] at h
    have hm : max B₀ B₂ ≤ c₀ * lg N + c₂ * lg N := max_le (by omega) (by omega)
    have h6 : 6 + L ≤ (6 + L) * lg N := Nat.le_mul_of_pos_right _ hl
    calc _ ≤ c₀ * lg N + c₂ * lg N + ((6 + L) * lg N + (c₂ + 6) * lg N) := by omega
      _ = lg N * (c₀ + 2 * c₂ + L + 12) := by ring
  obtain ⟨σ, A, hA, hout⟩ := shorten (fullB A₀ r₀ A₂ r₂ rk₂ Fin.val L R (9 * L * d) hK) (lg N)
    (c₀ + 2 * c₂ + L + 12) (by omega) hbits
    (fullB_broadcast A₀ r₀ A₂ r₂ rk₂ Fin.val L R (9 * L * d) hK h₀ h₂)
  refine ⟨σ, A, _, hA, ?_, fun V _ e G inp => hout V e G inp _⟩
  have hK' : 9 * L * d * (3 * L + 2) ≤ 9 * L * d * (3 * L + 2) * lg N :=
    Nat.le_mul_of_pos_right _ hl
  refine (Nat.mul_le_mul le_rfl ?_).trans_eq (mul_assoc _ _ _).symm
  calc _ ≤ c₀ * lg N + c₂ * lg N + 9 * L * d * (3 * L + 2) * lg N := by omega
    _ = _ := by ring

/-- Theorem 5, ratio `12 + ε` against the fractional total domination optimum. -/
theorem cds_theorem5_twelve_log (hE : EulerGirth) (I : Type) (S : Set ℕ) (a : ℕ)
    (h1 : TotalDomLog I S a 6 (fun G => gammaTF G)) (h2 : OrderLog I S a) (ε : ℝ) (hε : 0 < ε)
    (hε1 : ε ≤ 1) : CdsLog I S a (12 + ε) (fun G => gammaTF G) := by
  obtain ⟨c₀, h1⟩ := h1
  obtain ⟨L, hL⟩ := exists_nat_ge (24 / ε + 1)
  obtain ⟨d, c₂, hd, h2⟩ := h2 L
  have hL0 : 0 < L := by
    have : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL
    exact_mod_cast this
  have hK : 0 < 9 * L * d := by positivity
  refine ⟨(c₀ + 2 * c₂ + L + 12) * (c₀ + c₂ + 9 * L * d * (3 * L + 2)) * (a + 1),
    fun N _ hN => ?_⟩
  obtain ⟨σ₀, B₀, A₀, r₀, hb₀, hB₀, hr₀, hA₀⟩ := h1 N hN
  obtain ⟨σ₂, B₂, A₂, r₂, rk₂, R, hb₂, hB₂, hr₂, hR, hA₂⟩ := h2 N hN
  obtain ⟨σ, A, t, hA, ht, hout⟩ := size_rounds A₀ r₀ A₂ r₂ rk₂ L R d c₀ c₂ hK hb₀ hb₂ hB₀ hr₀
    hB₂ hr₂ hR
  refine ⟨σ, A, t, hA, fun V _ _ _ e G inp hNV hP hG =>
    ⟨ht.trans ((Nat.mul_le_mul le_rfl (lg_poly hNV)).trans_eq (mul_assoc _ _ _).symm), ?_⟩⟩
  rw [hout]
  obtain ⟨htot, hT⟩ := hA₀ V e G inp hNV hP hG
  obtain ⟨hRk, hdw⟩ := hA₂ V e G inp hNV hP hG
  have hL' : 4 * 6 / ε + 1 ≤ L := by norm_num; exact hL
  have hL3 := three_le_of 6 ε (by norm_num) hε hε1 L hL'
  obtain ⟨hcds, hS⟩ := bounded_total hE A₀ r₀ A₂ r₂ rk₂ Fin.val Fin.val_injective L R d hK hL3
    e G inp hP hG htot hRk hdw
  refine ⟨hcds, ?_⟩
  calc _ ≤ (2 + 4 / ((L : ℝ) - 1)) * ((outB A₀ e G inp r₀).card : ℝ) := hS.le
    _ ≤ (2 + 4 / ((L : ℝ) - 1)) * (6 * gammaTF G) :=
        mul_le_mul_of_nonneg_left hT (coef_nonneg (by norm_num) hL3)
    _ = ((2 + 4 / ((L : ℝ) - 1)) * 6) * gammaTF G := by ring
    _ ≤ (6 * 2 + ε) * gammaTF G :=
        mul_le_mul_of_nonneg_right (ratio_le 6 2 ε (by norm_num) hε L hL') (gammaTF_nonneg G)
    _ = (12 + ε) * gammaTF G := by ring

/-- Theorem 5, ratio `2 + ε` against the total domination number. -/
theorem cds_theorem5_two_log (hE : EulerGirth) (I : Type) (S : Set ℕ) (a : ℕ) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (h1 : TotalDomLog I S a (1 + ε / 6) (fun G => (gammaT G : ℝ)))
    (h2 : OrderLog I S a) : CdsLog I S a (2 + ε) (fun G => (gammaT G : ℝ)) := by
  obtain ⟨c₀, h1⟩ := h1
  obtain ⟨L, hL⟩ := exists_nat_ge (12 / ε + 1)
  obtain ⟨d, c₂, hd, h2⟩ := h2 L
  have hL0 : 0 < L := by
    have : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL
    exact_mod_cast this
  have hK : 0 < 9 * L * d := by positivity
  refine ⟨(c₀ + 2 * c₂ + L + 12) * (c₀ + c₂ + 9 * L * d * (3 * L + 2)) * (a + 1),
    fun N _ hN => ?_⟩
  obtain ⟨σ₀, B₀, A₀, r₀, hb₀, hB₀, hr₀, hA₀⟩ := h1 N hN
  obtain ⟨σ₂, B₂, A₂, r₂, rk₂, R, hb₂, hB₂, hr₂, hR, hA₂⟩ := h2 N hN
  obtain ⟨σ, A, t, hA, ht, hout⟩ := size_rounds A₀ r₀ A₂ r₂ rk₂ L R d c₀ c₂ hK hb₀ hb₂ hB₀ hr₀
    hB₂ hr₂ hR
  refine ⟨σ, A, t, hA, fun V _ _ _ e G inp hNV hP hG =>
    ⟨ht.trans ((Nat.mul_le_mul le_rfl (lg_poly hNV)).trans_eq (mul_assoc _ _ _).symm), ?_⟩⟩
  rw [hout]
  obtain ⟨htot, hT⟩ := hA₀ V e G inp hNV hP hG
  obtain ⟨hRk, hdw⟩ := hA₂ V e G inp hNV hP hG
  have hL3 := three_le_of_twelve hε hε1 hL
  obtain ⟨hcds, hS⟩ := bounded_total hE A₀ r₀ A₂ r₂ rk₂ Fin.val Fin.val_injective L R d hK hL3
    e G inp hP hG htot hRk hdw
  refine ⟨hcds, ?_⟩
  calc _ ≤ (2 + 4 / ((L : ℝ) - 1)) * ((outB A₀ e G inp r₀).card : ℝ) := hS.le
    _ ≤ (2 + 4 / ((L : ℝ) - 1)) * ((1 + ε / 6) * gammaT G) :=
        mul_le_mul_of_nonneg_left hT (coef_nonneg (by norm_num) hL3)
    _ = ((2 + 4 / ((L : ℝ) - 1)) * (1 + ε / 6)) * gammaT G := by ring
    _ ≤ (2 + ε) * gammaT G :=
        mul_le_mul_of_nonneg_right (two_add_le ε hε hε1 L hL) (Nat.cast_nonneg _)

/-! ## Non-vacuity -/

theorem univ_totalDom {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) : IsTotalDom G (Finset.univ : Finset V) := fun x => by
  obtain ⟨a, ha⟩ := hG.preconnected.exists_adj_of_nontrivial x
  exact ⟨a, Finset.mem_univ a, ha⟩

theorem one_le_gammaTF {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) : 1 ≤ gammaTF G := by
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  refine le_csInf ⟨_, fun _ => 1, fun _ => zero_le_one, fun v => ?_, rfl⟩ ?_
  · obtain ⟨a, -, ha⟩ := univ_totalDom hG v
    exact Finset.single_le_sum (f := fun _ : V => (1 : ℝ)) (fun _ _ => zero_le_one)
      (Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩)
  · rintro s ⟨x, hx, hs, rfl⟩
    exact (hs v).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun u _ _ => hx u))

/-- For a single bound `N` the constant ranks satisfy the statement on the order. -/
theorem order_single (N a : ℕ) : OrderLog Bool {N} a := by
  intro L
  refine ⟨N + 1, 1, by omega, fun M _ hM => ?_⟩
  obtain rfl : M = N := hM
  refine ⟨Unit, 1, allTrueB M, 0, fun _ _ => 0, 0, fun _ _ _ _ => rfl, ?_, by omega, ?_, ?_⟩
  · have := lg_pos M; omega
  · rw [zero_add, pow_one]; exact NeZero.pos M
  · intro V _ _ _ e G inp _ _ _
    refine ⟨fun _ => le_rfl, fun v => (Finset.card_filter_le _ _).trans ?_⟩
    have := Fintype.card_le_of_embedding e
    rw [Fintype.card_fin] at this
    rw [Finset.card_univ]; omega

/-- For identifiers below `6` the hypotheses of `cds_theorem5_twelve_log` on the two cited
algorithms hold, and there is a network in which only two of the six identifiers occur. -/
theorem twelve_log_nonvacuous :
    TotalDomLog Bool {6} 3 6 (fun G => gammaTF G) ∧ OrderLog Bool {6} 3 ∧
    ∃ (e : Fin 2 ↪ Fin 6) (G : SimpleGraph (Fin 2)), PlanarG G ∧ G.Connected ∧
      6 ≤ Fintype.card (Fin 2) ^ 3 ∧ ∃ w, ∀ v, e v ≠ w := by
  refine ⟨⟨1, fun N _ hN => ?_⟩, order_single 6 3, Fin.castLEEmb (by norm_num), ⊤,
    planarG_of_card_lt _ (by simp), connected_top,
    by simp, 5, by decide⟩
  obtain rfl : N = 6 := hN
  refine ⟨Unit, 1, allTrueB 6, 0, fun _ _ _ _ => rfl, ?_, by omega, ?_⟩
  · have := lg_pos 6; omega
  · intro V _ _ _ e G inp _ _ hG
    rw [outB_allTrueB]
    refine ⟨univ_totalDom hG, ?_⟩
    have h1 := one_le_gammaTF hG
    have h2 : (Fintype.card V : ℝ) ≤ 6 := by
      have := Fintype.card_le_of_embedding e
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    rw [Finset.card_univ]
    show (Fintype.card V : ℝ) ≤ 6 * gammaTF G
    linarith

/-- For identifiers below `2` and `ε = 1` the hypotheses of `cds_theorem5_two_log` on the two cited
algorithms hold, and there is a network. -/
theorem two_log_nonvacuous :
    TotalDomLog Bool {2} 1 (1 + 1 / 6) (fun G => (gammaT G : ℝ)) ∧ OrderLog Bool {2} 1 ∧
    ∃ (_ : Fin 2 ↪ Fin 2) (G : SimpleGraph (Fin 2)), PlanarG G ∧ G.Connected ∧
      2 ≤ Fintype.card (Fin 2) ^ 1 := by
  refine ⟨⟨1, fun N _ hN => ?_⟩, order_single 2 1, Function.Embedding.refl _, ⊤,
    planarG_of_card_lt _ (by simp), connected_top, by simp⟩
  obtain rfl : N = 2 := hN
  refine ⟨Unit, 1, allTrueB 2, 0, fun _ _ _ _ => rfl, ?_, by omega, ?_⟩
  · have := lg_pos 2; omega
  · intro V _ _ _ e G inp _ hP hG
    obtain ⟨h1, -, h3⟩ := bounded_nonvacuous.2.2.2.1 V e G inp hP hG
    exact ⟨h1, h3⟩

end CdsRounds
