import Mathlib
import GsAdaptive.Count
import GsAdaptive.Scalars
import GsAdaptive.Learner

/-!
# Theorem A and Corollary B

* `wt_eq_of_card`: the `G(n, p)` weight of a graph depends only on its number of edges.
* `two_mul_card_edges`: for a `d`-regular graph, `2 · #edges = n · d`.
* `unif_le_cond`: under the uniform law on `d`-regular graphs, an event has probability at most
  its `G(n, p)` weight divided by the `G(n, p)` weight of the regular graphs.
* `RegEnumBound n d` (hypothesis): `G(n, p)` with `p = d/(n-1)` is `d`-regular with
  probability at least `(3 √d)^(-n) / 2`.
* `card_regGraphs_lower`: the lower bound on `ln #R_{n,d}` used with Corollary B.
* `theoremA`: under `RegEnumBound n d`, a uniform `d`-regular graph has some setting of
  nullity at least `s* = ⌈n √(c_d/d)⌉ + 1` with probability at most `exp (-n)`.
* `PauliOutcomeBound K` (hypothesis): every outcome of one copy in setting `(W, Y)` has
  probability at most `2^(nul G W Y) / 2^n`.
* `corollaryB`: every adaptive learner (a mixture of deterministic strategies with `N` copies)
  that identifies every `d`-regular graph with probability at least `2/3` satisfies
  `(2/3 - exp (-n)) · #R_{n,d} ≤ 2^((s* - 1) N)`.
* Non-vacuity: `regEnumBound_five_two` (the hypotheses of `theoremA` hold at `n = 5`, `d = 2`),
  `pauliOutcomeBound_uniform` (a kernel satisfying `PauliOutcomeBound`).
-/

namespace GsAdaptive

open Finset Real

variable {n : ℕ}

open Classical in
/-- Degree of `v`: present pairs containing `v`. -/
noncomputable def deg (G : Graph n) (v : Fin n) : ℕ :=
  (univ.filter fun e : Pair n => v ∈ e.1 ∧ G e = true).card

/-- `G` is `d`-regular. -/
def Regular (d : ℕ) (G : Graph n) : Prop := ∀ v, deg G v = d

open Classical in
/-- The `d`-regular graphs on `Fin n`. -/
noncomputable def regGraphs (n d : ℕ) : Finset (Graph n) := univ.filter (Regular d)

open Classical in
/-- Number of edges. -/
noncomputable def nedges (G : Graph n) : ℕ := (univ.filter fun e : Pair n => G e = true).card

theorem wt_eq_of_card (p : ℝ) (G : Graph n) :
    wt p G = p ^ nedges G * (1 - p) ^ (Fintype.card (Pair n) - nedges G) := by
  classical
  unfold wt nedges
  rw [prod_ite, prod_const, prod_const]
  congr 2
  rw [filter_not, card_sdiff_of_subset (filter_subset _ _), card_univ]

theorem card_mem_pair (e : Pair n) : (univ.filter fun v : Fin n => v ∈ e.1).card = 2 := by
  classical
  obtain ⟨z, hz⟩ := e
  induction z using Sym2.ind with
  | h a b =>
    have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hz
    have : (univ.filter fun v : Fin n => v ∈ s(a, b)) = {a, b} := by
      ext v; simp [Sym2.mem_iff]
    rw [this, card_pair hab]

theorem two_mul_card_edges (d : ℕ) (G : Graph n) (hG : Regular d G) :
    2 * nedges G = n * d := by
  classical
  have h1 : ∑ v : Fin n, deg G v = n * d := by
    rw [sum_congr rfl (fun v _ => hG v), sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have h2 : ∑ v : Fin n, deg G v = ∑ e ∈ univ.filter (fun e : Pair n => G e = true), 2 := by
    unfold deg
    simp_rw [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    by_cases he : G e = true
    · simp only [he, and_true, if_true]
      rw [← sum_filter, ← card_eq_sum_ones, card_mem_pair]
    · simp [he]
  rw [← h1, h2, sum_const, smul_eq_mul, mul_comm]
  rfl

theorem wt_regular_eq (p : ℝ) (d : ℕ) (G G' : Graph n) (hG : Regular d G) (hG' : Regular d G') :
    wt p G = wt p G' := by
  have : nedges G = nedges G' := by
    have h1 := two_mul_card_edges d G hG
    have h2 := two_mul_card_edges d G' hG'
    omega
  rw [wt_eq_of_card, wt_eq_of_card, this]

theorem unif_le_cond {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) (E : Finset (Graph n))
    (hR : 0 < ∑ G ∈ regGraphs n d, wt p G) :
    ((regGraphs n d ∩ E).card : ℝ) / (regGraphs n d).card ≤
      (∑ G ∈ E, wt p G) / ∑ G ∈ regGraphs n d, wt p G := by
  classical
  have hne : (regGraphs n d).Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h; rw [h, sum_empty] at hR; exact lt_irrefl _ hR
  obtain ⟨G₀, hG₀⟩ := hne
  have hreg : ∀ G ∈ regGraphs n d, wt p G = wt p G₀ := fun G hG =>
    wt_regular_eq p d G G₀ (mem_filter.1 hG).2 (mem_filter.1 hG₀).2
  have hw0 : 0 < wt p G₀ := by
    rw [wt_eq_of_card]; exact mul_pos (pow_pos hp0 _) (pow_pos (by linarith) _)
  have hsumR : ∑ G ∈ regGraphs n d, wt p G = (regGraphs n d).card * wt p G₀ := by
    rw [sum_congr rfl hreg, sum_const, nsmul_eq_mul]
  have hsumRE : ∑ G ∈ regGraphs n d ∩ E, wt p G = (regGraphs n d ∩ E).card * wt p G₀ := by
    rw [sum_congr rfl fun G hG => hreg G (mem_inter.1 hG).1, sum_const, nsmul_eq_mul]
  have hsub : ∑ G ∈ regGraphs n d ∩ E, wt p G ≤ ∑ G ∈ E, wt p G :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun G _ _ => wt_nonneg hp0.le hp1.le G)
  have hcard : (0 : ℝ) < (regGraphs n d).card := by
    have : 0 < (regGraphs n d).card := card_pos.2 ⟨G₀, hG₀⟩
    exact_mod_cast this
  rw [div_le_div_iff₀ hcard hR, hsumR]
  calc ((regGraphs n d ∩ E).card : ℝ) * ((regGraphs n d).card * wt p G₀)
      = (∑ G ∈ regGraphs n d ∩ E, wt p G) * (regGraphs n d).card := by rw [hsumRE]; ring
    _ ≤ (∑ G ∈ E, wt p G) * (regGraphs n d).card :=
        mul_le_mul_of_nonneg_right hsub hcard.le

/-- Hypothesis (consequence of the asymptotic enumeration of graphs with given degrees,
reference [3] of the README, Combinatorica 11 (1991), valid for `d = o(n^(1/2))` and large
`n`): `G(n, p)` with `p = d/(n - 1)` is `d`-regular with probability at least
`(3 √d)^(-n) / 2`. -/
def RegEnumBound (n d : ℕ) : Prop :=
  (1 / (3 * sqrt d)) ^ n / 2 ≤ ∑ G ∈ regGraphs n d, wt ((d : ℝ) / (n - 1)) G

/-- Under `RegEnumBound n d`, the number of `d`-regular graphs satisfies
`(3 √d)^(-n) / 2 ≤ #R_{n,d} · p^(nd/2)`, i.e. `ln #R_{n,d} ≥ (nd/2) ln(1/p) - n ln(3 √d) - ln 2`. -/
theorem card_regGraphs_lower (n d k : ℕ) (hn : 2 ≤ n) (hd : 1 ≤ d)
    (hp : (d : ℝ) / (n - 1) ≤ 1 / 2) (hk : 2 * k = n * d) (hMW : RegEnumBound n d) :
    (1 / (3 * sqrt d)) ^ n / 2 ≤ (regGraphs n d).card * ((d : ℝ) / (n - 1)) ^ k := by
  classical
  unfold RegEnumBound at hMW
  set p : ℝ := (d : ℝ) / (n - 1) with hpdef
  have hn1 : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hp0 : 0 < p := div_pos hdpos hn1
  have hL : 0 < (1 / (3 * sqrt (d : ℝ))) ^ n / 2 := by positivity
  obtain ⟨G₀, hG₀⟩ : (regGraphs n d).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, sum_empty] at hMW
    linarith
  have hreg : ∀ G ∈ regGraphs n d, wt p G = wt p G₀ := fun G hG =>
    wt_regular_eq p d G G₀ (mem_filter.1 hG).2 (mem_filter.1 hG₀).2
  have hk0 : nedges G₀ = k := by
    have := two_mul_card_edges d G₀ (mem_filter.1 hG₀).2
    omega
  have hw : wt p G₀ ≤ p ^ k := by
    rw [wt_eq_of_card, hk0]
    exact mul_le_of_le_one_right (pow_nonneg hp0.le _) (pow_le_one₀ (by linarith) (by linarith))
  calc (1 / (3 * sqrt (d : ℝ))) ^ n / 2 ≤ ∑ G ∈ regGraphs n d, wt p G := hMW
    _ = (regGraphs n d).card * wt p G₀ := by rw [sum_congr rfl hreg, sum_const, nsmul_eq_mul]
    _ ≤ (regGraphs n d).card * p ^ k := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)

/-- `s* = ⌈n √(c_d/d)⌉ + 1`. -/
noncomputable def sstar (n d : ℕ) : ℕ := ⌈(n : ℝ) * sqrt (cd d / d)⌉₊ + 1

theorem theoremA (n d : ℕ) (hn : 2 ≤ n) (hd : 1 ≤ d) (hp : (d : ℝ) / (n - 1) ≤ 1 / 2)
    (hMW : RegEnumBound n d) :
    ((regGraphs n d ∩ bigNul n (sstar n d)).card : ℝ) / (regGraphs n d).card ≤ exp (-n) := by
  set p : ℝ := (d : ℝ) / (n - 1) with hpdef
  have hn1 : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hp0 : 0 < p := div_pos hdpos hn1
  have hsq : 0 < 3 * sqrt (d : ℝ) := by positivity
  have hL : 0 < (1 / (3 * sqrt (d : ℝ))) ^ n / 2 := by positivity
  have hR : 0 < ∑ G ∈ regGraphs n d, wt p G := lt_of_lt_of_le hL hMW
  have hs : (n : ℝ) * sqrt (cd d / d) + 1 ≤ (sstar n d : ℝ) := by
    unfold sstar; push_cast; linarith [Nat.le_ceil ((n : ℝ) * sqrt (cd d / d))]
  have hF := failure_bound n d hn hd hp (sstar n d) hs
  have hG := gnp_nul_bound (n := n) hp0.le hp (sstar n d)
  calc ((regGraphs n d ∩ bigNul n (sstar n d)).card : ℝ) / (regGraphs n d).card
      ≤ (∑ G ∈ bigNul n (sstar n d), wt p G) / ∑ G ∈ regGraphs n d, wt p G :=
        unif_le_cond hp0 (by linarith) d _ hR
    _ ≤ (3 ^ n * ((n.choose (sstar n d) : ℕ) : ℝ) * (1 - p) ^ ((sstar n d).choose 2)) /
          ((1 / (3 * sqrt (d : ℝ))) ^ n / 2) := by
        apply div_le_div₀ (mul_nonneg (by positivity) (pow_nonneg (by linarith) _)) hG hL hMW
    _ = 2 * 3 ^ n * (n.choose (sstar n d) : ℝ) * (3 * sqrt d) ^ n *
          (1 - p) ^ ((sstar n d).choose 2) := by
        rw [one_div, inv_pow, div_div_eq_mul_div, div_inv_eq_mul]; ring
    _ ≤ exp (-n) := hF

/-- Hypothesis (from the stabilizer description of graph-state measurements,
[1, Lemma 4] of the README, arXiv:2611.16456): measuring one copy of `|G⟩` in the setting
`(W, Y)` gives an outcome uniform on an affine subspace of dimension `n - nul G W Y`; in
particular every outcome has probability at most `2^(nul G W Y) / 2^n`. -/
def PauliOutcomeBound (K : Graph n → Finset (Fin n) × Finset (Fin n) → (Fin n → ZMod 2) → ℝ) :
    Prop :=
  (∀ G σ o, 0 ≤ K G σ o) ∧ (∀ G σ, ∑ o, K G σ o ≤ 1) ∧
    ∀ G σ o, K G σ o ≤ 2 ^ (nul G σ.1 σ.2) / 2 ^ n

theorem corollaryB (n d : ℕ) (hn : 2 ≤ n) (hd : 1 ≤ d) (hp : (d : ℝ) / (n - 1) ≤ 1 / 2)
    (hMW : RegEnumBound n d)
    (K : Graph n → Finset (Fin n) × Finset (Fin n) → (Fin n → ZMod 2) → ℝ)
    (hK : PauliOutcomeBound K) {N : ℕ} {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ)
    (hμ0 : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1)
    (Ls : Ω → Strat (Graph n) (Finset (Fin n) × Finset (Fin n)) (Fin n → ZMod 2) N)
    (hsucc : ∀ G ∈ regGraphs n d, (2 : ℝ) / 3 ≤ ∑ ω, μ ω * succ K G (Ls ω)) :
    (2 / 3 - exp (-n)) * (regGraphs n d).card ≤ (2 : ℝ) ^ ((sstar n d - 1) * N) := by
  classical
  obtain ⟨hK0, hK1, hK2⟩ := hK
  set s := sstar n d
  let good : Finset (Graph n) := univ.filter fun G => ∀ W Y : Finset (Fin n), nul G W Y < s
  have hs1 : 1 ≤ s := by unfold s sstar; omega
  have hc : ∀ G ∈ good, ∀ σ o, K G σ o ≤ 2 ^ (s - 1) / 2 ^ n := by
    intro G hG σ o
    have hlt := (mem_filter.1 hG).2 σ.1 σ.2
    calc K G σ o ≤ 2 ^ (nul G σ.1 σ.2) / 2 ^ n := hK2 G σ o
      _ ≤ 2 ^ (s - 1) / 2 ^ n := by
          gcongr
          · norm_num
          · omega
  have hcardO : (Fintype.card (Fin n → ZMod 2) : ℝ) = 2 ^ n := by
    simp [Fintype.card_fun, ZMod.card]
  have hLB := learner_bound K hK0 hK1 good (regGraphs n d) (2 ^ (s - 1) / 2 ^ n)
    (by positivity) hc μ hμ0 hμ1 Ls (2 / 3) hsucc
  rw [hcardO, div_mul_cancel₀ _ (by positivity)] at hLB
  have hbad : (regGraphs n d \ good) ⊆ regGraphs n d ∩ bigNul n s := by
    intro G hG
    obtain ⟨hR, hng⟩ := mem_sdiff.1 hG
    refine mem_inter.2 ⟨hR, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    by_contra h
    push_neg at h
    exact hng (mem_filter.2 ⟨mem_univ _, h⟩)
  have hA := theoremA n d hn hd hp hMW
  have hRpos : (0 : ℝ) ≤ (regGraphs n d).card := Nat.cast_nonneg _
  have hbad' : ((regGraphs n d \ good).card : ℝ) ≤ exp (-n) * (regGraphs n d).card := by
    have h1 : ((regGraphs n d \ good).card : ℝ) ≤ (regGraphs n d ∩ bigNul n s).card := by
      exact_mod_cast card_le_card hbad
    rcases (Nat.cast_nonneg (regGraphs n d).card : (0 : ℝ) ≤ _).eq_or_lt with h0 | h0
    · have : (regGraphs n d ∩ bigNul n s).card = 0 := by
        have : (regGraphs n d).card = 0 := by exact_mod_cast h0.symm
        exact Nat.eq_zero_of_le_zero
          (this ▸ card_le_card inter_subset_left)
      rw [this] at h1; push_cast at h1; linarith [mul_nonneg (exp_pos (-(n : ℝ))).le hRpos]
    · rw [div_le_iff₀ h0] at hA; linarith
  rw [← pow_mul] at hLB
  linarith

/-- Non-vacuity: the hypotheses of `theoremA` hold at `n = 5`, `d = 2` (a single 5-cycle
already carries enough weight). -/
theorem regEnumBound_five_two :
    (2 : ℕ) ≤ 5 ∧ 1 ≤ (2 : ℕ) ∧ ((2 : ℕ) : ℝ) / ((5 : ℕ) - 1) ≤ 1 / 2 ∧ RegEnumBound 5 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  classical
  -- the 5-cycle 0-1-2-3-4-0
  let C : Graph 5 := fun e => decide (e.1 ∈ ({s(0,1), s(1,2), s(2,3), s(3,4), s(4,0)} :
    Finset (Sym2 (Fin 5))))
  have hC : C ∈ regGraphs 5 2 := by
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    intro v; unfold deg; revert v; decide
  have hw : wt (((2 : ℕ) : ℝ) / ((5 : ℕ) - 1)) C = (1 / 2) ^ 10 := by
    rw [wt_eq_of_card]
    have h1 : nedges C = 5 := by unfold nedges; decide
    have h2 : Fintype.card (Pair 5) = 10 := by decide
    rw [h1, h2]; norm_num
  have hsq : (1.4 : ℝ) ≤ sqrt ((2 : ℕ) : ℝ) := by
    rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
  unfold RegEnumBound
  calc (1 / (3 * sqrt ((2 : ℕ) : ℝ))) ^ 5 / 2 ≤ (1 / (3 * 1.4)) ^ 5 / 2 := by
        gcongr
    _ ≤ (1 / 2) ^ 10 := by norm_num
    _ = wt (((2 : ℕ) : ℝ) / ((5 : ℕ) - 1)) C := hw.symm
    _ ≤ ∑ G ∈ regGraphs 5 2, wt (((2 : ℕ) : ℝ) / ((5 : ℕ) - 1)) G :=
        single_le_sum (fun G _ => wt_nonneg (by norm_num) (by norm_num) G) hC

/-- Non-vacuity: the uniform kernel satisfies `PauliOutcomeBound`. -/
theorem pauliOutcomeBound_uniform :
    PauliOutcomeBound (n := n) (fun _ _ _ => (1 : ℝ) / 2 ^ n) := by
  refine ⟨fun _ _ _ => by positivity, fun _ _ => ?_, fun G σ o => ?_⟩
  · simp [Fintype.card_fun, ZMod.card]
  · rw [div_le_div_iff_of_pos_right (by positivity)]
    exact one_le_pow₀ (by norm_num)

end GsAdaptive
