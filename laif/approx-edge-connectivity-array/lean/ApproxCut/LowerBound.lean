import ApproxCut.ArrayModel
import ApproxCut.Separation

/-! # Approximate edge connectivity lower bound (Theorem 2)

For two promised values `2w` and `2(w + Δ)`, the approximation intervals are disjoint
when `Δ > 3 ε w` and `ε ≤ 1/3`. Using the four-clique simple graph family and the
polynomial degree bound for `T`-query quantum algorithms, together with the
approximate counting degree lower bound (`ApproxCountDegree`), any bounded-error
quantum algorithm computing a `(1 ± ε)`-approximation of `λ` on `n`-vertex simple
graphs with `λ ∈ [L, 4L]` (`n` a multiple of 4, `n ≥ 80`, `0 < ε ≤ 1/3`, `2/ε ≤ L ≤ n/16`)
makes `Ω(n / (ε √L))` queries, and in particular `Ω(n / √ε)` queries for `ε ≥ 32/n`.
-/

open Finset

namespace RowApproxCut

/-- Polynomial degree lower bound for approximate Hamming-weight separation with constant `c`
([12, Section 4]; [13, Theorem 1.1]): any bounded multilinear polynomial
of degree at most `D` on `N` bits separating Hamming weight `w` from `w + Δ` (with `2w + Δ ≤ N`,
so `w` is at least as far from `N/2` as `w + Δ`) has `D ≥ c √(w(N - w)) / Δ`. -/
def ApproxCountDegreeWith (c : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (w Δ D : ℕ) (R : (ι → Bool) → ℝ),
    1 ≤ w → 1 ≤ Δ → 2 * w + Δ ≤ Fintype.card ι → IsJuntaSum D R →
    (∀ x, 0 ≤ R x ∧ R x ≤ 1) →
    (∀ x : ι → Bool, (∑ e, ind (x e)) = w → 2 / 3 ≤ R x) →
    (∀ x : ι → Bool, (∑ e, ind (x e)) = w + Δ → R x ≤ 1 / 3) →
    c * Real.sqrt ((w : ℝ) * ((Fintype.card ι : ℝ) - w)) / Δ ≤ D

/-- Approximate counting polynomial degree bound ([13, Theorem 1.1]) for some positive constant. -/
def ApproxCountDegree : Prop := ∃ c : ℝ, 0 < c ∧ ApproxCountDegreeWith c

/-- Construct a bitstring on `Cell t` of exact Hamming weight `k ≤ t * t`. -/
noncomputable def bitstringOfWeight (t : ℕ) [NeZero t] (k : ℕ) : Cell t → Bool :=
  fun c => decide ((Fintype.equivFin (Cell t) c).1 < k)

theorem wtX_bitstringOfWeight (t : ℕ) [NeZero t] {k : ℕ} (hk : k ≤ t * t) :
    wtX (bitstringOfWeight t k) = k := by
  unfold wtX bitstringOfWeight
  have hcard : Fintype.card (Cell t) = t * t := by simp [ZMod.card]
  rw [← (Fintype.equivFin (Cell t)).symm.sum_comp]
  have hsimp : ∀ i : Fin (Fintype.card (Cell t)),
      ind (decide (((Fintype.equivFin (Cell t)) ((Fintype.equivFin (Cell t)).symm i)).1 < k)) =
        if i.1 < k then 1 else 0 := by
    intro i; simp [ind]
  simp only [hsimp, Finset.sum_boole]
  have hk' : k ≤ Fintype.card (Cell t) := by omega
  have hcard_eq : (Finset.univ.filter (fun i : Fin (Fintype.card (Cell t)) => i.1 < k)).card = k := by
    rw [← Fintype.card_fin k]
    refine Finset.card_eq_of_bijective
      (fun j hj => ⟨j, lt_of_lt_of_le hj (by simpa using hk')⟩)
      (fun a ha => by
        rw [Finset.mem_filter] at ha
        exact ⟨a.1, ha.2, Fin.ext rfl⟩)
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
      (fun i j _ _ h => by simpa using congrArg Fin.val h)
  simpa using hcard_eq

/-- Core separation reduction: a `T`-query algorithm approximating `λ` within `1 ± ε`
for `λ ∈ [L, 4L]` gives a degree `2T` polynomial separating Hamming weights `w` and `w + Δ`. -/
theorem degree_from_approx_algorithm {c : ℝ} (hc0 : 0 < c) (hdeg : ApproxCountDegreeWith c)
    (t : ℕ) (ht : 20 ≤ t) {T : ℕ} {S : Type} [Fintype S] [DecidableEq S]
    (q : SimpleQAlg (Vx t) T S) {ε L : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 3)
    (hL1 : 2 / ε ≤ L) (hL2 : L ≤ ((4 * t : ℕ) : ℝ) / 16)
    (hq : letI : NeZero t := ⟨by omega⟩; q.ComputesApprox (by rw [card_vx]; omega) ε L) :
    (c / (40 * Real.sqrt 2)) * (((4 * t : ℕ) : ℝ) / (ε * Real.sqrt L)) ≤ T := by
  haveI : NeZero t := ⟨by omega⟩
  have hVt : 2 ≤ Fintype.card (Vx t) := by rw [card_vx]; omega
  set w : ℕ := Nat.ceil (L / 2) with hw_def
  set Δ : ℕ := Nat.ceil (3 * ε * (w : ℝ)) + 1 with hΔ_def
  have hL6 : 6 ≤ L := by
    have h1 : (2 : ℝ) / (1 / 3) ≤ 2 / ε := div_le_div_of_nonneg_left (by norm_num) hε0 hε1
    linarith
  have hw_ge : L / 2 ≤ (w : ℝ) := Nat.le_ceil (L / 2)
  have hw_lt : (w : ℝ) < L / 2 + 1 := Nat.ceil_lt_add_one (by linarith)
  have hw_ge3 : 3 ≤ (w : ℝ) := by linarith
  have hw1 : 1 ≤ w := by
    have : (1 : ℝ) ≤ (w : ℝ) := by linarith
    exact_mod_cast this
  have hew : 1 ≤ ε * (w : ℝ) := by
    have h2 : 1 / ε ≤ L / 2 := by
      have : (2 / ε) / 2 = 1 / ε := by ring
      linarith
    have h3 : 1 / ε ≤ (w : ℝ) := le_trans h2 hw_ge
    calc (1 : ℝ) = ε * (1 / ε) := by field_simp
      _ ≤ ε * (w : ℝ) := mul_le_mul_of_nonneg_left h3 hε0.le
  have hΔ_gt : 3 * ε * (w : ℝ) < (Δ : ℝ) := by
    have h1 : 3 * ε * (w : ℝ) ≤ Nat.ceil (3 * ε * (w : ℝ)) := Nat.le_ceil _
    have h2 : (Δ : ℝ) = (Nat.ceil (3 * ε * (w : ℝ)) : ℝ) + 1 := by simp [hΔ_def]
    linarith
  have hΔ_le : (Δ : ℝ) ≤ 5 * ε * (w : ℝ) := by
    have h0 : 0 ≤ 3 * ε * (w : ℝ) := by positivity
    have h1 : (Nat.ceil (3 * ε * (w : ℝ)) : ℝ) < 3 * ε * (w : ℝ) + 1 := Nat.ceil_lt_add_one h0
    have h2 : (Δ : ℝ) = (Nat.ceil (3 * ε * (w : ℝ)) : ℝ) + 1 := by simp [hΔ_def]
    linarith
  have hΔ_le_w : (Δ : ℝ) ≤ 5 * (w : ℝ) / 3 := by
    have : 5 * ε * (w : ℝ) ≤ 5 * (1 / 3) * (w : ℝ) := by
      gcongr
    linarith
  have hΔ1 : 1 ≤ Δ := by simp [hΔ_def]
  have ht_real : (20 : ℝ) ≤ t := by exact_mod_cast ht
  have hL_le_t4 : L ≤ (t : ℝ) / 4 := by
    have : ((4 * t : ℕ) : ℝ) / 16 = (t : ℝ) / 4 := by push_cast; ring
    linarith
  have hw_le_t8 : (w : ℝ) < (t : ℝ) / 8 + 1 := by linarith
  have hbound_real : (2 * ((w : ℝ) + Δ)) ≤ (t : ℝ) - 1 := by
    have h1 : 2 * ((w : ℝ) + Δ) ≤ 16 / 3 * (w : ℝ) := by linarith
    have h2 : 16 / 3 * (w : ℝ) < 16 / 3 * ((t : ℝ) / 8 + 1) := by linarith
    have h3 : 16 / 3 * ((t : ℝ) / 8 + 1) ≤ (t : ℝ) - 1 := by linarith
    linarith
  have hbound_nat : 2 * (w + Δ) ≤ t - 1 := by
    have h1 : ((2 * (w + Δ) : ℕ) : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by
      have ht1 : 1 ≤ t := by omega
      rw [Nat.cast_sub ht1]
      push_cast
      exact hbound_real
    exact_mod_cast h1
  have h2wt_le : 2 * (w + Δ) ≤ t * t := by
    have h1 : t - 1 ≤ t * t := le_trans (Nat.sub_le t 1) (Nat.le_mul_self t)
    omega
  have h2w_le1 : 2 * w ≤ t - 1 := by omega
  have h2w_le2 : 2 * w ≤ t * t := by omega
  have hN_card : Fintype.card (Cell t) = t * t := by simp [ZMod.card]
  have h2wΔ_card : 2 * w + Δ ≤ Fintype.card (Cell t) := by
    rw [hN_card]
    omega
  have hL_w : L ≤ 2 * (w : ℝ) ∧ 2 * (w : ℝ) ≤ 4 * L := by
    constructor <;> linarith
  have hL_wΔ : L ≤ 2 * ((w + Δ : ℕ) : ℝ) ∧ 2 * ((w + Δ : ℕ) : ℝ) ≤ 4 * L := by
    push_cast
    constructor
    · linarith
    · have h1 : 2 * ((w : ℝ) + Δ) ≤ 16 / 3 * (w : ℝ) := by linarith
      have h2 : 16 / 3 * (w : ℝ) < 16 / 3 * (L / 2 + 1) := by linarith
      have h3 : 16 / 3 * (L / 2 + 1) ≤ 4 * L := by linarith
      linarith
  let P : ℝ → Prop := fun z => z ≤ (1 + ε) * (2 * (w : ℝ))
  have hsep : (1 + ε) * (2 * (w : ℝ)) < (1 - ε) * (2 * ((w + Δ : ℕ) : ℝ)) := by
    push_cast
    exact approximation_intervals_separate hε0 hε1 (by linarith) hΔ_gt
  have hjunta : IsJuntaSum (2 * T) (fun x => q.prob (famArr x) P) :=
    q.isJuntaSum_prob (fun x => famArr x) famLoc (fun p x y h => famLoc_spec p x y h) P
  have hprob_w : ∀ x : Cell t → Bool, (∑ e, ind (x e)) = w →
      2 / 3 ≤ q.prob (famArr x) P := by
    intro x hx
    have hwx : wtX x = w := hx
    have hmc : simpleMinCut (famGraph x) hVt = 2 * w := by
      have := fam_minCut_eq (by omega) x (by rw [hwx]; exact h2w_le1) (by rw [hwx]; exact h2w_le2)
      rw [hwx] at this
      exact this
    have hcomp := hq (famGraph x) (famArr x) (famArr_represents x)
      (by rw [hmc]; exact_mod_cast hL_w.1) (by rw [hmc]; exact_mod_cast hL_w.2)
    refine hcomp.trans (q.prob_mono _ _ _ ?_)
    intro z hz
    rw [hmc] at hz
    push_cast at hz
    exact hz.2
  have hprob_wΔ : ∀ x : Cell t → Bool, (∑ e, ind (x e)) = w + Δ →
      q.prob (famArr x) P ≤ 1 / 3 := by
    intro x hx
    have hwx : wtX x = w + Δ := hx
    have hmc : simpleMinCut (famGraph x) hVt = 2 * (w + Δ) := by
      have := fam_minCut_eq (by omega) x (by rw [hwx]; exact hbound_nat) (by rw [hwx]; exact h2wt_le)
      rw [hwx] at this
      exact this
    have hcomp := hq (famGraph x) (famArr x) (famArr_represents x)
      (by rw [hmc]; exact_mod_cast hL_wΔ.1) (by rw [hmc]; exact_mod_cast hL_wΔ.2)
    have hadd := q.prob_add_le (famArr x) P
      (fun z => (1 - ε) * (simpleMinCut (famGraph x) hVt : ℝ) ≤ z ∧
        z ≤ (1 + ε) * (simpleMinCut (famGraph x) hVt : ℝ))
      (by
        intro z hz1 hz2
        rw [hmc] at hz2
        have hsep' : (1 + ε) * (2 * (w : ℝ)) < (1 - ε) * (2 * ((w : ℝ) + (Δ : ℝ))) := by
          push_cast at hsep; exact hsep
        push_cast at hz2
        exact separated_values_have_disjoint_outputs hz1 hz2.1 hsep')
    linarith
  have hdeg_bound := hdeg (Cell t) w Δ (2 * T) (fun x => q.prob (famArr x) P)
    hw1 hΔ1 h2wΔ_card hjunta (fun x => ⟨q.prob_nonneg _ _, q.prob_le_one _ _⟩)
    hprob_w hprob_wΔ
  rw [hN_card] at hdeg_bound
  have hw_le_L : (w : ℝ) ≤ L := by linarith
  have hN_half : ((t * t : ℕ) : ℝ) / 2 ≤ ((t * t : ℕ) : ℝ) - w := by
    have h1 : 2 * w ≤ t * t := h2w_le2
    have h2 : (2 : ℝ) * w ≤ ((t * t : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  have hw_pos : (0 : ℝ) < w := by linarith
  have hL_pos : (0 : ℝ) < L := by linarith
  have hΔ_pos : (0 : ℝ) < Δ := by exact_mod_cast hΔ1
  have hsq_direct : ((t : ℝ) * Real.sqrt w) / Real.sqrt 2 ≤
      Real.sqrt ((w : ℝ) * (((t * t : ℕ) : ℝ) - w)) := by
    apply Real.le_sqrt_of_sq_le
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqw : Real.sqrt w ^ 2 = w := Real.sq_sqrt hw_pos.le
    rw [div_pow, mul_pow, hsq2, hsqw]
    have h1 : ((t : ℝ) ^ 2 * w) / 2 = (w : ℝ) * (((t * t : ℕ) : ℝ) / 2) := by
      push_cast; ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left hN_half hw_pos.le
  have hquot : (t : ℝ) / (5 * Real.sqrt 2 * ε * Real.sqrt L) ≤
      Real.sqrt ((w : ℝ) * (((t * t : ℕ) : ℝ) - w)) / (Δ : ℝ) := by
    have hsqrt_le : Real.sqrt w ≤ Real.sqrt L := Real.sqrt_le_sqrt hw_le_L
    have hsqrt_w_pos : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw_pos
    have h1 : (t : ℝ) / (5 * Real.sqrt 2 * ε * Real.sqrt L) ≤
        (t : ℝ) / (5 * Real.sqrt 2 * ε * Real.sqrt w) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      gcongr
    have h2 : (t : ℝ) / (5 * Real.sqrt 2 * ε * Real.sqrt w) =
        ((t : ℝ) * Real.sqrt w / Real.sqrt 2) / (5 * ε * (w : ℝ)) := by
      have hsqw : Real.sqrt w * Real.sqrt w = w := Real.mul_self_sqrt hw_pos.le
      have hw_ne : Real.sqrt w ≠ 0 := hsqrt_w_pos.ne'
      have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      calc (t : ℝ) / (5 * Real.sqrt 2 * ε * Real.sqrt w)
          = ((t : ℝ) * Real.sqrt w / Real.sqrt 2) / (5 * ε * (Real.sqrt w * Real.sqrt w)) := by
            field_simp
        _ = ((t : ℝ) * Real.sqrt w / Real.sqrt 2) / (5 * ε * (w : ℝ)) := by rw [hsqw]
    have h3 : ((t : ℝ) * Real.sqrt w / Real.sqrt 2) / (5 * ε * (w : ℝ)) ≤
        Real.sqrt ((w : ℝ) * (((t * t : ℕ) : ℝ) - w)) / (Δ : ℝ) := by
      exact div_le_div₀ (by positivity) hsq_direct hΔ_pos hΔ_le
    linarith
  have hcomb : c * ((t : ℝ) / (5 * Real.sqrt 2 * ε * Real.sqrt L)) ≤ ((2 * T : ℕ) : ℝ) := by
    calc c * ((t : ℝ) / (5 * Real.sqrt 2 * ε * Real.sqrt L))
        ≤ c * (Real.sqrt ((w : ℝ) * (((t * t : ℕ) : ℝ) - w)) / (Δ : ℝ)) :=
          mul_le_mul_of_nonneg_left hquot hc0.le
      _ = c * Real.sqrt ((w : ℝ) * (((t * t : ℕ) : ℝ) - w)) / (Δ : ℝ) := by ring
      _ ≤ ((2 * T : ℕ) : ℝ) := hdeg_bound
  have hrewrite : (c / (40 * Real.sqrt 2)) * (((4 * t : ℕ) : ℝ) / (ε * Real.sqrt L)) =
      (c * ((t : ℝ) / (5 * Real.sqrt 2 * ε * Real.sqrt L))) / 2 := by
    push_cast
    ring
  rw [hrewrite]
  push_cast at hcomb
  linarith

/-- **Theorem 2 (lower bound in `ε` and `L`).**
Let `n = 4 * t` with `n ≥ 80`, `0 < ε ≤ 1/3`, and `2 / ε ≤ L ≤ n / 16`.
On simple graphs with `n` vertices and `λ ∈ [L, 4L]`, any `T`-query quantum algorithm
in the adjacency array model outputting a `(1 ± ε)`-approximation of `λ` with probability
at least `2/3` satisfies `T ≥ c * n / (ε √L)`. -/
theorem approx_edge_connectivity_lower_bound (hc : ApproxCountDegree) :
    ∃ c : ℝ, 0 < c ∧ ∀ (t T : ℕ) (S : Type) [Fintype S] [DecidableEq S]
      (q : SimpleQAlg (Vx t) T S) (ε L : ℝ) (ht : 80 ≤ 4 * t),
      0 < ε → ε ≤ 1 / 3 → 2 / ε ≤ L → L ≤ ((4 * t : ℕ) : ℝ) / 16 →
      (letI : NeZero t := ⟨by omega⟩; q.ComputesApprox (by rw [card_vx]; omega) ε L) →
      c * (((4 * t : ℕ) : ℝ) / (ε * Real.sqrt L)) ≤ T := by
  obtain ⟨c, hc0, hc1⟩ := hc
  refine ⟨c / (40 * Real.sqrt 2), by positivity, ?_⟩
  intro t T S _ _ q ε L ht hε0 hε1 hL1 hL2 hq
  exact degree_from_approx_algorithm hc0 hc1 t (by omega) q hε0 hε1 hL1 hL2 hq

/-- **Theorem 2 (corollary for `L = 2 / ε`).**
When `32 / n ≤ ε ≤ 1/3` with `n = 4 * t ≥ 80`, any bounded-error quantum algorithm
that `(1 ± ε)`-approximates `λ` on simple `n`-vertex graphs with `λ ∈ [2/ε, 8/ε]`
makes `Ω(n / √ε)` adjacency array queries. -/
theorem approx_edge_connectivity_lower_bound_eps (hc : ApproxCountDegree) :
    ∃ c : ℝ, 0 < c ∧ ∀ (t T : ℕ) (S : Type) [Fintype S] [DecidableEq S]
      (q : SimpleQAlg (Vx t) T S) (ε : ℝ) (ht : 80 ≤ 4 * t),
      32 / ((4 * t : ℕ) : ℝ) ≤ ε → ε ≤ 1 / 3 →
      (letI : NeZero t := ⟨by omega⟩; q.ComputesApprox (by rw [card_vx]; omega) ε (2 / ε)) →
      c * (((4 * t : ℕ) : ℝ) / Real.sqrt ε) ≤ T := by
  obtain ⟨c, hc0, hmain⟩ := approx_edge_connectivity_lower_bound hc
  refine ⟨c / Real.sqrt 2, by positivity, ?_⟩
  intro t T S _ _ q ε ht hε_lb hε_ub hq
  have hn_pos : (0 : ℝ) < ((4 * t : ℕ) : ℝ) := by
    have : 0 < 4 * t := by omega
    exact_mod_cast this
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε_lb
  have hL2 : 2 / ε ≤ ((4 * t : ℕ) : ℝ) / 16 := by
    rw [div_le_div_iff₀ hε0 (by norm_num)]
    rw [div_le_iff₀ hn_pos] at hε_lb
    linarith
  have hb := hmain t T S q ε (2 / ε) ht hε0 hε_ub le_rfl hL2 hq
  have hrew : (c / Real.sqrt 2) * (((4 * t : ℕ) : ℝ) / Real.sqrt ε) =
      c * (((4 * t : ℕ) : ℝ) / (ε * Real.sqrt (2 / ε))) := by
    have hsq : Real.sqrt (2 / ε) = Real.sqrt 2 / Real.sqrt ε := Real.sqrt_div (by norm_num) ε
    have hsq_eps : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε0.le
    have hne1 : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε0).ne'
    have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [hsq]
    calc (c / Real.sqrt 2) * (((4 * t : ℕ) : ℝ) / Real.sqrt ε)
        = c * (((4 * t : ℕ) : ℝ) / ((Real.sqrt ε * Real.sqrt ε) * (Real.sqrt 2 / Real.sqrt ε))) := by
          field_simp
      _ = c * (((4 * t : ℕ) : ℝ) / (ε * (Real.sqrt 2 / Real.sqrt ε))) := by rw [hsq_eps]
  rw [hrew]
  exact hb

/-! ## Non-vacuity of Theorem 2 -/

/-- The hypothesis `ApproxCountDegreeWith` is non-trivial: it fails for constant `c = 2`. -/
theorem not_approxCountDegreeWith_two : ¬ ApproxCountDegreeWith 2 := by
  intro h
  let R : (Fin 12 → Bool) → ℝ := fun x => ∑ e : Fin 12, (1 / 12 : ℝ) * (1 - ind (x e))
  have hJ : IsJuntaSum 1 R :=
    ⟨Fin 12, inferInstance, fun e => {e}, fun e x => (1 / 12 : ℝ) * (1 - ind (x e)),
      fun e => ⟨by simp, fun x y hxy => by dsimp only; rw [hxy e (mem_singleton_self e)]⟩,
      fun x => rfl⟩
  have hbound : ∀ x : Fin 12 → Bool, 0 ≤ R x ∧ R x ≤ 1 := by
    intro x
    have hterm0 : ∀ e : Fin 12, 0 ≤ (1 / 12 : ℝ) * (1 - ind (x e)) := fun e => by
      have : (ind (x e) : ℝ) ≤ 1 := by cases x e <;> norm_num [ind]
      linarith
    have hterm1 : ∀ e : Fin 12, (1 / 12 : ℝ) * (1 - ind (x e)) ≤ 1 / 12 := fun e => by
      have : (0 : ℝ) ≤ ind (x e) := by cases x e <;> norm_num [ind]
      linarith
    refine ⟨Finset.sum_nonneg fun e _ => hterm0 e, ?_⟩
    calc R x = ∑ e : Fin 12, (1 / 12 : ℝ) * (1 - ind (x e)) := rfl
      _ ≤ ∑ _e : Fin 12, (1 / 12 : ℝ) := Finset.sum_le_sum fun e _ => hterm1 e
      _ = 1 := by norm_num
  have hRsum : ∀ x : Fin 12 → Bool, R x = 1 - ((∑ e : Fin 12, ind (x e) : ℕ) : ℝ) / 12 := by
    intro x
    dsimp [R]
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Finset.mul_sum]
    push_cast
    ring
  have hb := h (Fin 12) 4 4 1 R (by norm_num) (by norm_num) (by simp) hJ hbound
    (fun x hx => by rw [hRsum, hx]; norm_num)
    (fun x hx => by rw [hRsum, hx]; norm_num)
  have hcard : Fintype.card (Fin 12) = 12 := by simp
  rw [hcard] at hb
  push_cast at hb
  have hsqrt : Real.sqrt ((4 : ℝ) * ((12 : ℝ) - 4)) = 4 * Real.sqrt 2 := by
    rw [show (4 : ℝ) * ((12 : ℝ) - 4) = 4 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  rw [hsqrt] at hb
  have hs : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  nlinarith

/-- Concrete parameters satisfy all preconditions of Theorem 2 (`n = 96`, `ε = 1/3`, `L = 6`),
and a `0`-query quantum algorithm cannot satisfy `ComputesApprox` on this instance. -/
theorem lower_bound_nonvacuous :
    (∃ (t : ℕ) (ε L : ℝ), 80 ≤ 4 * t ∧ 0 < ε ∧ ε ≤ 1 / 3 ∧ 2 / ε ≤ L ∧
      L ≤ ((4 * t : ℕ) : ℝ) / 16) ∧
    (∀ (S : Type) [Fintype S] [DecidableEq S] (q : SimpleQAlg (Vx 24) 0 S),
      ¬ q.ComputesApprox (by rw [card_vx]; norm_num) (1 / 3) 6) := by
  refine ⟨⟨24, 1 / 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  intro S _ _ q hq
  let x₁ : Cell 24 → Bool := bitstringOfWeight 24 3
  let x₂ : Cell 24 → Bool := bitstringOfWeight 24 7
  have hwt1 : wtX x₁ = 3 := wtX_bitstringOfWeight 24 (by norm_num)
  have hwt2 : wtX x₂ = 7 := wtX_bitstringOfWeight 24 (by norm_num)
  have hVt : 2 ≤ Fintype.card (Vx 24) := by rw [card_vx]; norm_num
  have hmc1 : simpleMinCut (famGraph x₁) hVt = 6 := by
    have := fam_minCut_eq (t := 24) (by norm_num) x₁ (by rw [hwt1]; norm_num) (by rw [hwt1]; norm_num)
    rw [hwt1] at this; exact this
  have hmc2 : simpleMinCut (famGraph x₂) hVt = 14 := by
    have := fam_minCut_eq (t := 24) (by norm_num) x₂ (by rw [hwt2]; norm_num) (by rw [hwt2]; norm_num)
    rw [hwt2] at this; exact this
  have hp1 := hq (famGraph x₁) (famArr x₁) (famArr_represents x₁)
    (by rw [hmc1]; norm_num) (by rw [hmc1]; norm_num)
  have hp2 := hq (famGraph x₂) (famArr x₂) (famArr_represents x₂)
    (by rw [hmc2]; norm_num) (by rw [hmc2]; norm_num)
  have heq_state : ∀ s : S, q.state (famArr x₁) 0 le_rfl s = q.state (famArr x₂) 0 le_rfl s := by
    intro s; rfl
  let P₁ : ℝ → Prop := fun z =>
    (1 - (1 / 3 : ℝ)) * (simpleMinCut (famGraph x₁) hVt : ℝ) ≤ z ∧
    z ≤ (1 + (1 / 3 : ℝ)) * (simpleMinCut (famGraph x₁) hVt : ℝ)
  let P₂ : ℝ → Prop := fun z =>
    (1 - (1 / 3 : ℝ)) * (simpleMinCut (famGraph x₂) hVt : ℝ) ≤ z ∧
    z ≤ (1 + (1 / 3 : ℝ)) * (simpleMinCut (famGraph x₂) hVt : ℝ)
  have hp2' : 2 / 3 ≤ q.prob (famArr x₁) P₂ := by
    have hpeq : q.prob (famArr x₁) P₂ = q.prob (famArr x₂) P₂ := by
      unfold SimpleQAlg.prob
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [heq_state s]
    rw [hpeq]
    exact hp2
  have hadd := q.prob_add_le (famArr x₁) P₁ P₂ (by
    intro z hz1 hz2
    dsimp [P₁, P₂] at hz1 hz2
    rw [hmc1] at hz1
    rw [hmc2] at hz2
    linarith)
  have hp1' : 2 / 3 ≤ q.prob (famArr x₁) P₁ := hp1
  linarith

end RowApproxCut
