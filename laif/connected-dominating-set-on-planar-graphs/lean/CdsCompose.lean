import Mathlib
import CdsLocal

/-!
# Connected dominating sets from a total dominating set algorithm

An algorithm `A₀` in the message model computes a set `T` in `r₀` rounds. Running the
connection step on its output gives one algorithm, fixed before the graph, with `r₀ + 3 L + 6`
rounds.

* `run_local`: after `t` rounds the state of a node depends only on the inputs and neighbour sets
  of the nodes within distance `t`.
* `cds_compose_total`: if `T` is a total dominating set of a connected graph whose cluster graph
  satisfies Euler's edge bound, the output `S` is a connected dominating set with
  `|S| < (2 + 4 / (L - 1)) |T|`.
* `cds_ratio`: if `A₀` computes on a class of graphs a total dominating set with
  `|T| ≤ (1 + ε / 6) γ_t(G)` (such as the algorithm of [1, Theorem D (ii)] on planar graphs), and
  the cluster graphs satisfy Euler's edge bound (as they do for planar graphs), then for
  `L ≥ 12 / ε + 1` the output satisfies `|S| ≤ (2 + ε) γ_t(G)`.
-/

namespace CdsCompose

open SimpleGraph Finset CdsConnect LocalGather CdsLocal Cslib.Congest
open Classical

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

/-- After `t` rounds the state of `v` depends only on the inputs and neighbour sets of the nodes
within distance `t` of `v`. -/
theorem run_local {σ : Type} {B : ℕ} (A : Algorithm V I σ B) (G G' : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (inp inp' : V → I) :
    ∀ (t : ℕ) (v : V), (∀ u, Within G t u v → inp u = inp' u ∧ ∀ w, (G.Adj u w ↔ G'.Adj u w)) →
      A.run G inp t v = A.run G' inp' t v := by
  intro t
  induction t with
  | zero =>
    intro v h
    simp only [Algorithm.run]
    rw [(h v (within_refl G 0 v)).1]
  | succ t ih =>
    intro v h
    simp only [Algorithm.run]
    have hv : A.run G inp t v = A.run G' inp' t v :=
      ih v (fun u hu => h u (within_mono (by omega) hu))
    rw [hv]
    congr 1
    funext w
    have hadj : G.Adj w v ↔ G'.Adj w v := by
      rw [G.adj_comm, G'.adj_comm]; exact (h v (within_refl G _ v)).2 w
    by_cases hw : G.Adj w v
    · rw [if_pos hw, if_pos (hadj.mp hw),
        ih w (fun u hu => h u (within_trans hu (within_one_of_adj hw)))]
    · rw [if_neg hw, if_neg (fun h' => hw (hadj.mpr h'))]

theorem near_of_ballData {G G' : SimpleGraph V} {inp inp' : V → I} {R : ℕ} {v : V}
    (hb : ballData G inp R v = ballData G' inp' R v) (u : V) (hu : Within G R u v) :
    inp u = inp' u ∧ ∀ w, (G.Adj u w ↔ G'.Adj u w) := by
  have h := congrFun hb u
  unfold ballData at h
  rw [if_pos hu] at h
  by_cases hu' : Within G' R u v
  · rw [if_pos hu'] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨h1, fun w => ?_⟩
    have := congrArg (w ∈ ·) h2
    simpa using this
  · rw [if_neg hu'] at h
    exact absurd h (by simp)

/-- The set of nodes that output `true` after `t` rounds. -/
noncomputable def outT {σ : Type} {B : ℕ} (A : Algorithm V I σ B) (G : SimpleGraph V)
    [DecidableRel G.Adj] (inp : V → I) (t : ℕ) : Finset V :=
  Finset.univ.filter (fun v => A.out v (A.run G inp t v) = true)

/-- The connection step on the output of `A₀`: one algorithm with `r₀ + 3 L + 6` rounds. -/
theorem compose_alg {σ₀ : Type} {B₀ : ℕ} (A₀ : Algorithm V I σ₀ B₀) (r₀ : ℕ) (id : V → ℕ)
    (L : ℕ) :
    ∃ A : Algorithm V I (St V I) (bits V I), ∀ (G : SimpleGraph V) (inp : V → I) (v : V),
      A.out v (A.run G inp (r₀ + 3 * L + 6) v) =
        decide (memV G (outT A₀ G inp r₀) (ctrL G (outT A₀ G inp r₀)) id L v) := by
  obtain ⟨A, hA⟩ := local_of_ball
    (fun G inp v => decide (memV G (outT A₀ G inp r₀) (ctrL G (outT A₀ G inp r₀)) id L v))
    (r₀ + 3 * L + 5)
    (fun G G' inp inp' v hb => by
      simp only [decide_eq_decide]
      refine memV_agree id L (fun u hu => ?_)
      have hR : Within G (r₀ + 3 * L + 5) u v := within_mono (by omega) hu
      refine ⟨?_, (near_of_ballData hb u hR).2⟩
      simp only [outT, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [run_local A₀ G G' inp inp' r₀ u (fun u' hu' =>
        near_of_ballData hb u' (within_mono (by omega) (within_trans hu' hu)))])
  exact ⟨A, fun G inp v => hA G inp v⟩

theorem outT_eq_connSet {σ : Type} {B : ℕ} (A : Algorithm V I σ B) {σ₀ : Type} {B₀ : ℕ}
    (A₀ : Algorithm V I σ₀ B₀) (r₀ : ℕ) (id : V → ℕ) (L : ℕ)
    (hA : ∀ (G : SimpleGraph V) (inp : V → I) (v : V),
      A.out v (A.run G inp (r₀ + 3 * L + 6) v) =
        decide (memV G (outT A₀ G inp r₀) (ctrL G (outT A₀ G inp r₀)) id L v))
    (G : SimpleGraph V) (inp : V → I)
    (hdom : ∀ x, x ∉ outT A₀ G inp r₀ → ∃ a, a ∈ outT A₀ G inp r₀ ∧ G.Adj x a) :
    outT A G inp (r₀ + 3 * L + 6) =
      connSet G (outT A₀ G inp r₀) (ctrL G (outT A₀ G inp r₀)) id L
        (realE G (outT A₀ G inp r₀) (ctrL G (outT A₀ G inp r₀))) := by
  have hctr : ∀ x, ctrL G (outT A₀ G inp r₀) x ∈ outT A₀ G inp r₀ := fun x => by
    by_cases hx : x ∈ outT A₀ G inp r₀
    · rw [ctrL_fix hx]; exact hx
    · exact (ctrL_spec hx (hdom x hx)).1
  ext v
  rw [mem_connSet_iff id L hctr, outT, Finset.mem_filter, hA]
  simp

/-- The connection step on the output of an algorithm for total dominating sets. -/
theorem cds_compose_total {σ₀ : Type} {B₀ : ℕ} (A₀ : Algorithm V I σ₀ B₀) (r₀ : ℕ)
    (id : V → ℕ) (hid : Function.Injective id) (L : ℕ) (hL : 3 ≤ L) :
    ∃ A : Algorithm V I (St V I) (bits V I), ∀ (G : SimpleGraph V) (inp : V → I),
      G.Connected →
      (∀ x, ∃ a, a ∈ outT A₀ G inp r₀ ∧ G.Adj x a) →
      GirthEdgeBound (clusterGraph G (outT A₀ G inp r₀) (ctrL G (outT A₀ G inp r₀))) (L + 1) →
      IsCDS G (outT A G inp (r₀ + 3 * L + 6)) ∧
        ((outT A G inp (r₀ + 3 * L + 6)).card : ℝ) <
          (2 + 4 / ((L : ℝ) - 1)) * (outT A₀ G inp r₀).card := by
  obtain ⟨A, hA⟩ := compose_alg A₀ r₀ id L
  refine ⟨A, fun G inp hG htot hE => ?_⟩
  have hdom : ∀ x, x ∉ outT A₀ G inp r₀ → ∃ a, a ∈ outT A₀ G inp r₀ ∧ G.Adj x a :=
    fun x _ => htot x
  rw [outT_eq_connSet A A₀ r₀ id L hA G inp hdom]
  exact connection_total G (outT A₀ G inp r₀) (ctrL G (outT A₀ G inp r₀)) id L _ hG hid
    (fun x => by
      by_cases hx : x ∈ outT A₀ G inp r₀
      · rw [ctrL_fix hx]; exact hx
      · exact (ctrL_spec hx (hdom x hx)).1)
    (fun x hx => ctrL_fix hx) (fun x hx => (ctrL_spec hx (hdom x hx)).2)
    (fun a _ => by obtain ⟨b, hb, hab⟩ := htot a; exact ⟨b, hb, hab⟩) hL hE
    (realE_isRealizing G (outT A₀ G inp r₀) (ctrL G (outT A₀ G inp r₀)))

/-! ## The ratio against the total domination number -/

/-- `T` is a total dominating set of `G`: every vertex has a neighbour in `T`. -/
def IsTotalDom (G : SimpleGraph V) (T : Finset V) : Prop := ∀ x, ∃ a, a ∈ T ∧ G.Adj x a

/-- The total domination number: the smallest size of a total dominating set (`0` if there is
none). -/
noncomputable def gammaT (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ T : Finset V, T.card = k ∧ IsTotalDom G T}

theorem two_add_le (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (L : ℕ) (hL : 12 / ε + 1 ≤ L) :
    (2 + 4 / ((L : ℝ) - 1)) * (1 + ε / 6) ≤ 2 + ε := by
  have hL1 : 12 / ε ≤ (L : ℝ) - 1 := by linarith
  have h12 : 0 < 12 / ε := by positivity
  have hpos : 0 < (L : ℝ) - 1 := by linarith
  have h4 : 4 / ((L : ℝ) - 1) ≤ ε / 3 := by
    rw [div_le_iff₀ hpos]
    have h1 := mul_le_mul_of_nonneg_left hL1 hε.le
    have h2 : ε * (12 / ε) = 12 := by field_simp
    linarith
  have h4' : 0 ≤ 4 / ((L : ℝ) - 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ 1 + ε / 6)]

/-- The connected dominating set against `γ_t`: an algorithm `A₀` that computes in `r₀` rounds a
total dominating set with `|T| ≤ (1 + ε / 6) γ_t(G)` on a class `P` of connected graphs whose
cluster graphs satisfy Euler's edge bound gives one algorithm with `r₀ + 3 L + 6` rounds and
`|S| ≤ (2 + ε) γ_t(G)`. -/
theorem cds_ratio (P : SimpleGraph V → Prop) {σ₀ : Type} {B₀ : ℕ} (A₀ : Algorithm V I σ₀ B₀)
    (r₀ : ℕ) (id : V → ℕ) (hid : Function.Injective id) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (L : ℕ) (hL : 12 / ε + 1 ≤ L)
    (hA₀ : ∀ (G : SimpleGraph V) (inp : V → I), P G →
      IsTotalDom G (outT A₀ G inp r₀) ∧
        ((outT A₀ G inp r₀).card : ℝ) ≤ (1 + ε / 6) * gammaT G)
    (hEu : ∀ (G : SimpleGraph V) (inp : V → I), P G →
      GirthEdgeBound (clusterGraph G (outT A₀ G inp r₀) (ctrL G (outT A₀ G inp r₀))) (L + 1)) :
    ∃ A : Algorithm V I (St V I) (bits V I), ∀ (G : SimpleGraph V) (inp : V → I),
      P G → G.Connected →
      IsCDS G (outT A G inp (r₀ + 3 * L + 6)) ∧
        ((outT A G inp (r₀ + 3 * L + 6)).card : ℝ) ≤ (2 + ε) * gammaT G := by
  have h12 : (12 : ℝ) ≤ 12 / ε := by
    rw [le_div_iff₀ hε]; nlinarith
  have hL3 : 3 ≤ L := by
    have : (3 : ℝ) ≤ L := by linarith
    exact_mod_cast this
  obtain ⟨A, hA⟩ := cds_compose_total A₀ r₀ id hid L hL3
  refine ⟨A, fun G inp hP hG => ?_⟩
  obtain ⟨htot, hcard⟩ := hA₀ G inp hP
  obtain ⟨hcds, hS⟩ := hA G inp hG htot (hEu G inp hP)
  refine ⟨hcds, ?_⟩
  have hc : 0 ≤ 2 + 4 / ((L : ℝ) - 1) := by
    have : (0 : ℝ) < (L : ℝ) - 1 := by linarith
    positivity
  calc ((outT A G inp (r₀ + 3 * L + 6)).card : ℝ)
      ≤ (2 + 4 / ((L : ℝ) - 1)) * (outT A₀ G inp r₀).card := hS.le
    _ ≤ (2 + 4 / ((L : ℝ) - 1)) * ((1 + ε / 6) * gammaT G) :=
        mul_le_mul_of_nonneg_left hcard hc
    _ = ((2 + 4 / ((L : ℝ) - 1)) * (1 + ε / 6)) * gammaT G := by ring
    _ ≤ (2 + ε) * gammaT G :=
        mul_le_mul_of_nonneg_right (two_add_le ε hε hε1 L hL) (Nat.cast_nonneg _)

/-! ## Non-vacuity -/

/-- The algorithm with no rounds in which every node outputs `true`. -/
def allTrue : Algorithm (Fin 2) Bool Unit 1 where
  init _ _ := ()
  send _ _ _ := fun _ => false
  step _ _ _ := ()
  out _ _ := true

theorem outT_allTrue (G : SimpleGraph (Fin 2)) (inp : Fin 2 → Bool) :
    outT allTrue G inp 0 = Finset.univ := by
  ext v; simp [outT, allTrue]

theorem gammaT_top : gammaT (⊤ : SimpleGraph (Fin 2)) = 2 := by
  have htd : ∀ T : Finset (Fin 2), IsTotalDom ⊤ T → T = Finset.univ := by
    intro T hT
    ext v
    simp only [Finset.mem_univ, iff_true]
    obtain ⟨a, ha, hva⟩ := hT (v + 1)
    have : a = v := by
      fin_cases v <;> fin_cases a <;> simp_all
    exact this ▸ ha
  have hmem : 2 ∈ {k | ∃ T : Finset (Fin 2), T.card = k ∧ IsTotalDom ⊤ T} :=
    ⟨Finset.univ, by simp, fun x => ⟨x + 1, by simp, by fin_cases x <;> decide⟩⟩
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨2, hmem⟩
  rintro k ⟨T, rfl, hT⟩
  rw [htd T hT]
  simp

/-- The hypotheses of `cds_ratio` hold for the class consisting of the edge on two nodes, with
`A₀` the algorithm in which every node outputs `true`, `ε = 1` and `L = 13`. -/
theorem cds_ratio_nonvacuous :
    (∀ (G : SimpleGraph (Fin 2)) (inp : Fin 2 → Bool), G = ⊤ →
      IsTotalDom G (outT allTrue G inp 0) ∧
        ((outT allTrue G inp 0).card : ℝ) ≤ (1 + 1 / 6) * gammaT G) ∧
    (∀ (G : SimpleGraph (Fin 2)) (inp : Fin 2 → Bool), G = ⊤ →
      GirthEdgeBound (clusterGraph G (outT allTrue G inp 0)
        (ctrL G (outT allTrue G inp 0))) (13 + 1)) ∧
    (12 / (1 : ℝ) + 1 ≤ (13 : ℕ)) := by
  refine ⟨fun G inp hG => ?_, fun G inp _ => ?_, by norm_num⟩
  · subst hG
    rw [outT_allTrue, gammaT_top]
    refine ⟨fun x => ⟨x + 1, by simp, by fin_cases x <;> decide⟩, ?_⟩
    norm_num
  · apply girthEdgeBound_of_card_lt
    rw [outT_allTrue]
    simp

end CdsCompose
