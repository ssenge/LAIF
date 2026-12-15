import Mathlib
import CdsCompose

/-!
# The ratios of Theorems 1 and 2 and Corollaries 3 and 4

* `gammaTF`, `gammaF`, `gammaC`: the optima of the linear relaxations of total domination and of
  domination, and the minimum size of a connected dominating set.
* `cds_ratio_total_gen` and `cds_ratio_dom_gen`: an algorithm that computes a total dominating set
  (a dominating set) of size at most `c g(G)` on a class of graphs whose cluster graphs satisfy
  Euler's edge bound gives one algorithm whose output `S` is a connected dominating set with
  `|S| ≤ (2 + 4 / (L - 1)) c g(G)` (with `3` in place of `2`).
* `cds_theorem1`: with `c = 6` and `g = γ_{t,f}`, as for the algorithm of [1, Theorem F.1] on
  planar graphs, and `L ≥ 24 / ε + 1`, `|S| ≤ (12 + ε) γ_{t,f}(G)`, and `|S| ≤ (12 + ε) γ_c(G)`
  when `γ_c(G) ≥ 2` (`gammaTF_le_gammaC`).
* `cds_theorem2`: with `c = 7` and `g = γ_f`, as for the algorithm of [1, Theorem C], and
  `L ≥ 28 / ε + 1`, `|S| ≤ (21 + ε) γ_f(G)`.
-/

namespace CdsRatio

open SimpleGraph Finset CdsConnect LocalGather CdsLocal CdsCompose Cslib.Congest
open Classical

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

/-! ## The optima -/

/-- The optimum of the linear relaxation of total domination. -/
noncomputable def gammaTF (G : SimpleGraph V) : ℝ :=
  sInf {s | ∃ x : V → ℝ, (∀ v, 0 ≤ x v) ∧
    (∀ v, 1 ≤ ∑ u ∈ Finset.univ.filter (G.Adj v), x u) ∧ ∑ v, x v = s}

/-- The optimum of the linear relaxation of domination. -/
noncomputable def gammaF (G : SimpleGraph V) : ℝ :=
  sInf {s | ∃ x : V → ℝ, (∀ v, 0 ≤ x v) ∧
    (∀ v, 1 ≤ ∑ u ∈ Finset.univ.filter (fun u => u = v ∨ G.Adj v u), x u) ∧ ∑ v, x v = s}

/-- The minimum size of a connected dominating set (`0` if there is none). -/
noncomputable def gammaC (G : SimpleGraph V) : ℕ := sInf {k | ∃ S : Finset V, S.card = k ∧ IsCDS G S}

/-- `D` is a dominating set of `G`. -/
def IsDom (G : SimpleGraph V) (D : Finset V) : Prop := ∀ x, x ∉ D → ∃ a, a ∈ D ∧ G.Adj x a

theorem gammaTF_nonneg (G : SimpleGraph V) : 0 ≤ gammaTF G := by
  apply Real.sInf_nonneg
  rintro s ⟨x, hx, -, rfl⟩
  exact Finset.sum_nonneg fun v _ => hx v

theorem gammaF_nonneg (G : SimpleGraph V) : 0 ≤ gammaF G := by
  apply Real.sInf_nonneg
  rintro s ⟨x, hx, -, rfl⟩
  exact Finset.sum_nonneg fun v _ => hx v

/-- A connected dominating set with at least two vertices is a total dominating set. -/
theorem isTotalDom_of_isCDS {G : SimpleGraph V} {S : Finset V} (hS : IsCDS G S)
    (h2 : 2 ≤ S.card) : IsTotalDom G S := by
  intro v
  by_cases hv : v ∈ S
  · obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) v
    obtain ⟨p, hp⟩ := hS.2 v hv w hw
    cases p with
    | nil => exact absurd rfl hwv
    | cons h q => exact ⟨_, hp _ (by simp), h⟩
  · obtain h | ⟨a, ha, hva⟩ := hS.1 v
    · exact absurd h hv
    · exact ⟨a, ha, hva⟩

theorem gammaTF_le_card {G : SimpleGraph V} {T : Finset V} (hT : IsTotalDom G T) :
    gammaTF G ≤ T.card := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro s ⟨x, hx, -, rfl⟩
    exact Finset.sum_nonneg fun v _ => hx v
  · refine ⟨fun u => if u ∈ T then 1 else 0, fun u => by dsimp only; split_ifs <;> norm_num, fun v => ?_, ?_⟩
    · obtain ⟨a, ha, hva⟩ := hT v
      have hmem : a ∈ Finset.univ.filter (G.Adj v) := by simp [hva]
      calc (1 : ℝ) = if a ∈ T then 1 else 0 := by simp [ha]
        _ ≤ ∑ u ∈ Finset.univ.filter (G.Adj v), (if u ∈ T then (1 : ℝ) else 0) :=
          Finset.single_le_sum (f := fun u => if u ∈ T then (1 : ℝ) else 0)
            (fun u _ => by split_ifs <;> norm_num) hmem
    · rw [Finset.sum_ite_mem, Finset.univ_inter]
      simp

/-- `γ_{t,f}(G) ≤ γ_t(G)` whenever `G` has a total dominating set. -/
theorem gammaTF_le_gammaT (G : SimpleGraph V) (h : ∃ T : Finset V, IsTotalDom G T) :
    gammaTF G ≤ gammaT G := by
  have hne : {k | ∃ T : Finset V, T.card = k ∧ IsTotalDom G T}.Nonempty := by
    obtain ⟨T, hT⟩ := h
    exact ⟨T.card, T, rfl, hT⟩
  obtain ⟨T, hcard, hT⟩ := Nat.sInf_mem hne
  have hc : gammaT G = T.card := hcard.symm
  rw [hc]
  exact gammaTF_le_card hT

/-- `γ_{t,f}(G) ≤ γ_c(G)` whenever `γ_c(G) ≥ 2`. -/
theorem gammaTF_le_gammaC (G : SimpleGraph V) (h2 : 2 ≤ gammaC G) :
    gammaTF G ≤ gammaC G := by
  have hne : {k | ∃ S : Finset V, S.card = k ∧ IsCDS G S}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have : gammaC G = 0 := by rw [gammaC, h, Nat.sInf_empty]
    omega
  obtain ⟨S, hcard, hS⟩ := Nat.sInf_mem hne
  have hc : gammaC G = S.card := hcard.symm
  rw [hc] at h2 ⊢
  exact gammaTF_le_card (isTotalDom_of_isCDS hS h2)

/-! ## Composition with a ratio -/

theorem cds_compose_dom {σ₀ : Type} {B₀ : ℕ} (A₀ : Algorithm V I σ₀ B₀) (r₀ : ℕ)
    (id : V → ℕ) (hid : Function.Injective id) (L : ℕ) (hL : 3 ≤ L) :
    ∃ A : Algorithm V I (St V I) (bits V I), ∀ (G : SimpleGraph V) (inp : V → I),
      G.Connected → IsDom G (outT A₀ G inp r₀) →
      GirthEdgeBound (clusterGraph G (outT A₀ G inp r₀) (ctrL G (outT A₀ G inp r₀))) (L + 1) →
      IsCDS G (outT A G inp (r₀ + 3 * L + 6)) ∧
        ((outT A G inp (r₀ + 3 * L + 6)).card : ℝ) ≤
          (3 + 4 / ((L : ℝ) - 1)) * (outT A₀ G inp r₀).card := by
  obtain ⟨A, hA⟩ := compose_alg A₀ r₀ id L
  refine ⟨A, fun G inp hG hdom hE => ?_⟩
  rw [outT_eq_connSet A A₀ r₀ id L hA G inp hdom]
  exact connection_dom G (outT A₀ G inp r₀) (ctrL G (outT A₀ G inp r₀)) id L _ hG hid
    (fun x => by
      by_cases hx : x ∈ outT A₀ G inp r₀
      · rw [ctrL_fix hx]; exact hx
      · exact (ctrL_spec hx (hdom x hx)).1)
    (fun x hx => ctrL_fix hx) (fun x hx => (ctrL_spec hx (hdom x hx)).2) hL hE
    (realE_isRealizing G (outT A₀ G inp r₀) (ctrL G (outT A₀ G inp r₀)))

theorem cds_ratio_total_gen (P : SimpleGraph V → Prop) {σ₀ : Type} {B₀ : ℕ}
    (A₀ : Algorithm V I σ₀ B₀) (r₀ : ℕ) (id : V → ℕ) (hid : Function.Injective id) (L : ℕ)
    (hL : 3 ≤ L) (c : ℝ) (g : SimpleGraph V → ℝ)
    (hA₀ : ∀ (G : SimpleGraph V) (inp : V → I), P G →
      IsTotalDom G (outT A₀ G inp r₀) ∧ ((outT A₀ G inp r₀).card : ℝ) ≤ c * g G)
    (hEu : ∀ (G : SimpleGraph V) (inp : V → I), P G →
      GirthEdgeBound (clusterGraph G (outT A₀ G inp r₀) (ctrL G (outT A₀ G inp r₀))) (L + 1)) :
    ∃ A : Algorithm V I (St V I) (bits V I), ∀ (G : SimpleGraph V) (inp : V → I),
      P G → G.Connected →
      IsCDS G (outT A G inp (r₀ + 3 * L + 6)) ∧
        ((outT A G inp (r₀ + 3 * L + 6)).card : ℝ) ≤ (2 + 4 / ((L : ℝ) - 1)) * (c * g G) := by
  obtain ⟨A, hA⟩ := cds_compose_total A₀ r₀ id hid L hL
  refine ⟨A, fun G inp hP hG => ?_⟩
  obtain ⟨htot, hcard⟩ := hA₀ G inp hP
  obtain ⟨hcds, hS⟩ := hA G inp hG htot (hEu G inp hP)
  have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (3 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hk : 0 ≤ 2 + 4 / ((L : ℝ) - 1) := by positivity
  exact ⟨hcds, hS.le.trans (mul_le_mul_of_nonneg_left hcard hk)⟩

theorem cds_ratio_dom_gen (P : SimpleGraph V → Prop) {σ₀ : Type} {B₀ : ℕ}
    (A₀ : Algorithm V I σ₀ B₀) (r₀ : ℕ) (id : V → ℕ) (hid : Function.Injective id) (L : ℕ)
    (hL : 3 ≤ L) (c : ℝ) (g : SimpleGraph V → ℝ)
    (hA₀ : ∀ (G : SimpleGraph V) (inp : V → I), P G →
      IsDom G (outT A₀ G inp r₀) ∧ ((outT A₀ G inp r₀).card : ℝ) ≤ c * g G)
    (hEu : ∀ (G : SimpleGraph V) (inp : V → I), P G →
      GirthEdgeBound (clusterGraph G (outT A₀ G inp r₀) (ctrL G (outT A₀ G inp r₀))) (L + 1)) :
    ∃ A : Algorithm V I (St V I) (bits V I), ∀ (G : SimpleGraph V) (inp : V → I),
      P G → G.Connected →
      IsCDS G (outT A G inp (r₀ + 3 * L + 6)) ∧
        ((outT A G inp (r₀ + 3 * L + 6)).card : ℝ) ≤ (3 + 4 / ((L : ℝ) - 1)) * (c * g G) := by
  obtain ⟨A, hA⟩ := cds_compose_dom A₀ r₀ id hid L hL
  refine ⟨A, fun G inp hP hG => ?_⟩
  obtain ⟨hdom, hcard⟩ := hA₀ G inp hP
  obtain ⟨hcds, hS⟩ := hA G inp hG hdom (hEu G inp hP)
  have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (3 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hk : 0 ≤ 3 + 4 / ((L : ℝ) - 1) := by positivity
  exact ⟨hcds, hS.trans (mul_le_mul_of_nonneg_left hcard hk)⟩

/-- `k (b + 4 / (L - 1)) ≤ k b + ε` when `L - 1 ≥ 4 k / ε`. -/
theorem ratio_le (k b ε : ℝ) (hk : 0 < k) (hε : 0 < ε) (L : ℕ) (hL : 4 * k / ε + 1 ≤ L) :
    (b + 4 / ((L : ℝ) - 1)) * k ≤ k * b + ε := by
  have hpos : 0 < 4 * k / ε := by positivity
  have hL1 : 0 < (L : ℝ) - 1 := by linarith
  have h1 : 4 * k / ε ≤ (L : ℝ) - 1 := by linarith
  have h2 : 4 * k ≤ ε * ((L : ℝ) - 1) := by
    rw [div_le_iff₀ hε] at h1; linarith
  have h3 : 4 / ((L : ℝ) - 1) * k ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hL1]; linarith
  nlinarith

theorem three_le_of (k ε : ℝ) (hk : 1 ≤ k) (hε : 0 < ε) (hε1 : ε ≤ 1) (L : ℕ)
    (hL : 4 * k / ε + 1 ≤ L) : 3 ≤ L := by
  have : (4 : ℝ) ≤ 4 * k / ε := by
    rw [le_div_iff₀ hε]; nlinarith
  have : (3 : ℝ) ≤ L := by linarith
  exact_mod_cast this

/-- Theorem 1, with the algorithm of [1, Theorem F.1] (`|T| ≤ 6 γ_{t,f}(G)` on a class `P`) and
Euler's edge bound for the cluster graphs as hypotheses. -/
theorem cds_theorem1 (P : SimpleGraph V → Prop) {σ₀ : Type} {B₀ : ℕ} (A₀ : Algorithm V I σ₀ B₀)
    (r₀ : ℕ) (id : V → ℕ) (hid : Function.Injective id) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (L : ℕ) (hL : 24 / ε + 1 ≤ L)
    (hA₀ : ∀ (G : SimpleGraph V) (inp : V → I), P G →
      IsTotalDom G (outT A₀ G inp r₀) ∧ ((outT A₀ G inp r₀).card : ℝ) ≤ 6 * gammaTF G)
    (hEu : ∀ (G : SimpleGraph V) (inp : V → I), P G →
      GirthEdgeBound (clusterGraph G (outT A₀ G inp r₀) (ctrL G (outT A₀ G inp r₀))) (L + 1)) :
    ∃ A : Algorithm V I (St V I) (bits V I), ∀ (G : SimpleGraph V) (inp : V → I),
      P G → G.Connected →
      IsCDS G (outT A G inp (r₀ + 3 * L + 6)) ∧
        ((outT A G inp (r₀ + 3 * L + 6)).card : ℝ) ≤ (12 + ε) * gammaTF G ∧
        (2 ≤ gammaC G → ((outT A G inp (r₀ + 3 * L + 6)).card : ℝ) ≤ (12 + ε) * gammaC G) := by
  have hL' : 4 * 6 / ε + 1 ≤ L := by norm_num; exact hL
  obtain ⟨A, hA⟩ := cds_ratio_total_gen P A₀ r₀ id hid L (three_le_of 6 ε (by norm_num) hε hε1 L hL')
    6 gammaTF hA₀ hEu
  refine ⟨A, fun G inp hP hG => ?_⟩
  obtain ⟨hcds, hS⟩ := hA G inp hP hG
  have hr := ratio_le 6 2 ε (by norm_num) hε L hL'
  have hg := gammaTF_nonneg G
  have h1 : ((outT A G inp (r₀ + 3 * L + 6)).card : ℝ) ≤ (12 + ε) * gammaTF G := by
    calc _ ≤ (2 + 4 / ((L : ℝ) - 1)) * (6 * gammaTF G) := hS
      _ = ((2 + 4 / ((L : ℝ) - 1)) * 6) * gammaTF G := by ring
      _ ≤ (6 * 2 + ε) * gammaTF G := mul_le_mul_of_nonneg_right hr hg
      _ = (12 + ε) * gammaTF G := by ring
  refine ⟨hcds, h1, fun h2 => h1.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (gammaTF_le_gammaC G h2) (by linarith)

/-- Theorem 2, with the algorithm of [1, Theorem C] (`|D| ≤ 7 γ_f(G)` on a class `P`) and
Euler's edge bound for the cluster graphs as hypotheses. -/
theorem cds_theorem2 (P : SimpleGraph V → Prop) {σ₀ : Type} {B₀ : ℕ} (A₀ : Algorithm V I σ₀ B₀)
    (r₀ : ℕ) (id : V → ℕ) (hid : Function.Injective id) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (L : ℕ) (hL : 28 / ε + 1 ≤ L)
    (hA₀ : ∀ (G : SimpleGraph V) (inp : V → I), P G →
      IsDom G (outT A₀ G inp r₀) ∧ ((outT A₀ G inp r₀).card : ℝ) ≤ 7 * gammaF G)
    (hEu : ∀ (G : SimpleGraph V) (inp : V → I), P G →
      GirthEdgeBound (clusterGraph G (outT A₀ G inp r₀) (ctrL G (outT A₀ G inp r₀))) (L + 1)) :
    ∃ A : Algorithm V I (St V I) (bits V I), ∀ (G : SimpleGraph V) (inp : V → I),
      P G → G.Connected →
      IsCDS G (outT A G inp (r₀ + 3 * L + 6)) ∧
        ((outT A G inp (r₀ + 3 * L + 6)).card : ℝ) ≤ (21 + ε) * gammaF G := by
  have hL' : 4 * 7 / ε + 1 ≤ L := by norm_num; exact hL
  obtain ⟨A, hA⟩ := cds_ratio_dom_gen P A₀ r₀ id hid L (three_le_of 7 ε (by norm_num) hε hε1 L hL')
    7 gammaF hA₀ hEu
  refine ⟨A, fun G inp hP hG => ?_⟩
  obtain ⟨hcds, hS⟩ := hA G inp hP hG
  have hr := ratio_le 7 3 ε (by norm_num) hε L hL'
  have hg := gammaF_nonneg G
  refine ⟨hcds, ?_⟩
  calc _ ≤ (3 + 4 / ((L : ℝ) - 1)) * (7 * gammaF G) := hS
    _ = ((3 + 4 / ((L : ℝ) - 1)) * 7) * gammaF G := by ring
    _ ≤ (7 * 3 + ε) * gammaF G := mul_le_mul_of_nonneg_right hr hg
    _ = (21 + ε) * gammaF G := by ring

/-! ## Non-vacuity -/

theorem gammaTF_top_ge : 2 ≤ gammaTF (⊤ : SimpleGraph (Fin 2)) := by
  apply le_csInf
  · refine ⟨2, fun _ => 1, fun _ => by norm_num, fun v => ?_, by simp⟩
    rw [Finset.sum_filter, Fin.sum_univ_two]
    fin_cases v <;> simp
  · rintro s ⟨x, hx, hcov, rfl⟩
    have h0 := hcov 0
    have h1 := hcov 1
    simp [Finset.sum_filter, Fin.sum_univ_two] at h0 h1
    rw [Fin.sum_univ_two]
    linarith

theorem gammaF_top_ge : 1 ≤ gammaF (⊤ : SimpleGraph (Fin 2)) := by
  apply le_csInf
  · refine ⟨2, fun _ => 1, fun _ => by norm_num, fun v => ?_, by simp⟩
    rw [Finset.sum_filter, Fin.sum_univ_two]
    fin_cases v <;> simp
  · rintro s ⟨x, hx, hcov, rfl⟩
    have h0 := hcov 0
    simp [Finset.sum_filter, Fin.sum_univ_two] at h0
    rw [Fin.sum_univ_two]
    linarith

/-- The hypotheses on the algorithm in `cds_theorem1` and `cds_theorem2` hold for the class
consisting of the edge on two nodes, with the algorithm in which every node outputs `true`. -/
theorem cds_theorems_nonvacuous :
    (∀ (G : SimpleGraph (Fin 2)) (inp : Fin 2 → Bool), G = ⊤ →
      IsTotalDom G (outT allTrue G inp 0) ∧
        ((outT allTrue G inp 0).card : ℝ) ≤ 6 * gammaTF G) ∧
    (∀ (G : SimpleGraph (Fin 2)) (inp : Fin 2 → Bool), G = ⊤ →
      IsDom G (outT allTrue G inp 0) ∧
        ((outT allTrue G inp 0).card : ℝ) ≤ 7 * gammaF G) := by
  refine ⟨fun G inp hG => ?_, fun G inp hG => ?_⟩
  · subst hG
    rw [outT_allTrue]
    refine ⟨fun x => ⟨x + 1, by simp, by fin_cases x <;> decide⟩, ?_⟩
    have := gammaTF_top_ge
    norm_num
    linarith
  · subst hG
    rw [outT_allTrue]
    refine ⟨fun x hx => absurd (Finset.mem_univ x) hx, ?_⟩
    have := gammaF_top_ge
    norm_num
    linarith

/-! ## Corollary 3 -/

/-- Corollary 3, with random bits as inputs drawn with probabilities `μ`: if `A₀` always outputs
a total dominating set and its expected size is at most `(1 + ε / 6) γ_t(G)`, as for the scheme of
[1, Theorem D (i)], then the output is always a connected dominating set and its expected size is
at most `(2 + ε) γ_t(G)`. -/
theorem cds_corollary3 (P : SimpleGraph V → Prop) {σ₀ : Type} {B₀ : ℕ}
    (A₀ : Algorithm V I σ₀ B₀) (r₀ : ℕ) (id : V → ℕ) (hid : Function.Injective id) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (L : ℕ) (hL : 12 / ε + 1 ≤ L) (μ : (V → I) → ℝ)
    (hμ : ∀ ω, 0 ≤ μ ω) (_hμ1 : ∑ ω, μ ω = 1)
    (hA₀ : ∀ G : SimpleGraph V, P G → (∀ inp, IsTotalDom G (outT A₀ G inp r₀)) ∧
      ∑ inp, μ inp * ((outT A₀ G inp r₀).card : ℝ) ≤ (1 + ε / 6) * gammaT G)
    (hEu : ∀ (G : SimpleGraph V) (inp : V → I), P G →
      GirthEdgeBound (clusterGraph G (outT A₀ G inp r₀) (ctrL G (outT A₀ G inp r₀))) (L + 1)) :
    ∃ A : Algorithm V I (St V I) (bits V I), ∀ G : SimpleGraph V, P G → G.Connected →
      (∀ inp, IsCDS G (outT A G inp (r₀ + 3 * L + 6))) ∧
        ∑ inp, μ inp * ((outT A G inp (r₀ + 3 * L + 6)).card : ℝ) ≤ (2 + ε) * gammaT G := by
  have hL3 : 3 ≤ L := three_le_of 3 ε (by norm_num) hε hε1 L (by norm_num; exact hL)
  obtain ⟨A, hA⟩ := cds_compose_total A₀ r₀ id hid L hL3
  refine ⟨A, fun G hP hG => ?_⟩
  obtain ⟨htot, hexp⟩ := hA₀ G hP
  have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (3 : ℝ) ≤ L := by exact_mod_cast hL3
    linarith
  have hk : 0 ≤ 2 + 4 / ((L : ℝ) - 1) := by positivity
  refine ⟨fun inp => (hA G inp hG (htot inp) (hEu G inp hP)).1, ?_⟩
  calc ∑ inp, μ inp * ((outT A G inp (r₀ + 3 * L + 6)).card : ℝ)
      ≤ ∑ inp, μ inp * ((2 + 4 / ((L : ℝ) - 1)) * (outT A₀ G inp r₀).card) := by
        apply Finset.sum_le_sum
        intro inp _
        exact mul_le_mul_of_nonneg_left (hA G inp hG (htot inp) (hEu G inp hP)).2.le (hμ inp)
    _ = (2 + 4 / ((L : ℝ) - 1)) * ∑ inp, μ inp * ((outT A₀ G inp r₀).card : ℝ) := by
        rw [Finset.mul_sum]; congr 1; funext inp; ring
    _ ≤ (2 + 4 / ((L : ℝ) - 1)) * ((1 + ε / 6) * gammaT G) := mul_le_mul_of_nonneg_left hexp hk
    _ = ((2 + 4 / ((L : ℝ) - 1)) * (1 + ε / 6)) * gammaT G := by ring
    _ ≤ (2 + ε) * gammaT G :=
        mul_le_mul_of_nonneg_right (two_add_le ε hε hε1 L hL) (Nat.cast_nonneg _)

/-- The hypotheses of `cds_corollary3` hold for the class consisting of the edge on two nodes,
with the algorithm in which every node outputs `true` and the uniform distribution on the inputs.
-/
theorem cds_corollary3_nonvacuous :
    (∑ ω : Fin 2 → Bool, (1 / 4 : ℝ) = 1) ∧
    ∀ G : SimpleGraph (Fin 2), G = ⊤ → (∀ inp, IsTotalDom G (outT allTrue G inp 0)) ∧
      ∑ inp : Fin 2 → Bool, (1 / 4 : ℝ) * ((outT allTrue G inp 0).card : ℝ) ≤
        (1 + 1 / 6) * gammaT G := by
  refine ⟨by simp, fun G hG => ?_⟩
  subst hG
  simp only [outT_allTrue, gammaT_top]
  refine ⟨fun _ x => ⟨x + 1, by simp, by fin_cases x <;> decide⟩, ?_⟩
  simp

/-! ## Bounds against `γ_c` -/

/-- `γ_t(G) ≤ γ_c(G)` whenever `γ_c(G) ≥ 2`. -/
theorem gammaT_le_gammaC (G : SimpleGraph V) (h2 : 2 ≤ gammaC G) : gammaT G ≤ gammaC G := by
  have hne : {k | ∃ S : Finset V, S.card = k ∧ IsCDS G S}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have : gammaC G = 0 := by rw [gammaC, h, Nat.sInf_empty]
    omega
  obtain ⟨S, hcard, hS⟩ := Nat.sInf_mem hne
  have hc : gammaC G = S.card := hcard.symm
  rw [hc] at h2 ⊢
  exact Nat.sInf_le ⟨S, rfl, isTotalDom_of_isCDS hS h2⟩

/-- Corollary 4 against `γ_c`: under the hypotheses of `cds_ratio`, also
`|S| ≤ (2 + ε) γ_c(G)` whenever `γ_c(G) ≥ 2`. -/
theorem cds_corollary4 (P : SimpleGraph V → Prop) {σ₀ : Type} {B₀ : ℕ}
    (A₀ : Algorithm V I σ₀ B₀) (r₀ : ℕ) (id : V → ℕ) (hid : Function.Injective id) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (L : ℕ) (hL : 12 / ε + 1 ≤ L)
    (hA₀ : ∀ (G : SimpleGraph V) (inp : V → I), P G →
      IsTotalDom G (outT A₀ G inp r₀) ∧
        ((outT A₀ G inp r₀).card : ℝ) ≤ (1 + ε / 6) * gammaT G)
    (hEu : ∀ (G : SimpleGraph V) (inp : V → I), P G →
      GirthEdgeBound (clusterGraph G (outT A₀ G inp r₀) (ctrL G (outT A₀ G inp r₀))) (L + 1)) :
    ∃ A : Algorithm V I (St V I) (bits V I), ∀ (G : SimpleGraph V) (inp : V → I),
      P G → G.Connected →
      IsCDS G (outT A G inp (r₀ + 3 * L + 6)) ∧
        ((outT A G inp (r₀ + 3 * L + 6)).card : ℝ) ≤ (2 + ε) * gammaT G ∧
        (2 ≤ gammaC G → ((outT A G inp (r₀ + 3 * L + 6)).card : ℝ) ≤ (2 + ε) * gammaC G) := by
  obtain ⟨A, hA⟩ := cds_ratio P A₀ r₀ id hid ε hε hε1 L hL hA₀ hEu
  refine ⟨A, fun G inp hP hG => ?_⟩
  obtain ⟨h1, h2⟩ := hA G inp hP hG
  refine ⟨h1, h2, fun hc => h2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast gammaT_le_gammaC G hc) (by linarith)

/-- Corollary 3 against `γ_c`: under the hypotheses of `cds_corollary3`, also the expected size
is at most `(2 + ε) γ_c(G)` whenever `γ_c(G) ≥ 2`. -/
theorem cds_corollary3_gammaC (P : SimpleGraph V → Prop) {σ₀ : Type} {B₀ : ℕ}
    (A₀ : Algorithm V I σ₀ B₀) (r₀ : ℕ) (id : V → ℕ) (hid : Function.Injective id) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (L : ℕ) (hL : 12 / ε + 1 ≤ L) (μ : (V → I) → ℝ)
    (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1)
    (hA₀ : ∀ G : SimpleGraph V, P G → (∀ inp, IsTotalDom G (outT A₀ G inp r₀)) ∧
      ∑ inp, μ inp * ((outT A₀ G inp r₀).card : ℝ) ≤ (1 + ε / 6) * gammaT G)
    (hEu : ∀ (G : SimpleGraph V) (inp : V → I), P G →
      GirthEdgeBound (clusterGraph G (outT A₀ G inp r₀) (ctrL G (outT A₀ G inp r₀))) (L + 1)) :
    ∃ A : Algorithm V I (St V I) (bits V I), ∀ G : SimpleGraph V, P G → G.Connected →
      (∀ inp, IsCDS G (outT A G inp (r₀ + 3 * L + 6))) ∧
        ∑ inp, μ inp * ((outT A G inp (r₀ + 3 * L + 6)).card : ℝ) ≤ (2 + ε) * gammaT G ∧
        (2 ≤ gammaC G →
          ∑ inp, μ inp * ((outT A G inp (r₀ + 3 * L + 6)).card : ℝ) ≤ (2 + ε) * gammaC G) := by
  obtain ⟨A, hA⟩ := cds_corollary3 P A₀ r₀ id hid ε hε hε1 L hL μ hμ hμ1 hA₀ hEu
  refine ⟨A, fun G hP hG => ?_⟩
  obtain ⟨h1, h2⟩ := hA G hP hG
  refine ⟨h1, h2, fun hc => h2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast gammaT_le_gammaC G hc) (by linarith)

/-- `γ_{t,f}(G) ≤ 2 γ_f(G)` when every vertex has a neighbour: for a fractional dominating set
`x` and a neighbour `f v` of every `v`, moving a second copy of `x v` to `f v` gives a fractional
total dominating set of twice the size. -/
theorem gammaTF_le_two_gammaF (G : SimpleGraph V) (h : ∀ v, ∃ u, G.Adj v u) :
    gammaTF G ≤ 2 * gammaF G := by
  set f : V → V := fun v => Classical.choose (h v)
  have hf : ∀ v, G.Adj v (f v) := fun v => Classical.choose_spec (h v)
  have hne : {s | ∃ x : V → ℝ, (∀ v, 0 ≤ x v) ∧
      (∀ v, 1 ≤ ∑ u ∈ Finset.univ.filter (fun u => u = v ∨ G.Adj v u), x u) ∧
        ∑ v, x v = s}.Nonempty :=
    ⟨_, fun _ => 1, fun _ => zero_le_one, fun v => Finset.single_le_sum (f := fun _ => (1 : ℝ))
      (fun _ _ => zero_le_one) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩), rfl⟩
  have key : ∀ s ∈ {s | ∃ x : V → ℝ, (∀ v, 0 ≤ x v) ∧
      (∀ v, 1 ≤ ∑ u ∈ Finset.univ.filter (fun u => u = v ∨ G.Adj v u), x u) ∧
        ∑ v, x v = s}, gammaTF G ≤ 2 * s := by
    rintro s ⟨x, hx, hdom, rfl⟩
    set y : V → ℝ := fun u => x u + ∑ v ∈ Finset.univ.filter (fun v => f v = u), x v
    have hfib : ∑ u, ∑ v ∈ Finset.univ.filter (fun v => f v = u), x v = ∑ v, x v := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      simp
    have hin : ∀ u, 0 ≤ ∑ v ∈ Finset.univ.filter (fun v => f v = u), x v :=
      fun u => Finset.sum_nonneg fun v _ => hx v
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro s ⟨z, hz, -, rfl⟩
      exact Finset.sum_nonneg fun v _ => hz v
    · refine ⟨y, fun u => add_nonneg (hx u) (hin u), fun w => ?_, ?_⟩
      · have hins : Finset.univ.filter (fun u => u = w ∨ G.Adj w u) =
            insert w (Finset.univ.filter (G.Adj w)) := by
          ext u; simp
        have hnot : w ∉ Finset.univ.filter (G.Adj w) := by simp
        have h1 := hdom w
        rw [hins, Finset.sum_insert hnot] at h1
        have h2 : x w ≤ ∑ u ∈ Finset.univ.filter (G.Adj w),
            ∑ v ∈ Finset.univ.filter (fun v => f v = u), x v := by
          calc x w ≤ ∑ v ∈ Finset.univ.filter (fun v => f v = f w), x v :=
                Finset.single_le_sum (fun v _ => hx v) (by simp)
            _ ≤ _ := Finset.single_le_sum (fun u _ => hin u) (by simp [hf w])
        calc (1 : ℝ) ≤ x w + ∑ u ∈ Finset.univ.filter (G.Adj w), x u := h1
          _ ≤ ∑ u ∈ Finset.univ.filter (G.Adj w), y u := by
            simp only [y, Finset.sum_add_distrib]; linarith
      · simp only [y, Finset.sum_add_distrib, hfib]; ring
  have : gammaTF G / 2 ≤ gammaF G := le_csInf hne (fun s hs => by have := key s hs; linarith)
  linarith

end CdsRatio
