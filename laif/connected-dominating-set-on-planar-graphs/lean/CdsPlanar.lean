import Mathlib
import CdsTheorem5

/-!
# Planar networks

* `IsMinor H G`: `H` is a minor of `G`, given by disjoint connected branch sets in `G`.
* `PlanarG G`: `G` has neither `K₅` nor `K₃,₃` as a minor, which is planarity by Wagner's theorem.
* `clusterGraph_isMinor`: the cluster graph of the connection step is a minor of `G`, with the cells
  as branch sets. `isMinor_trans` and `planarG_of_isMinor`: minors of planar graphs are planar.
* `EulerGirth`: Euler's edge bound for planar graphs of girth at least `g`, a classical theorem that
  is a hypothesis below.
* The results for connected planar networks: `cds_theorem1_planar`, `cds_theorem2_planar`,
  `cds_corollary3_planar`, `cds_corollary4_planar`, `cds_theorem5_twelve_planar` and
  `cds_theorem5_two_planar`. The remaining hypotheses are `EulerGirth` and the cited algorithms.
-/

namespace CdsPlanar

open SimpleGraph Finset Cslib.Congest CongestTools CdsConnect LocalGather CdsLocal CdsCompose
  CdsRatio CdsBcastFull CdsTheorem5
open Classical

/-! ## Minors -/

/-- `f` maps the vertices of `G` to the vertices of `H` or to `none`, such that every fibre
`f ⁻¹ {some w}` is connected in `G` (so nonempty) and every edge of `H` comes from an edge of `G`
between the two fibres. -/
def MinorModel {W V : Type} (H : SimpleGraph W) (G : SimpleGraph V) (f : V → Option W) : Prop :=
  (∀ w, (G.induce {v | f v = some w}).Connected) ∧
    ∀ a b, H.Adj a b → ∃ x y, G.Adj x y ∧ f x = some a ∧ f y = some b

/-- `H` is a minor of `G`. -/
def IsMinor {W V : Type} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ f : V → Option W, MinorModel H G f

theorem isMinor_refl {V : Type} (G : SimpleGraph V) : IsMinor G G := by
  refine ⟨some, fun w => ?_, fun a b h => ⟨a, b, h, rfl, rfl⟩⟩
  haveI : Nonempty {v : V | some v = some w} := ⟨⟨w, rfl⟩⟩
  refine ⟨fun x y => ?_⟩
  have : x = y := Subtype.ext ((Option.some.inj x.2).trans (Option.some.inj y.2).symm)
  rw [this]

/-- Vertices joined inside `S` are joined inside every larger set. -/
theorem reachable_mono {V : Type} (G : SimpleGraph V) {S S' : Set V} (h : S ⊆ S') {x y : V}
    {hx : x ∈ S} {hy : y ∈ S} (hr : (G.induce S).Reachable ⟨x, hx⟩ ⟨y, hy⟩) :
    (G.induce S').Reachable ⟨x, h hx⟩ ⟨y, h hy⟩ :=
  hr.map (⟨fun a => ⟨a.1, h a.2⟩, fun hab => hab⟩ : G.induce S →g G.induce S')

/-- A minor of a minor is a minor. -/
theorem isMinor_trans {U W V : Type} {K : SimpleGraph U} {H : SimpleGraph W} {G : SimpleGraph V}
    (hKH : IsMinor K H) (hHG : IsMinor H G) : IsMinor K G := by
  obtain ⟨g, hg, hgA⟩ := hKH
  obtain ⟨f, hf, hfA⟩ := hHG
  have key : ∀ {x : V} {w : W} {u : U}, f x = some w → g w = some u →
      (f x).bind g = some u := fun h1 h2 => by rw [h1]; exact h2
  refine ⟨fun v => (f v).bind g, fun u => ?_, fun a b hab => ?_⟩
  · have hsub : ∀ w, g w = some u → {v | f v = some w} ⊆ {v | (f v).bind g = some u} :=
      fun w hw v hv => key hv hw
    have hfib : ∀ w (hw : g w = some u) x y (hx : f x = some w) (hy : f y = some w),
        (G.induce {v | (f v).bind g = some u}).Reachable ⟨x, key hx hw⟩ ⟨y, key hy hw⟩ :=
      fun w hw x y hx hy =>
        reachable_mono G (hsub w hw) ((hf w).preconnected ⟨x, hx⟩ ⟨y, hy⟩)
    have hwalk : ∀ (p q : {w | g w = some u}), (H.induce {w | g w = some u}).Walk p q →
        ∀ x y (hx : f x = some p.1) (hy : f y = some q.1),
          (G.induce {v | (f v).bind g = some u}).Reachable ⟨x, key hx p.2⟩ ⟨y, key hy q.2⟩ := by
      intro p q W
      induction W with
      | @nil p => intro x y hx hy; exact hfib p.1 p.2 x y hx hy
      | @cons p r q h W ih =>
        intro x y hx hy
        obtain ⟨x', y', hadj, hx', hy'⟩ := hfA p.1 r.1 h
        have h1 := hfib p.1 p.2 x x' hx hx'
        have h2 : (G.induce {v | (f v).bind g = some u}).Adj ⟨x', key hx' p.2⟩
            ⟨y', key hy' r.2⟩ := hadj
        exact (h1.trans h2.reachable).trans (ih y' y hy' hy)
    obtain ⟨w₀, hw₀⟩ := (hg u).nonempty
    obtain ⟨v₀, hv₀⟩ := (hf w₀).nonempty
    haveI : Nonempty {v | (f v).bind g = some u} := ⟨⟨v₀, key hv₀ hw₀⟩⟩
    refine ⟨fun x y => ?_⟩
    obtain ⟨w, hw, hw'⟩ := Option.bind_eq_some_iff.1 x.2
    obtain ⟨w', hw1, hw1'⟩ := Option.bind_eq_some_iff.1 y.2
    obtain ⟨W⟩ := (hg u).preconnected ⟨w, hw'⟩ ⟨w', hw1'⟩
    exact hwalk _ _ W x.1 y.1 hw hw1
  · obtain ⟨w, w', hww, hw, hw'⟩ := hgA a b hab
    obtain ⟨x, y, hxy, hx, hy⟩ := hfA w w' hww
    exact ⟨x, y, hxy, key hx hw, key hy hw'⟩

/-- A graph has at least as many vertices as each of its minors. -/
theorem card_le_of_isMinor {W V : Type} [Fintype W] [Fintype V] {H : SimpleGraph W}
    {G : SimpleGraph V} (h : IsMinor H G) : Fintype.card W ≤ Fintype.card V := by
  obtain ⟨f, hf, -⟩ := h
  have hne : ∀ w, ∃ v, f v = some w := fun w => by
    obtain ⟨v, hv⟩ := (hf w).nonempty; exact ⟨v, hv⟩
  choose r hr using hne
  exact Fintype.card_le_of_injective r fun a b hab =>
    Option.some.inj ((hr a).symm.trans ((congrArg f hab).trans (hr b)))

/-! ## Planarity -/

/-- `G` is planar: neither `K₅` nor `K₃,₃` is a minor of `G` (Wagner's theorem). -/
def PlanarG {V : Type} (G : SimpleGraph V) : Prop :=
  ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) G ∧ ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G

theorem planarG_of_isMinor {W V : Type} {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsMinor H G) (hG : PlanarG G) : PlanarG H :=
  ⟨fun h5 => hG.1 (isMinor_trans h5 h), fun h3 => hG.2 (isMinor_trans h3 h)⟩

theorem planarG_of_card_lt {V : Type} [Fintype V] (G : SimpleGraph V) (h : Fintype.card V < 5) :
    PlanarG G := by
  refine ⟨fun h5 => ?_, fun h3 => ?_⟩
  · have := card_le_of_isMinor h5
    simp at this; omega
  · have := card_le_of_isMinor h3
    simp at this; omega

/-- The complete graph on five vertices is not planar. -/
theorem not_planarG_top_five : ¬ PlanarG (⊤ : SimpleGraph (Fin 5)) := fun h => h.1 (isMinor_refl _)

/-- Euler's edge bound: in a finite planar graph, every connected spanning subgraph with a cycle in
which all cycles have at least `g ≥ 3` edges has at most `g (n - 2) / (g - 2)` edges. This is the
classical consequence of Euler's formula, with planarity expressed by Wagner's theorem. -/
def EulerGirth : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (g : ℕ), 3 ≤ g → PlanarG H → GirthEdgeBound H g

/-! ## The cluster graph -/

/-- The cluster graph is a minor of `G`: the cells are the branch sets. -/
theorem clusterGraph_isMinor {V : Type} [Fintype V] (G : SimpleGraph V) (T : Finset V)
    (ctr : V → V) (hctr : ∀ v, ctr v ∈ T) (hfix : ∀ v ∈ T, ctr v = v)
    (hadj : ∀ v, v ∉ T → G.Adj v (ctr v)) : IsMinor (clusterGraph G T ctr) G := by
  refine ⟨fun v => some ⟨ctr v, hctr v⟩, fun a => ?_, fun a b hab => ?_⟩
  · have ha : (some (⟨ctr a.1, hctr a.1⟩ : (T : Set V))) = some a :=
      congrArg some (Subtype.ext (hfix a.1 a.2))
    have hto : ∀ x : {v | (some (⟨ctr v, hctr v⟩ : (T : Set V))) = some a},
        (G.induce {v | (some (⟨ctr v, hctr v⟩ : (T : Set V))) = some a}).Reachable x ⟨a.1, ha⟩ := by
      intro x
      have hx : ctr x.1 = a.1 := congrArg Subtype.val (Option.some.inj x.2)
      by_cases hxT : x.1 ∈ T
      · have : x = ⟨a.1, ha⟩ := Subtype.ext ((hfix x.1 hxT).symm.trans hx)
        rw [this]
      · have h1 : G.Adj x.1 a.1 := hx ▸ hadj x.1 hxT
        have h2 : (G.induce {v | (some (⟨ctr v, hctr v⟩ : (T : Set V))) = some a}).Adj x
          ⟨a.1, ha⟩ := h1
        exact h2.reachable
    haveI : Nonempty {v | (some (⟨ctr v, hctr v⟩ : (T : Set V))) = some a} := ⟨⟨a.1, ha⟩⟩
    exact ⟨fun x y => (hto x).trans (hto y).symm⟩
  · rw [clusterGraph, fromRel_adj] at hab
    obtain ⟨-, ⟨x, y, h, hx, hy⟩ | ⟨x, y, h, hx, hy⟩⟩ := hab
    · exact ⟨x, y, h, congrArg some (Subtype.ext hx), congrArg some (Subtype.ext hy)⟩
    · exact ⟨y, x, h.symm, congrArg some (Subtype.ext hy), congrArg some (Subtype.ext hx)⟩

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

/-- Euler's bound for the cluster graph of a dominating set of a planar graph. -/
theorem girthEdgeBound_cluster (hE : EulerGirth) (G : SimpleGraph V) (hG : PlanarG G)
    (T : Finset V) (hT : IsDom G T) (g : ℕ) (hg : 3 ≤ g) :
    GirthEdgeBound (clusterGraph G T (ctrL G T)) g := by
  have hctr : ∀ v, ctrL G T v ∈ T := by
    intro v
    by_cases hv : v ∈ T
    · rw [ctrL_fix hv]; exact hv
    · exact (ctrL_spec hv (hT v hv)).1
  exact hE _ _ g hg (planarG_of_isMinor (clusterGraph_isMinor G T (ctrL G T) hctr
    (fun v hv => ctrL_fix hv) (fun v hv => (ctrL_spec hv (hT v hv)).2)) hG)

theorem isDom_of_isTotalDom {G : SimpleGraph V} {T : Finset V} (h : IsTotalDom G T) : IsDom G T :=
  fun x _ => h x

/-- `k / ε + 1 ≤ L` with `k ≥ 1` and `ε ≤ 1` gives `3 ≤ L + 1`. -/
theorem three_le_succ {k ε : ℝ} (hk : 1 ≤ k) (hε : 0 < ε) (hε1 : ε ≤ 1) {L : ℕ}
    (hL : k / ε + 1 ≤ L) : 3 ≤ L + 1 := by
  have h1 : 1 ≤ k / ε := by rw [le_div_iff₀ hε]; linarith
  have h2 : (2 : ℝ) ≤ L := by linarith
  have h3 : 2 ≤ L := by exact_mod_cast h2
  omega

/-! ## The results for connected planar networks -/

section Local

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

/-- Theorem 1 on connected planar networks, with the algorithm of [1, Theorem F.1]. -/
theorem cds_theorem1_planar (hE : EulerGirth) {σ₀ : Type} {B₀ : ℕ} (A₀ : Algorithm V I σ₀ B₀)
    (r₀ : ℕ) (id : V → ℕ) (hid : Function.Injective id) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (L : ℕ) (hL : 24 / ε + 1 ≤ L)
    (hA₀ : ∀ (G : SimpleGraph V) (inp : V → I), PlanarG G → G.Connected →
      IsTotalDom G (outT A₀ G inp r₀) ∧ ((outT A₀ G inp r₀).card : ℝ) ≤ 6 * gammaTF G) :
    ∃ A : Algorithm V I (St V I) (bits V I), ∀ (G : SimpleGraph V) (inp : V → I),
      PlanarG G → G.Connected →
      IsCDS G (outT A G inp (r₀ + 3 * L + 6)) ∧
        ((outT A G inp (r₀ + 3 * L + 6)).card : ℝ) ≤ (12 + ε) * gammaTF G ∧
        (2 ≤ gammaC G → ((outT A G inp (r₀ + 3 * L + 6)).card : ℝ) ≤ (12 + ε) * gammaC G) := by
  obtain ⟨A, hA⟩ := cds_theorem1 (fun G : SimpleGraph V => PlanarG G ∧ G.Connected) A₀ r₀ id hid ε
    hε hε1 L hL (fun G inp h => hA₀ G inp h.1 h.2) (fun G inp h => girthEdgeBound_cluster hE G h.1 _
      (isDom_of_isTotalDom (hA₀ G inp h.1 h.2).1) _ (three_le_succ (by norm_num) hε hε1 hL))
  exact ⟨A, fun G inp hp hc => hA G inp ⟨hp, hc⟩ hc⟩

/-- Theorem 2 on connected planar networks, with the algorithm of [1, Theorem C]. -/
theorem cds_theorem2_planar (hE : EulerGirth) {σ₀ : Type} {B₀ : ℕ} (A₀ : Algorithm V I σ₀ B₀)
    (r₀ : ℕ) (id : V → ℕ) (hid : Function.Injective id) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (L : ℕ) (hL : 28 / ε + 1 ≤ L)
    (hA₀ : ∀ (G : SimpleGraph V) (inp : V → I), PlanarG G → G.Connected →
      IsDom G (outT A₀ G inp r₀) ∧ ((outT A₀ G inp r₀).card : ℝ) ≤ 7 * gammaF G) :
    ∃ A : Algorithm V I (St V I) (bits V I), ∀ (G : SimpleGraph V) (inp : V → I),
      PlanarG G → G.Connected →
      IsCDS G (outT A G inp (r₀ + 3 * L + 6)) ∧
        ((outT A G inp (r₀ + 3 * L + 6)).card : ℝ) ≤ (21 + ε) * gammaF G := by
  obtain ⟨A, hA⟩ := cds_theorem2 (fun G : SimpleGraph V => PlanarG G ∧ G.Connected) A₀ r₀ id hid ε
    hε hε1 L hL (fun G inp h => hA₀ G inp h.1 h.2) (fun G inp h => girthEdgeBound_cluster hE G h.1 _
      (hA₀ G inp h.1 h.2).1 _ (three_le_succ (by norm_num) hε hε1 hL))
  exact ⟨A, fun G inp hp hc => hA G inp ⟨hp, hc⟩ hc⟩

/-- Corollary 3 on connected planar networks, with the algorithm of [1, Theorem D (i)] for
`δ = ε / 6`; the random bits are the inputs, with probabilities `μ`. -/
theorem cds_corollary3_planar (hE : EulerGirth) {σ₀ : Type} {B₀ : ℕ} (A₀ : Algorithm V I σ₀ B₀)
    (r₀ : ℕ) (id : V → ℕ) (hid : Function.Injective id) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (L : ℕ) (hL : 12 / ε + 1 ≤ L) (μ : (V → I) → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1)
    (hA₀ : ∀ G : SimpleGraph V, PlanarG G → G.Connected →
      (∀ inp, IsTotalDom G (outT A₀ G inp r₀)) ∧
      ∑ inp, μ inp * ((outT A₀ G inp r₀).card : ℝ) ≤ (1 + ε / 6) * gammaT G) :
    ∃ A : Algorithm V I (St V I) (bits V I), ∀ G : SimpleGraph V, PlanarG G → G.Connected →
      (∀ inp, IsCDS G (outT A G inp (r₀ + 3 * L + 6))) ∧
        ∑ inp, μ inp * ((outT A G inp (r₀ + 3 * L + 6)).card : ℝ) ≤ (2 + ε) * gammaT G ∧
        (2 ≤ gammaC G →
          ∑ inp, μ inp * ((outT A G inp (r₀ + 3 * L + 6)).card : ℝ) ≤ (2 + ε) * gammaC G) := by
  obtain ⟨A, hA⟩ := cds_corollary3_gammaC (fun G : SimpleGraph V => PlanarG G ∧ G.Connected) A₀ r₀
    id hid ε hε hε1 L hL μ hμ hμ1 (fun G h => hA₀ G h.1 h.2) (fun G inp h =>
      girthEdgeBound_cluster hE G h.1 _ (isDom_of_isTotalDom ((hA₀ G h.1 h.2).1 inp)) _
        (three_le_succ (by norm_num) hε hε1 hL))
  exact ⟨A, fun G hp hc => hA G ⟨hp, hc⟩ hc⟩

/-- Corollary 4 on connected planar networks, with the algorithm of [1, Theorem D (ii)] for
`δ = ε / 6`. -/
theorem cds_corollary4_planar (hE : EulerGirth) {σ₀ : Type} {B₀ : ℕ} (A₀ : Algorithm V I σ₀ B₀)
    (r₀ : ℕ) (id : V → ℕ) (hid : Function.Injective id) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (L : ℕ) (hL : 12 / ε + 1 ≤ L)
    (hA₀ : ∀ (G : SimpleGraph V) (inp : V → I), PlanarG G → G.Connected →
      IsTotalDom G (outT A₀ G inp r₀) ∧
        ((outT A₀ G inp r₀).card : ℝ) ≤ (1 + ε / 6) * gammaT G) :
    ∃ A : Algorithm V I (St V I) (bits V I), ∀ (G : SimpleGraph V) (inp : V → I),
      PlanarG G → G.Connected →
      IsCDS G (outT A G inp (r₀ + 3 * L + 6)) ∧
        ((outT A G inp (r₀ + 3 * L + 6)).card : ℝ) ≤ (2 + ε) * gammaT G ∧
        (2 ≤ gammaC G → ((outT A G inp (r₀ + 3 * L + 6)).card : ℝ) ≤ (2 + ε) * gammaC G) := by
  obtain ⟨A, hA⟩ := cds_corollary4 (fun G : SimpleGraph V => PlanarG G ∧ G.Connected) A₀ r₀ id hid
    ε hε hε1 L hL (fun G inp h => hA₀ G inp h.1 h.2) (fun G inp h => girthEdgeBound_cluster hE G h.1
      _ (isDom_of_isTotalDom (hA₀ G inp h.1 h.2).1) _ (three_le_succ (by norm_num) hε hε1 hL))
  exact ⟨A, fun G inp hp hc => hA G inp ⟨hp, hc⟩ hc⟩

end Local

section Broadcast

variable {I : Type}

/-- Theorem 5 on connected planar networks, ratio `12 + ε`, with the algorithm of
[1, Theorem F.1] and the order of [2, Theorem 3 and Lemma 7]. -/
theorem cds_theorem5_twelve_planar (hE : EulerGirth) {σ₀ σ₂ : Type} {B₀ B₂ : ℕ}
    (A₀ : Algorithm V I σ₀ B₀) (r₀ : ℕ) (A₂ : Algorithm V I σ₂ B₂) (r₂ : ℕ) (rk₂ : V → σ₂ → ℕ)
    (id : V → ℕ) (hid : Function.Injective id) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (L R d : ℕ) (hL : 24 / ε + 1 ≤ L) (hK : 0 < 9 * L * d)
    (h₀ : IsBroadcast A₀) (h₂ : IsBroadcast A₂)
    (hA₀ : ∀ (G : SimpleGraph V) (inp : V → I), PlanarG G → G.Connected →
      IsTotalDom G (outT A₀ G inp r₀) ∧ ((outT A₀ G inp r₀).card : ℝ) ≤ 6 * gammaTF G)
    (hA₂ : OrderAlg PlanarG A₂ r₂ rk₂ L R d) :
    IsBroadcast (full A₀ r₀ A₂ r₂ rk₂ id L R (9 * L * d) hK) ∧
    ∀ (G : SimpleGraph V) (inp : V → I), PlanarG G → G.Connected →
      IsCDS G (outT (full A₀ r₀ A₂ r₂ rk₂ id L R (9 * L * d) hK) G inp
        (r₀ + r₂ + 9 * L * d * (3 * L + 2))) ∧
      ((outT (full A₀ r₀ A₂ r₂ rk₂ id L R (9 * L * d) hK) G inp
        (r₀ + r₂ + 9 * L * d * (3 * L + 2))).card : ℝ) ≤ (12 + ε) * gammaTF G := by
  obtain ⟨hB, hA⟩ := cds_theorem5_twelve (fun G : SimpleGraph V => PlanarG G ∧ G.Connected) A₀ r₀
    A₂ r₂ rk₂ id hid ε hε hε1 L R d hL hK h₀ h₂ (fun G inp h => hA₀ G inp h.1 h.2)
    (fun G inp h hc => hA₂ G inp h.1 hc) (fun G inp h => girthEdgeBound_cluster hE G h.1 _
      (isDom_of_isTotalDom (hA₀ G inp h.1 h.2).1) _ (three_le_succ (by norm_num) hε hε1 hL))
  exact ⟨hB, fun G inp hp hc => hA G inp ⟨hp, hc⟩ hc⟩

/-- Theorem 5 on connected planar networks, ratio `2 + ε`, with the algorithm of
[1, Theorem D (ii)] for `δ = ε / 6` and the order of [2, Theorem 3 and Lemma 7]. -/
theorem cds_theorem5_two_planar (hE : EulerGirth) {σ₀ σ₂ : Type} {B₀ B₂ : ℕ}
    (A₀ : Algorithm V I σ₀ B₀) (r₀ : ℕ) (A₂ : Algorithm V I σ₂ B₂) (r₂ : ℕ) (rk₂ : V → σ₂ → ℕ)
    (id : V → ℕ) (hid : Function.Injective id) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (L R d : ℕ) (hL : 12 / ε + 1 ≤ L) (hK : 0 < 9 * L * d)
    (h₀ : IsBroadcast A₀) (h₂ : IsBroadcast A₂)
    (hA₀ : ∀ (G : SimpleGraph V) (inp : V → I), PlanarG G → G.Connected →
      IsTotalDom G (outT A₀ G inp r₀) ∧
        ((outT A₀ G inp r₀).card : ℝ) ≤ (1 + ε / 6) * gammaT G)
    (hA₂ : OrderAlg PlanarG A₂ r₂ rk₂ L R d) :
    IsBroadcast (full A₀ r₀ A₂ r₂ rk₂ id L R (9 * L * d) hK) ∧
    ∀ (G : SimpleGraph V) (inp : V → I), PlanarG G → G.Connected →
      IsCDS G (outT (full A₀ r₀ A₂ r₂ rk₂ id L R (9 * L * d) hK) G inp
        (r₀ + r₂ + 9 * L * d * (3 * L + 2))) ∧
      ((outT (full A₀ r₀ A₂ r₂ rk₂ id L R (9 * L * d) hK) G inp
        (r₀ + r₂ + 9 * L * d * (3 * L + 2))).card : ℝ) ≤ (2 + ε) * gammaT G := by
  obtain ⟨hB, hA⟩ := cds_theorem5_two (fun G : SimpleGraph V => PlanarG G ∧ G.Connected) A₀ r₀
    A₂ r₂ rk₂ id hid ε hε hε1 L R d hL hK h₀ h₂ (fun G inp h => hA₀ G inp h.1 h.2)
    (fun G inp h hc => hA₂ G inp h.1 hc) (fun G inp h => girthEdgeBound_cluster hE G h.1 _
      (isDom_of_isTotalDom (hA₀ G inp h.1 h.2).1) _ (three_le_succ (by norm_num) hε hε1 hL))
  exact ⟨hB, fun G inp hp hc => hA G inp ⟨hp, hc⟩ hc⟩

end Broadcast

/-! ## Non-vacuity -/

/-- On two vertices the connected planar graphs are exactly the single edge. With it the
non-vacuity lemmas for the class of the single edge apply to connected planar networks. -/
theorem planar_connected_two (G : SimpleGraph (Fin 2)) : PlanarG G ∧ G.Connected ↔ G = ⊤ := by
  constructor
  · rintro ⟨-, hc⟩
    have h01 : G.Adj 0 1 := by
      obtain ⟨v, hv⟩ := hc.preconnected.exists_adj_of_nontrivial 0
      have : v = 1 := by
        have := hv.ne
        fin_cases v <;> simp_all
      exact this ▸ hv
    ext a b
    fin_cases a <;> fin_cases b <;> simp [h01, h01.symm]
  · rintro rfl
    exact ⟨planarG_of_card_lt _ (by simp), connected_top⟩

/-- The hypotheses on the cited algorithms hold together on the two-vertex networks, with the
algorithm in which every vertex outputs `true`, for `ε = 1`, `L = 25`, `d = 2` and equal ranks. -/
theorem cds_planar_nonvacuous :
    (∀ (G : SimpleGraph (Fin 2)) (inp : Fin 2 → Bool), PlanarG G → G.Connected →
      IsTotalDom G (outT allTrue G inp 0) ∧
        ((outT allTrue G inp 0).card : ℝ) ≤ 6 * gammaTF G ∧
        ((outT allTrue G inp 0).card : ℝ) ≤ (1 + 1 / 6) * gammaT G) ∧
    OrderAlg (fun G : SimpleGraph (Fin 2) => PlanarG G) allTrue 0 (fun _ _ => 0) 25 0 2 ∧
    IsBroadcast allTrue ∧ (∃ G : SimpleGraph (Fin 2), PlanarG G ∧ G.Connected) := by
  obtain ⟨hB, -, -, -, hO, hA, -⟩ := cds_theorem5_nonvacuous
  exact ⟨fun G inp hp hc => hA G inp ((planar_connected_two G).1 ⟨hp, hc⟩),
    fun G inp hp hc => hO G inp ((planar_connected_two G).1 ⟨hp, hc⟩) hc, hB,
    ⟨⊤, (planar_connected_two ⊤).2 rfl⟩⟩

end CdsPlanar
