import MWCUniversal

/-!
# Theorem 1 with the shortcut quality of the network

`shortcutQuality G` is the parameter of [2, Definition 2.2], and `mwc_shortcutQuality_lower_bound`
is Theorem 1 for it.
-/

namespace MWCUniversal

open Cslib.Congest SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The edges of `G` with both ends in `S`, as a graph on `V`: the graph `G[S]`. -/
def partGraph (G : SimpleGraph V) (S : Set V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∈ S ∧ v ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

open Classical in
/-- `G` admits shortcuts of quality `Q` [2, Definition 2.2]: for all pairwise disjoint connected
parts `P i` there are subgraphs `H i` of `G` and `c + d ≤ Q` such that two vertices of `P i` are
joined by a walk of length at most `d` in `G[P i] ∪ H i`, and every edge lies in at most `c` of the
`H i`. -/
def AdmitsShortcuts (G : SimpleGraph V) (Q : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : ι → Set V), (∀ i, (G.induce (P i)).Connected) →
    (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
    ∃ (H : ι → SimpleGraph V) (c d : ℕ), c + d ≤ Q ∧ (∀ i, H i ≤ G) ∧
      (∀ i, ∀ u ∈ P i, ∀ v ∈ P i, ∃ p : (partGraph G (P i) ⊔ H i).Walk u v, p.length ≤ d) ∧
      ∀ e : Sym2 V, (Finset.univ.filter (fun i => e ∈ (H i).edgeSet)).card ≤ c

/-- `ShortcutQuality(G)` of [2]: the least `Q` such that `G` admits shortcuts of quality `Q`. -/
noncomputable def shortcutQuality (G : SimpleGraph V) : ℕ := sInf {Q | AdmitsShortcuts G Q}

/-- With empty `H i`, every graph admits shortcuts of quality `|V|`, so the minimum exists. -/
theorem admitsShortcuts_card (G : SimpleGraph V) : AdmitsShortcuts G (Fintype.card V) := by
  classical
  intro ι _ P hP _
  refine ⟨fun _ => ⊥, 0, Fintype.card V, by simp, fun _ => bot_le, fun i u hu v hv => ?_, ?_⟩
  · obtain ⟨q, hq⟩ := ((hP i).preconnected ⟨u, hu⟩ ⟨v, hv⟩).exists_isPath
    let f : G.induce (P i) →g (partGraph G (P i) ⊔ ⊥) :=
      ⟨Subtype.val, fun {a b} h => Or.inl ⟨h, a.2, b.2⟩⟩
    refine ⟨q.map f, ?_⟩
    rw [Walk.length_map]
    exact hq.length_lt.le.trans (Fintype.card_subtype_le _)
  · intro e
    simp

theorem admitsShortcuts_shortcutQuality (G : SimpleGraph V) :
    AdmitsShortcuts G (shortcutQuality G) :=
  Nat.sInf_mem (s := {Q | AdmitsShortcuts G Q}) ⟨_, admitsShortcuts_card G⟩

theorem shortcutQuality_le_card (G : SimpleGraph V) : shortcutQuality G ≤ Fintype.card V :=
  Nat.sInf_le (admitsShortcuts_card G)

/-- The shortcut quality of a connected graph is at least its hop diameter (take `V` as the only
part), so it is not a trivial quantity. -/
theorem diam_le_shortcutQuality (G : SimpleGraph V) (hG : G.Connected) :
    G.diam ≤ shortcutQuality G := by
  classical
  haveI := hG.nonempty
  obtain ⟨u, v, huv⟩ := exists_dist_eq_diam (G := G)
  obtain ⟨H, c, d, hcd, hH, hd, -⟩ := admitsShortcuts_shortcutQuality G Unit (fun _ => Set.univ)
    (fun _ => (induceUnivIso G).connected_iff.2 hG) (fun i j h => (h (Subsingleton.elim i j)).elim)
  obtain ⟨p, hp⟩ := hd () u trivial v trivial
  have hle : partGraph G Set.univ ⊔ H () ≤ G := sup_le (fun _ _ h => h.1) (hH ())
  have h1 : G.dist u v ≤ (p.mapLe hle).length := dist_le _
  have h2 : (p.mapLe hle).length = p.length := Walk.length_map _ _
  omega

/-- Theorem 1: on every connected network with a cycle, every `α`-Apx-MWC algorithm with error at
most `1/3` needs `Ω̃(ShortcutQuality(G))` rounds, with the polylogarithmic factors `κ₁`, `κ₂` of
[2, Lemma 2.5] and [2, Lemma 4.2] explicit. Only weights `1` and `⌈α n⌉ + 1` are used. -/
theorem mwc_shortcutQuality_lower_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcyc : ¬ G.IsAcyclic) (B : ℕ) (hB : 1 ≤ B) (κ₁ κ₂ : ℝ)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 ≤ κ₂) (h25 : HWZLemma25 G B κ₁)
    (h42 : HWZLemma42 G (shortcutQuality G) κ₂)
    (α : ℝ) (hα : 1 ≤ α) {Ω σ : Type} [Fintype Ω] [Nonempty Ω]
    (A : Algorithm V ((V → ℕ) × Ω) σ B) (est : V → σ → ℕ) (T : ℕ)
    (hA : SolvesApxMWC G A est α (⌈α * Fintype.card V⌉₊ + 1) T) :
    (shortcutQuality G : ℝ) ≤ κ₂ * (κ₁ * (T + 1) + 2 * T + 2) :=
  mwc_universal_lower_bound G hconn hcyc B hB κ₁ κ₂ _ hκ₁ hκ₂ h25 h42 α hα A est T hA

/-- Non-vacuity: on `C4` all hypotheses of `mwc_shortcutQuality_lower_bound` hold together with
`B = 1`, `κ₁ = 3`, `κ₂ = 4`, `α = 1`, `T = 1`, and the shortcut quality of `C4` is positive. The
second cited statement is met by the gadget of distance `1`. -/
theorem mwc_shortcutQuality_nonvacuous :
    C4.Connected ∧ ¬ C4.IsAcyclic ∧ HWZLemma25 C4 1 3 ∧ HWZLemma42 C4 (shortcutQuality C4) 4 ∧
      0 < shortcutQuality C4 ∧
      ∃ (σ : Type) (A : Algorithm (Fin 4) ((Fin 4 → ℕ) × Unit) σ 1) (est : Fin 4 → σ → ℕ),
        SolvesApxMWC C4 A est 1 5 1 := by
  obtain ⟨hc, ha, h25, ⟨Γ, ℓ, hcut⟩, -, halg⟩ := mwc_universal_lower_bound_nonvacuous
  refine ⟨hc, ha, h25, ⟨1, Or.inr ⟨Unit, inferInstance, inferInstance, Γ, ℓ, hcut⟩, ?_⟩, ?_, halg⟩
  · have h : (shortcutQuality C4 : ℝ) ≤ 4 := by
      exact_mod_cast (shortcutQuality_le_card C4).trans (by simp)
    have h0 : (0 : ℝ) ≤ C4.diam := Nat.cast_nonneg _
    push_cast
    linarith
  · have h01 : C4.Adj 0 1 := by decide
    have h1 : C4.dist 0 1 = 1 := dist_eq_one_iff_adj.2 h01
    have h2 : C4.dist 0 1 ≤ C4.diam :=
      dist_le_diam (connected_iff_ediam_ne_top.1 hc)
    have := diam_le_shortcutQuality C4 hc
    omega

end MWCUniversal
