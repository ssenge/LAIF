import MinCutArray.Upper

/-!
# Content of the statements

The promises of the lower bounds are met by concrete instances, no algorithm without queries meets the
specifications, and the connectivity hypothesis is a real constraint.
-/

open Finset

namespace MinCutArray

variable {V : Type} {S : Type} [Fintype S] [DecidableEq S]

/-- Without queries the outcome distribution does not depend on the input. -/
theorem QAlg.prob_zero_queries (q : QAlg V 0 S) (a b : AdjArray V) (P : ℕ → Prop) [DecidablePred P] :
    q.prob a P = q.prob b P := rfl

/-- The hypotheses of Theorem 3 on the parameters hold for `t = 8`, `τ = 8`, `m = 32`, and every input of the
sparse family with `d = 2` meets the promise. -/
theorem content_allDensities (x : SCell 8 1 → Bool) (h : swtX x ≤ 8) :
    (4 * 8 ≤ 32 ∧ 32 * 32 ≤ (4 * 8) ^ 2 ∧ 1 ≤ 8 ∧ 4 * 8 ≤ 4 * 8 ∧ 8 * (4 * 8) ≤ 8 * 32) ∧
    (sgraph (t := 8) 8 (by norm_num) x).RatioAtMost 8 ∧
    (sgraph (t := 8) 8 (by norm_num) x).EdgesAtMost (2 * 32) ∧
    (sgraph (t := 8) 8 (by norm_num) x).Represents ((slisting (t := 8) 8 (by norm_num) (by norm_num)).arr x) ∧
    (sgraph (t := 8) 8 (by norm_num) x).IsMinCut (2 * swtX x) := by
  refine ⟨by norm_num, sgraph_ratio 8 (by norm_num) _ x, ?_, Listing.represents _ x,
    sIsMinCut 8 _ le_rfl x (by omega)⟩
  exact (sgraph_edges 8 (by norm_num) (by norm_num) x).trans (by norm_num)

/-- No algorithm without queries computes the minimum cut on the promise of Theorem 3: the conclusion of the lower
bounds fails for `T = 0` because such an algorithm does not meet the specification. -/
theorem content_no_zero_query (t τ r M : ℕ) [NeZero t] (hr : 2 * r < t) (hτ : 1 ≤ τ) (hτt : τ ≤ t)
    (hτr : 2 ≤ τ * (2 * r)) (hM : 4 * t * (2 * r) ≤ M) (q : QAlg (Vx t) 0 S) : ¬ q.ComputesOn τ M := by
  intro hq
  have hr0 : 0 < 2 * r := Nat.pos_of_ne_zero fun h => by simp [h] at hτr
  let e : SCell t r := (0, ⟨0, hr0⟩)
  let x₀ : SCell t r → Bool := fun _ => false
  let x₁ : SCell t r → Bool := fun i => decide (i = e)
  have h0 : swtX x₀ = 0 := by simp [swtX, x₀, ind]
  have h1 : swtX x₁ = 1 := by
    have : ∀ i, ind (x₁ i) = if i = e then 1 else 0 := by
      intro i
      by_cases h : i = e <;> simp [x₁, h, ind]
    simp [swtX, this]
  have H : ∀ x : SCell t r → Bool, swtX x ≤ 1 →
      2 / 3 ≤ q.prob ((slisting τ hτ hr).arr x) (· = 2 * swtX x) := by
    intro x hx
    exact hq (sgraph τ hr x) _ _ (sgraph_ratio τ hτ hr x) ((sgraph_edges τ hτ hr x).trans (by omega))
      (Listing.represents _ x) (sIsMinCut τ hr hτt x (by omega))
  have a := H x₀ (by omega)
  have b := H x₁ (by omega)
  rw [h0, q.prob_zero_queries _ ((slisting τ hτ hr).arr x₁)] at a
  rw [h1] at b
  have c := q.prob_add_le ((slisting τ hτ hr).arr x₁) (· = 2 * 0) (· = 2 * 1) (by intro n hn hn'; omega)
  linarith

/-- No algorithm without queries outputs a shore of a minimum cut, already for simple graphs on `45` vertices. -/
theorem content_shores_no_zero_query (q : QAlg (Vx5 9) 0 S) (dec : ℕ → Finset (Vx5 9)) :
    ¬ q.ComputesShores 1 dec := by
  classical
  intro hq
  obtain ⟨Ed, -, hE⟩ : ∃ Ed ⊆ (univ : Finset (ZMod 9 × ZMod 9)), Ed.card = 2 * 3 :=
    exists_subset_card_eq (by simp [ZMod.card])
  have hw : ∀ w ≤ 4, ∃ x : Cell 9 → Bool, wtX x = w := by
    intro w hw
    obtain ⟨s, -, hs⟩ : ∃ s ⊆ (univ : Finset (Cell 9)), s.card = w :=
      exists_subset_card_eq (by simp [ZMod.card]; omega)
    refine ⟨fun e => decide (e ∈ s), ?_⟩
    have : ∀ e, ind (decide (e ∈ s)) = if e ∈ s then 1 else 0 := by
      intro e
      by_cases h : e ∈ s <;> simp [h, ind]
    simp only [wtX, this, sum_boole, filter_univ_mem, Nat.cast_id, hs]
  obtain ⟨x₀, h0⟩ := hw 2 (by norm_num)
  obtain ⟨x₁, h1⟩ := hw 4 le_rfl
  let L := flisting (t := 9) 1 le_rfl Ed
  have H : ∀ x : Cell 9 → Bool, 2 / 3 ≤ q.prob (L.arr x) (fun n => (fgraph 1 Ed x).IsShore (dec n)) :=
    fun x => hq _ _ (fgraph_ratio 1 le_rfl Ed x) (L.represents x)
  have hdisj : ∀ n, (fgraph 1 Ed x₀).IsShore (dec n) → ¬ (fgraph 1 Ed x₁).IsShore (dec n) := by
    intro n hlo hhi
    have hne : (Eshore 9).Nonempty ∧ (Eshore 9)ᶜ.Nonempty :=
      ⟨⟨.inr 0, by simp [Eshore]⟩, ⟨.inl (.A, 0), by simp [Eshore]⟩⟩
    obtain ⟨Y, hY, hY', hcut⟩ := fcut_ACE 1 Ed x₀
    have hle := hlo.2.2 Y hY hY'
    rw [hcut, h0] at hle
    by_cases hP : dec n = Eshore 9 ∨ dec n = (Eshore 9)ᶜ
    · have : (fgraph 1 Ed x₀).cut (dec n) = 6 := by
        rcases hP with h | h
        · rw [h, (fcut_E 1 Ed x₀).1, hE]
        · rw [h, (fcut_E 1 Ed x₀).2, hE]
      omega
    · push Not at hP
      have hgt := (fcut_ge 1 3 Ed x₁ hE (by norm_num) (by norm_num) h1.le (dec n) hhi.1 hhi.2.1 hP.1 hP.2).2 h1
      have h' := hhi.2.2 (Eshore 9) hne.1 hne.2
      rw [(fcut_E 1 Ed x₁).1, hE] at h'
      omega
  have a := H x₀
  have b := H x₁
  rw [q.prob_zero_queries _ (L.arr x₁)] at a
  have c := q.prob_add_le (L.arr x₁) _ _ hdisj
  linarith

/-- The connectivity hypothesis fails with the constant `2`: on one vertex there is no cut, so the algorithm without
queries meets the specification. -/
theorem content_connectivity : ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (T : ℕ) (S : Type) [Fintype S]
    [DecidableEq S] (q : QAlg V T S), q.ComputesOn 1 (2 * Fintype.card V) →
      2 * (Fintype.card V : ℝ) ≤ T + 1 := by
  intro h
  let q : QAlg Unit 0 Unit :=
    { pos := fun _ => .inl (), phase := fun _ _ => 1, normSq_phase := by simp, U := fun _ => 1,
      init := (), out := fun _ => 0 }
  have hq : q.ComputesOn 1 (2 * Fintype.card Unit) := by
    intro G a m _ _ _ hm
    obtain ⟨X, hX, hX', -⟩ := hm.1
    obtain ⟨u, hu⟩ := hX
    obtain ⟨v, hv⟩ := hX'
    exact absurd (Subsingleton.elim v u ▸ hu) (mem_compl.1 hv)
  have := h Unit 0 Unit q hq
  norm_num at this

end MinCutArray
