import SsspFlow.SimDefs

/-!
# Edges between hosts of the dual network

An edge between distinct hosts follows an edge of the original network.
For each ordered pair of hosts the two possible pairs of identifiers exchange
the roles of `r1` and `r2`. The identifier space has size `5 m²`.
-/

set_option autoImplicit false

namespace SsspFlow.Congest

open XNode Kind FourColor FlowScaling
open Cslib.Congest Cslib.Congest.Algorithm

theorem dual_host_adj {m : ℕ} (N : Net (Fin m)) (b a : Fin (idCard m))
    (h : (dualNet N (idEquiv m)).G.Adj b a) (hne : simHost m b ≠ simHost m a) :
    N.G.Adj (simHost m b) (simHost m a) := by
  exact ((dual_adj_cross (N := N) (e := idEquiv m) (b := b) (a := a) hne).mp h).1

/-- C3: at most two edges of the dual network go from one host to another. -/
theorem dual_cross_le {m : ℕ} (N : Net (Fin m)) (v u : Fin m) (hvu : v ≠ u) :
    Nat.card {p : Fin (idCard m) × Fin (idCard m) //
      simHost m p.1 = v ∧ simHost m p.2 = u ∧ (dualNet N (idEquiv m)).G.Adj p.1 p.2} ≤ 2 := by
  let edges : Set (Fin (idCard m) × Fin (idCard m)) :=
    {p | simHost m p.1 = v ∧ simHost m p.2 = u ∧ (dualNet N (idEquiv m)).G.Adj p.1 p.2}
  have hsub : edges ⊆ Set.range (crossId (idEquiv m) v u) := by
    rintro ⟨b, a⟩ ⟨rfl, rfl, h⟩
    exact ((dual_adj_cross (N := N) (e := idEquiv m) (b := b) (a := a) hvu).mp h).2
  calc
    Nat.card edges ≤ Nat.card (Set.range (crossId (idEquiv m) v u)) :=
      Nat.card_mono (Set.finite_range _) hsub
    _ ≤ Nat.card (Fin 2) :=
      Nat.card_le_card_of_surjective (Set.rangeFactorization (crossId (idEquiv m) v u))
        Set.rangeFactorization_surjective
    _ = 2 := Nat.card_fin 2

/-- C4: the identifiers of the dual network are only polynomially many. -/
theorem logN_idCard (m : ℕ) : logN (idCard m) ≤ 6 * logN m := by
  simp only [idCard, Fintype.card_prod, Fintype.card_fin, Kind.card_eq]
  exact (logN_dual m).trans (Nat.mul_le_mul_right _ (by decide : 4 ≤ 6))

/-- The ring edge over the dart from vertex zero to vertex one has distinct hosts. -/
theorem dual_host_adj_nonvacuous :
    ∃ b a : Fin (idCard 3), simHost 3 b = 0 ∧ simHost 3 a = 1 ∧
      (dualNet triNet (idEquiv 3)).G.Adj b a ∧ simHost 3 b ≠ simHost 3 a := by
  let b := idEquiv 3 (0, 1, r1)
  let a := idEquiv 3 (1, 0, r2)
  have hb : simHost 3 b = 0 := by simp [simHost, b]
  have ha : simHost 3 a = 1 := by simp [simHost, a]
  have hne : simHost 3 b ≠ simHost 3 a := by rw [hb, ha]; decide
  refine ⟨b, a, hb, ha, ?_, hne⟩
  apply (dual_adj_cross (N := triNet) (e := idEquiv 3) (b := b) (a := a) hne).mpr
  simp only [b, a, Equiv.symm_apply_apply]
  exact ⟨by decide, 0, by simp [crossId]⟩

/-- The edge from zero to one in the triangle carries a dual edge. -/
theorem dual_cross_le_nonvacuous :
    triNet.G.Adj 0 1 ∧ (0 : Fin 3) ≠ 1 ∧
      0 < Nat.card {p : Fin (idCard 3) × Fin (idCard 3) //
        simHost 3 p.1 = 0 ∧ simHost 3 p.2 = 1 ∧ (dualNet triNet (idEquiv 3)).G.Adj p.1 p.2} := by
  obtain ⟨b, a, hb, ha, h, hne⟩ := dual_host_adj_nonvacuous
  refine ⟨?_, by decide, Nat.card_pos_iff.mpr ⟨⟨⟨(b, a), hb, ha, h⟩⟩, inferInstance⟩⟩
  simpa only [hb, ha] using dual_host_adj triNet b a h hne

/-- The triangle has forty-five identifiers. -/
theorem logN_idCard_nonvacuous :
    idCard 3 = 45 ∧ logN (idCard 3) ≤ 6 * logN 3 := by
  refine ⟨?_, logN_idCard 3⟩
  norm_num [idCard, Fintype.card_prod, Fintype.card_fin, Kind.card_eq]

end SsspFlow.Congest

