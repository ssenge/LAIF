import SsspFlow.SimLoc
import SsspFlow.SimHost
import SsspFlow.LocalFlow
import SsspFlow.HostSimK

/-!
# Exact maximum flow on the original network

Each vertex simulates the dual nodes it hosts. For a pair of identifiers
incident to the host, the rotation list at the hosted endpoint determines
adjacency. At most two messages cross each directed edge in a round.
The tail of each dart reads its flow from the state of its corner.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace SsspFlow.Congest

open XNode Kind FourColor FlowScaling
open Cslib.Congest Cslib.Congest.Algorithm

/-- A local algorithm on the dual network gives a maximum flow algorithm on its hosts. -/
theorem exactFlow_onN (a : ℕ)
    (hloc : ∃ C₀ c₀ : ℕ, ∀ n D : ℕ, 1 ≤ D →
      ∃ (σ : Type) (A : Algorithm (Fin n) (LocIn n) σ (C₀ * (logN n + 1) ^ c₀)) (out : Fin n → σ → ℤ) (T : ℕ),
        T ≤ C₀ * (logN n + 1) ^ c₀ * D ∧
        ∀ {V : Type} [Fintype V] [DecidableEq V] (N : Net V) (e : V × V × Kind ≃ Fin n) (R : N.RPath),
          N.toRot.Planar → N.toRot.Connected → (∀ v, ∃ u, N.G.Adj v u) → N.DiamLE D → 1 ≤ R.L → R.L ≤ D →
          ∀ cap : N.G.Dart → ℤ, (∀ z, 0 ≤ cap z) →
            (n + 1) * (∑ z : N.G.Dart, (cap z).toNat + 1) ≤ (n + 2) ^ (a + 1) →
            let f := fun z : N.G.Dart => out (idx N e corner z)
              (A.run (dualNet N e).G (R.locIn e cap) T (idx N e corner z))
            ∃ lam : ℤ, R.IsStFlow f lam ∧ (∀ z, f z ≤ cap z) ∧
              ∀ (g : N.G.Dart → ℤ) (y' : ℤ), R.IsStFlow g y' → (∀ z, g z ≤ cap z) → y' ≤ lam) :
    ∃ C c : ℕ, ∀ m D : ℕ, 1 ≤ D →
      ∃ (σ : Type) (A : Algorithm (Fin m) (NodeIn m) σ (C * (logN m + 1) ^ c))
        (out : Fin m → σ → Fin m → ℤ) (T : ℕ),
        T ≤ C * (logN m + 1) ^ c * D ∧
        ∀ (N : Net (Fin m)) (R : N.RPath),
          N.toRot.Planar → N.toRot.Connected → (∀ v, ∃ u, N.G.Adj v u) → N.DiamLE D → 1 ≤ R.L → R.L ≤ D →
          ∀ cap : N.G.Dart → ℤ, (∀ z, 0 ≤ cap z) →
            (m + 1) * (∑ z : N.G.Dart, (cap z).toNat + 1) ≤ (m + 2) ^ a →
            let f := fun z : N.G.Dart => out z.fst (A.run N.G (R.nodeIn cap) T z.fst) z.snd
            ∃ lam : ℤ, R.IsStFlow f lam ∧ (∀ z, f z ≤ cap z) ∧
              ∀ (g : N.G.Dart → ℤ) (y' : ℤ), R.IsStFlow g y' → (∀ z, g z ≤ cap z) → y' ≤ lam := by
  obtain ⟨C₀, c₀, hlocal⟩ := hloc
  refine ⟨2 * C₀ * 6 ^ c₀, c₀, fun m D hD => ?_⟩
  obtain ⟨σ, A, out, T, hT, hflow⟩ := hlocal (idCard m) D hD
  obtain ⟨readLoc, hread⟩ := locIn_of_nodeIn m
  let attach (v : Fin m) (x : NodeIn m) := (v, x)
  let vin (_ : Fin m) (p : Fin m × NodeIn m) := readLoc p.1 p.2
  let view (p : Fin m × NodeIn m) (b i : Fin (idCard m)) : Prop :=
    if simHost m b = p.1 then i ∈ (readLoc p.1 p.2 b).nbrs
    else b ∈ (readLoc p.1 p.2 i).nbrs
  let sim := simulateView (k := 2) A (simHost m) view vin
  have hlog : logN (idCard m) + 1 ≤ 6 * (logN m + 1) := by
    have := logN_idCard m
    omega
  have hw : 2 * (C₀ * (logN (idCard m) + 1) ^ c₀) ≤
      2 * C₀ * 6 ^ c₀ * (logN m + 1) ^ c₀ := by
    calc
      _ ≤ 2 * (C₀ * (6 * (logN m + 1)) ^ c₀) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_left hlog c₀))
      _ = _ := by simp only [mul_pow, Nat.mul_assoc]
  refine ⟨_, (sim.keep attach).widen hw,
    fun v s u => out (idEquiv m (v, u, corner)) (s.2.2 (idEquiv m (v, u, corner))), T, ?_, ?_⟩
  · exact hT.trans (Nat.mul_le_mul_right D ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans hw))
  intro N R hpl hcon hiso hdiam hL hLD cap hcap hsize f
  have hm : m ≤ idCard m := by
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective (fun v : Fin m => (v, v, corner))
        (fun _ _ h => congrArg Prod.fst h)
  have hsum : (∑ z : N.G.Dart, (cap z).toNat + 1) ≤ (idCard m + 2) ^ a :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos m)).trans
      (hsize.trans (Nat.pow_le_pow_left (Nat.add_le_add_right hm 2) a))
  have hsize' : (idCard m + 1) * (∑ z : N.G.Dart, (cap z).toNat + 1) ≤
      (idCard m + 2) ^ (a + 1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul (Nat.le_succ _) hsum
  let inp := fun v => attach v (R.nodeIn cap v)
  have hin : ∀ i, R.locIn (idEquiv m) cap i = vin (simHost m i) (inp (simHost m i)) i :=
    fun i => (hread N R hL cap i).symm
  have hview : ∀ v b i, (simHost m b = v ∨ simHost m i = v) →
      (view (inp v) b i ↔ (dualNet N (idEquiv m)).G.Adj b i) := by
    intro v b i hv
    dsimp only [view, inp, attach]
    by_cases hb : simHost m b = v
    · rw [if_pos hb, ← hb, hread N R hL cap b]
      exact (dualNet N (idEquiv m)).mem_rotList b i
    · have hi := hv.resolve_left hb
      rw [if_neg hb, ← hi, hread N R hL cap i]
      exact ((dualNet N (idEquiv m)).mem_rotList i b).trans ⟨fun h => h.symm, fun h => h.symm⟩
  have heq : f = fun z : N.G.Dart => out (idx N (idEquiv m) corner z)
      (A.run (dualNet N (idEquiv m)).G (R.locIn (idEquiv m) cap) T (idx N (idEquiv m) corner z)) := by
    funext z
    have hz : simHost m (idx N (idEquiv m) corner z) = z.fst := by
      simp only [simHost, idx, Equiv.symm_apply_apply]
    unfold f
    rw [run_widen, run_keep]
    exact congrArg (out (idx N (idEquiv m) corner z))
      ((run_simulateView (k := 2) A (simHost m) view vin N.G (dualNet N (idEquiv m)).G
        inp (R.locIn (idEquiv m) cap) hin hview (dual_host_adj N) (dual_cross_le N) T z.fst).2
          (idx N (idEquiv m) corner z) hz)
  rw [heq]
  exact hflow N (idEquiv m) R hpl hcon hiso hdiam hL hLD cap hcap hsize'

/-- The exact maximum st-flow on N, from the cited results alone. -/
theorem exactFlow_onN_of_boxes {Cr Cl cl : ℕ} (hC : RealizationBox Cr) (hL : DistanceLabelBox Cl cl)
    (hF : FaceIdBox) (hA : AggBox) (hE : ExactSsspBound) (a : ℕ) :
    ∃ C c : ℕ, ∀ m D : ℕ, 1 ≤ D →
      ∃ (σ : Type) (A : Algorithm (Fin m) (NodeIn m) σ (C * (logN m + 1) ^ c))
        (out : Fin m → σ → Fin m → ℤ) (T : ℕ),
        T ≤ C * (logN m + 1) ^ c * D ∧
        ∀ (N : Net (Fin m)) (R : N.RPath),
          N.toRot.Planar → N.toRot.Connected → (∀ v, ∃ u, N.G.Adj v u) → N.DiamLE D → 1 ≤ R.L → R.L ≤ D →
          ∀ cap : N.G.Dart → ℤ, (∀ z, 0 ≤ cap z) →
            (m + 1) * (∑ z : N.G.Dart, (cap z).toNat + 1) ≤ (m + 2) ^ a →
            let f := fun z : N.G.Dart => out z.fst (A.run N.G (R.nodeIn cap) T z.fst) z.snd
            ∃ lam : ℤ, R.IsStFlow f lam ∧ (∀ z, f z ≤ cap z) ∧
              ∀ (g : N.G.Dart → ℤ) (y' : ℤ), R.IsStFlow g y' → (∀ z, g z ≤ cap z) → y' ≤ lam := by
  exact exactFlow_onN a (exactFlow_local hC hL hF hA hE (a + 1))

/-- Capacity three on the triangle satisfies both size bounds for exponent three on the hosts. -/
theorem exactFlow_onN_nonvacuous :
    1 ≤ (2 : ℕ) ∧ triNet.toRot.Planar ∧ triNet.toRot.Connected ∧ (∀ v, ∃ u, triNet.G.Adj v u) ∧
    triNet.DiamLE 2 ∧ 1 ≤ triPath.L ∧ triPath.L ≤ 2 ∧
    let cap := fun _ : triNet.G.Dart => (3 : ℤ)
    (∀ z, 0 ≤ cap z) ∧ (3 + 1) * (∑ z, (cap z).toNat + 1) ≤ (3 + 2) ^ 3 ∧
    (idCard 3 + 1) * (∑ z, (cap z).toNat + 1) ≤ (idCard 3 + 2) ^ (3 + 1) := by
  obtain ⟨_, hD, hp, hc, ha, hd, hl, hu, hcap, hsize⟩ := exactFlow_local_nonvacuous
  refine ⟨hD, hp, hc, ha, hd, hl, hu, hcap, ?_, ?_⟩
  · have hcard : Fintype.card triNet.G.Dart = 6 := by decide
    norm_num [Finset.sum_const, Finset.card_univ, hcard]
  · rw [logN_idCard_nonvacuous.1]
    exact hsize.trans (Nat.pow_le_pow_right (by decide) (by decide : 2 ≤ 3 + 1))

/-- With capacity three on every dart of the triangle, a feasible flow of value six
gives a lower bound of six for every maximum flow value. -/
theorem exactFlow_onN_of_boxes_nonvacuous :
    1 ≤ (2 : ℕ) ∧ triNet.toRot.Planar ∧ triNet.toRot.Connected ∧ (∀ v, ∃ u, triNet.G.Adj v u) ∧
    triNet.DiamLE 2 ∧ 1 ≤ triPath.L ∧ triPath.L ≤ 2 ∧
    let cap := fun _ : triNet.G.Dart => (3 : ℤ)
    (∀ z, 0 ≤ cap z) ∧ (3 + 1) * (∑ z, (cap z).toNat + 1) ≤ (3 + 2) ^ 3 ∧
    (∃ f, triPath.IsStFlow f 6 ∧ ∀ z, f z ≤ cap z) ∧
    ∀ lam : ℤ, (∀ (g : triNet.G.Dart → ℤ) (y : ℤ), triPath.IsStFlow g y →
      (∀ z, g z ≤ cap z) → y ≤ lam) → 6 ≤ lam := by
  obtain ⟨hD, hp, hc, ha, hd, hl, hu, hcap, hsize, _⟩ := exactFlow_onN_nonvacuous
  refine ⟨hD, hp, hc, ha, hd, hl, hu, hcap, hsize, triPath_stFlow.1, ?_⟩
  intro lam hmax
  obtain ⟨f, hf, hle⟩ := triPath_stFlow.1
  exact hmax f 6 hf hle

end SsspFlow.Congest

