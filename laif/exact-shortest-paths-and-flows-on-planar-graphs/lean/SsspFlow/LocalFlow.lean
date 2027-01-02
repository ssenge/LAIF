import SsspFlow.LocalFun
import SsspFlow.LocalFixed

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

/-!
# Maximum flow from local inputs

Each node initially holds the identifier of its second neighbour in rotation order,
using its own identifier if that neighbour is absent. Two rounds of copying along
these pointers give the third iterate. Together with the local marks this determines
the dual data for the fixed zigzag, so the flow computation can start in round three.
-/

namespace SsspFlow.Congest

open XNode Kind FourColor FlowScaling
open Cslib.Congest Cslib.Congest.Algorithm

/-- b2: two rounds with messages of one identifier give every node its `dloc`. -/
theorem dloc_two_rounds (n B : ℕ) (hB : n ≤ 2 ^ B) :
    ∃ (σ : Type) (A : Algorithm (Fin n) (LocIn n) σ B) (out : Fin n → σ → DualLoc n),
      ∀ {V : Type} [Fintype V] [DecidableEq V] (N : Net V) (e : V × V × Kind ≃ Fin n) (R : N.RPath)
        (hL1 : 1 ≤ R.L) (x y : (dualNet N e).G.Dart × Bool),
        Net.IsCut (dualNet N e) ((R.zigPath hL1 e).s (R.zigPath hL1 e).m) x →
        Net.IsCut (dualNet N e) ((R.zigPath hL1 e).s 0) y →
        ∀ (cap : N.G.Dart → ℤ) (a : Fin n),
          out a (A.run (dualNet N e).G (R.locIn e cap) 2 a) = R.dlocR e (R.zigPath hL1 e) x y cap a := by
  obtain ⟨f, hf⟩ := dloc_of_locIn n
  obtain ⟨σ, A, get, hA⟩ := chase_spec (Fin n) B
  let start (v : Fin n) (l : LocIn n) : Option (Fin n) × ℕ :=
    (l.nbrs[1]?, (l.nbrs[1]?.getD v).val)
  let readId (v : Fin n) (k : ℕ) : Fin n := if h : k < n then ⟨k, h⟩ else v
  refine ⟨_, A.keep start, fun v s => f v s.1 (readId v (get s.2)), ?_⟩
  intro V _ _ N e R hL1 x y hx hy cap a
  let M := dualNet N e
  let inp := fun v => start v (R.locIn e cap v)
  have hadj : ∀ v u, (inp v).1 = some u → M.G.Adj u v := by
    intro v u h
    change (M.rotList v)[1]? = some u at h
    exact ((M.mem_rotList v u).mp (List.mem_of_getElem? h)).symm
  have hfit : ∀ v, (inp v).2 < 2 ^ B :=
    fun v => (snd1 M v).isLt.trans_le hB
  have hget : get (A.run M.G inp 2 a) = (snd1 M (snd1 M (snd1 M a))).val :=
    hA M.G inp hadj hfit 2 a
  have hread (p : Fin n) : readId a p.val = p := by
    unfold readId
    rw [dif_pos p.isLt]
  rw [run_keep]
  change f a (R.locIn e cap a) (readId a (get (A.run M.G inp 2 a))) = _
  rw [hget, hread]
  exact hf N e R hL1 x y hx hy cap a

/-- b3: one algorithm with local inputs returns a maximum integer st-flow at the dart corners. -/
theorem exactFlow_local {Cr Cl cl : ℕ} (hC : RealizationBox Cr) (hL : DistanceLabelBox Cl cl)
    (hF : FaceIdBox) (hA : AggBox) (hE : ExactSsspBound) (a : ℕ) :
    ∃ C₀ c₀ : ℕ, ∀ n D : ℕ, 1 ≤ D →
      ∃ (σ : Type) (A : Algorithm (Fin n) (LocIn n) σ (C₀ * (logN n + 1) ^ c₀)) (out : Fin n → σ → ℤ) (T : ℕ),
        T ≤ C₀ * (logN n + 1) ^ c₀ * D ∧
        ∀ {V : Type} [Fintype V] [DecidableEq V] (N : Net V) (e : V × V × Kind ≃ Fin n) (R : N.RPath),
          N.toRot.Planar → N.toRot.Connected → (∀ v, ∃ u, N.G.Adj v u) → N.DiamLE D → 1 ≤ R.L → R.L ≤ D →
          ∀ cap : N.G.Dart → ℤ, (∀ z, 0 ≤ cap z) →
            (n + 1) * (∑ z : N.G.Dart, (cap z).toNat + 1) ≤ (n + 2) ^ a →
            let f := fun z : N.G.Dart => out (idx N e corner z)
              (A.run (dualNet N e).G (R.locIn e cap) T (idx N e corner z))
            ∃ lam : ℤ, R.IsStFlow f lam ∧ (∀ z, f z ≤ cap z) ∧
              ∀ (g : N.G.Dart → ℤ) (y' : ℤ), R.IsStFlow g y' → (∀ z, g z ≤ cap z) → y' ≤ lam := by
  obtain ⟨C, c, hflow⟩ := exactFlow_oneAlg_fixed hC hL hF hA hE a
  refine ⟨C + 2, c + 1, fun n D hD => ?_⟩
  let B := (C + 2) * (logN n + 1) ^ (c + 1)
  have hlog : logN n ≤ B := by
    calc
      logN n ≤ logN n + 1 := Nat.le_succ _
      _ ≤ (logN n + 1) ^ (c + 1) := Nat.le_self_pow (by omega) _
      _ ≤ B := Nat.le_mul_of_pos_left _ (by omega : 0 < C + 2)
  have hB : n ≤ 2 ^ B :=
    ((Nat.le_add_right n 2).trans (lt_two_pow_logN n).le).trans
      (Nat.pow_le_pow_right (by decide) hlog)
  have hbudget : 2 + C * (logN n + 1) ^ c ≤ B := by
    have hp : (logN n + 1) ^ c ≤ (logN n + 1) ^ (c + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ c)
    have hc := Nat.mul_le_mul_left C hp
    have hpos : 0 < (logN n + 1) ^ (c + 1) := by positivity
    unfold B
    rw [Nat.add_mul, Nat.add_comm 2]
    exact Nat.add_le_add hc (Nat.le_mul_of_pos_right _ hpos)
  have hw : C * (logN n + 1) ^ c ≤ B := (Nat.le_add_left _ _).trans hbudget
  obtain ⟨σ, A, out, T, hT, hA'⟩ := hflow n D hD
  obtain ⟨τ, P, read, hP⟩ := dloc_two_rounds n B hB
  refine ⟨_, P.seq 2 read (A.widen hw), fun v => Sum.elim (fun _ => 0) (out v), 2 + T, ?_, ?_⟩
  · calc
      2 + T ≤ 2 * D + C * (logN n + 1) ^ c * D :=
        Nat.add_le_add (Nat.le_mul_of_pos_right _ hD) hT
      _ ≤ B * D := by
        rw [← Nat.add_mul]
        exact Nat.mul_le_mul_right D hbudget
  intro V _ _ N e R hpl hcon hiso hdiam hL1 hLD cap hcap hsize f
  obtain ⟨x, y, hx, hy, hmax⟩ := hA' N e R hpl hcon hiso hdiam hL1 hLD
  have hinp : (fun v => read v (P.run (dualNet N e).G (R.locIn e cap) 2 v)) =
      R.dlocR e (R.zigPath hL1 e) x y cap :=
    funext (hP N e R hL1 x y hx hy cap)
  have heq : f = fun z : N.G.Dart => out (idx N e corner z)
      (A.run (dualNet N e).G (R.dlocR e (R.zigPath hL1 e) x y cap) T (idx N e corner z)) := by
    funext z
    unfold f
    rw [run_seq, hinp, run_widen] <;> rfl
  rw [heq]
  exact hmax cap hcap hsize

open PortalRoot

/-- At the first node of the triangle zigzag the two rounds recover a successor. -/
theorem dloc_two_rounds_nonvacuous :
    let Q := triPath.zigPath triPath_zig.1 triIds
    ∃ (σ : Type) (A : Algorithm (Fin 45) (LocIn 45) σ 6) (out : Fin 45 → σ → DualLoc 45)
      (x y : (dualNet triNet triIds).G.Dart × Bool) (a : Fin 45),
      Net.IsCut (dualNet triNet triIds) (Q.s Q.m) x ∧
      Net.IsCut (dualNet triNet triIds) (Q.s 0) y ∧
      let d := out a (A.run (dualNet triNet triIds).G (triPath.locIn triIds (fun _ => 3)) 2 a)
      d = triPath.dlocR triIds Q x y (fun _ => 3) a ∧ d.next ≠ none := by
  intro Q
  obtain ⟨σ, A, out, h⟩ := dloc_two_rounds 45 6 (by decide)
  obtain ⟨x, y, hx, hy⟩ := exactFlow_oneAlg_fixed_nonvacuous
  have hpos : 0 < Q.m := by
    obtain ⟨Q', hQ', _, _, hstart, hmem⟩ := triPath.exists_spath_fixed triPath_zig.1 triIds
    subst Q'
    obtain ⟨j, hj, he⟩ := (hmem 0 triPath_zig.1).2
    have hne : j ≠ 0 := by
      intro hj0
      subst j
      have hd := FlowEnd.injective (N := triNet) triIds (he.symm.trans hstart)
      exact triPath_zig.2.2.2.2.2 (congrArg (fun z => (node corner z : XNode (Fin 3) triNet.G.Dart)) hd)
    exact (Nat.pos_of_ne_zero hne).trans_le hj
  refine ⟨σ, A, out, x, y, Q.s 0, hx, hy, ?_⟩
  intro d
  have he : d = triPath.dlocR triIds Q x y (fun _ => 3) (Q.s 0) :=
    h triNet triIds triPath triPath_zig.1 x y hx hy (fun _ => 3) (Q.s 0)
  refine ⟨he, ?_⟩
  rw [he]
  change (triPath.dloc triIds Q x y (fun _ => 3) (Q.s 0)).next ≠ none
  rw [(OnePass.pathLinks triPath triIds Q x y (fun _ => 3) 0 (Nat.zero_le _)).2, if_pos hpos]
  simp

/-- Capacity three on the triangle satisfies the size bound with exponent two. -/
theorem exactFlow_local_nonvacuous :
    Nonempty (Fin 3 × Fin 3 × Kind ≃ Fin 45) ∧ 1 ≤ (2 : ℕ) ∧
    triNet.toRot.Planar ∧ triNet.toRot.Connected ∧ (∀ v, ∃ u, triNet.G.Adj v u) ∧
    triNet.DiamLE 2 ∧ 1 ≤ triPath.L ∧ triPath.L ≤ 2 ∧
    let cap := fun _ : triNet.G.Dart => (3 : ℤ)
    (∀ z, 0 ≤ cap z) ∧ (45 + 1) * (∑ z, (cap z).toNat + 1) ≤ (45 + 2) ^ 2 := by
  obtain ⟨hi, hD, hp, hc, ha, hd, hl, hu, hcap, hsize, _⟩ := exactFlow_oneAlg_nonvacuous
  exact ⟨hi, hD, hp, hc, ha, hd, hl, hu, hcap, hsize⟩


end SsspFlow.Congest
