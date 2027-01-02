import SsspFlow.LocalDefs

/-!
# Maximum flow along a fixed zigzag path

The zigzag path contains both portal corners of each path edge. At either endpoint
the cut uses the first neighbour in rotation order. Restricting the two arc maps
to neighbours preserves the inputs of the scaling passes and the final distance run.
-/

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

open scoped ENNReal

namespace SsspFlow.Congest

open XNode Kind FourColor FlowScaling
open Cslib.Congest Cslib.Congest.Algorithm

namespace Net

variable {V : Type} [Fintype V] [DecidableEq V] {N : Net V}

/-- The fixed zigzag path starts at the first corner and contains all portal corners. -/
theorem RPath.exists_spath_fixed (R : N.RPath) (hL : 1 ≤ R.L) {n : ℕ} (e : V × V × Kind ≃ Fin n) :
    ∃ Q : SPath (dualNet N e), Q = R.zigPath hL e ∧ Q.i = 0 ∧ Q.m + 5 ≤ 8 * R.L ∧ Q.s 0 = idx N e corner (R.a 0) ∧
      ∀ k, k < R.L → (∃ j, j ≤ Q.m ∧ Q.s j = idx N e corner (R.a k)) ∧
        ∃ j, j ≤ Q.m ∧ Q.s j = idx N e corner (N.rotPerm.symm (R.a k)) := by
  obtain ⟨hnd, hch, hlen, hhd, hmem⟩ := R.zig_spec hL
  have hinj : Function.Injective (xPad N e).ι := Function.LeftInverse.injective (xPad N e).back_ι
  have hne : R.zig.map (xPad N e).ι ≠ [] := by
    intro h
    rw [List.map_eq_nil_iff] at h
    rw [h] at hhd
    simp at hhd
  have hnd' := hnd.map hinj
  have hch' : (R.zig.map (xPad N e).ι).IsChain (dualNet N e).G.Adj :=
    List.isChain_map_of_isChain _ (fun _ _ h => padNet_adj_ι (P := xPad N e) (N₀ := N.xNet) h) hch
  refine ⟨SPath.ofList _ hne hnd' hch', rfl, rfl, ?_, ?_, fun k hk => ⟨?_, ?_⟩⟩
  · show (R.zig.map (xPad N e).ι).length - 1 + 5 ≤ 8 * R.L
    rw [List.length_map]
    omega
  · exact SPath.ofList_zero _ hne hnd' hch' (by rw [List.head?_map, hhd]; rfl)
  · exact SPath.ofList_mem _ hne hnd' hch' (List.mem_map.2 ⟨_, (hmem k hk).1, rfl⟩)
  · exact SPath.ofList_mem _ hne hnd' hch' (List.mem_map.2 ⟨_, (hmem k hk).2, rfl⟩)

/-- Each node has a first neighbour in the dual network of a path. -/
theorem RPath.exists_cut_fixed (R : N.RPath) {n D : ℕ} (e : V × V × Kind ≃ Fin n)
    (hdiam : N.DiamLE D) (a : Fin n) :
    ∃ x : (dualNet N e).G.Dart × Bool, Net.IsCut (dualNet N e) a x := by
  have hne : idx N e corner (R.a 0) ≠ idx N e m1 (R.a 0) := fun h => by
    have := e.injective h
    simp at this
  have hadj : ∃ c, (dualNet N e).G.Adj a c := by
    by_cases h : a = idx N e corner (R.a 0)
    · exact exists_adj_of_diam _ (dualNet_diam hdiam) (h ▸ hne)
    · exact exists_adj_of_diam _ (dualNet_diam hdiam) h
  obtain ⟨c, hc⟩ := hadj
  have hn : (dualNet N e).rotList a ≠ [] := by
    intro he
    rw [← (dualNet N e).mem_rotList, he] at hc
    simp at hc
  exact ⟨(⟨(a, ((dualNet N e).rotList a).head hn),
    ((dualNet N e).mem_rotList _ _).1 (List.head_mem hn)⟩, true),
    rfl, List.head?_eq_some_head hn, rfl⟩

/-- Both length inputs agree with the unrestricted ones on the rotation list. -/
theorem RPath.inputs_local_fixed (R : N.RPath) {n : ℕ} (e : V × V × Kind ≃ Fin n) (Q : SPath (dualNet N e))
    (x₀ y₀ : (dualNet N e).G.Dart × Bool) (cap C : N.G.Dart → ℤ) (hC : ∀ d, 0 ≤ C d) (c : Fin n → ℕ)
    (hc : ∀ x, c (idx N e corner x) = (C x).toNat ∧ c (idx N e m1 x) = (C x).toNat) :
    (∀ a, flagIn (dualNet N e) (R.scaled (natG C) e) Q.r Q.sp (some (x₀, y₀)) a =
        (R.dlocR e Q x₀ y₀ cap a).flag (1 + ∑ x : N.G.Dart, (C x).toNat) (c a)) ∧
    ∀ (φ : Fin n → ℕ∞) (a : Fin n),
      (dualNet N e).oracleIn (R.exactLen e C) φ a =
        (R.dlocR e Q x₀ y₀ cap a).oracle (1 + 9 * ∑ x : N.G.Dart, (C x).toNat) (9 * c a) (φ a) := by
  obtain ⟨hflag, horacle⟩ := R.inputs_local e Q x₀ y₀ cap C hC c hc
  have hn : ∀ a, (R.dloc e Q x₀ y₀ cap a).nbrs = (dualNet N e).rotList a := fun _ => rfl
  constructor
  · intro a
    refine (hflag a).trans (Prod.ext ?_ rfl)
    simp only [DualLoc.flag, RPath.dlocR, hn, LocalIn.mk.injEq, true_and]
    constructor <;> funext u <;> by_cases hu : u ∈ (dualNet N e).rotList a <;> simp [hu]
  · intro φ a
    refine (horacle φ a).trans ?_
    simp only [DualLoc.oracle, RPath.dlocR, hn, OracleIn.mk.injEq, true_and, and_true]
    constructor <;> funext u <;> by_cases hu : u ∈ (dualNet N e).rotList a <;> simp [hu]

end Net

/-- Every portal corner occurs on the path used for the portal bounds. -/
theorem portalBounds_path_mem_fixed {Cr Cl cl : ℕ} (hC : RealizationBox Cr) (hL : DistanceLabelBox Cl cl)
    (hF : FaceIdBox) (hA : AggBox) (K : ℕ) (hK : 4 ≤ K) :
    ∃ C c : ℕ, ∀ n D : ℕ, 1 ≤ D →
      ∃ (σ : Type) (A : Algorithm (Fin n) (FlagIn n) σ (C * (logN n + 1) ^ c)) (U : ℕ)
        (out : Fin n → σ → Fin n → Fin n → ℝ≥0∞), 1 ≤ U ∧
        ∀ {V : Type} [Fintype V] [DecidableEq V] (N : Net V) (e : V × V × Kind ≃ Fin n) (R : N.RPath),
          N.toRot.Planar → N.toRot.Connected → (∀ v, ∃ u, N.G.Adj v u) → N.DiamLE D → ∀ hL1 : 1 ≤ R.L, R.L ≤ D →
          ∃ (Q : SPath (dualNet N e)) (x y : (dualNet N e).G.Dart × Bool),
            Q = R.zigPath hL1 e ∧ Q.i = 0 ∧ Q.m ≤ 8 * D + 6 ∧
            Net.IsCut (dualNet N e) (Q.s Q.m) x ∧ Net.IsCut (dualNet N e) (Q.s 0) y ∧
              (∀ z, R.Corner z → ∃ j, j ≤ Q.m ∧ Q.s j = idx N e corner z) ∧
            ∀ g : V → V → ℕ, (∀ u w, ¬ N.G.Adj u w → g u w = 0) → 18 * n * N.capM g + 1 ≤ (n + 2) ^ K →
            ∀ (v : Fin n) (z z' : N.G.Dart), R.Corner z → R.Corner z' →
              36 * R.plane.least (N.costZ g) (N.toRot.dual.tail z) (N.toRot.dual.tail z') ≤
                  5 * (portalB n U (out v (A.run (dualNet N e).G
                    (flagIn (dualNet N e) (R.scaled g e) Q.r Q.sp (some (x, y)))
                    (C * (logN n + 1) ^ c * (8 * D + 6) * 12) v) (idx N e corner z) (idx N e corner z')) : ℤ) ∧
                (portalB n U (out v (A.run (dualNet N e).G
                    (flagIn (dualNet N e) (R.scaled g e) Q.r Q.sp (some (x, y)))
                    (C * (logN n + 1) ^ c * (8 * D + 6) * 12) v) (idx N e corner z) (idx N e corner z')) : ℤ) ≤
                  9 * R.plane.least (N.costZ g) (N.toRot.dual.tail z) (N.toRot.dual.tail z') := by
  obtain ⟨C, c, hPV⟩ := pathValues_of_boxes hC hL hF hA K
  refine ⟨C, c, fun n D hD => ?_⟩
  have h12 : 12 ≤ (n + 2) ^ K :=
    calc 12 ≤ 2 ^ 4 := by norm_num
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
      _ ≤ (n + 2) ^ K := Nat.pow_le_pow_left (by omega) K
  obtain ⟨σ, A, U, out, hU, hval⟩ := hPV n 12 (8 * D + 6) (by norm_num) h12 (by omega)
  refine ⟨σ, A, U, out, hU, ?_⟩
  intro V _ _ N e R hpl hcon hiso hdiam hL1 hLD
  obtain ⟨Q, hQ, hi, hm, -, hmem⟩ := R.exists_spath_fixed hL1 e
  have hdiam' : (dualNet N e).DiamLE (8 * D + 6) := diamLE_mono (dualNet_diam hdiam) (by omega)
  obtain ⟨x, hx⟩ := R.exists_cut_fixed e hdiam (Q.s Q.m)
  obtain ⟨y, hy⟩ := R.exists_cut_fixed e hdiam (Q.s 0)
  have hcor : ∀ z, R.Corner z → ∃ j, j ≤ Q.m ∧ Q.s j = idx N e corner z := by
    rintro z ⟨k, hk, rfl | rfl⟩
    exacts [(hmem k hk).1, (hmem k hk).2]
  refine ⟨Q, x, y, hQ, hi, by omega, hx, hy, hcor, fun g hg hB v z z' hz hz' => ?_⟩
  obtain ⟨j, hj, hjz⟩ := hcor z hz
  obtain ⟨j', hj', hjz'⟩ := hcor z' hz'
  have h := hval (dualNet N e) (R.scaled g e) Q x y
    (dualNet_planar hpl hiso hdiam hcon) hdiam' (R.lensIn_scaled hg e hB) (by omega)
    hx.1 hy.1 hx.2.2 hy.2.2 v j j' hj hj'
  rw [hjz, hjz'] at h
  exact R.portal_bounds hL1 g e hU hz hz' h.1 h.2

/-- Restriction of arc maps leaves the pointers for transferring costs unchanged. -/
theorem OnePass.cFrom_fixed {n : ℕ} {V : Type} [Fintype V] [DecidableEq V] {N : Net V}
    (R : N.RPath) (e : V × V × Kind ≃ Fin n) (Q : SPath (dualNet N e))
    (x y : (dualNet N e).G.Dart × Bool) (cap : N.G.Dart → ℤ) (z : N.G.Dart) :
    (R.dlocR e Q x y cap (idx N e corner z)).cFrom = none ∧
    (R.dlocR e Q x y cap (idx N e m1 z)).cFrom = some (idx N e corner z) := by
  obtain ⟨_, _, _, _, _, _, h₁, h₂, _⟩ := OnePass.links R e Q x y cap z
  exact ⟨h₁, h₂⟩

section
open OnePass SsspFlow.PathPipe

/-- **One pass in `Õ(D)` rounds**, from data that hold the capacity of every dart at its corner, the total
`S` of the initial capacities and a tree towards the first node of `Q`. -/
theorem onePass_of_boxes_fixed {Cr Cl cl : ℕ} (hC : RealizationBox Cr) (hL : DistanceLabelBox Cl cl)
    (hF : FaceIdBox) (hA : AggBox) (hE : ExactSsspBound) (a : ℕ) :
    ∃ C₀ c₀ : ℕ, ∀ n D : ℕ, 1 ≤ D →
      ∃ (σ : Type) (P : Algorithm (Fin n) (DualLoc n × PassData n) σ (C₀ * (logN n + 1) ^ c₀))
        (upd : Fin n → DualLoc n × PassData n → σ → PassData n) (T : ℕ),
        0 < T ∧ T ≤ C₀ * (logN n + 1) ^ c₀ * D ∧
        ∀ {V : Type} [Fintype V] [DecidableEq V] (N : Net V) (e : V × V × Kind ≃ Fin n) (R : N.RPath),
          N.toRot.Planar → N.toRot.Connected → (∀ v, ∃ u, N.G.Adj v u) → N.DiamLE D → ∀ hL1 : 1 ≤ R.L,
          R.L ≤ D →
          ∃ (Q : SPath (dualNet N e)) (x y : (dualNet N e).G.Dart × Bool)
            (B : (N.G.Dart → ℤ) → N.toRot.dual.Vertex → N.toRot.dual.Vertex → ℤ),
            Q = R.zigPath hL1 e ∧ Q.i = 0 ∧ Q.m ≤ 8 * D + 6 ∧
            Net.IsCut (dualNet N e) (Q.s Q.m) x ∧ Net.IsCut (dualNet N e) (Q.s 0) y ∧
            ∀ (cap C : N.G.Dart → ℤ) (i S : ℕ) (d : Fin n → PassData n),
              (∀ z, 0 ≤ C z) → S ≤ (n + 2) ^ a → i < Nat.clog 5 ((n + 2) ^ a) →
              ∑ z, C z = 9 ^ i * (S : ℤ) →
              (∀ v, (d v).S = S ∧ (d v).i = i) →
              (∀ z, (d (idx N e corner z)).c = (C z).toNat) →
              (∀ v p, (d v).par = some p → (dualNet N e).G.Adj p v) →
              (∀ v, (fun w => ((d w).par).getD w)^[5 * D + 6] v = Q.s 0) →
              (∀ u ∈ R.portals, ∀ v ∈ R.portals,
                36 * R.plane.least C u v ≤ 5 * B C u v ∧ B C u v ≤ 9 * R.plane.least C u v) ∧
              ∃ (ψ : N.toRot.dual.Vertex → ℤ) (J : ℤ),
                R.plane.Sys R.portals C (B C) J ψ ∧
                (∀ J', (∃ ψ', R.plane.Sys R.portals C (B C) J' ψ') → J' ≤ J) ∧ 0 ≤ J ∧
                let inp := fun v => (R.dlocR e Q x y cap v, d v)
                let d' := fun v => upd v (inp v) (P.run (dualNet N e).G inp T v)
                let ϕ := fill R.portals (R.portals_nonempty hL1) ψ fun u v => 9 * R.plane.least C u v
                (∀ v, (d' v).S = S ∧ (d' v).i = i + 1 ∧ (d' v).par = (d v).par ∧
                  (d' v).β = 9 * (d v).β + J.toNat) ∧
                ∀ z, 0 ≤ ϕ (N.toRot.dual.tail z) ∧ 0 ≤ 9 * C z - flow R.plane ϕ J z ∧
                  (d' (idx N e corner z)).c = (9 * C z - flow R.plane ϕ J z).toNat ∧
                  (d' (idx N e corner z)).Φ = 9 * (d (idx N e corner z)).Φ + (ϕ (N.toRot.dual.tail z)).toNat := by
  classical
  obtain ⟨K, hK, hsizes⟩ := sizeExponent a
  obtain ⟨bits, hlog, hbits⟩ := bitBudget K
  obtain ⟨P, p, hp⟩ := portalBounds_path_mem_fixed hC hL hF hA K hK
  obtain ⟨O, o, ho⟩ := exactPass_corners hE K
  obtain ⟨C₀, c₀, hc₀⟩ := resources P p O o bits hlog
  refine ⟨C₀, c₀, fun n D hD => ?_⟩
  let M := (n + 2) ^ K
  let b := bits n
  let W := C₀ * (logN n + 1) ^ c₀
  let u := P * (logN n + 1) ^ p
  let r := O * logN n ^ o
  let q := 8 * D + 6
  let t := 5 * D + 6
  obtain ⟨hb, hu, hr, htime⟩ := hc₀ n D hD
  have hw : b ≤ W := (Nat.le_succ b).trans hb
  have hM : M < 2 ^ b := (hbits n).1
  obtain ⟨σA, A, U, out, _, hA'⟩ := hp n D hD
  obtain ⟨σE, E, dist, hE'⟩ := ho n D hD
  obtain ⟨σH, H, get, hH⟩ := chase_spec (Fin n) b
  obtain ⟨σG, F, words, hF'⟩ := gather_spec (Fin n) b
  obtain ⟨solve, hsolve⟩ := rootSolve n
  let p₁ := OnePass.step hw (exch (Fin n) b) 1
    (fun _ (z : DualLoc n × PassData n) => min z.2.c M)
    (fun _ z s => ({ l := z.1, d := z.2, c := localCost z.1 z.2 s.2 } : Memory n))
  let p₂ := p₁.follow (OnePass.step hw H 3
    (fun _ (z : Memory n) => (z.l.symF, min z.d.c M))
    (fun _ z s => { z with rev := get s }))
  let p₃ := p₂.follow (OnePass.step hu A (u * q * 12)
    (fun _ (z : Memory n) => z.l.flag (1 + z.total) z.c)
    (fun v z s => { z with tab := fun a' b' => portalB n U (out v s a' b') }))
  let p₄ := p₃.follow (OnePass.step hb F q
    (fun v (z : Memory n) => z.sendWord M v)
    (fun v z s => { z with ans := answer M solve v z.tab (words s) }))
  let p₅ := p₄.follow (OnePass.step hb (pipeAlg (Fin n) b) (2 * q)
    (fun v (z : Memory n) => z.pipe v)
    (fun v z s => { z with pot := pipeOut v s }))
  let p₆ := p₅.follow (OnePass.step hw H t
    (fun _ (z : Memory n) => (z.d.par, min z.ans.2 M))
    (fun _ z s => { z with j := get s }))
  let p₇ := p₆.follow (OnePass.step hr E (r * t)
    (fun _ (z : Memory n) => z.l.oracle (1 + 9 * z.total) (9 * z.c) (offset z.l z.pot))
    (fun v z s => { z with own := (dist v s).1.toNat }))
  let alg := p₇.follow (OnePass.step hw H 3
    (fun _ (z : Memory n) => (z.l.oppF, min z.own M))
    (fun _ z s => OnePass.update z.l z.d z.j z.own (get s)))
  obtain ⟨σ, A₀, read, hread⟩ := alg.real
  refine ⟨σ, A₀, fun v _ s => read v s, rounds u r D, by unfold rounds; omega, htime, ?_⟩
  intro V _ _ N e R hpl hcon hiso hdiam hL1 hLD
  obtain ⟨Q, x, y, hQ, hiQ, hm, hx, hy, hmem, htab⟩ :=
    hA' N e R hpl hcon hiso hdiam hL1 hLD
  let G := (dualNet N e).G
  letI : DecidableRel G.Adj := inferInstanceAs (DecidableRel (dualNet N e).G.Adj)
  let flags := fun X : N.G.Dart → ℤ =>
    flagIn (dualNet N e) (R.scaled (Net.natG X) e) Q.r Q.sp (some (x, y))
  let tab := fun (X : N.G.Dart → ℤ) (v w : Fin n) =>
    portalB n U (out (Q.s 0) (A.run G (flags X) (u * q * 12) (Q.s 0)) v w)
  refine ⟨Q, x, y, fun X => R.cornerB e (tab X), hQ, hiQ, hm, hx, hy, ?_⟩
  intro cap C i S d hC' hS hi hsum hd hdart hpar htree
  let l := R.dlocR e Q x y cap
  let inp := fun v => (l v, d v)
  obtain ⟨hs, hc, hc9, hc'⟩ := costFacts C i S hC' hsum
  have hsize : 18 * n * N.capM (Net.natG C) + 1 ≤ M ∧
      18 * N.capM (Net.natG C) ≤ M := by
    rw [hc]
    have h := hsizes n i S hS hi
    unfold M
    rw [mul_add 18 n 1, add_mul] at h
    omega
  have hcost (z : N.G.Dart) : (C z).toNat ≤ M := by
    have := hc' z
    have h := hsize.2
    rw [hc] at h
    omega
  have hsmall (z : N.G.Dart) : min (d (idx N e corner z)).c M = (C z).toNat := by
    rw [hdart, min_eq_left (hcost z)]
  let c := fun v => (p₁.eval G inp v).c
  have hlocal (z : N.G.Dart) :
      c (idx N e corner z) = (C z).toNat ∧ c (idx N e m1 z) = (C z).toNat := by
    obtain ⟨h₁, h₂⟩ := cFrom_fixed R e Q x y cap z
    have h₃ : G.Adj (idx N e corner z) (idx N e m1 z) := adj_idx (by simp [Net.xList])
    let send := fun v => min (d v).c M
    have hex (v : Fin n) : c v = localCost (l v) (d v)
        (fun w => if G.Adj w v then some (send w) else none) := by
      change localCost (l v) (d v) (((exch (Fin n) b).run G send 1 v).2) = _
      rw [run_exch G send (fun w => (min_le_right _ M).trans_lt hM)]
    rw [hex, hex]
    unfold localCost l
    rw [h₁, h₂]
    simpa [h₃, send, hsmall] using hdart z
  obtain ⟨hflag, horacle⟩ := R.inputs_local_fixed e Q x y cap C hC' c hlocal
  have htot (v : Fin n) : 9 ^ (d v).i * (d v).S = ∑ z, (C z).toNat := by
    rw [(hd v).1, (hd v).2, hs]
  let rev := fun v => (p₂.eval G inp v).rev
  have hrev (z : N.G.Dart) :
      rev (idx N e corner (N.rotPerm.symm z)) = (C z.symm).toNat := by
    let a' := fun v => ((l v).symF, min (d v).c M)
    have h := hH G a' (fun v w he => valid R e Q x y cap v w (.inl he))
      (fun v => (min_le_right _ M).trans_lt hM) 3 (idx N e corner (N.rotPerm.symm z))
    change get (H.run G a' 3 _) = _
    rw [h]
    change min (d ((fun v => (l v).symF.getD v)^[3] (idx N e corner (N.rotPerm.symm z)))).c M = _
    have hr : (fun v => (l v).symF.getD v)^[3] (idx N e corner (N.rotPerm.symm z)) =
        idx N e corner z.symm := (routes R e Q x y cap z).1
    rw [hr, hsmall]
  have htable : (p₃.eval G inp (Q.s 0)).tab = tab C := by
    have he : (fun v => (l v).flag (1 + 9 ^ (d v).i * (d v).S) (c v)) = flags C := by
      funext v
      rw [htot]
      exact (hflag v).symm
    change (fun a' b' => portalB n U (out (Q.s 0)
      (A.run G (fun v => (l v).flag (1 + 9 ^ (d v).i * (d v).S) (c v))
        (u * q * 12) (Q.s 0)) a' b')) = _
    rw [he] <;> rfl
  let packet := fun v => pack M v (l v) (d v).c (rev v)
  let gi := fun v => ((l v).prev, (l v).next, code (packet v))
  let xs := (List.range (Q.m + 1)).map fun j => code (packet (Q.s j))
  have hgather : words (F.run G gi q (Q.s 0)) = xs :=
    hF' G gi Q.s Q.m Q.adj Q.inj
      (fun j hj => (pathLinks R e Q x y cap j hj).1)
      (fun j hj => (pathLinks R e Q x y cap j hj).2)
      (fun v => (Fintype.equivFin (Packet n M) (packet v)).isLt.trans (hbits n).2) q hm
  let w := readWords M (Q.s 0) xs
  obtain ⟨hwds, hans⟩ := answer_map M solve (Q.s 0) (tab C) Q.m (fun j => packet (Q.s j))
  have hword (j : ℕ) (hj : j ≤ Q.m) : w j = unpack (packet (Q.s j)) := hwds j hj
  have hid (j : ℕ) (hj : j ≤ Q.m) : (w j).1 = Q.s j := by rw [hword j hj] <;> rfl
  have hbnd := htab (Net.natG C) (Net.natG_off C) hsize.1 (Q.s 0)
  rw [Net.costZ_natG hC'] at hbnd
  have hroot := hsolve N e R hpl hcon hL1 Q C w (tab C) hC' hmem hid
  have ha : ∀ j, j ≤ Q.m → ∀ k, k < R.L → Q.s j = idx N e corner (R.a k) →
      (w j).2.1 = some (idx N e corner (N.rotPerm.symm (R.a k)), (C (R.a k)).toNat) := by
    intro j hj k hk he
    rw [hword j hj, he]
    have hmark := (marks R e Q x y cap (R.a k)).1.mpr ⟨k, hk, rfl⟩
    simp [packet, unpack, pack, l, Net.RPath.dlocR, hmark, small, hsmall]
  have ha' : ∀ j, j ≤ Q.m → (w j).2.1.isSome →
      ∃ k, k < R.L ∧ Q.s j = idx N e corner (R.a k) := by
    intro j hj h
    apply (marked R e Q x y cap (Q.s j)).1
    rw [hword j hj] at h
    simpa [packet, unpack, pack, l, Net.RPath.dlocR] using h
  have hb' : ∀ j, j ≤ Q.m → ∀ k, k < R.L → Q.s j = idx N e corner (N.rotPerm.symm (R.a k)) →
      (w j).2.2 = some (C (R.a k).symm).toNat := by
    intro j hj k hk he
    rw [hword j hj, he]
    have hmark := (marks R e Q x y cap (N.rotPerm.symm (R.a k))).2.mpr ⟨k, hk, rfl⟩
    simp [packet, unpack, pack, l, Net.RPath.dlocR, hmark, small, hrev, min_eq_left (hcost (R.a k).symm)]
  have hb'' : ∀ j, j ≤ Q.m → (w j).2.2.isSome →
      ∃ k, k < R.L ∧ Q.s j = idx N e corner (N.rotPerm.symm (R.a k)) := by
    intro j hj h
    apply (marked R e Q x y cap (Q.s j)).2
    rw [hword j hj] at h
    by_contra hn
    simp [packet, unpack, pack, l, Net.RPath.dlocR, hn] at h
  obtain ⟨hB, ψ, J, hsys, hmax, hψ, hJ, hJ', hsol, hval⟩ := hroot ha ha' hb' hb'' hbnd
  refine ⟨hB, ψ, J, hsys, hmax, hJ, ?_⟩
  let sol := solve Q.m w (tab C)
  let stream := fun j => min (sol.1 (w j).1) M
  let ans := fun v => (p₄.eval G inp v).ans
  have hrootAns : ans (Q.s 0) = ((List.range (Q.m + 1)).map stream, min sol.2 M) := by
    change answer M solve (Q.s 0) (p₃.eval G inp (Q.s 0)).tab
      (words (F.run G gi q (Q.s 0))) = _
    rw [htable, hgather]
    exact hans
  have hJsmall : J.toNat ≤ M := by have := hsize.2; omega
  have hψsmall (z : N.G.Dart) (hz : R.Corner z) :
      (ψ (N.toRot.dual.tail z)).toNat ≤ M := by
    have := (hψ _ (R.corner_portal hz)).2
    have h := hsize.2
    omega
  let pot := fun v => (p₅.eval G inp v).pot
  have hpipe := pipeInput R e Q x y cap hiQ stream (fun v => (ans v).1)
    (congrArg Prod.fst hrootAns)
  have hpot (z : N.G.Dart) (hz : R.Corner z) :
      pot (idx N e corner z) = some (ψ (N.toRot.dual.tail z)).toNat := by
    obtain ⟨j, hj, he⟩ := hmem z hz
    have hpip := pipe_spec b G Q.s Q.m Q.adj Q.inj stream
      (fun _ _ => (min_le_right _ M).trans_lt hM) (2 * q) (Nat.mul_le_mul_left 2 hm) j hj
    rw [← hpipe] at hpip
    calc
      pot (idx N e corner z) = pot (Q.s j) := congrArg pot he.symm
      _ = some (stream j) := hpip
      _ = _ := by
        unfold stream sol
        rw [hid j hj, he, hsol z hz, min_eq_left (hψsmall z hz)]
  let value := fun v => (p₆.eval G inp v).j
  have hvalue (v : Fin n) : value v = J.toNat := by
    let broadcast := fun v => ((d v).par, min (ans v).2 M)
    have h := hH G broadcast hpar (fun _ => (min_le_right _ M).trans_lt hM) t v
    change get (H.run G broadcast t v) = _
    rw [h]
    change min (ans ((fun w => ((d w).par).getD w)^[5 * D + 6] v)).2 M = _
    rw [htree, hrootAns]
    change min (min (solve Q.m w (tab C)).2 M) M = _
    rw [hval, min_eq_left hJsmall, min_eq_left hJsmall]
  let ϕ := fill R.portals (R.portals_nonempty hL1) ψ fun u v => 9 * R.plane.least C u v
  have h9 : N.capM (Net.natG fun z => 9 * C z) ≤ M := by
    have h := hsize.2
    rw [hc] at h
    rw [hc9]
    omega
  have hψM : ∀ p ∈ R.portals, 0 ≤ ψ p ∧ ψ p ≤ (M : ℤ) := by
    intro f hf
    obtain ⟨h1, h2⟩ := hψ f hf
    have := hsize.2
    exact ⟨h1, by omega⟩
  have hdist := hE' N e R hpl hcon hiso hdiam hL1 C ψ hC' h9 hψM
  have hpos (z : N.G.Dart) : 0 ≤ ϕ (N.toRot.dual.tail z) := (hdist z).2
  let oi := fun v => (l v).oracle (1 + 9 * (9 ^ (d v).i * (d v).S)) (9 * c v)
    (offset (l v) (pot v))
  have hoi : oi = (dualNet N e).oracleIn (R.exactLen e C) (R.cornerOff e ψ) := by
    funext v
    unfold oi
    have hoff : offset (l v) (pot v) = R.cornerOff e ψ v := offset_eq R e Q x y cap ψ pot hpot v
    rw [htot, hoff]
    exact (horacle _ v).symm
  let own := fun v => (p₇.eval G inp v).own
  have hown (z : N.G.Dart) : own (idx N e corner z) = (ϕ (N.toRot.dual.tail z)).toNat := by
    have he := (hdist z).1
    rw [← ENat.toENNReal_coe, ENat.toENNReal_inj] at he
    change (dist (idx N e corner z) (E.run G oi (r * t) (idx N e corner z))).1.toNat = _
    rw [hoi, he, ENat.toNat_natCast]
  have hclip (z : N.G.Dart) : min (own (idx N e corner z)) M = (ϕ (N.toRot.dual.tail z)).toNat := by
    rw [hown]
    apply min_eq_left
    obtain ⟨f, hf⟩ := R.portals_nonempty hL1
    have hf' := (hψ f hf).2
    have hl := (R.least_bounds_of_chain (Net.natG C)
      (R.gamma_all hL1 hcon f hf (N.toRot.dual.tail z))).2
    rw [Net.costZ_natG hC'] at hl
    have hu' : ϕ (N.toRot.dual.tail z) ≤
        ψ f + 9 * R.plane.least C f (N.toRot.dual.tail z) :=
      Finset.inf'_le (fun p => ψ p + 9 * R.plane.least C p (N.toRot.dual.tail z)) hf
    have := hsize.2
    omega
  let across := fun v => ((l v).oppF, min (own v) M)
  let other := fun v => get (H.run G across 3 v)
  have hother (z : N.G.Dart) : other (idx N e corner z) = (ϕ (N.toRot.dual.tail z.symm)).toNat := by
    have h := hH G across (fun v w he => valid R e Q x y cap v w (.inr he))
      (fun _ => (min_le_right _ M).trans_lt hM) 3 (idx N e corner z)
    unfold other
    rw [h]
    change min (own ((fun v => (l v).oppF.getD v)^[3] (idx N e corner z))) M = _
    have hr : (fun v => (l v).oppF.getD v)^[3] (idx N e corner z) =
        idx N e corner (N.rotPerm.symm z) := (routes R e Q x y cap z).2
    rw [hr, hclip, Net.tail_rot_symm]
  let result := fun v => read v (A₀.run G inp (rounds u r D) v)
  have hout (v : Fin n) : result v =
      OnePass.update (l v) (d v) J.toNat (own v) (other v) := by
    rw [← hvalue v]
    exact congrFun (hread G inp) v
  constructor
  · intro v
    change (result v).S = S ∧ (result v).i = i + 1 ∧ (result v).par = (d v).par ∧
      (result v).β = 9 * (d v).β + J.toNat
    rw [hout]
    exact ⟨(hd v).1, congrArg (· + 1) (hd v).2, rfl, rfl⟩
  · intro z
    have hle := R.pass_le hL1 (fun z _ => hC' z) (R.cornerB e (tab C)) ψ J
      (fun f hf g hg => (hB f hf g hg).2) hsys z
    refine ⟨(hdist z).2, sub_nonneg.mpr hle, ?_⟩
    change (result (idx N e corner z)).c = (9 * C z - flow R.plane ϕ J z).toNat ∧
      (result (idx N e corner z)).Φ = 9 * (d (idx N e corner z)).Φ + (ϕ (N.toRot.dual.tail z)).toNat
    rw [hout, hown, hother]
    have hsig : (l (idx N e corner z)).sig = R.sig z :=
      (links R e Q x y cap z).2.2.2.2.2.2.2.2
    constructor
    · change (9 * ((d (idx N e corner z)).c : ℤ) - (((ϕ (N.toRot.dual.tail z.symm)).toNat : ℤ) -
        (ϕ (N.toRot.dual.tail z)).toNat + (l (idx N e corner z)).sig * J.toNat)).toNat = _
      rw [hdart, hsig, Int.toNat_of_nonneg (hC' z), Int.toNat_of_nonneg hJ,
        Int.toNat_of_nonneg (hpos z), Int.toNat_of_nonneg (hpos z.symm)] <;> rfl
    · rfl

end

/-- **The passes as one algorithm** on the dual network, in `Õ(D)` rounds. -/
theorem passes_of_boxes_fixed {Cr Cl cl : ℕ} (hC : RealizationBox Cr) (hL : DistanceLabelBox Cl cl)
    (hF : FaceIdBox) (hA : AggBox) (hE : ExactSsspBound) (a : ℕ) :
    ∃ C₀ c₀ : ℕ, ∀ n D : ℕ, 1 ≤ D →
      ∃ (σ : Type) (A : Algorithm (Fin n) (DualLoc n) σ (C₀ * (logN n + 1) ^ c₀))
        (out : Fin n → σ → PassData n) (T : ℕ),
        T ≤ C₀ * (logN n + 1) ^ c₀ * D ∧
        ∀ {V : Type} [Fintype V] [DecidableEq V] (N : Net V) (e : V × V × Kind ≃ Fin n) (R : N.RPath),
          N.toRot.Planar → N.toRot.Connected → (∀ v, ∃ u, N.G.Adj v u) → N.DiamLE D → ∀ hL1 : 1 ≤ R.L,
          R.L ≤ D →
          ∃ (Q : SPath (dualNet N e)) (x y : (dualNet N e).G.Dart × Bool),
            Q = R.zigPath hL1 e ∧ Q.i = 0 ∧ Q.m ≤ 8 * D + 6 ∧
            Net.IsCut (dualNet N e) (Q.s Q.m) x ∧ Net.IsCut (dualNet N e) (Q.s 0) y ∧
            ∀ cap : N.G.Dart → ℤ, (∀ z, 0 ≤ cap z) → ∑ z : N.G.Dart, (cap z).toNat ≤ (n + 2) ^ a →
              let τ := Nat.clog 5 ((n + 2) ^ a)
              ∃ (B : (N.G.Dart → ℤ) → N.toRot.dual.Vertex → N.toRot.dual.Vertex → ℤ)
                (C : ℕ → N.G.Dart → ℤ) (ψ : ℕ → N.toRot.dual.Vertex → ℤ) (J : ℕ → ℤ),
                (∀ i, i < τ → (∀ z, 0 ≤ C i z) ∧ ∀ u ∈ R.portals, ∀ v ∈ R.portals,
                  36 * R.plane.least (C i) u v ≤ 5 * B (C i) u v ∧ B (C i) u v ≤ 9 * R.plane.least (C i) u v) ∧
                R.plane.Passes R.portals (R.portals_nonempty hL1) τ cap B C ψ J ∧
                ∀ z : N.G.Dart,
                  let o := out (idx N e corner z)
                    (A.run (dualNet N e).G (R.dlocR e Q x y cap) T (idx N e corner z))
                  (o.c : ℤ) = C τ z ∧
                  (o.Φ : ℤ) = phiS (fillS R.portals (R.portals_nonempty hL1) ψ fun i => R.plane.least (C i)) τ
                    (N.toRot.dual.tail z) ∧
                  (o.β : ℤ) = betaS J τ := by
  classical
  obtain ⟨K, k, hk⟩ := onePass_of_boxes_fixed hC hL hF hA hE a
  obtain ⟨C₀, c₀, hres⟩ := AllPass.resources a K k
  refine ⟨C₀, c₀, fun n D hD => ?_⟩
  let b := logN n * a + 1
  let t := 3 * (5 * D + 6) + 3
  let τ := Nat.clog 5 ((n + 2) ^ a)
  obtain ⟨hw, hu, htime⟩ := hres n D hD
  obtain ⟨σ₀, A₀, read, htree⟩ := treeSum_spec (Fin n) b
  obtain ⟨σ₁, P, upd, T, hT, hbound, hpass⟩ := hk n D hD
  let start := fun (v : Fin n) (l : DualLoc n) => (decide (v = l.r), l.cap)
  let prep := OnePass.step hw A₀ t start
    (fun _ l s => (l, AllPass.initial l (read s)))
  let loop := P.iter T (fun _ j => j) (AllPass.advance upd)
  let alg := prep.follow (OnePass.step hu loop (τ * T)
    (fun _ (j : DualLoc n × PassData n) => j) (fun _ _ s => s.1.2))
  obtain ⟨σ, A, out, hout⟩ := alg.real
  refine ⟨σ, A, out, t + τ * T, htime T hbound, ?_⟩
  intro V _ _ N e R hpl hcon hiso hdiam hL1 hLD
  obtain ⟨Q, x, y, B, hQ, hiQ, hm, hx, hy, hone⟩ := hpass N e R hpl hcon hiso hdiam hL1 hLD
  refine ⟨Q, x, y, hQ, hiQ, hm, hx, hy, ?_⟩
  intro cap hcap hsize
  let G := (dualNet N e).G
  letI : DecidableRel G.Adj := inferInstanceAs (DecidableRel (dualNet N e).G.Adj)
  let l := R.dlocR e Q x y cap
  let inp := fun v => start v (l v)
  let S := ∑ z, (cap z).toNat
  have hsum : (∑ v, (inp v).2) = S := AllPass.corner_sum R e Q x y cap
  have hroot (v : Fin n) : (inp v).1 = true ↔ v = Q.s 0 := by
    change decide (v = Q.s Q.i) = true ↔ _
    rw [hiQ, decide_eq_true_eq]
  have hbits : (∑ v, (inp v).2) < 2 ^ b := by
    rw [hsum]
    exact lt_two_pow_of_le hsize
  have ht := htree G inp (Q.s 0) (5 * D + 6) hroot (dualNet_diam (e := e) hdiam (Q.s 0))
    hbits t le_rfl
  let d₀ := fun v => AllPass.initial (l v) (read (A₀.run G inp t v))
  obtain ⟨d, hd₀, hnext, hfinal⟩ := AllPass.repetitions P upd G l d₀ hT τ
  have hresult (v : Fin n) : out v (A.run G l (t + τ * T) v) = d τ v :=
    (congrFun (hout G l) v).trans (hfinal v)
  let w := idx N e corner
  let C := fun i z => ((d i (w z)).c : ℤ)
  let Φ := fun i z => ((d i (w z)).Φ : ℤ)
  let β := fun i z => ((d i (w z)).β : ℤ)
  let Inv := fun i => ∀ v, (d i v).S = S ∧ (d i v).i = i ∧ (d i v).par = (d₀ v).par
  let Good := fun i => (∀ z, 0 ≤ C i z) ∧ ∀ u ∈ R.portals, ∀ v ∈ R.portals,
    36 * R.plane.least (C i) u v ≤ 5 * B (C i) u v ∧ B (C i) u v ≤ 9 * R.plane.least (C i) u v
  have hc : C 0 = cap := by
    funext z
    have hz : (l (w z)).cap = (cap z).toNat := by
      simp only [l, w, Net.RPath.dlocR, Net.RPath.dloc, idx, Equiv.symm_apply_apply, dif_pos z.adj] <;> rfl
    change ((d 0 (w z)).c : ℤ) = cap z
    rw [hd₀]
    change ((l (w z)).cap : ℤ) = cap z
    rw [hz, Int.toNat_of_nonneg (hcap z)]
  have hΦ (z : N.G.Dart) : Φ 0 z = 0 := by unfold Φ; rw [hd₀] <;> rfl
  have hβ (z : N.G.Dart) : β 0 z = 0 := by unfold β; rw [hd₀] <;> rfl
  have hinv : Inv 0 := by
    intro v
    rw [hd₀]
    exact ⟨(ht v).1.trans hsum, rfl, rfl⟩
  have hS : (∑ z, cap z) = (S : ℤ) := by
    unfold S
    push_cast
    exact Finset.sum_congr rfl fun z _ => (Int.toNat_of_nonneg (hcap z)).symm
  obtain ⟨ψ, J, hgood, hpasses, hvalues⟩ :=
    AllPass.history R.plane R.portals (R.portals_nonempty hL1) τ cap B C Φ β Inv Good
      hc hΦ hβ hinv (by
        intro i hi hI htotal
        rw [hS] at htotal
        have hpar (v p : Fin n) (hp : (d i v).par = some p) : G.Adj p v := by
          rw [(hI v).2.2] at hp
          exact (ht v).2.1 p hp
        have hpath (v : Fin n) : (fun u => (d i u).par.getD u)^[5 * D + 6] v = Q.s 0 := by
          have he : (fun u => (d i u).par.getD u) = fun u => (d₀ u).par.getD u := by
            funext u
            rw [(hI u).2.2]
          rw [he]
          exact (ht v).2.2
        have hpos (z : N.G.Dart) : 0 ≤ C i z := Nat.cast_nonneg _
        obtain ⟨hB, p, j, hsys, hmax, hj, hv, hz⟩ :=
          hone cap (C i) i S (d i) hpos hsize hi htotal
            (fun v => ⟨(hI v).1, (hI v).2.1⟩)
            (fun z => (Int.toNat_natCast _).symm) hpar hpath
        refine ⟨p, j, ⟨hpos, hB⟩, ?_, hsys, hmax, fun z => ?_⟩
        · intro v
          rw [hnext i]
          exact ⟨(hv v).1, (hv v).2.1, (hv v).2.2.1.trans (hI v).2.2⟩
        · let f := fill R.portals (R.portals_nonempty hL1) p fun u v => 9 * R.plane.least (C i) u v
          obtain ⟨hφ, hr, hcz, hφz⟩ := hz z
          have hbj := (hv (w z)).2.2.2
          change ((d (i + 1) (w z)).c : ℤ) = 9 * C i z - flow R.plane f j z ∧
            ((d (i + 1) (w z)).Φ : ℤ) = 9 * ((d i (w z)).Φ : ℤ) + f (N.toRot.dual.tail z) ∧
            ((d (i + 1) (w z)).β : ℤ) = 9 * ((d i (w z)).β : ℤ) + j
          rw [hnext i]
          refine ⟨?_, ?_, ?_⟩
          · exact (congrArg (fun m : ℕ => (m : ℤ)) hcz).trans (Int.toNat_of_nonneg hr)
          · refine (congrArg (fun m : ℕ => (m : ℤ)) hφz).trans ?_
            rw [Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hφ] <;> rfl
          · refine (congrArg (fun m : ℕ => (m : ℤ)) hbj).trans ?_
            rw [Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hj] <;> rfl)
  refine ⟨B, C, ψ, J, hgood, hpasses, ?_⟩
  intro z
  let o := out (w z) (A.run G l (t + τ * T) (w z))
  have ho : o = d τ (w z) := hresult (w z)
  exact ⟨congrArg (fun s : PassData n => (s.c : ℤ)) ho,
    (congrArg (fun s : PassData n => (s.Φ : ℤ)) ho).trans (hvalues z).1,
    (congrArg (fun s : PassData n => (s.β : ℤ)) ho).trans (hvalues z).2⟩

namespace FlowEnd

variable {n : ℕ}

section
variable {V : Type} [Fintype V] [DecidableEq V] {N : Net V}
    (R : N.RPath) (e : V × V × Kind ≃ Fin n) (Q : SPath (dualNet N e))
    (x y : (dualNet N e).G.Dart × Bool) (cap : N.G.Dart → ℤ)

local notation "L" => R.dlocR e Q x y cap

/-- Both endpoints of the cost arc use the reduced cost, including on path darts. -/
theorem arc_fixed (r : N.G.Dart → ℤ) (c : Fin n → ℕ)
    (hc : ∀ z, c (idx N e corner z) = (r z).toNat ∧ c (idx N e m1 z) = (r z).toNat)
    {a b : Fin n} (hab : (dualNet N e).G.Adj a b) :
    let M := N.capM (Net.natG r)
    N.distLen e r a b = (locLen M (c a) false ((L a).arcOut b) : ℕ) ∧
    N.distLen e r a b = (locLen M (c b) false ((L b).arcIn a) : ℕ) := by
  have hout := ((dualNet N e).mem_rotList _ _).2 hab
  have hin := ((dualNet N e).mem_rotList _ _).2 hab.symm
  simp only [Net.RPath.dlocR, if_pos hout, if_pos hin]
  exact arc R e Q x y cap r c hc hab

end

open OnePass

/-- Selection of the source and construction of the distance input. -/
theorem prepare_fixed {b w W t : ℕ} {S : ℤ} (hS : 0 < S)
    (hb : W < 2 ^ b) (hw : 2 * b + 2 ≤ w) :
    ∃ p : Stage n w (t + t + (3 * t + 3) + 1) (DualLoc n × PassData n) (Ready n),
      ∀ {V : Type} [Fintype V] [DecidableEq V] (N : Net V) (e : V × V × Kind ≃ Fin n)
        (R : N.RPath) (Q : SPath (dualNet N e)) (x y : (dualNet N e).G.Dart × Bool)
        (cap r : N.G.Dart → ℤ) (d : Fin n → PassData n),
        S ≤ (W : ℤ) → n ≤ W → (dualNet N e).DiamLE t → N.capM (Net.natG r) ≤ W →
        let l := R.dlocR e Q x y cap
        (∀ z, cost S (l (idx N e corner z)) (d (idx N e corner z)) = (r z).toNat) →
        let m := p.eval (dualNet N e).G (fun v => (l v, d v))
        ∃ z₀ : N.G.Dart,
          (fun v => Ready.input v (m v)) = (dualNet N e).oracleIn (N.distLen e r) (N.distOff e z₀) ∧
          ∀ v, (m v).l = l v ∧ (m v).d = d v ∧
            (m v).base = residue S (d (idx N e corner z₀)).Φ := by
  classical
  have hw' : b ≤ w := by omega
  obtain ⟨σ, A, read, hA⟩ := treeSum_spec (Fin n) b
  let F := minFlood (V := Fin n) b
  let p₁ := OnePass.step hw' F t
    (fun v (j : DualLoc n × PassData n) => candidate v j.1)
    (fun _ j s => ({ l := j.1, d := j.2, src := s.1 } : Ready n))
  let p₂ := p₁.follow (OnePass.step hw' F t (origin S)
    (fun _ j s => { j with base := s.1 }))
  let p₃ := p₂.follow (OnePass.step hw A (3 * t + 3)
    (fun v (j : Ready n) => (decide (v.val = j.src), contribution S j))
    (fun _ j s => { j with total := (read s).1 }))
  let p := p₃.follow (OnePass.step hw' (exch (Fin n) b) 1
    (fun _ (j : Ready n) => contribution S j)
    (fun _ j s => { j with c := (j.l.cFrom.bind s.2).getD (contribution S j) }))
  refine ⟨p, ?_⟩
  intro V _ _ N e R Q x y cap r d hs hn hd hsize l hcost m
  let G := (dualNet N e).G
  letI : DecidableRel G.Adj := inferInstanceAs (DecidableRel (dualNet N e).G.Adj)
  let inp := fun v => (l v, d v)
  let w₀ := idx N e corner
  let a := fun v => candidate v (l v)
  have ha (z : N.G.Dart) : a (w₀ z) = (w₀ z).val := by
    have h : (l (w₀ z)).isCorner = true := atCorner R e Q x y cap z
    unfold a candidate
    rw [h] <;> rfl
  have hab (v : Fin n) : a v < 2 ^ b := by
    have := v.isLt
    unfold a candidate
    split <;> omega
  obtain ⟨z₀, _, hz₀⟩ := Finset.exists_min_image Finset.univ (fun z => (w₀ z).val)
    ⟨R.a 0, Finset.mem_univ _⟩
  let u := w₀ z₀
  have hmin (v : Fin n) : u.val ≤ a v := by
    by_cases h : (l v).isCorner = true
    · obtain ⟨z, rfl⟩ := cornerOf R e Q x y cap h
      change u.val ≤ a (w₀ z)
      rw [ha z]
      exact hz₀ z (Finset.mem_univ _)
    · exact (show u.val ≤ n from u.isLt.le).trans (by simp [a, candidate, h])
  have hsrc (v : Fin n) : (p₁.eval G inp v).src = u.val :=
    run_minFlood G a hab hd hmin ⟨u, ha z₀⟩ v
  let o := fun v => origin S v (p₁.eval G inp v)
  let q := residue S (d u).Φ
  have ho (v : Fin n) : o v = if v = u then q else S.toNat := by
    unfold o origin
    rw [hsrc]
    by_cases h : v = u
    · subst v
      rw [ite_eq_left (show u.val = u.val from rfl), ite_eq_left (show u = u from rfl)] <;> rfl
    · rw [ite_eq_right h, ite_eq_right (mt Fin.ext h)]
  have hq : (q : ℤ) < S := residue_lt hS _
  have hob (v : Fin n) : o v < 2 ^ b := by rw [ho]; split <;> omega
  have hom (v : Fin n) : q ≤ o v := by rw [ho]; split <;> omega
  have hbase (v : Fin n) : (m v).base = q :=
    run_minFlood G o hob hd hom ⟨u, by simp [ho]⟩ v
  let send := fun v => contribution S (p₂.eval G inp v)
  have hz (z : N.G.Dart) : send (w₀ z) = (r z).toNat := by
    change (if (l (w₀ z)).isCorner then cost S (l (w₀ z)) (d (w₀ z)) else 0) = _
    have h : (l (w₀ z)).isCorner = true := atCorner R e Q x y cap z
    rw [ite_eq_left h]
    exact hcost z
  have hsum : (∑ v, send v) = ∑ z, (r z).toNat := by
    symm
    refine Fintype.sum_of_injective w₀ (injective (N := N) e) (fun z => (r z).toNat) send ?_ ?_
    · intro v hv
      have h : (l v).isCorner ≠ true := by
        intro he
        obtain ⟨z, heq⟩ := cornerOf R e Q x y cap he
        exact hv ⟨z, heq.symm⟩
      change (if (l v).isCorner then cost S (l v) (d v) else 0) = 0
      exact ite_eq_right h
    · intro z
      exact (hz z).symm
  have hM : N.capM (Net.natG r) = 1 + ∑ v, send v := by
    rw [hsum]
    have hg (z : N.G.Dart) : Net.natG r z.fst z.snd = (r z).toNat := by
      unfold Net.natG
      rw [dite_eq_left z.adj]
    simp only [Net.capM, hg]
  have hbits : ∑ v, send v < 2 ^ b := by omega
  let tree := fun v : Fin n => (decide (v.val = (p₁.eval G inp v).src), send v)
  have hroot (v : Fin n) : (tree v).1 = true ↔ v = u := by
    simp only [tree, hsrc, decide_eq_true_eq, Fin.ext_iff]
  have htotal (v : Fin n) : 1 + (m v).total = N.capM (Net.natG r) := by
    rw [hM]
    exact congrArg (1 + ·) (hA G tree u t hroot (hd u) hbits (3 * t + 3) le_rfl v).1
  have hsmall (v : Fin n) : send v < 2 ^ b :=
    lt_of_le_of_lt (Finset.single_le_sum (f := send) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)) hbits
  have hex (v : Fin n) : (m v).c =
      ((l v).cFrom.bind (fun w => if G.Adj w v then some (send w) else none)).getD (send v) := by
    change ((l v).cFrom.bind ((exch (Fin n) b).run G send 1 v).2).getD (send v) = _
    rw [run_exch G send hsmall]
  let c := fun v => (m v).c
  have hc (z : N.G.Dart) : c (idx N e corner z) = (r z).toNat ∧ c (idx N e m1 z) = (r z).toNat := by
    obtain ⟨h₁, h₂⟩ := cFrom_fixed R e Q x y cap z
    have h₃ : G.Adj (idx N e corner z) (idx N e m1 z) := adj_idx (by simp [Net.xList])
    unfold c
    rw [hex, hex]
    unfold l
    rw [h₁, h₂]
    have h₄ : send (idx N e corner z) = (r z).toNat := hz z
    simp [h₃, h₄]
  refine ⟨z₀, ?_, fun v => ⟨rfl, rfl, hbase v⟩⟩
  funext v
  have hl : (m v).l = l v := rfl
  have hu : (m v).src = u.val := hsrc v
  have hnbr : (l v).nbrs = (dualNet N e).rotList v := rfl
  have hoff : (if v.val = u.val then (0 : ℕ∞) else ⊤) = N.distOff e z₀ v := by
    change _ = if v = u then 0 else ⊤
    simp only [Fin.ext_iff]
  simp only [Ready.input, hl, hu, hoff, htotal, Net.oracleIn, hnbr,
    (dualNet N e).mem_rotList, OracleIn.mk.injEq, true_and, and_true]
  constructor
  · funext j
    by_cases h : (dualNet N e).G.Adj v j
    · simp only [ite_eq_left h]
      exact (arc_fixed R e Q x y cap r c hc h).1.symm
    · simp only [ite_eq_right h]
  · funext j
    by_cases h : (dualNet N e).G.Adj v j
    · simp only [ite_eq_left h]
      exact (arc_fixed R e Q x y cap r c hc h.symm).2.symm
    · simp only [ite_eq_right h]

end FlowEnd

open FlowEnd

/-- b0: `exactFlow_oneAlg` with the path and the first cut fixed by `R`. -/
theorem exactFlow_oneAlg_fixed {Cr Cl cl : ℕ} (hC : RealizationBox Cr) (hL : DistanceLabelBox Cl cl)
    (hF : FaceIdBox) (hA : AggBox) (hE : ExactSsspBound) (a : ℕ) :
    ∃ C₀ c₀ : ℕ, ∀ n D : ℕ, 1 ≤ D →
      ∃ (σ : Type) (A : Algorithm (Fin n) (DualLoc n) σ (C₀ * (logN n + 1) ^ c₀)) (out : Fin n → σ → ℤ) (T : ℕ),
        T ≤ C₀ * (logN n + 1) ^ c₀ * D ∧
        ∀ {V : Type} [Fintype V] [DecidableEq V] (N : Net V) (e : V × V × Kind ≃ Fin n) (R : N.RPath),
          N.toRot.Planar → N.toRot.Connected → (∀ v, ∃ u, N.G.Adj v u) → N.DiamLE D → ∀ hL1 : 1 ≤ R.L, R.L ≤ D →
          ∃ x y : (dualNet N e).G.Dart × Bool,
            Net.IsCut (dualNet N e) ((R.zigPath hL1 e).s (R.zigPath hL1 e).m) x ∧
            Net.IsCut (dualNet N e) ((R.zigPath hL1 e).s 0) y ∧
            ∀ cap : N.G.Dart → ℤ, (∀ z, 0 ≤ cap z) →
              (n + 1) * (∑ z : N.G.Dart, (cap z).toNat + 1) ≤ (n + 2) ^ a →
              let f := fun z : N.G.Dart => out (idx N e corner z)
                (A.run (dualNet N e).G (R.dlocR e (R.zigPath hL1 e) x y cap) T (idx N e corner z))
              ∃ lam : ℤ, R.IsStFlow f lam ∧ (∀ z, f z ≤ cap z) ∧
                ∀ (g : N.G.Dart → ℤ) (y' : ℤ), R.IsStFlow g y' → (∀ z, g z ≤ cap z) → y' ≤ lam := by
  classical
  let K := 3 * (a + 1) + 5
  obtain ⟨P, p, hP⟩ := passes_of_boxes_fixed hC hL hF hA hE a
  obtain ⟨O, o, hO⟩ := exactStep3_of_bound hE K
  obtain ⟨C₀, c₀, k, hk⟩ := FlowEnd.budget P p O o K
  refine ⟨C₀, c₀, fun n D hD => ?_⟩
  let τ := Nat.clog 5 ((n + 2) ^ a)
  let S := (9 : ℤ) ^ τ
  let W := (n + 2) ^ K
  let b := logN n * k + 1
  let t := 5 * D + 6
  let v₀ := O * logN n ^ o
  have hS : 0 < S := by unfold S; positivity
  obtain ⟨hbits, hw, hu, hv, htime⟩ := hk n D hD
  have hbits' : 2 * W + 1 < 2 ^ b := hbits
  have hb : W < 2 ^ b := by omega
  have hw' : b ≤ C₀ * (logN n + 1) ^ c₀ := by
    change 2 * b + 2 ≤ _ at hw
    omega
  obtain ⟨σP, A, read, T, hT, hpass⟩ := hP n D hD
  obtain ⟨σO, E, dist, he⟩ := hO n D hD
  obtain ⟨σH, H, get, hH⟩ := chase_spec (Fin n) b
  obtain ⟨prep, hprep⟩ := prepare_fixed (n := n) (t := t) hS hb hw
  let first := OnePass.step hu A T (fun _ (l : DualLoc n) => l) (fun v l s => (l, read v s))
  let second := (first.follow prep).follow (OnePass.step hv E (v₀ * t) Ready.input
    (fun v m s => (m, Ready.floor S m (dist v s).1.toNat)))
  let alg := second.follow (OnePass.step hw' H 3
    (fun _ (j : Ready n × ℤ) => (j.1.l.oppF, residue (modulus W) j.2))
    (fun _ j s => FlowEnd.decode W j.2 (j.1.l.sig * value S j.1.d) (get s)))
  obtain ⟨σ, A₀, out, hout⟩ := alg.real
  refine ⟨σ, A₀, out, T + (t + t + (3 * t + 3) + 1) + v₀ * t + 3, htime T hT, ?_⟩
  intro V _ _ N e R hpl hcon hiso hdiam hL1 hLD
  obtain ⟨Q, x, y, hQ, _, _, hx, hy, hpass⟩ := hpass N e R hpl hcon hiso hdiam hL1 hLD
  rw [← hQ]
  refine ⟨x, y, hx, hy, ?_⟩
  intro cap hcap hsize f
  let G := (dualNet N e).G
  letI : DecidableRel G.Adj := inferInstanceAs (DecidableRel (dualNet N e).G.Adj)
  let w := idx N e corner
  let l := R.dlocR e Q x y cap
  let d := fun v => read v (A.run G l T v)
  let s := ∑ z, (cap z).toNat
  have hm : Fintype.card N.G.Dart < n + 1 := by
    have hc := Fintype.card_le_of_injective w (FlowEnd.injective (N := N) e)
    rw [Fintype.card_fin] at hc
    exact Nat.lt_succ_of_le hc
  obtain ⟨hs, hn, hsw, hscale, hsz⟩ := FlowEnd.sizes n a s _ hm hsize
  have hsum : ∑ z, cap z = (s : ℤ) := by
    unfold s
    push_cast
    exact Finset.sum_congr rfl fun z _ => (Int.toNat_of_nonneg (hcap z)).symm
  obtain ⟨B, C, ψ, J, hgood, hp, hvalues⟩ := hpass cap hcap hs
  let Φ := phiS (fillS R.portals (R.portals_nonempty hL1) ψ fun i => R.plane.least (C i)) τ
  let β := betaS J τ
  have hd (z : N.G.Dart) : ((d (w z)).c : ℤ) = C τ z ∧
      ((d (w z)).Φ : ℤ) = Φ (N.toRot.dual.tail z) ∧ ((d (w z)).β : ℤ) = β := hvalues z
  obtain ⟨lam, Z, z, hFe, hZ, hZσ, hZc, -⟩ := R.exists_cut hpl hcon hL1 hcap
  have hσ (u : N.G.Dart) : R.plane.σ u ≤ 1 := by
    show R.sig u ≤ 1
    rcases R.sig_cases u with h | h | h <;> rw [h] <;> norm_num
  have hτ : (n + 1) * (s + 1) ≤ 5 ^ τ := hsize.trans (Nat.le_pow_clog (by decide : 1 < 5) _)
  have hΛ : lam ≤ (s : ℤ) := (R.feas_le_sum hpl hcon hL1 hcap hFe).trans hsum.le
  have hex : R.plane.Exact cap lam (n + 1) S β Φ :=
    R.plane.exact_passes R.portals (R.portals_nonempty hL1) R.hRP (R.gamma_join hL1)
      hZ hZσ hcap hp (fun i hi _ => (hgood i hi).2) hFe hZc hσ (by omega) hΛ
      (by exact_mod_cast hτ)
  have hlam : (β + S - 1) / S = lam := hex.1.1
  have hmax : ∀ u, R.plane.Feas cap u → u ≤ lam := fun u h => (hex.2.2 u h).trans hlam.le
  have hsz' : 1 + S * (∑ z, cap z + Fintype.card N.G.Dart) ≤ (W : ℤ) := by
    rw [hsum]
    unfold S W K τ
    exact_mod_cast hsz
  let r := R.plane.red S lam β cap Φ
  have hr : ∀ z, 0 ≤ r z := by
    intro z
    have h : 0 ≤ R.plane.red S ((β + S - 1) / S) β cap Φ z := hex.1.2 z
    rw [hlam] at h
    exact h
  have hM : N.capM (Net.natG r) ≤ W := by
    have h := Net.capM_natG (N := N) hr
    have h' : ∑ z, r z ≤ S * (∑ z, cap z + Fintype.card N.G.Dart) :=
      R.plane.sum_red_le hS hlam cap Φ
    omega
  have hsig (u : N.G.Dart) : (l (w u)).sig = R.sig u :=
    (OnePass.links R e Q x y cap u).2.2.2.2.2.2.2.2
  have hvalue (u : N.G.Dart) : value S (d (w u)) = lam := by
    unfold value
    rw [(hd u).2.2, hlam]
  have hc (u : N.G.Dart) : cost S (l (w u)) (d (w u)) = (r u).toNat := by
    unfold cost
    rw [hvalue, hsig, (hd u).1, (hd u).2.2]
    exact (congrArg Int.toNat (reduced R.plane R.portals (R.portals_nonempty hL1) hp lam u)).symm
  let m := prep.eval G (fun v => (l v, d v))
  have hsW : S ≤ (W : ℤ) := by unfold S W K τ; exact_mod_cast hscale
  obtain ⟨z₀, hoi, hmem⟩ := hprep N e R Q x y cap r d hsW hn (dualNet_diam hdiam) hM hc
  let oi := fun v => Ready.input v (m v)
  have hinput : oi = (dualNet N e).oracleIn (N.distLen e r) (N.distOff e z₀) := hoi
  obtain ⟨-, dr, hdr, hfl⟩ :=
    he N e R hpl hcon hiso hdiam cap lam (n + 1) S β Φ z₀ hex hm hS hsz'
  let base := Φ (N.toRot.dual.tail z₀)
  let π := fun u => (dr u - base + Φ u) / S
  let g := flow R.plane π lam
  have hflow : R.IsStFlow g lam := R.flow_isStFlow hL1 π lam
  have hbound (u : N.G.Dart) : g u ≤ (W : ℤ) := by
    have h₁ : cap u ≤ ∑ z, cap z :=
      Finset.single_le_sum (f := cap) (fun z _ => hcap z) (Finset.mem_univ _)
    have h₂ : g u ≤ cap u := hfl u
    have h₃ : s ≤ W := hsw
    omega
  let own := fun v => Ready.floor S (m v) (dist v (E.run G oi (v₀ * t) v)).1.toNat
  have hown (u : N.G.Dart) : own (w u) = π (N.toRot.dual.tail u) + base / S := by
    have hd' : (dist (w u) (E.run G oi (v₀ * t) (w u))).1.toNat =
        (dr (N.toRot.dual.tail u)).toNat := by
      have h := (hdr u).2
      rw [← ENat.toENNReal_coe, ENat.toENNReal_inj] at h
      rw [hinput]
      exact (congrArg ENat.toNat h).trans (ENat.toNat_natCast _)
    have hd₁ : (m (w u)).d = d (w u) := (hmem (w u)).2.1
    have hd₂ : (m (w u)).base = residue S (d (w z₀)).Φ := (hmem (w u)).2.2
    unfold own Ready.floor
    rw [hd', Int.toNat_of_nonneg (hdr u).1, hd₁, hd₂, (hd z₀).2.1, (hd u).2.1]
    exact rounded hS _ _ _
  let across := fun v => ((m v).l.oppF, residue (modulus W) (own v))
  have ha (v u : Fin n) (h : (across v).1 = some u) : G.Adj u v := by
    have hl : (m v).l = l v := (hmem v).1
    change (m v).l.oppF = some u at h
    rw [hl] at h
    exact OnePass.valid R e Q x y cap v u (.inr h)
  have hab (v : Fin n) : (across v).2 < 2 ^ b := by
    have h := residue_lt (show 0 < modulus W by unfold modulus; omega) (own v)
    unfold modulus at h
    change residue (modulus W) (own v) < 2 ^ b
    unfold modulus
    omega
  have other (u : N.G.Dart) :
      get (H.run G across 3 (w u)) = residue (modulus W) (π (N.toRot.dual.tail u.symm) + base / S) := by
    have hf : (fun v => ((across v).1).getD v) = fun v => (l v).oppF.getD v := by
      funext v
      change (m v).l.oppF.getD v = _
      rw [show (m v).l = l v from (hmem v).1]
    have route : (fun v => (l v).oppF.getD v)^[3] (w u) = w (N.rotPerm.symm u) :=
      (OnePass.routes R e Q x y cap u).2
    rw [hH G across ha hab, hf, route]
    change residue (modulus W) (own (w (N.rotPerm.symm u))) = _
    rw [hown, Net.tail_rot_symm]
  have heq : f = g := by
    funext u
    have hread : f u = FlowEnd.decode W (own (w u))
        ((m (w u)).l.sig * value S (m (w u)).d) (get (H.run G across 3 (w u))) :=
      congrFun (hout G l) (w u)
    have hl : (m (w u)).l = l (w u) := (hmem (w u)).1
    have hdm : (m (w u)).d = d (w u) := (hmem (w u)).2.1
    rw [hread, other, hown, hl, hdm, hsig, hvalue]
    have hdiff : π (N.toRot.dual.tail u.symm) + base / S - (π (N.toRot.dual.tail u) + base / S) +
        R.sig u * lam = g u := by
      change _ = π (N.toRot.dual.tail u.symm) - π (N.toRot.dual.tail u) + R.sig u * lam
      ring
    have hlow : -(W : ℤ) ≤ g u := by
      have h := hbound u.symm
      rw [hflow.1 u] at h
      omega
    exact (decode_eq W (π (N.toRot.dual.tail u.symm) + base / S)
      (π (N.toRot.dual.tail u) + base / S) (R.sig u * lam)
      (hlow.trans hdiff.ge) (hdiff.le.trans (hbound u))).trans hdiff
  rw [heq]
  exact ⟨lam, hflow, hfl, (R.isMaxStFlow hpl hcon hL1 hFe hmax).2⟩

open PortalRoot in
/-- Both endpoints of the triangle zigzag have the prescribed cut corners. -/
theorem exactFlow_oneAlg_fixed_nonvacuous :
    ∃ x y : (dualNet triNet triIds).G.Dart × Bool,
      Net.IsCut (dualNet triNet triIds)
        ((triPath.zigPath triPath_zig.1 triIds).s (triPath.zigPath triPath_zig.1 triIds).m) x ∧
      Net.IsCut (dualNet triNet triIds) ((triPath.zigPath triPath_zig.1 triIds).s 0) y := by
  obtain ⟨_, _, _, _, _, hd, _⟩ := exactFlow_oneAlg_nonvacuous
  let Q := triPath.zigPath triPath_zig.1 triIds
  obtain ⟨x, hx⟩ := triPath.exists_cut_fixed triIds hd (Q.s Q.m)
  obtain ⟨y, hy⟩ := triPath.exists_cut_fixed triIds hd (Q.s 0)
  exact ⟨x, y, hx, hy⟩

end SsspFlow.Congest

