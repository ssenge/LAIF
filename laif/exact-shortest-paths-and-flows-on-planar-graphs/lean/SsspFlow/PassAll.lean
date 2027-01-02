import SsspFlow.PassOne

/-!
# All scaling passes on the dual network

A tree rooted at the first path node supplies the total capacity to every node.
Each repetition preserves the tree and the initial total. The corner capacities
determine the successive residual networks, and the corner potentials and flow
values accumulate with scale factor nine.
-/

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
open scoped ENNReal
namespace SsspFlow.Congest

open XNode Kind FourColor FlowScaling
open Cslib.Congest Cslib.Congest.Algorithm

namespace AllPass

/-- A common bound for the messages, the tree sum and all repetitions. -/
theorem resources (a K k : ℕ) :
    ∃ C c : ℕ, ∀ n D : ℕ, 1 ≤ D →
      let w := C * (logN n + 1) ^ c
      let u := K * (logN n + 1) ^ k
      let b := logN n * a + 1
      2 * b + 2 ≤ w ∧ u ≤ w ∧
        ∀ T : ℕ, T ≤ u * D →
          3 * (5 * D + 6) + 3 + Nat.clog 5 ((n + 2) ^ a) * T ≤ w * D := by
  have hu : PolyLog (fun n => K * (logN n + 1) ^ k) := by
    refine ⟨K * 2 ^ k, k, fun n => ?_⟩
    rw [mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := one_le_logN n; omega) _)
  have hl := polyLog_logN.mul (PolyLog.const a)
  obtain ⟨C, c, hc⟩ := (((PolyLog.const 36).add ((PolyLog.const 2).mul hl)).add hu).add (hl.mul hu)
  refine ⟨C, c, fun n D hD => ?_⟩
  let u := K * (logN n + 1) ^ k
  let l := logN n * a
  have hw : 36 + 2 * l + u + l * u ≤ C * (logN n + 1) ^ c :=
    (hc n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have ht : Nat.clog 5 ((n + 2) ^ a) ≤ l :=
    Nat.clog_le_of_le_pow ((pow_le_two_pow n a).trans (Nat.pow_le_pow_left (by decide : 2 ≤ 5) l))
  change 2 * (l + 1) + 2 ≤ _ ∧ u ≤ _ ∧ _
  refine ⟨by omega, by omega, ?_⟩
  intro T hT
  calc
    3 * (5 * D + 6) + 3 + Nat.clog 5 ((n + 2) ^ a) * T ≤ 36 * D + l * (u * D) :=
      Nat.add_le_add (by omega) (Nat.mul_le_mul ht hT)
    _ = (36 + l * u) * D := by rw [Nat.add_mul 36 (l * u) D, Nat.mul_assoc l u D]
    _ ≤ _ := Nat.mul_le_mul_right D (by omega)

variable {n : ℕ}

/-- Only the corner of each dart contributes its capacity. -/
theorem corner_sum {V : Type} [Fintype V] [DecidableEq V] {N : Net V}
    (R : N.RPath) (e : V × V × Kind ≃ Fin n) (Q : SPath (dualNet N e))
    (x y : (dualNet N e).G.Dart × Bool) (cap : N.G.Dart → ℤ) :
    (∑ v, (R.dloc e Q x y cap v).cap) = ∑ z, (cap z).toNat := by
  classical
  have hinj : Function.Injective (idx N e corner) := by
    intro z w h
    have he : (z.fst, z.snd, corner) = (w.fst, w.snd, corner) := e.injective h
    exact SimpleGraph.Dart.ext _ _ (congrArg (fun t : V × V × Kind => (t.1, t.2.1)) he)
  symm
  refine Fintype.sum_of_injective (idx N e corner) hinj (fun z => (cap z).toNat)
    (fun v => (R.dloc e Q x y cap v).cap) ?_ ?_
  · intro v hv
    obtain ⟨⟨u, w, k⟩, rfl⟩ := e.surjective v
    by_cases hk : k = corner
    · subst k
      have h : ¬ N.G.Adj u w := fun hu => hv ⟨⟨(u, w), hu⟩, rfl⟩
      simp [Net.RPath.dloc, h]
    · simp [Net.RPath.dloc, hk]
  · intro z
    simp only [Net.RPath.dloc, idx, Equiv.symm_apply_apply, dif_pos z.adj] <;> rfl

def initial (l : DualLoc n) (t : ℕ × Option (Fin n)) : PassData n :=
  { c := l.cap, Φ := 0, β := 0, S := t.1, i := 0, par := t.2 }

variable {σ : Type} {b : ℕ}

def advance (upd : Fin n → DualLoc n × PassData n → σ → PassData n)
    (v : Fin n) (j : DualLoc n × PassData n) (s : σ) : DualLoc n × PassData n :=
  (j.1, upd v j s)

/-- At the boundary between two periods the local input is unchanged. -/
theorem repetitions (P : Algorithm (Fin n) (DualLoc n × PassData n) σ b)
    (upd : Fin n → DualLoc n × PassData n → σ → PassData n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (l : Fin n → DualLoc n) (d₀ : Fin n → PassData n) {T : ℕ} (hT : 0 < T) (τ : ℕ) :
    ∃ d : ℕ → Fin n → PassData n, d 0 = d₀ ∧
      (∀ i, d (i + 1) = fun v =>
        upd v (l v, d i v) (P.run G (fun u => (l u, d i u)) T v)) ∧
      ∀ v, ((P.iter T (fun _ j => j) (advance upd)).run G
        (fun w => (l w, d₀ w)) (τ * T) v).1.2 = d τ v := by
  let j₀ := fun w => (l w, d₀ w)
  let g := fun (_ : Fin n) (j : DualLoc n × PassData n) => j
  let j := iterData P T g (advance upd) G j₀
  let d := fun i v => (j i v).2
  have hf (i : ℕ) (v : Fin n) : (j i v).1 = l v := by
    induction i with
    | zero => rfl
    | succ i ih =>
      unfold j
      rw [iterData]
      exact ih
  have hj (i : ℕ) : j i = fun v => (l v, d i v) := by
    funext v
    exact Prod.ext (hf i v) rfl
  refine ⟨d, rfl, ?_, ?_⟩
  · intro i
    change (fun v => (j (i + 1) v).2) = _
    have hnext : j (i + 1) = fun v =>
        advance upd v (j i v) (P.run G (j i) T v) := by
      unfold j
      rw [iterData] <;> rfl
    rw [hnext, hj i] <;> rfl
  · intro v
    exact congrArg (fun s : (DualLoc n × PassData n) × ℕ × σ => s.1.2)
      (congrFun (run_iter P g (advance upd) G j₀ hT τ 0 hT) v)

/-- A prefix of valid passes supplies the total required for the next pass. -/
theorem history {Dart F : Type} [Fintype Dart] (G : Plane Dart F)
    (P : Finset F) (hP : P.Nonempty) (τ : ℕ) (cap : Dart → ℤ)
    (B : (Dart → ℤ) → F → F → ℤ) (C Φ β : ℕ → Dart → ℤ) (Inv Good : ℕ → Prop)
    (hC : C 0 = cap) (hΦ : ∀ z, Φ 0 z = 0) (hβ : ∀ z, β 0 z = 0) (h0 : Inv 0)
    (step : ∀ i, i < τ → Inv i → (∑ z, C i z) = 9 ^ i * ∑ z, cap z →
      ∃ (p : F → ℤ) (j : ℤ),
        Good i ∧ Inv (i + 1) ∧ G.Sys P (C i) (B (C i)) j p ∧
        (∀ j', (∃ p', G.Sys P (C i) (B (C i)) j' p') → j' ≤ j) ∧
        let f := fill P hP p fun u v => 9 * G.least (C i) u v
        ∀ z, C (i + 1) z = 9 * C i z - flow G f j z ∧
          Φ (i + 1) z = 9 * Φ i z + f (G.rgt z) ∧ β (i + 1) z = 9 * β i z + j) :
    ∃ (ψ : ℕ → F → ℤ) (J : ℕ → ℤ),
      (∀ i, i < τ → Good i) ∧ G.Passes P hP τ cap B C ψ J ∧
      ∀ z, Φ τ z = phiS (fillS P hP ψ fun i => G.least (C i)) τ (G.rgt z) ∧
        β τ z = betaS J τ := by
  classical
  choose! ψ J hs using step
  have hist (i : ℕ) (hi : i ≤ τ) : Inv i ∧ G.Passes P hP i cap B C ψ J := by
    induction i with
    | zero =>
      exact ⟨h0, hC, fun _ h => False.elim (Nat.not_lt_zero _ h),
        fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ i ih =>
      obtain ⟨hinv, hp⟩ := ih (by omega)
      obtain ⟨_, hn, hsys, hmax, hz⟩ := hs i hi hinv (G.sum_passes P hP hp i le_rfl)
      refine ⟨hn, hC, ?_, ?_, ?_⟩
      · intro k hk
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | rfl
        · exact hp.step k h
        · exact fun z => (hz z).1
      · intro k hk
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | rfl
        · exact hp.sys k h
        · exact hsys
      · intro k hk
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | rfl
        · exact hp.max k h
        · exact hmax
  have runStep (i : ℕ) (hi : i < τ) :=
    hs i hi (hist i hi.le).1 (G.sum_passes P hP (hist τ le_rfl).2 i hi.le)
  refine ⟨ψ, J, fun i hi => (runStep i hi).1, (hist τ le_rfl).2, ?_⟩
  intro z
  have accum (i : ℕ) (hi : i ≤ τ) :
      Φ i z = phiS (fillS P hP ψ fun k => G.least (C k)) i (G.rgt z) ∧
      β i z = betaS J i := by
    induction i with
    | zero => exact ⟨hΦ z, hβ z⟩
    | succ i ih =>
      obtain ⟨hp, hb⟩ := ih (by omega)
      obtain ⟨_, hφ, hj⟩ := (runStep i hi).2.2.2.2 z
      rw [hφ, hj, hp, hb, phiS, betaS]
      exact ⟨rfl, rfl⟩
  exact accum τ le_rfl

end AllPass

/-! ### Lemma 6: all passes -/

/-- **The passes as one algorithm** on the dual network, in `Õ(D)` rounds. -/
theorem passes_of_boxes {Cr Cl cl : ℕ} (hC : RealizationBox Cr) (hL : DistanceLabelBox Cl cl)
    (hF : FaceIdBox) (hA : AggBox) (hE : ExactSsspBound) (a : ℕ) :
    ∃ C₀ c₀ : ℕ, ∀ n D : ℕ, 1 ≤ D →
      ∃ (σ : Type) (A : Algorithm (Fin n) (DualLoc n) σ (C₀ * (logN n + 1) ^ c₀))
        (out : Fin n → σ → PassData n) (T : ℕ),
        T ≤ C₀ * (logN n + 1) ^ c₀ * D ∧
        ∀ {V : Type} [Fintype V] [DecidableEq V] (N : Net V) (e : V × V × Kind ≃ Fin n) (R : N.RPath),
          N.toRot.Planar → N.toRot.Connected → (∀ v, ∃ u, N.G.Adj v u) → N.DiamLE D → ∀ hL1 : 1 ≤ R.L,
          R.L ≤ D →
          ∃ (Q : SPath (dualNet N e)) (x y : (dualNet N e).G.Dart × Bool),
            Q.i = 0 ∧ Q.m ≤ 8 * D + 6 ∧
            ∀ cap : N.G.Dart → ℤ, (∀ z, 0 ≤ cap z) → ∑ z : N.G.Dart, (cap z).toNat ≤ (n + 2) ^ a →
              let τ := Nat.clog 5 ((n + 2) ^ a)
              ∃ (B : (N.G.Dart → ℤ) → N.toRot.dual.Vertex → N.toRot.dual.Vertex → ℤ)
                (C : ℕ → N.G.Dart → ℤ) (ψ : ℕ → N.toRot.dual.Vertex → ℤ) (J : ℕ → ℤ),
                (∀ i, i < τ → (∀ z, 0 ≤ C i z) ∧ ∀ u ∈ R.portals, ∀ v ∈ R.portals,
                  36 * R.plane.least (C i) u v ≤ 5 * B (C i) u v ∧ B (C i) u v ≤ 9 * R.plane.least (C i) u v) ∧
                R.plane.Passes R.portals (R.portals_nonempty hL1) τ cap B C ψ J ∧
                ∀ z : N.G.Dart,
                  let o := out (idx N e corner z)
                    (A.run (dualNet N e).G (R.dloc e Q x y cap) T (idx N e corner z))
                  (o.c : ℤ) = C τ z ∧
                  (o.Φ : ℤ) = phiS (fillS R.portals (R.portals_nonempty hL1) ψ fun i => R.plane.least (C i)) τ
                    (N.toRot.dual.tail z) ∧
                  (o.β : ℤ) = betaS J τ := by
  classical
  obtain ⟨K, k, hk⟩ := onePass_of_boxes hC hL hF hA hE a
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
  obtain ⟨Q, x, y, B, hiQ, hm, hone⟩ := hpass N e R hpl hcon hiso hdiam hL1 hLD
  refine ⟨Q, x, y, hiQ, hm, ?_⟩
  intro cap hcap hsize
  let G := (dualNet N e).G
  letI : DecidableRel G.Adj := inferInstanceAs (DecidableRel (dualNet N e).G.Adj)
  let l := R.dloc e Q x y cap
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
      simp only [l, w, Net.RPath.dloc, idx, Equiv.symm_apply_apply, dif_pos z.adj] <;> rfl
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

open PortalRoot in
/-- Capacity three on each dart of the triangle gives total capacity eighteen
and at least one pass with exponent one. -/
theorem passes_of_boxes_nonvacuous :
    triNet.toRot.Planar ∧ triNet.toRot.Connected ∧ (∀ v, ∃ u, triNet.G.Adj v u) ∧
    triNet.DiamLE 2 ∧ 1 ≤ triPath.L ∧ triPath.L ≤ 2 ∧
    let cap := fun _ : triNet.G.Dart => (3 : ℤ)
    (∀ z, 0 ≤ cap z) ∧ (∑ z, (cap z).toNat) ≤ (45 + 2) ^ 1 ∧
      1 ≤ Nat.clog 5 ((45 + 2) ^ 1) := by
  obtain ⟨hp, hc, ha, hd, hl, hu, -⟩ := triPath_wire triIds
  refine ⟨hp, hc, ha, hd, hl, hu, fun _ => (by decide : (0 : ℤ) ≤ 3), ?_,
    Nat.clog_pos (by decide) (by decide)⟩
  have hcard : Fintype.card triNet.G.Dart = 6 := by decide
  norm_num [Finset.sum_const, Finset.card_univ, hcard]


end SsspFlow.Congest
