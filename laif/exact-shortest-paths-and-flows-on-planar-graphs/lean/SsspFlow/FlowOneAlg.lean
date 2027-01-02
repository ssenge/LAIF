import SsspFlow.PassAll
import SsspFlow.MinFlood

/-!
# Exact maximum flow on the dual network

The final residual capacities give the reduced lengths locally. The least
corner identifier selects a source, and its potential modulo the scale fixes
the rounding of all face potentials. Only residues of the rounded potentials
need to cross the darts, since both directions of each dart have bounded flow.
-/

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
open scoped ENNReal
namespace SsspFlow.Congest

open XNode Kind FourColor FlowScaling
open Cslib.Congest Cslib.Congest.Algorithm

namespace FlowEnd

variable {n : ℕ}

/-- The scale of the fixed number of passes and the total size of the distance input. -/
theorem sizes (n a s m : ℕ) (hm : m < n + 1)
    (hs : (n + 1) * (s + 1) ≤ (n + 2) ^ a) :
    let τ := Nat.clog 5 ((n + 2) ^ a)
    let W := (n + 2) ^ (3 * (a + 1) + 5)
    s ≤ (n + 2) ^ a ∧ n ≤ W ∧ s ≤ W ∧ 9 ^ τ ≤ W ∧ 1 + 9 ^ τ * (s + m) ≤ W := by
  let X := (n + 2) ^ a
  let τ := Nat.clog 5 X
  let W := (n + 2) ^ (3 * (a + 1) + 5)
  have hsm : s + m < X := by unfold X; nlinarith [Nat.zero_le (n * s)]
  have hn : n < X := by unfold X; nlinarith [Nat.zero_le (n * s)]
  have hX : X ≤ W := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow : 5 ^ τ < 5 * (X * (1 + 1)) := by
    cases ht : τ with
    | zero => rw [pow_zero]; omega
    | succ i =>
      have hi : i < Nat.clog 5 X := by change i < τ; omega
      have := Nat.pow_lt_of_lt_clog hi
      rw [pow_succ]
      omega
  have hx : X * (1 + 1) ≤ (n + 2) ^ (a + 1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  have he : 1 + 9 ^ τ * (1 + (s + m)) ≤ W :=
    step3_size n (a + 1) τ X 1 (s + m) hsm hx hpow
  rw [mul_add, mul_one] at he
  change s ≤ X ∧ n ≤ W ∧ s ≤ W ∧ 9 ^ τ ≤ W ∧ 1 + 9 ^ τ * (s + m) ≤ W
  have hsX : s ≤ X := (Nat.le_add_right s m).trans hsm.le
  refine ⟨hsX, hn.le.trans hX, hsX.trans hX, ?_, ?_⟩
  · exact (Nat.le_add_right _ _).trans ((Nat.le_add_left _ _).trans he)
  · exact (Nat.add_le_add_left (Nat.le_add_left _ _) 1).trans he

/-- A common width suffices for the passes, two floods, a sum, the distance run and the relays. -/
theorem budget (P p O o K : ℕ) :
    ∃ C c k : ℕ, ∀ n D : ℕ, 1 ≤ D →
      let w := C * (logN n + 1) ^ c
      let u := P * (logN n + 1) ^ p
      let v := O * logN n ^ o
      let b := logN n * k + 1
      let t := 5 * D + 6
      2 * (n + 2) ^ K + 1 < 2 ^ b ∧ 2 * b + 2 ≤ w ∧ u ≤ w ∧ v ≤ w ∧
        ∀ T, T ≤ u * D → T + (t + t + (3 * t + 3) + 1) + v * t + 3 ≤ w * D := by
  obtain ⟨k, hk⟩ := ((PolyN.const 2).mul (polyN_pow K)).add (PolyN.const 1)
  have hu : PolyLog (fun n => P * (logN n + 1) ^ p) := by
    refine ⟨P * 2 ^ p, p, fun n => ?_⟩
    rw [mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := one_le_logN n; omega) _)
  have hb := (polyLog_logN.mul (PolyLog.const k)).add (PolyLog.const 1)
  obtain ⟨C, c, hc⟩ := (PolyLog.const 100).mul
    ((((PolyLog.const 1).add hb).add hu).add (polyLog_pow O o))
  refine ⟨C, c, k, fun n D hD => ?_⟩
  let u := P * (logN n + 1) ^ p
  let v := O * logN n ^ o
  let b := logN n * k + 1
  let w := C * (logN n + 1) ^ c
  have hw : 100 * (1 + b + u + v) ≤ w :=
    (hc n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  refine ⟨lt_two_pow_of_le (hk n), ?_, ?_, ?_, ?_⟩
  · change 2 * b + 2 ≤ w
    omega
  · change u ≤ w
    omega
  · change v ≤ w
    omega
  · intro T hT
    change T ≤ u * D at hT
    change T + (5 * D + 6 + (5 * D + 6) + (3 * (5 * D + 6) + 3) + 1) +
      v * (5 * D + 6) + 3 ≤ w * D
    refine le_trans ?_ (Nat.mul_le_mul_right D hw)
    nlinarith only [hD, hT, Nat.zero_le (b * D), Nat.zero_le (u * D),
      Nat.zero_le (v * D), Nat.mul_le_mul_left v hD]

def value (S : ℤ) (d : PassData n) : ℤ := ((d.β : ℤ) + S - 1) / S

def cost (S : ℤ) (l : DualLoc n) (d : PassData n) : ℕ :=
  ((d.c : ℤ) + (1 - l.sig) * (S * value S d - d.β)).toNat

/-- The gap between the scaled value and the accumulated value corrects the residual cost. -/
theorem reduced {E F : Type} (G : Plane E F) (P : Finset F) (hP : P.Nonempty)
    {τ : ℕ} {cap : E → ℤ} {B : (E → ℤ) → F → F → ℤ} {C : ℕ → E → ℤ}
    {ψ : ℕ → F → ℤ} {J : ℕ → ℤ} (hp : G.Passes P hP τ cap B C ψ J)
    (lam : ℤ) (z : E) :
    G.red (9 ^ τ) lam (betaS J τ) cap (phiS (fillS P hP ψ fun i => G.least (C i)) τ) z =
      C τ z + (1 - G.σ z) * (9 ^ τ * lam - betaS J τ) := by
  let f := fillS P hP ψ fun i => G.least (C i)
  have hi (i : ℕ) (hi : i ≤ τ) :
      C i z = 9 ^ i * cap z - flow G (phiS f i) (betaS J i) z := by
    induction i with
    | zero => simp [hp.zero, flow, phiS, betaS]
    | succ i ih =>
      rw [hp.step i hi z, ih (by omega)]
      simp only [flow, phiS, betaS, pow_succ, f]
      ring
  rw [hi τ le_rfl]
  unfold Plane.red flow f
  ring

def residue (M x : ℤ) : ℕ := (x % M).toNat

theorem residue_lt {M : ℤ} (h : 0 < M) (x : ℤ) : (residue M x : ℤ) < M := by
  unfold residue
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ h.ne')]
  exact Int.emod_lt_of_pos _ h

/-- Removing multiples of the scale from the source potential translates every floor equally. -/
theorem rounded {S : ℤ} (h : 0 < S) (d p q : ℤ) :
    (d - (residue S p : ℤ) + q) / S = (d - p + q) / S + p / S := by
  unfold residue
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ h.ne'), Int.emod_def,
    show d - (p - S * (p / S)) + q = d - p + q + p / S * S by ring,
    Int.add_mul_ediv_right _ _ h.ne']

def modulus (W : ℕ) : ℤ := 2 * (W : ℤ) + 1

def decode (W : ℕ) (own term : ℤ) (other : ℕ) : ℤ :=
  ((other : ℤ) - own + term + W) % modulus W - W

/-- One residue fixes the difference because the flow lies between the two capacity bounds. -/
theorem decode_eq (W : ℕ) (p q term : ℤ)
    (lo : -(W : ℤ) ≤ p - q + term) (hi : p - q + term ≤ (W : ℤ)) :
    decode W q term (residue (modulus W) p) = p - q + term := by
  let M := modulus W
  have hM : 0 < M := by unfold M modulus; omega
  have h₀ : 0 ≤ p - q + term + W := by omega
  have h₁ : p - q + term + W < M := by unfold M modulus; omega
  change (((p % M).toNat : ℤ) - q + term + W) % M - W = _
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hM.ne'), Int.emod_def p M,
    show p - M * (p / M) - q + term + W = p - q + term + W + (-(p / M)) * M by ring,
    Int.add_mul_emod_self_right, Int.emod_eq_of_lt h₀ h₁]
  omega

section Network

variable {V : Type} [Fintype V] [DecidableEq V] {N : Net V}
    (R : N.RPath) (e : V × V × Kind ≃ Fin n) (Q : SPath (dualNet N e))
    (x y : (dualNet N e).G.Dart × Bool) (cap : N.G.Dart → ℤ)

local notation "L" => R.dloc e Q x y cap

theorem injective : Function.Injective (idx N e corner) := by
  intro z w h
  have he : (z.fst, z.snd, corner) = (w.fst, w.snd, corner) := e.injective h
  exact SimpleGraph.Dart.ext _ _ (congrArg (fun t : V × V × Kind => (t.1, t.2.1)) he)

theorem atCorner (z : N.G.Dart) : (L (idx N e corner z)).isCorner = true := by
  simp only [Net.RPath.dloc, idx, Equiv.symm_apply_apply, dite_eq_left z.adj]
  rfl

theorem cornerOf {v : Fin n} (h : (L v).isCorner = true) : ∃ z, v = idx N e corner z := by
  obtain ⟨⟨u, w, k⟩, rfl⟩ := e.surjective v
  by_cases ha : N.G.Adj u w
  · have hk : k = corner := by simpa [Net.RPath.dloc, ha] using h
    subst k
    exact ⟨⟨(u, w), ha⟩, rfl⟩
  · simp [Net.RPath.dloc, ha] at h

/-- Both endpoints of the cost arc use the reduced cost, including on path darts. -/
theorem arc (r : N.G.Dart → ℤ) (c : Fin n → ℕ)
    (hc : ∀ z, c (idx N e corner z) = (r z).toNat ∧ c (idx N e m1 z) = (r z).toNat)
    {a b : Fin n} (hab : (dualNet N e).G.Adj a b) :
    let M := N.capM (Net.natG r)
    N.distLen e r a b = (locLen M (c a) false ((L a).arcOut b) : ℕ) ∧
    N.distLen e r a b = (locLen M (c b) false ((L b).arcIn a) : ℕ) := by
  have hout : (L a).arcOut b = (dualW e (fun _ _ => 1) a b).map (fun z => decide (z = 1)) := rfl
  have hin : (L b).arcIn a = (dualW e (fun _ _ => 1) a b).map (fun z => decide (z = 1)) := rfl
  simp only [hout, hin, Net.distLen]
  cases hw : dualW e (fun _ _ => 1) a b with
  | none =>
    have hn : ∀ g, dualW e g a b = none := by
      intro g
      have hk : ∀ (k l : Kind) (z : ℤ), kindW 1 k l = none → kindW z k l = none := by
        intro k l z
        cases k <;> cases l <;> simp [kindW]
      unfold dualW at hw ⊢
      split
      · rfl
      · rename_i h
        rw [ite_eq_right h] at hw
        exact hk _ _ _ hw
    simp [capLen, dualLen, hn, locLen]
  | some z =>
    cases dual_arc hab hw with
    | cost d =>
      have hg : Net.natG r d.fst d.snd = (r d).toNat := by
        unfold Net.natG
        rw [dite_eq_left d.adj]
      rw [(hc d).1, (hc d).2, ← hg]
      simp [capLen, dualLen, dualW_idx, kindW, locLen]
    | _ => simp [capLen, dualLen, dualW_idx, kindW, locLen]

end Network

structure Ready (n : ℕ) where
  l : DualLoc n
  d : PassData n
  src : ℕ
  base : ℕ := 0
  total : ℕ := 0
  c : ℕ := 0

def Ready.input (v : Fin n) (s : Ready n) : OracleIn (Fin n) :=
  { nbrs := s.l.nbrs
    lenOut := fun u => if u ∈ s.l.nbrs then (locLen (1 + s.total) s.c false (s.l.arcOut u) : ℕ∞) else ⊤
    lenIn := fun u => if u ∈ s.l.nbrs then (locLen (1 + s.total) s.c false (s.l.arcIn u) : ℕ∞) else ⊤
    offset := if v.val = s.src then 0 else ⊤ }

def Ready.floor (S : ℤ) (s : Ready n) (d : ℕ) : ℤ :=
  ((d : ℤ) - s.base + s.d.Φ) / S

def candidate (v : Fin n) (l : DualLoc n) : ℕ := if l.isCorner then v.val else n

def origin (S : ℤ) (v : Fin n) (s : Ready n) : ℕ :=
  if v.val = s.src then residue S s.d.Φ else S.toNat

def contribution (S : ℤ) (s : Ready n) : ℕ := if s.l.isCorner then cost S s.l s.d else 0

open OnePass

/-- Selection of the source and construction of the distance input. -/
theorem prepare {b w W t : ℕ} {S : ℤ} (hS : 0 < S)
    (hb : W < 2 ^ b) (hw : 2 * b + 2 ≤ w) :
    ∃ p : Stage n w (t + t + (3 * t + 3) + 1) (DualLoc n × PassData n) (Ready n),
      ∀ {V : Type} [Fintype V] [DecidableEq V] (N : Net V) (e : V × V × Kind ≃ Fin n)
        (R : N.RPath) (Q : SPath (dualNet N e)) (x y : (dualNet N e).G.Dart × Bool)
        (cap r : N.G.Dart → ℤ) (d : Fin n → PassData n),
        S ≤ (W : ℤ) → n ≤ W → (dualNet N e).DiamLE t → N.capM (Net.natG r) ≤ W →
        let l := R.dloc e Q x y cap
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
    unfold a candidate l w₀
    rw [atCorner R e Q x y cap z] <;> rfl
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
    obtain ⟨_, _, _, _, _, _, h₁, h₂, _⟩ := links R e Q x y cap z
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
      exact (arc R e Q x y cap r c hc h).1.symm
    · simp only [ite_eq_right h]
  · funext j
    by_cases h : (dualNet N e).G.Adj v j
    · simp only [ite_eq_left h]
      exact (arc R e Q x y cap r c hc h.symm).2.symm
    · simp only [ite_eq_right h]

end FlowEnd

open FlowEnd

/-- A single algorithm returns a maximum integer st-flow at the dart corners. -/
theorem exactFlow_oneAlg {Cr Cl cl : ℕ} (hC : RealizationBox Cr) (hL : DistanceLabelBox Cl cl)
    (hF : FaceIdBox) (hA : AggBox) (hE : ExactSsspBound) (a : ℕ) :
    ∃ C₀ c₀ : ℕ, ∀ n D : ℕ, 1 ≤ D →
      ∃ (σ : Type) (A : Algorithm (Fin n) (DualLoc n) σ (C₀ * (logN n + 1) ^ c₀)) (out : Fin n → σ → ℤ) (T : ℕ),
        T ≤ C₀ * (logN n + 1) ^ c₀ * D ∧
        ∀ {V : Type} [Fintype V] [DecidableEq V] (N : Net V) (e : V × V × Kind ≃ Fin n) (R : N.RPath),
          N.toRot.Planar → N.toRot.Connected → (∀ v, ∃ u, N.G.Adj v u) → N.DiamLE D → 1 ≤ R.L → R.L ≤ D →
          ∃ (Q : SPath (dualNet N e)) (x y : (dualNet N e).G.Dart × Bool),
            Q.i = 0 ∧ Q.m ≤ 8 * D + 6 ∧
            ∀ cap : N.G.Dart → ℤ, (∀ z, 0 ≤ cap z) →
              (n + 1) * (∑ z : N.G.Dart, (cap z).toNat + 1) ≤ (n + 2) ^ a →
              let f := fun z : N.G.Dart => out (idx N e corner z)
                (A.run (dualNet N e).G (R.dloc e Q x y cap) T (idx N e corner z))
              ∃ lam : ℤ, R.IsStFlow f lam ∧ (∀ z, f z ≤ cap z) ∧
                ∀ (g : N.G.Dart → ℤ) (y' : ℤ), R.IsStFlow g y' → (∀ z, g z ≤ cap z) → y' ≤ lam := by
  classical
  let K := 3 * (a + 1) + 5
  obtain ⟨P, p, hP⟩ := passes_of_boxes hC hL hF hA hE a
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
  obtain ⟨prep, hprep⟩ := prepare (n := n) (t := t) hS hb hw
  let first := OnePass.step hu A T (fun _ (l : DualLoc n) => l) (fun v l s => (l, read v s))
  let second := (first.follow prep).follow (OnePass.step hv E (v₀ * t) Ready.input
    (fun v m s => (m, Ready.floor S m (dist v s).1.toNat)))
  let alg := second.follow (OnePass.step hw' H 3
    (fun _ (j : Ready n × ℤ) => (j.1.l.oppF, residue (modulus W) j.2))
    (fun _ j s => FlowEnd.decode W j.2 (j.1.l.sig * value S j.1.d) (get s)))
  obtain ⟨σ, A₀, out, hout⟩ := alg.real
  refine ⟨σ, A₀, out, T + (t + t + (3 * t + 3) + 1) + v₀ * t + 3, htime T hT, ?_⟩
  intro V _ _ N e R hpl hcon hiso hdiam hL1 hLD
  obtain ⟨Q, x, y, hiQ, hmQ, hpass⟩ := hpass N e R hpl hcon hiso hdiam hL1 hLD
  refine ⟨Q, x, y, hiQ, hmQ, ?_⟩
  intro cap hcap hsize f
  let G := (dualNet N e).G
  letI : DecidableRel G.Adj := inferInstanceAs (DecidableRel (dualNet N e).G.Adj)
  let w := idx N e corner
  let l := R.dloc e Q x y cap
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
/-- On the triangle with capacity three, the size bound holds with exponent two
and every maximum flow has value at least six. -/
theorem exactFlow_oneAlg_nonvacuous :
    Nonempty (Fin 3 × Fin 3 × Kind ≃ Fin 45) ∧ 1 ≤ (2 : ℕ) ∧
    triNet.toRot.Planar ∧ triNet.toRot.Connected ∧ (∀ v, ∃ u, triNet.G.Adj v u) ∧
    triNet.DiamLE 2 ∧ 1 ≤ triPath.L ∧ triPath.L ≤ 2 ∧
    let cap := fun _ : triNet.G.Dart => (3 : ℤ)
    (∀ z, 0 ≤ cap z) ∧ (45 + 1) * (∑ z, (cap z).toNat + 1) ≤ (45 + 2) ^ 2 ∧
    (∃ f, triPath.IsStFlow f 6 ∧ ∀ z, f z ≤ cap z) ∧
    ∀ lam : ℤ, (∀ (g : triNet.G.Dart → ℤ) (y : ℤ), triPath.IsStFlow g y →
      (∀ z, g z ≤ cap z) → y ≤ lam) → 6 ≤ lam ∧ 0 < lam := by
  obtain ⟨hp, hc, ha, hd, hl, hu, hcap, -⟩ := passes_of_boxes_nonvacuous
  refine ⟨⟨triIds⟩, by decide, hp, hc, ha, hd, hl, hu, hcap, ?_, triPath_stFlow.1, ?_⟩
  · have hcard : Fintype.card triNet.G.Dart = 6 := by decide
    norm_num [Finset.sum_const, Finset.card_univ, hcard]
  · intro lam hmax
    obtain ⟨f, hf, hle⟩ := triPath_stFlow.1
    have h := hmax f 6 hf hle
    omega


end SsspFlow.Congest
