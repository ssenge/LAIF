import SsspFlow.PassDefs
import SsspFlow.PassInputs
import SsspFlow.PassRoot
import SsspFlow.PassPrims
import SsspFlow.PathGather
import SsspFlow.PortalPathMem

/-!
# One scaling pass

The corners exchange capacities and collect path constraints at the root.
The maximizing value travels down the tree and the portal potentials travel
along the path. Exact distances extend the potentials to every face.
A final exchange across each dart gives the new residual capacities.
-/

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
open scoped ENNReal
namespace SsspFlow.Congest

open XNode Kind FourColor FlowScaling
open Cslib.Congest Cslib.Congest.Algorithm
open SsspFlow.PathPipe

namespace OnePass

noncomputable section

variable {n b t : ℕ} {I O J σ : Type}

/-- A local readout of an algorithm after a fixed number of rounds. -/
structure Stage (n b t : ℕ) (I O : Type) where
  eval : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], (Fin n → I) → Fin n → O
  real : ∃ (S : Type) (A : Algorithm (Fin n) I S b) (read : Fin n → S → O),
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (inp : Fin n → I),
      (fun v => read v (A.run G inp t v)) = eval G inp

def step {w : ℕ} (hw : w ≤ b) (A : Algorithm (Fin n) J σ w) (t : ℕ)
    (g : Fin n → I → J) (f : Fin n → I → σ → O) : Stage n b t I O where
  eval := by
    intro G inst inp v
    exact f v (inp v) (A.run G (fun u => g u (inp u)) t v)
  real := by
    refine ⟨_, (A.widen hw).keep g, fun v p => f v p.1 p.2, ?_⟩
    intro G inst inp
    rw [run_keep, run_widen]

def Stage.follow {s : ℕ} (p : Stage n b t I J) (q : Stage n b s J O) :
    Stage n b (t + s) I O where
  eval := by
    intro G inst inp
    exact q.eval G (p.eval G inp)
  real := by
    obtain ⟨S, A, f, ha⟩ := p.real
    obtain ⟨U, B, g, hb⟩ := q.real
    refine ⟨_, A.seq t f B, fun v z => g v (Sum.elim (fun (a : ℕ × S) => B.init v (f v a.2)) id z), ?_⟩
    intro G inst inp
    rw [run_seq]
    change (fun v => g v (B.run G (fun u => f u (A.run G inp t u)) s v)) = _
    rw [ha G inp]
    exact hb G (p.eval G inp)

abbrev Packet (n M : ℕ) := Fin n × Option (Fin n × Fin (M + 1)) × Option (Fin (M + 1))

def small (M x : ℕ) : Fin (M + 1) := ⟨min x M, Nat.lt_succ_of_le (min_le_right _ _)⟩

def pack (M : ℕ) (v : Fin n) (l : DualLoc n) (c rev : ℕ) : Packet n M :=
  (v, l.pA.map (fun u => (u, small M c)), if l.pB then some (small M rev) else none)

def unpack {M : ℕ} (p : Packet n M) : RootWord n :=
  (p.1, p.2.1.map fun q => (q.1, q.2.val), p.2.2.map Fin.val)

def code {M : ℕ} (p : Packet n M) := (Fintype.equivFin (Packet n M) p).val

def decode (M : ℕ) (v : Fin n) (x : ℕ) : RootWord n :=
  if h : x < Fintype.card (Packet n M) then
    unpack ((Fintype.equivFin (Packet n M)).symm ⟨x, h⟩)
  else (v, none, none)

theorem decode_code {M : ℕ} (v : Fin n) (p : Packet n M) :
    decode M v (code p) = unpack p := by
  have h : code p < Fintype.card (Packet n M) := (Fintype.equivFin (Packet n M) p).isLt
  rw [decode, dif_pos h]
  exact congrArg unpack ((Fintype.equivFin (Packet n M)).symm_apply_apply p)

abbrev Table (n : ℕ) := Fin n → Fin n → ℕ
abbrev Solver (n : ℕ) := ℕ → (ℕ → RootWord n) → Table n → (Fin n → ℕ) × ℕ

def readWords (M : ℕ) (v : Fin n) (xs : List ℕ) (j : ℕ) : RootWord n :=
  decode M v (xs[j]?.getD 0)

def answer (M : ℕ) (solve : Solver n) (v : Fin n) (tab : Table n) (xs : List ℕ) :
    List ℕ × ℕ :=
  let w := readWords M v xs
  let sol := solve (xs.length - 1) w tab
  ((List.range xs.length).map fun j => min (sol.1 (w j).1) M, min sol.2 M)

theorem answer_map (M : ℕ) (solve : Solver n) (v : Fin n) (tab : Table n)
    (m : ℕ) (p : ℕ → Packet n M) :
    let w := readWords M v ((List.range (m + 1)).map fun j => code (p j))
    (∀ j, j ≤ m → w j = unpack (p j)) ∧
    answer M solve v tab ((List.range (m + 1)).map fun j => code (p j)) =
      ((List.range (m + 1)).map fun j => min ((solve m w tab).1 (w j).1) M,
        min (solve m w tab).2 M) := by
  constructor
  · intro j hj
    have h : j < ((List.range (m + 1)).map fun k => code (p k)).length := by rw [List.length_map, List.length_range]; omega
    simp only [readWords, List.getElem?_eq_getElem h, List.getElem_map, List.getElem_range,
      Option.getD_some, decode_code]
  · simp only [answer, List.length_map, List.length_range, Nat.add_sub_cancel]

def localCost (l : DualLoc n) (d : PassData n) (msg : Fin n → Option ℕ) : ℕ :=
  (l.cFrom.bind msg).getD d.c

def offset (l : DualLoc n) (o : Option ℕ) : ℕ∞ :=
  if l.pA.isSome || l.pB then (o.getD 0 : ℕ) else ⊤

def update (l : DualLoc n) (d : PassData n) (j own other : ℕ) : PassData n :=
  { d with
    i := d.i + 1
    β := 9 * d.β + j
    Φ := 9 * d.Φ + own
    c := (9 * (d.c : ℤ) - ((other : ℤ) - own + l.sig * j)).toNat }

section Network

variable {V : Type} [Fintype V] [DecidableEq V] {N : Net V}
    (R : N.RPath) (e : V × V × Kind ≃ Fin n) (Q : SPath (dualNet N e))
    (x y : (dualNet N e).G.Dart × Bool) (cap : N.G.Dart → ℤ)

local notation "L" => R.dloc e Q x y cap

theorem pathLinks (j : ℕ) (hj : j ≤ Q.m) :
    (L (Q.s j)).prev = (if j = 0 then none else some (Q.s (j - 1))) ∧
    (L (Q.s j)).next = (if j < Q.m then some (Q.s (j + 1)) else none) := by
  classical
  constructor
  · simp only [Net.RPath.dloc]
    split
    · rename_i h
      have he := Q.inj _ _ (Nat.succ_le_of_lt h.choose_spec.1) hj h.choose_spec.2
      rw [if_neg (by omega : j ≠ 0), show j - 1 = h.choose by omega]
    · rename_i h
      have hj0 : j = 0 := by
        by_contra hn
        exact h ⟨j - 1, by omega, by rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]⟩
      rw [if_pos hj0]
  · simp only [Net.RPath.dloc]
    split
    · rename_i h
      have he := Q.inj _ _ h.choose_spec.1.le hj h.choose_spec.2
      have hlt : j < Q.m := by
        have := h.choose_spec.1
        omega
      rw [if_pos hlt, he]
    · rename_i h
      rw [if_neg (fun hj' => h ⟨j, hj', rfl⟩ : ¬ j < Q.m)]

theorem pipeInput (hi : Q.i = 0) (w : ℕ → ℕ) (xs : Fin n → List ℕ) (hr : xs (Q.s 0) = (List.range (Q.m + 1)).map w) :
    (fun v => ((L v).prev, (L v).next, if v = (L v).r then xs v else [])) =
      pipeIn Q.s Q.m w := by
  classical
  funext v
  by_cases h : ∃ j, j ≤ Q.m ∧ Q.s j = v
  · rw [pipeIn, dif_pos h]
    obtain ⟨hj, hv⟩ := h.choose_spec
    let j := h.choose
    have hv' : Q.s j = v := hv
    suffices ∀ k, k ≤ Q.m → Q.s k = v →
        ((L v).prev, (L v).next, if v = (L v).r then xs v else []) =
        (if 0 < k then some (Q.s (k - 1)) else none,
         if k < Q.m then some (Q.s (k + 1)) else none,
         if k = 0 then (List.range (Q.m + 1)).map w else []) from this j hj hv'
    rintro k hk rfl
    obtain ⟨hp, hn⟩ := pathLinks R e Q x y cap k hk
    rw [hp, hn]
    have he : (L (Q.s k)).r = Q.s 0 := congrArg Q.s hi
    rw [he]
    by_cases hk0 : k = 0
    · subst k
      simp [hr]
    · have hne : Q.s k ≠ Q.s 0 := fun h' => hk0 (Q.inj _ _ hk (Nat.zero_le _) h')
      simp [hk0, Nat.pos_of_ne_zero hk0, hne]
  · rw [pipeIn, dif_neg h]
    have hp : ¬ ∃ j, j < Q.m ∧ Q.s (j + 1) = v :=
      fun ⟨j, hj, he⟩ => h ⟨j + 1, hj, he⟩
    have hn : ¬ ∃ j, j < Q.m ∧ Q.s j = v :=
      fun ⟨j, hj, he⟩ => h ⟨j, hj.le, he⟩
    have hr' : v ≠ Q.r := fun he => h ⟨Q.i, Q.hi, he.symm⟩
    simp only [Net.RPath.dloc, dif_neg hp, dif_neg hn, if_neg hr']

theorem classify (v : Fin n) :
    (∃ (k : Kind) (z : N.G.Dart), v = idx N e k z) ∨
    ((L v).symF = none ∧ (L v).oppF = none ∧ (L v).pA = none ∧ (L v).pB = false) := by
  classical
  by_cases h : N.G.Adj (e.symm v).1 (e.symm v).2.1
  · exact Or.inl ⟨(e.symm v).2.2, ⟨((e.symm v).1, (e.symm v).2.1), h⟩, (e.apply_symm_apply v).symm⟩
  · right
    simp [Net.RPath.dloc, h, Option.mem_def]

theorem links (z : N.G.Dart) :
    (L (idx N e corner z)).symF = some (idx N e r2 (N.rotPerm z)) ∧
    (L (idx N e r2 z)).symF = some (idx N e r1 z.symm) ∧
    (L (idx N e r1 z)).symF = some (idx N e corner z) ∧
    (L (idx N e corner z)).oppF = some (idx N e m1 z) ∧
    (L (idx N e m1 z)).oppF = some (idx N e m2 z) ∧
    (L (idx N e m2 z)).oppF = some (idx N e corner (N.rotPerm.symm z)) ∧
    (L (idx N e corner z)).cFrom = none ∧
    (L (idx N e m1 z)).cFrom = some (idx N e corner z) ∧
    (L (idx N e corner z)).sig = R.sig z := by
  simp only [Net.RPath.dloc, idx, Equiv.symm_apply_apply, dif_pos z.adj]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem valid (v u : Fin n) (h : (L v).symF = some u ∨ (L v).oppF = some u) : (dualNet N e).G.Adj u v := by
  rcases classify R e Q x y cap v with ⟨k, z, rfl⟩ | ⟨hs, ho, -⟩
  · obtain ⟨a, b', c, d, f, g, -⟩ := links R e Q x y cap z
    apply SimpleGraph.Adj.symm
    cases k with
    | corner =>
      simp only [a, d, Option.some.injEq] at h
      rcases h with rfl | rfl <;> exact adj_idx (by simp [Net.xList])
    | m1 =>
      have hn : (L (idx N e m1 z)).symF = none := by
        simp only [Net.RPath.dloc, idx, Equiv.symm_apply_apply] <;> rfl
      simp only [hn, f, reduceCtorEq, false_or, Option.some.injEq] at h
      subst u
      exact adj_idx (by simp [Net.xList])
    | m2 =>
      have hn : (L (idx N e m2 z)).symF = none := by
        simp only [Net.RPath.dloc, idx, Equiv.symm_apply_apply] <;> rfl
      simp only [hn, g, reduceCtorEq, false_or, Option.some.injEq] at h
      subst u
      exact adj_idx (by simp [Net.xList])
    | r1 =>
      have hn : (L (idx N e r1 z)).oppF = none := by
        simp only [Net.RPath.dloc, idx, Equiv.symm_apply_apply] <;> rfl
      simp only [hn, c, reduceCtorEq, or_false, Option.some.injEq] at h
      subst u
      exact adj_idx (by simp [Net.xList])
    | r2 =>
      have hn : (L (idx N e r2 z)).oppF = none := by
        simp only [Net.RPath.dloc, idx, Equiv.symm_apply_apply] <;> rfl
      simp only [hn, b', reduceCtorEq, or_false, Option.some.injEq] at h
      subst u
      exact adj_idx (by simp [Net.xList])
  · simp [hs, ho] at h

theorem routes (z : N.G.Dart) :
    (fun v => (L v).symF.getD v)^[3] (idx N e corner (N.rotPerm.symm z)) =
        idx N e corner z.symm ∧
    (fun v => (L v).oppF.getD v)^[3] (idx N e corner z) =
        idx N e corner (N.rotPerm.symm z) := by
  obtain ⟨_, h2, _, h4, h5, h6, -⟩ := links R e Q x y cap z
  have h1 := (links R e Q x y cap (N.rotPerm.symm z)).1
  have h3 := (links R e Q x y cap z.symm).2.2.1
  constructor <;>
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, h1, h2, h3, h4, h5,
      h6, Option.getD_some, Equiv.apply_symm_apply] <;> rfl

theorem marks (z : N.G.Dart) :
    ((L (idx N e corner z)).pA = some (idx N e corner (N.rotPerm.symm z)) ↔
      ∃ j, j < R.L ∧ z = R.a j) ∧
    ((L (idx N e corner z)).pB = true ↔ ∃ j, j < R.L ∧ z = N.rotPerm.symm (R.a j)) := by
  classical
  simp only [Net.RPath.dloc, idx, Equiv.symm_apply_apply, dif_pos z.adj]
  change ((if ∃ j, j < R.L ∧ z = R.a j then some (idx N e corner (N.rotPerm.symm z)) else none) =
      some (idx N e corner (N.rotPerm.symm z)) ↔ _) ∧
    (decide (corner = corner ∧ ∃ x ∈ some z, ∃ j, j < R.L ∧ x = N.rotPerm.symm (R.a j)) = true ↔ _)
  constructor
  · by_cases h : ∃ j, j < R.L ∧ z = R.a j <;> simp [h]
  · simp [Option.mem_def]
    exact exists_congr fun _ => and_comm

theorem marked (v : Fin n) :
    ((L v).pA.isSome = true → ∃ k, k < R.L ∧ v = idx N e corner (R.a k)) ∧
    ((L v).pB = true → ∃ k, k < R.L ∧ v = idx N e corner (N.rotPerm.symm (R.a k))) := by
  classical
  rcases classify R e Q x y cap v with ⟨k, z, rfl⟩ | ⟨_, _, ha, hb⟩
  · cases k
    · constructor
      · intro h
        have ha : ∃ j, j < R.L ∧ z = R.a j := by
          by_contra hn
          have he : (L (idx N e corner z)).pA = none := by
            simp only [Net.RPath.dloc, idx, Equiv.symm_apply_apply, dif_pos z.adj]
            change (if ∃ j, j < R.L ∧ z = R.a j then some (idx N e corner (N.rotPerm.symm z)) else none) = none
            exact if_neg hn
          simp [he] at h
        obtain ⟨j, hj, rfl⟩ := ha
        exact ⟨j, hj, rfl⟩
      · intro h
        obtain ⟨j, hj, rfl⟩ := (marks R e Q x y cap z).2.mp h
        exact ⟨j, hj, rfl⟩
    all_goals simp [Net.RPath.dloc, idx]
  · simp [ha, hb]

theorem offset_eq (ψ : N.toRot.dual.Vertex → ℤ) (o : Fin n → Option ℕ)
    (ho : ∀ z, R.Corner z → o (idx N e corner z) = some (ψ (N.toRot.dual.tail z)).toNat)
    (v : Fin n) : offset (L v) (o v) = R.cornerOff e ψ v := by
  classical
  by_cases h : ∃ z, R.Corner z ∧ v = idx N e corner z
  · obtain ⟨z, hz, rfl⟩ := h
    rw [R.cornerOff_eq e ψ hz, ho z hz]
    obtain ⟨k, hk, ha | hb⟩ := hz
    · simp [offset, (marks R e Q x y cap z).1.mpr ⟨k, hk, ha⟩]
    · simp [offset, (marks R e Q x y cap z).2.mpr ⟨k, hk, hb⟩]
  · have ha : (L v).pA.isSome ≠ true := by
      intro ht
      obtain ⟨k, hk, he⟩ := (marked R e Q x y cap v).1 ht
      exact h ⟨_, ⟨k, hk, Or.inl rfl⟩, he⟩
    have hb : (L v).pB ≠ true := by
      intro ht
      obtain ⟨k, hk, he⟩ := (marked R e Q x y cap v).2 ht
      exact h ⟨_, ⟨k, hk, Or.inr rfl⟩, he⟩
    simp [Net.RPath.cornerOff, h, offset, ha, hb]

end Network

theorem sizeExponent (a : ℕ) :
    ∃ K : ℕ, 4 ≤ K ∧ ∀ n i S : ℕ, S ≤ (n + 2) ^ a → i < Nat.clog 5 ((n + 2) ^ a) →
      18 * (n + 1) * (1 + 9 ^ i * S) + 1 ≤ (n + 2) ^ K := by
  have hp := polyN_pow a
  obtain ⟨k, hk⟩ := (((PolyN.const 18).mul (polyN_id.add (PolyN.const 1))).mul
    ((PolyN.const 1).add ((hp.mul hp).mul hp))).add (PolyN.const 1)
  refine ⟨max 4 k, le_max_left _ _, ?_⟩
  intro n i S hS hi
  have h5 := (Nat.pow_lt_of_lt_clog hi).le
  have h9 : 9 ^ i ≤ (n + 2) ^ a * (n + 2) ^ a := by
    refine le_trans ?_ (Nat.mul_le_mul h5 h5)
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  refine le_trans ?_ ((hk n).trans (Nat.pow_le_pow_right (by omega) (le_max_right 4 k)))
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.mul_le_mul h9 hS) 1)) 1

theorem bitBudget (K : ℕ) :
    ∃ bits : ℕ → ℕ, PolyLog bits ∧ ∀ n, (n + 2) ^ K < 2 ^ bits n ∧
      Fintype.card (Packet n ((n + 2) ^ K)) < 2 ^ bits n := by
  have h := (polyN_pow K).add (PolyN.const 1)
  obtain ⟨k, hk⟩ := (polyN_pow K).add (polyN_id.mul
    (((polyN_id.mul h).add (PolyN.const 1)).mul (h.add (PolyN.const 1))))
  refine ⟨fun n => logN n * k + 1, (polyLog_logN.mul (PolyLog.const k)).add (PolyLog.const 1), ?_⟩
  intro n
  have hl : (n + 2) ^ K + Fintype.card (Packet n ((n + 2) ^ K)) < 2 ^ (logN n * k + 1) := by
    simp only [Packet, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    exact lt_two_pow_of_le (hk n)
  exact ⟨(Nat.le_add_right _ _).trans_lt hl, (Nat.le_add_left _ _).trans_lt hl⟩

def rounds (p o D : ℕ) : ℕ :=
  1 + 3 + p * (8 * D + 6) * 12 + (8 * D + 6) + 2 * (8 * D + 6) +
    (5 * D + 6) + o * (5 * D + 6) + 3

theorem resources (P p O o : ℕ) (bits : ℕ → ℕ) (hb : PolyLog bits) :
    ∃ C c : ℕ, ∀ n D : ℕ, 1 ≤ D →
      let w := C * (logN n + 1) ^ c
      let u := P * (logN n + 1) ^ p
      let v := O * logN n ^ o
      bits n + 1 ≤ w ∧ u ≤ w ∧ v ≤ w ∧ rounds u v D ≤ w * D := by
  have hu : PolyLog (fun n => P * (logN n + 1) ^ p) := by
    refine ⟨P * 2 ^ p, p, fun n => ?_⟩
    rw [mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := one_le_logN n; omega) _)
  obtain ⟨C, c, hc⟩ := (PolyLog.const 200).mul
    ((((PolyLog.const 1).add hb).add hu).add (polyLog_pow O o))
  refine ⟨C, c, fun n D hD => ?_⟩
  let u := P * (logN n + 1) ^ p
  let v := O * logN n ^ o
  have hw : 200 * (1 + bits n + u + v) ≤ C * (logN n + 1) ^ c :=
    (hc n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  change bits n + 1 ≤ _ ∧ u ≤ _ ∧ v ≤ _ ∧ rounds u v D ≤ _
  refine ⟨by omega, by omega, by omega, le_trans ?_ (Nat.mul_le_mul_right D hw)⟩
  unfold rounds
  nlinarith only [hD, Nat.zero_le (bits n * D), Nat.zero_le (u * D), Nat.zero_le (v * D),
    Nat.mul_le_mul_left u hD, Nat.mul_le_mul_left v hD]

structure Memory (n : ℕ) where
  l : DualLoc n
  d : PassData n
  c : ℕ
  rev : ℕ := 0
  tab : Table n := fun _ _ => 0
  ans : List ℕ × ℕ := ([], 0)
  pot : Option ℕ := none
  j : ℕ := 0
  own : ℕ := 0

def Memory.total (s : Memory n) := 9 ^ s.d.i * s.d.S

def Memory.sendWord (s : Memory n) (M : ℕ) (v : Fin n) :=
  (s.l.prev, s.l.next, code (pack M v s.l s.d.c s.rev))

def Memory.pipe (s : Memory n) (v : Fin n) : PipeIn (Fin n) :=
  (s.l.prev, s.l.next, if v = s.l.r then s.ans.1 else [])

theorem costFacts {V : Type} [Fintype V] [DecidableEq V] {N : Net V}
    (C : N.G.Dart → ℤ) (i S : ℕ) (hC : ∀ z, 0 ≤ C z)
    (hs : ∑ z, C z = 9 ^ i * (S : ℤ)) :
    (∑ z, (C z).toNat) = 9 ^ i * S ∧
    N.capM (Net.natG C) = 1 + 9 ^ i * S ∧
    N.capM (Net.natG fun z => 9 * C z) = 1 + 9 * (9 ^ i * S) ∧
    ∀ z, (C z).toNat ≤ 9 ^ i * S := by
  have hc : (∑ z, (C z).toNat) = 9 ^ i * S := by
    apply Int.ofNat_inj.mp
    push_cast
    exact (Finset.sum_congr rfl fun z _ => Int.toNat_of_nonneg (hC z)).trans hs
  have hm := Net.capM_natG hC
  rw [hs] at hm
  have hm' := Net.capM_natG (N := N) (C := fun z => 9 * C z)
    (fun z => mul_nonneg (by norm_num) (hC z))
  rw [← Finset.mul_sum, hs] at hm'
  refine ⟨hc, by exact_mod_cast hm, by exact_mod_cast hm', fun z => ?_⟩
  rw [← hc]
  exact Finset.single_le_sum (f := fun z => (C z).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ z)

end
end OnePass

open OnePass

/-- **One pass in `Õ(D)` rounds**, from data that hold the capacity of every dart at its corner, the total
`S` of the initial capacities and a tree towards the first node of `Q`. -/
theorem onePass_of_boxes {Cr Cl cl : ℕ} (hC : RealizationBox Cr) (hL : DistanceLabelBox Cl cl)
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
            Q.i = 0 ∧ Q.m ≤ 8 * D + 6 ∧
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
                let inp := fun v => (R.dloc e Q x y cap v, d v)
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
  obtain ⟨P, p, hp⟩ := portalBounds_path_mem hC hL hF hA K hK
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
  obtain ⟨Q, x, y, hiQ, hm, _, _, _, _, hmem, htab⟩ :=
    hA' N e R hpl hcon hiso hdiam hL1 hLD
  let G := (dualNet N e).G
  letI : DecidableRel G.Adj := inferInstanceAs (DecidableRel (dualNet N e).G.Adj)
  let flags := fun X : N.G.Dart → ℤ =>
    flagIn (dualNet N e) (R.scaled (Net.natG X) e) Q.r Q.sp (some (x, y))
  let tab := fun (X : N.G.Dart → ℤ) (v w : Fin n) =>
    portalB n U (out (Q.s 0) (A.run G (flags X) (u * q * 12) (Q.s 0)) v w)
  refine ⟨Q, x, y, fun X => R.cornerB e (tab X), hiQ, hm, ?_⟩
  intro cap C i S d hC' hS hi hsum hd hdart hpar htree
  let l := R.dloc e Q x y cap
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
    obtain ⟨_, _, _, _, _, _, h₁, h₂, _⟩ := links R e Q x y cap z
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
  obtain ⟨hflag, horacle⟩ := R.inputs_local e Q x y cap C hC' c hlocal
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
    rw [(routes R e Q x y cap z).1, hsmall]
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
    simp [packet, unpack, pack, l, hmark, small, hsmall]
  have ha' : ∀ j, j ≤ Q.m → (w j).2.1.isSome →
      ∃ k, k < R.L ∧ Q.s j = idx N e corner (R.a k) := by
    intro j hj h
    apply (marked R e Q x y cap (Q.s j)).1
    rw [hword j hj] at h
    simpa [packet, unpack, pack, l] using h
  have hb' : ∀ j, j ≤ Q.m → ∀ k, k < R.L → Q.s j = idx N e corner (N.rotPerm.symm (R.a k)) →
      (w j).2.2 = some (C (R.a k).symm).toNat := by
    intro j hj k hk he
    rw [hword j hj, he]
    have hmark := (marks R e Q x y cap (N.rotPerm.symm (R.a k))).2.mpr ⟨k, hk, rfl⟩
    simp [packet, unpack, pack, l, hmark, small, hrev, min_eq_left (hcost (R.a k).symm)]
  have hb'' : ∀ j, j ≤ Q.m → (w j).2.2.isSome →
      ∃ k, k < R.L ∧ Q.s j = idx N e corner (N.rotPerm.symm (R.a k)) := by
    intro j hj h
    apply (marked R e Q x y cap (Q.s j)).2
    rw [hword j hj] at h
    by_contra hn
    simp [packet, unpack, pack, l, hn] at h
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
    rw [htot, offset_eq R e Q x y cap ψ pot hpot v]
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
    rw [(routes R e Q x y cap z).2, hclip, Net.tail_rot_symm]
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

open PortalRoot in
/-- On the triangle the initial capacity is three on each dart and the parent
pointers reach the first path vertex within sixteen steps. -/
theorem onePass_of_boxes_nonvacuous :
    triNet.toRot.Planar ∧ triNet.toRot.Connected ∧ (∀ v, ∃ u, triNet.G.Adj v u) ∧
    triNet.DiamLE 2 ∧ 1 ≤ triPath.L ∧ triPath.L ≤ 2 ∧
    ∃ (Q : SPath (dualNet triNet triIds)) (d : Fin 45 → PassData 45),
      Q.i = 0 ∧ Q.m ≤ 8 * 2 + 6 ∧
      let cap := fun _ : triNet.G.Dart => (3 : ℤ)
      let C := cap
      let S := 18
      let i := 0
      (∀ z, 0 ≤ C z) ∧ S ≤ (45 + 2) ^ 1 ∧ i < Nat.clog 5 ((45 + 2) ^ 1) ∧
      (∑ z, C z) = 9 ^ i * (S : ℤ) ∧
      (∀ v, (d v).S = S ∧ (d v).i = i) ∧
      (∀ z, (d (idx triNet triIds corner z)).c = (C z).toNat) ∧
      (∀ v p, (d v).par = some p → (dualNet triNet triIds).G.Adj p v) ∧
      (∀ v, (fun w => ((d w).par).getD w)^[5 * 2 + 6] v = Q.s 0) := by
  obtain ⟨hp, hc, ha, hd, hl, hu, -⟩ := triPath_wire triIds
  obtain ⟨Q, hi, hm, -⟩ := triPath.exists_spath hl triIds
  obtain ⟨σ, A, out, h⟩ := treeSum_spec (Fin 45) 1
  let inp := fun v : Fin 45 => (decide (v = Q.s 0), (0 : ℕ))
  let G := (dualNet triNet triIds).G
  letI : DecidableRel G.Adj := inferInstanceAs (DecidableRel (dualNet triNet triIds).G.Adj)
  have htree := h G inp (Q.s 0) (5 * 2 + 6) (by intro v; simp [inp])
    (dualNet_diam (e := triIds) hd (Q.s 0)) (by simp [inp]) (3 * (5 * 2 + 6) + 3) le_rfl
  let d : Fin 45 → PassData 45 := fun v =>
    { c := 3
      Φ := 0
      β := 0
      S := 18
      i := 0
      par := (out (A.run G inp (3 * (5 * 2 + 6) + 3) v)).2 }
  refine ⟨hp, hc, ha, hd, hl, hu, Q, d, hi, by omega, fun _ => (by decide : (0 : ℤ) ≤ 3), by decide,
    Nat.clog_pos (by decide) (by decide), ?_, fun _ => ⟨rfl, rfl⟩, fun _ => rfl,
    fun v => (htree v).2.1, fun v => (htree v).2.2⟩
  have hcard : Fintype.card triNet.G.Dart = 6 := by decide
  norm_num [Finset.sum_const, Finset.card_univ, hcard]


end SsspFlow.Congest
