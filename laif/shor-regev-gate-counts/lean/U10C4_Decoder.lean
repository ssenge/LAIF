import Mathlib
import U10C4_Circuit

/-!
# A one-hot decoder with fan-in and fan-out at most two

For `m ≥ 1` the circuit `decoder m` has `m` inputs `x_0, ..., x_{m-1}` (the binary digits of a
number `e < 2^m`) and, for every `v < 2^m`, an output gate whose value is `1` exactly when
`v = e`.  Layer `k` holds the gates `V_{k+1}[j]` with value `[j = e mod 2^{k+1}]`.  The digit
`x_k` and its negation are broadcast to the `2^k` gates of the layer through chains of identity
gates, so that every node has fan-out at most two.  The circuit has at most `4 * 2^m` gates and
the output gates have fan-out zero.
-/

set_option linter.unusedSectionVars false

namespace U10C4
namespace Decoder

/-- The kinds of gates of the decoder: the constant one, the chains for `¬x_k` and `x_k`, and the
layer gates. -/
inductive Tag
  | one | cn | cp | v
  deriving DecidableEq

/-- A gate is named by its kind, a layer index and a position in the layer. -/
abbrev Raw := Tag × ℕ × ℕ

/-- The admissible names of gates for `m` inputs. -/
def Valid (m : ℕ) : Raw → Prop
  | (Tag.one, k, i) => k = 0 ∧ i = 0
  | (Tag.cn, k, i) => k < m ∧ i < 2 ^ k
  | (Tag.cp, k, i) => k < m ∧ i < 2 ^ k
  | (Tag.v, k, j) => k < m ∧ j < 2 ^ (k + 1)

/-- The finite set of gate names. -/
def gateSet (m : ℕ) : Finset Raw :=
  {(Tag.one, 0, 0)} ∪
  (Finset.range m).biUnion (fun k => (Finset.range (2 ^ k)).image (fun i => (Tag.cn, k, i))) ∪
  (Finset.range m).biUnion (fun k => (Finset.range (2 ^ k)).image (fun i => (Tag.cp, k, i))) ∪
  (Finset.range m).biUnion (fun k => (Finset.range (2 ^ (k + 1))).image (fun j => (Tag.v, k, j)))

lemma mem_gateSet {m : ℕ} {r : Raw} : r ∈ gateSet m ↔ Valid m r := by
  obtain ⟨t, k, i⟩ := r
  cases t <;> simp [gateSet, Valid, and_comm]

lemma sum_pow_two_add_one (m : ℕ) : ∑ k ∈ Finset.range m, 2 ^ k + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega

lemma card_gateSet_le (m : ℕ) : (gateSet m).card ≤ 4 * 2 ^ m := by
  have h1 : ∀ f : ℕ → ℕ, ((Finset.range m).biUnion
      (fun k => (Finset.range (f k)).image (fun i => (Tag.cn, k, i)))).card ≤ ∑ k ∈ Finset.range m, f k := by
    intro f
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => ?_)
    exact Finset.card_image_le.trans (by simp)
  have hcp : ∀ f : ℕ → ℕ, ((Finset.range m).biUnion
      (fun k => (Finset.range (f k)).image (fun i => (Tag.cp, k, i)))).card ≤ ∑ k ∈ Finset.range m, f k := by
    intro f
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => ?_)
    exact Finset.card_image_le.trans (by simp)
  have hv : ∀ f : ℕ → ℕ, ((Finset.range m).biUnion
      (fun k => (Finset.range (f k)).image (fun i => (Tag.v, k, i)))).card ≤ ∑ k ∈ Finset.range m, f k := by
    intro f
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => ?_)
    exact Finset.card_image_le.trans (by simp)
  have hs := sum_pow_two_add_one m
  have hs2 : ∑ k ∈ Finset.range m, 2 ^ (k + 1) = 2 * ∑ k ∈ Finset.range m, 2 ^ k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring
  have key : ∀ A B Cc D : Finset Raw,
      (A ∪ B ∪ Cc ∪ D).card ≤ A.card + B.card + Cc.card + D.card := by
    intro A B Cc D
    calc (A ∪ B ∪ Cc ∪ D).card ≤ (A ∪ B ∪ Cc).card + D.card := Finset.card_union_le _ _
      _ ≤ (A ∪ B).card + Cc.card + D.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ A.card + B.card + Cc.card + D.card :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
  unfold gateSet
  refine (key _ _ _ _).trans ?_
  have a1 : ({(Tag.one, 0, 0)} : Finset Raw).card = 1 := by simp
  have a2 := h1 (fun k => 2 ^ k)
  have a3 := hcp (fun k => 2 ^ k)
  have a4 := hv (fun k => 2 ^ (k + 1))
  omega

/-- The input node of a digit, empty when the index is out of range. -/
def eref (m k : ℕ) : List (Fin m ⊕ Raw) := if h : k < m then [Sum.inl ⟨k, h⟩] else []

/-- Predecessors of a gate, by name. -/
def predRaw (m : ℕ) : Raw → List (Fin m ⊕ Raw)
  | (Tag.one, _, _) => []
  | (Tag.cn, k, i) => if i = 0 then eref m k else [Sum.inr (Tag.cn, k, i - 1)]
  | (Tag.cp, k, i) => if i = 0 then eref m k else [Sum.inr (Tag.cp, k, i - 1)]
  | (Tag.v, k, j) =>
      [Sum.inr (if k = 0 then (Tag.one, 0, 0) else (Tag.v, k - 1, j % 2 ^ k)),
       Sum.inr (if j < 2 ^ k then (Tag.cn, k, j) else (Tag.cp, k, j - 2 ^ k))]

/-- Gate functions, by name. -/
def fnRaw : Raw → List Bool → Bool
  | (Tag.one, _, _) => fun _ => true
  | (Tag.cn, _, i) => fun l => if i = 0 then !(l.headD false) else l.headD false
  | (Tag.cp, _, _) => fun l => l.headD false
  | (Tag.v, _, _) => fun l => l.getD 0 false && l.getD 1 false

/-- Ranks, by name. -/
def rankRaw : Raw → ℕ
  | (Tag.one, _, _) => 0
  | (Tag.cn, _, i) => i + 1
  | (Tag.cp, _, i) => i + 1
  | (Tag.v, k, _) => 2 ^ (k + 2)

/-- Rank of a node given by name. -/
def rankN (m : ℕ) : Fin m ⊕ Raw → ℕ := Sum.elim (fun _ => 0) rankRaw

/-- Predecessor names of a valid gate are valid. -/
def PredOk (m : ℕ) (u : Fin m ⊕ Raw) : Prop := ∀ w, u = Sum.inr w → Valid m w

lemma predOk (m : ℕ) (r : Raw) (hr : Valid m r) : ∀ u ∈ predRaw m r, PredOk m u := by
  obtain ⟨t, k, i⟩ := r
  cases t
  · simp [predRaw]
  · intro u hu
    simp only [predRaw] at hu
    split_ifs at hu with h0
    · simp only [eref] at hu
      split_ifs at hu <;> simp at hu <;> subst hu <;> intro w hw <;> simp at hw
    · simp at hu; subst hu; intro w hw; simp at hw; subst hw; simp only [Valid] at hr ⊢; omega
  · intro u hu
    simp only [predRaw] at hu
    split_ifs at hu with h0
    · simp only [eref] at hu
      split_ifs at hu <;> simp at hu <;> subst hu <;> intro w hw <;> simp at hw
    · simp at hu; subst hu; intro w hw; simp at hw; subst hw; simp only [Valid] at hr ⊢; omega
  · intro u hu
    simp only [Valid] at hr
    simp only [predRaw, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · intro w hw
      simp only [Sum.inr.injEq] at hw
      subst hw
      split_ifs with hk
      · simp [Valid]
      · simp only [Valid]
        refine ⟨by omega, ?_⟩
        have : k - 1 + 1 = k := by omega
        rw [this]; exact Nat.mod_lt _ (by positivity)
    · intro w hw
      simp only [Sum.inr.injEq] at hw
      subst hw
      split_ifs with hj
      · simp only [Valid]; omega
      · simp only [Valid]
        refine ⟨hr.1, ?_⟩
        rw [pow_succ] at hr; omega

/-- The type of gates of the decoder. -/
abbrev Gate (m : ℕ) : Type := ↥(gateSet m)

/-- Transport a node name to a node of the decoder. -/
def liftNode (m : ℕ) : (u : Fin m ⊕ Raw) → PredOk m u → Fin m ⊕ Gate m
  | Sum.inl k, _ => Sum.inl k
  | Sum.inr w, h => Sum.inr ⟨w, mem_gateSet.2 (h w rfl)⟩

/-- Forget the proof that a gate name is valid. -/
def eraseNode (m : ℕ) : Fin m ⊕ Gate m → Fin m ⊕ Raw := Sum.map id Subtype.val

lemma eraseNode_injective (m : ℕ) : Function.Injective (eraseNode m) := by
  exact Function.Injective.sumMap Function.injective_id Subtype.val_injective

lemma eraseNode_liftNode (m : ℕ) (u : Fin m ⊕ Raw) (h : PredOk m u) :
    eraseNode m (liftNode m u h) = u := by
  cases u <;> simp [liftNode, eraseNode]

/-- Predecessors of a gate of the decoder. -/
def predG (m : ℕ) (g : Gate m) : List (Fin m ⊕ Gate m) :=
  (predRaw m g.1).pmap (liftNode m) (predOk m g.1 (mem_gateSet.1 g.2))

lemma predG_erase (m : ℕ) (g : Gate m) : (predG m g).map (eraseNode m) = predRaw m g.1 := by
  unfold predG
  rw [List.map_pmap, List.pmap_eq_self]
  intro a ha
  exact eraseNode_liftNode m a _

lemma rankN_lt (m : ℕ) (r : Raw) (hr : Valid m r) : ∀ u ∈ predRaw m r, rankN m u < rankRaw r := by
  obtain ⟨t, k, i⟩ := r
  intro u hu
  cases t
  · simp [predRaw] at hu
  · simp only [predRaw] at hu
    split_ifs at hu with h0
    · simp only [eref] at hu
      split_ifs at hu <;> simp at hu <;> subst hu <;> simp [rankN, rankRaw]
    · simp at hu; subst hu; simp [rankN, rankRaw]; omega
  · simp only [predRaw] at hu
    split_ifs at hu with h0
    · simp only [eref] at hu
      split_ifs at hu <;> simp at hu <;> subst hu <;> simp [rankN, rankRaw]
    · simp at hu; subst hu; simp [rankN, rankRaw]; omega
  · simp only [Valid] at hr
    simp only [predRaw, List.mem_cons, List.not_mem_nil, or_false] at hu
    have hk : 2 ^ k < 2 ^ (k + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hk1 : 2 ^ (k + 1) < 2 ^ (k + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hk0 : 0 < 2 ^ (k + 2) := by positivity
    rcases hu with rfl | rfl
    · split_ifs with h
      · simp [rankN, rankRaw]
      · simp only [rankN, rankRaw, Sum.elim_inr]
        have : k - 1 + 2 = k + 1 := by omega
        rw [this]; exact hk1
    · split_ifs with h
      · simp only [rankN, rankRaw, Sum.elim_inr]; omega
      · simp only [rankN, rankRaw, Sum.elim_inr]; omega

/-- The decoder circuit. -/
def decoder (m : ℕ) : Circuit (Fin m) (Gate m) where
  pred := predG m
  fn g := fnRaw g.1
  rank g := rankRaw g.1
  rank_lt g u hu := by
    have h1 : eraseNode m u ∈ predRaw m g.1 := by
      rw [← predG_erase]; exact List.mem_map_of_mem hu
    have h2 := rankN_lt m g.1 (mem_gateSet.1 g.2) _ h1
    cases u <;> simpa [rankN, eraseNode] using h2


/-! ### Fan-in and fan-out -/

lemma predRaw_length_le (m : ℕ) (r : Raw) : (predRaw m r).length ≤ 2 := by
  obtain ⟨t, k, i⟩ := r
  cases t <;> simp only [predRaw]
  · simp
  · split_ifs <;> simp [eref] <;> split_ifs <;> simp
  · split_ifs <;> simp [eref] <;> split_ifs <;> simp
  · simp

lemma predRaw_nodup (m : ℕ) (r : Raw) : (predRaw m r).Nodup := by
  obtain ⟨t, k, i⟩ := r
  cases t <;> simp only [predRaw]
  · simp
  · split_ifs <;> simp [eref] <;> split_ifs <;> simp
  · split_ifs <;> simp [eref] <;> split_ifs <;> simp
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, Sum.inr.injEq]
    split_ifs <;> simp

/-- The possible consumers of a node, by name. -/
def consumers (m : ℕ) : Fin m ⊕ Raw → Finset Raw
  | Sum.inl k => ({(Tag.cn, k.val, 0), (Tag.cp, k.val, 0)} : Finset Raw)
  | Sum.inr (Tag.one, _, _) => ({(Tag.v, 0, 0), (Tag.v, 0, 1)} : Finset Raw)
  | Sum.inr (Tag.cn, k, i) => ({(Tag.cn, k, i + 1), (Tag.v, k, i)} : Finset Raw)
  | Sum.inr (Tag.cp, k, i) => ({(Tag.cp, k, i + 1), (Tag.v, k, i + 2 ^ k)} : Finset Raw)
  | Sum.inr (Tag.v, k, j) => ({(Tag.v, k + 1, j), (Tag.v, k + 1, j + 2 ^ (k + 1))} : Finset Raw)

lemma consumers_card (m : ℕ) (u : Fin m ⊕ Raw) : (consumers m u).card ≤ 2 := by
  rcases u with k | ⟨t, k, i⟩
  · exact Finset.card_le_two
  · cases t <;> exact Finset.card_le_two

lemma mem_consumers (m : ℕ) (r : Raw) (hr : Valid m r) (u : Fin m ⊕ Raw) (hu : u ∈ predRaw m r) :
    r ∈ consumers m u := by
  obtain ⟨t, k, i⟩ := r
  cases t
  · simp [predRaw] at hu
  · simp only [Valid] at hr
    simp only [predRaw] at hu
    split_ifs at hu with h0
    · simp only [eref] at hu
      split_ifs at hu with hk
      · simp at hu; subst hu; subst h0; simp [consumers]
      · simp at hu
    · simp at hu; subst hu; simp only [consumers, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, true_and]; left; omega
  · simp only [Valid] at hr
    simp only [predRaw] at hu
    split_ifs at hu with h0
    · simp only [eref] at hu
      split_ifs at hu with hk
      · simp at hu; subst hu; subst h0; simp [consumers]
      · simp at hu
    · simp at hu; subst hu; simp only [consumers, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, true_and]; left; omega
  · simp only [Valid] at hr
    simp only [predRaw, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · split_ifs with h
      · subst h; simp only [consumers, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
          true_and, and_true]; omega
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        simp only [consumers, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_and,
          Nat.add_sub_cancel]
        have hp : 0 < 2 ^ (k' + 1) := by positivity
        have : i % 2 ^ (k' + 1) = i ∨ i % 2 ^ (k' + 1) + 2 ^ (k' + 1) = i := by
          have hr2 : i < 2 ^ (k' + 1) * 2 := by rw [← pow_succ]; exact hr.2
          generalize 2 ^ (k' + 1) = P at hp hr2 ⊢
          rcases Nat.lt_or_ge i P with h | h
          · left; exact Nat.mod_eq_of_lt h
          · right
            have : i % P = i - P := by rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
            omega
        rcases this with h | h
        · left; exact h.symm
        · right; exact h.symm
    · split_ifs with h
      · simp [consumers]
      · simp only [consumers, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_and]
        omega

lemma consumers_not_valid_out (m : ℕ) (hm : 1 ≤ m) (v : ℕ) (r : Raw) (hr : Valid m r)
    (h : r ∈ consumers m (Sum.inr (Tag.v, m - 1, v))) : False := by
  obtain ⟨t, k, i⟩ := r
  simp only [consumers, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  rcases h with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;> cases t <;> simp [Valid] at hr <;> omega

variable (m : ℕ)

lemma fanin_le : ∀ g, (decoder m).fanin g ≤ 2 := by
  intro g
  show (predG m g).length ≤ 2
  have := predRaw_length_le m g.1
  rwa [← predG_erase, List.length_map] at this

lemma pred_nodup (g : Gate m) : ((decoder m).pred g).Nodup := by
  have h := predRaw_nodup m g.1
  rw [← predG_erase] at h
  exact List.Nodup.of_map _ h

lemma fanout_le_two_of {ι G : Type} [Fintype G] [DecidableEq ι] [DecidableEq G]
    (C : Circuit ι G) (u : ι ⊕ G) (S : Finset G) (hS : S.card ≤ 2)
    (hsupp : ∀ g, u ∈ C.pred g → g ∈ S) (hnd : ∀ g, (C.pred g).Nodup) :
    C.fanout u ≤ 2 := by
  unfold Circuit.fanout
  calc ∑ g, cnt u (C.pred g) = ∑ g ∈ S, cnt u (C.pred g) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro g _ hg
        exact cnt_eq_zero.2 fun h => hg (hsupp g h)
    _ ≤ ∑ _g ∈ S, 1 := Finset.sum_le_sum fun g _ => cnt_le_one_of_nodup (hnd g)
    _ = S.card := by simp
    _ ≤ 2 := hS

lemma fanout_eq_zero_of {ι G : Type} [Fintype G] [DecidableEq ι] [DecidableEq G]
    (C : Circuit ι G) (u : ι ⊕ G) (h : ∀ g, u ∉ C.pred g) : C.fanout u = 0 := by
  unfold Circuit.fanout
  exact Finset.sum_eq_zero fun g _ => cnt_eq_zero.2 (h g)

/-- The consumers of a node, as a finite set of gates. -/
def consumerSet (u : Fin m ⊕ Gate m) : Finset (Gate m) :=
  Finset.univ.filter fun g => g.1 ∈ consumers m (eraseNode m u)

lemma consumerSet_card (u : Fin m ⊕ Gate m) : (consumerSet m u).card ≤ 2 := by
  refine le_trans ?_ (consumers_card m (eraseNode m u))
  refine Finset.card_le_card_of_injOn (fun g => g.1) (fun g hg => ?_) Subtype.val_injective.injOn
  exact (Finset.mem_filter.1 hg).2

lemma mem_consumerSet (u : Fin m ⊕ Gate m) (g : Gate m) (h : u ∈ (decoder m).pred g) :
    g ∈ consumerSet m u := by
  have h1 : eraseNode m u ∈ predRaw m g.1 := by
    rw [← predG_erase]; exact List.mem_map_of_mem h
  simp only [consumerSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact mem_consumers m g.1 (mem_gateSet.1 g.2) _ h1

lemma fanout_le (u : Fin m ⊕ Gate m) : (decoder m).fanout u ≤ 2 :=
  fanout_le_two_of _ u (consumerSet m u) (consumerSet_card m u) (mem_consumerSet m u)
    (pred_nodup m)

theorem fanLE : (decoder m).FanLE 2 2 := ⟨fanin_le m, fanout_le m⟩

theorem size_le : (decoder m).size ≤ 4 * 2 ^ m := by
  unfold Circuit.size
  rw [Fintype.card_coe]
  exact card_gateSet_le m


/-! ### Correctness -/

/-- The claimed value of a node when the input digits spell the number `E`. -/
def gval (m E : ℕ) : Fin m ⊕ Raw → Bool
  | Sum.inl k => E.testBit k
  | Sum.inr (Tag.one, _, _) => true
  | Sum.inr (Tag.cn, k, _) => !E.testBit k
  | Sum.inr (Tag.cp, k, _) => E.testBit k
  | Sum.inr (Tag.v, k, j) => decide (j = E % 2 ^ (k + 1))

lemma v_step (k E j : ℕ) (hj : j < 2 ^ (k + 1)) :
    decide (j = E % 2 ^ (k + 1)) =
      (decide (j % 2 ^ k = E % 2 ^ k) && if j < 2 ^ k then !E.testBit k else E.testBit k) := by
  have h1 : E % 2 ^ (k + 1) = E % 2 ^ k + 2 ^ k * (E / 2 ^ k % 2) := Nat.mod_pow_succ
  have h2 : E.testBit k = decide (E / 2 ^ k % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
  have h3 : E % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
  have h4 : E / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have h5 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
  rw [h2]
  generalize E / 2 ^ k % 2 = b at *
  generalize E % 2 ^ k = a at *
  generalize 2 ^ k = P at *
  have hP : 0 < P ∨ P = 0 := by omega
  rcases Nat.lt_or_ge j P with hjP | hjP
  · have : j % P = j := Nat.mod_eq_of_lt hjP
    rw [this]
    interval_cases b <;> simp [hjP] <;> omega
  · have : j % P = j - P := by rw [Nat.mod_eq_sub_mod hjP, Nat.mod_eq_of_lt (by omega)]
    rw [this]
    have : ¬ j < P := by omega
    interval_cases b <;> simp [this] <;> omega

lemma gval_eq (m E : ℕ) (r : Raw) (hr : Valid m r) :
    gval m E (Sum.inr r) = fnRaw r ((predRaw m r).map (gval m E)) := by
  obtain ⟨t, k, i⟩ := r
  cases t
  · simp [gval, fnRaw]
  · simp only [Valid] at hr
    simp only [predRaw]
    split_ifs with h0
    · simp [eref, hr.1, gval, fnRaw, h0]
    · simp [gval, fnRaw, h0]
  · simp only [Valid] at hr
    simp only [predRaw]
    split_ifs with h0
    · simp [eref, hr.1, gval, fnRaw, h0]
    · simp [gval, fnRaw, h0]
  · simp only [Valid] at hr
    rw [show gval m E (Sum.inr (Tag.v, k, i)) = decide (i = E % 2 ^ (k + 1)) from rfl,
      v_step k E i hr.2]
    by_cases hk : k = 0
    · subst hk
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · simp [predRaw, fnRaw, gval, Nat.mod_one]
      · simp [predRaw, fnRaw, gval, Nat.mod_one]
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      by_cases hj : i < 2 ^ (k' + 1) <;> simp [predRaw, fnRaw, gval, hj]

lemma ofBits_testBit {m : ℕ} (x : Fin m → Bool) (k : Fin m) : (Nat.ofBits x).testBit k = x k := by
  simp [Nat.testBit_ofBits_lt]

/-- The value of every node of the decoder, when the digits are `x`. -/
theorem val_eq (x : Fin m → Bool) (u : Fin m ⊕ Gate m) :
    (decoder m).val x u = gval m (Nat.ofBits x) (eraseNode m u) := by
  have hev : (decoder m).Eval x (fun u => gval m (Nat.ofBits x) (eraseNode m u)) := by
    constructor
    · intro k; simp [eraseNode, gval, ofBits_testBit]
    · intro g
      have h1 := gval_eq m (Nat.ofBits x) g.1 (mem_gateSet.1 g.2)
      have h2 : ((decoder m).pred g).map (fun u => gval m (Nat.ofBits x) (eraseNode m u)) =
          (predRaw m g.1).map (gval m (Nat.ofBits x)) := by
        rw [← predG_erase, List.map_map]; rfl
      rw [h2]
      exact h1
  rw [← (decoder m).eval_eq_val hev]

/-- The output gate for the position `v`. -/
def out (hm : 1 ≤ m) (v : Fin (2 ^ m)) : Gate m :=
  ⟨(Tag.v, m - 1, v.1), mem_gateSet.2 (by
    simp only [Valid]; refine ⟨by omega, ?_⟩
    have : m - 1 + 1 = m := by omega
    rw [this]; exact v.2)⟩

lemma out_injective (hm : 1 ≤ m) : Function.Injective (out m hm) := by
  intro a b h
  simp only [out, Subtype.mk.injEq, Prod.mk.injEq, true_and] at h
  exact Fin.ext h

/-- The output gate for `v` has value one exactly when `v` is the encoded number. -/
theorem val_out (hm : 1 ≤ m) (x : Fin m → Bool) (v : Fin (2 ^ m)) :
    (decoder m).val x (Sum.inr (out m hm v)) = decide (v.1 = Nat.ofBits x) := by
  rw [val_eq]
  simp only [eraseNode, out, Sum.map_inr, gval]
  have : m - 1 + 1 = m := by omega
  rw [this, Nat.mod_eq_of_lt (Nat.ofBits_lt_two_pow x)]

/-- The output gates have fan-out zero. -/
theorem fanout_out (hm : 1 ≤ m) (v : Fin (2 ^ m)) :
    (decoder m).fanout (Sum.inr (out m hm v)) = 0 := by
  refine fanout_eq_zero_of _ _ fun g h => ?_
  have h1 := mem_consumerSet m _ g h
  simp only [consumerSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1
  exact consumers_not_valid_out m hm v.1 g.1 (mem_gateSet.1 g.2) (by simpa [eraseNode, out] using h1)

end Decoder
end U10C4
