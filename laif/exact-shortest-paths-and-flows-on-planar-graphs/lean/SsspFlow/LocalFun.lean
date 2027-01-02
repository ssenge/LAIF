import SsspFlow.LocalDefs

set_option autoImplicit false

/-!
# Local reconstruction of the zigzag

At a host, positions in the rotation identify the darts. A ring neighbour across an
edge is labelled by the position of the reverse dart. Consecutive pairs of the zigzag
split into crown segments, links through the centre, and the two edges entering the
next segment. The root distinguishes the missing entrance of the first segment.
-/

namespace SsspFlow.Congest

open XNode Kind FourColor FlowScaling
open Cslib.Congest Cslib.Congest.Algorithm

namespace LocalFun

variable {V : Type} [Fintype V] [DecidableEq V] {N : Net V} {n : ℕ}
    (e : V × V × Kind ≃ Fin n)

abbrev X (N : Net V) := XNode V N.G.Dart

theorem rot_node (k : Kind) (d : N.G.Dart) :
    (dualNet N e).rotList (idx N e k d) =
      (N.xList (node k d)).map (xPad N e).ι := by
  unfold idx
  rw [dualNet_rotList]
  unfold vRot
  rw [ite_eq_left ((N.mem_rotList _ _).2 d.adj)]
  cases k <;> rfl

theorem hops (d : N.G.Dart) :
    snd1 (dualNet N e) (snd1 (dualNet N e) (snd1 (dualNet N e) (idx N e corner d))) =
      idx N e corner (N.rotPerm.symm d) := by
  have h₁ : snd1 (dualNet N e) (idx N e corner d) = idx N e m1 d := by
    rw [snd1, rot_node]; rfl
  have h₂ : snd1 (dualNet N e) (idx N e m1 d) = idx N e m2 d := by
    rw [snd1, rot_node]; rfl
  rw [h₁, h₂, snd1, rot_node]
  rfl

end LocalFun

/-- b1a: the one pointer of `dloc` that is not a neighbour is three steps along second neighbours. -/
theorem pA_three_hops {V : Type} [Fintype V] [DecidableEq V] {N : Net V} {n : ℕ} (e : V × V × Kind ≃ Fin n)
    (R : N.RPath) (Q : SPath (dualNet N e)) (x y : (dualNet N e).G.Dart × Bool) (cap : N.G.Dart → ℤ)
    (a p : Fin n) (h : (R.dlocR e Q x y cap a).pA = some p) :
    p = snd1 (dualNet N e) (snd1 (dualNet N e) (snd1 (dualNet N e) a)) := by
  change (R.dloc e Q x y cap a).pA = some p at h
  have hs : (R.dloc e Q x y cap a).pA.isSome = true := by simp [h]
  obtain ⟨k,hk,rfl⟩ := (OnePass.marked R e Q x y cap a).1 hs
  have hp := (OnePass.marks R e Q x y cap (R.a k)).1.mpr ⟨k,hk,rfl⟩
  exact (Option.some.inj (h.symm.trans hp)).trans (LocalFun.hops e (R.a k)).symm

namespace LocalFun

open Net
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {N : Net V} {n : ℕ}
    (R : N.RPath) (e : V × V × Kind ≃ Fin n)

def pos (d : N.G.Dart) := (N.rotList d.fst).idxOf d.snd
def deg (d : N.G.Dart) := (N.rotList d.fst).length
def inc (m i : ℕ) := (i + 1) % m
def dec (m i : ℕ) := if i = 0 then m - 1 else i - 1

theorem pos_lt (d : N.G.Dart) : pos d < deg d :=
  List.idxOf_lt_length_iff.mpr ((N.mem_rotList _ _).mpr d.adj)

theorem at_pos (d : N.G.Dart) : (N.dartsAt d.fst)[pos d]? = some d := by
  have h := pos_lt d
  unfold deg at h
  rw [List.getElem?_eq_getElem (by rw [N.length_dartsAt]; exact h)]
  refine congrArg some (SimpleGraph.Dart.ext _ _ (Prod.ext (by simp [dartsAt]) ?_))
  unfold pos at h
  simpa [dartsAt,pos] using (List.getElem_idxOf h)

theorem pos_inj {x y : N.G.Dart} (h : x.fst = y.fst) : pos x = pos y ↔ x = y := by
  refine ⟨fun he => ?_, by rintro rfl; rfl⟩
  have hx := at_pos x
  rw [h, he, at_pos] at hx
  exact (Option.some.inj hx).symm

theorem pos_rot (d : N.G.Dart) : inc (deg d) (pos d) = pos (N.rotPerm d) := by
  have h := pos_lt d
  unfold deg pos at h
  have he := List.formPerm_apply_getElem _ (N.nodup d.fst) _ h
  rw [List.getElem_idxOf h] at he
  change _ = (N.rotList d.fst).idxOf ((N.rotList d.fst).formPerm d.snd)
  rw [he, (N.nodup _).idxOf_getElem] <;> rfl

theorem pos_rev (d : N.G.Dart) : dec (deg d) (pos d) = pos (N.rotPerm.symm d) := by
  have he := pos_rot (N.rotPerm.symm d)
  rw [Equiv.apply_symm_apply] at he
  have h : pos (N.rotPerm.symm d) < deg d := pos_lt _
  change (pos (N.rotPerm.symm d) + 1) % deg d = pos d at he
  unfold dec
  by_cases hl : pos (N.rotPerm.symm d) + 1 < deg d
  · rw [Nat.mod_eq_of_lt hl] at he
    split <;> omega
  · have eq : pos (N.rotPerm.symm d) + 1 = deg d := by omega
    rw [eq, Nat.mod_self] at he
    split <;> omega

def oddB (k : ℕ) := decide (k % 2 = 1)

theorem flip (k : ℕ) : oddB (k+1) = !(oddB k) := by
  rw [Bool.eq_iff_iff]
  simp [oddB] <;> omega

def marked (b : Bool) (k : ℕ) : N.G.Dart := if b then R.a k else (R.a k).symm

theorem mark_iff (d : N.G.Dart) (b s : Bool) :
    R.mark d = some (b,s) ↔ ∃ k, k < R.L ∧ d = marked R b k ∧ oddB k = s := by
  classical
  have uniq : ∀ i j, i < R.L → j < R.L → R.a i = R.a j → i = j := by
    intro i j hi hj he
    exact R.inj i j hi.le hj.le (by rw [← R.snd i hi, ← R.snd j hj, he])
  constructor
  · unfold RPath.mark
    split
    · rename_i h
      intro he
      cases he
      exact ⟨_, h.choose_spec.1, h.choose_spec.2, rfl⟩
    · split
      · rename_i h
        intro he
        cases he
        exact ⟨_, h.choose_spec.1, h.choose_spec.2, rfl⟩
      · simp
  · rintro ⟨k,hk,rfl,rfl⟩
    unfold RPath.mark
    cases b
    · have h₁ : ¬∃ j, j < R.L ∧ marked R false k = R.a j := by
        rintro ⟨j,hj,he⟩
        exact R.a_ne_symm hk hj he.symm
      have h₂ : ∃ j, j < R.L ∧ marked R false k = (R.a j).symm := ⟨k,hk,rfl⟩
      rw [dif_neg h₁, dif_pos h₂, ← uniq _ _ hk h₂.choose_spec.1
        (SimpleGraph.Dart.symm_involutive.injective h₂.choose_spec.2)]
      rfl
    · have h : ∃ j, j < R.L ∧ marked R true k = R.a j := ⟨k,hk,rfl⟩
      rw [dif_pos h, ← uniq _ _ hk h.choose_spec.1 h.choose_spec.2]
      rfl

def M (l : List (Option PMark)) (i : ℕ) (b s : Bool) : Prop := l[i]? = some (some (b,s))

theorem mark_pos (d : N.G.Dart) :
    ((N.dartsAt d.fst).map R.mark)[pos d]? = some (R.mark d) := by
  rw [List.getElem?_map, at_pos] <;> rfl

theorem index_iff (v : V) (i : ℕ) (b s : Bool) :
    M ((N.dartsAt v).map R.mark) i b s ↔
      ∃ k, k < R.L ∧ (marked R b k).fst = v ∧ pos (marked R b k) = i ∧ oddB k = s := by
  unfold M
  constructor
  · rw [List.getElem?_map]
    cases he : (N.dartsAt v)[i]? with
    | none => simp
    | some d =>
      intro h
      obtain ⟨k,hk,rfl,hs⟩ := (mark_iff R d b s).mp (Option.some.inj h)
      have hm := List.mem_of_getElem? he
      have hv := N.mem_dartsAt.mp hm
      refine ⟨k,hk,hv,?_,hs⟩
      have ht := at_pos (marked R b k)
      rw [hv] at ht
      obtain ⟨hi,hi'⟩ := List.getElem?_eq_some_iff.mp he
      obtain ⟨hj,hj'⟩ := List.getElem?_eq_some_iff.mp ht
      exact (N.dartsAt_nodup v).getElem_inj_iff.mp (hj'.trans hi'.symm)
  · rintro ⟨k,hk,rfl,rfl,rfl⟩
    rw [mark_pos, (mark_iff R _ _ _).mpr ⟨k,hk,rfl,rfl⟩]

inductive Tag where
  | ctr
  | here (k : Kind) (i : ℕ)
  | there (k : Kind) (i : ℕ)

open Tag

def host : X N → V
  | center v => v
  | node _ d => d.fst

def tag (v : V) : X N → Tag
  | center _ => ctr
  | node k d => if d.fst = v then here k (pos d) else there k (pos d.symm)

def Near (v : V) : X N → Prop
  | center w => w = v
  | node _ d => d.fst = v ∨ d.snd = v

theorem tag_here {v : V} (k : Kind) {d : N.G.Dart} (h : d.fst = v) :
    tag (N := N) v (node k d) = here k (pos d) := by simp [tag,h]

theorem tag_there {v : V} (k : Kind) {d : N.G.Dart} (h : d.snd = v) :
    tag (N := N) v (node k d) = there k (pos d.symm) := by
  subst v
  simp [tag,d.adj.ne]

theorem tag_inj {v : V} {z w : X N} (hz : Near v z) (hw : Near v w)
    (he : tag v z = tag v w) : z = w := by
  cases z with
  | center u =>
    cases w with
    | center t => exact congrArg center ((show u = v from hz).trans (Eq.symm hw))
    | node k d => by_cases h : d.fst = v <;> simp [tag,h] at he
  | node k d =>
    cases w with
    | center t => by_cases h : d.fst = v <;> simp [tag,h] at he
    | node l f =>
      rcases (show d.fst = v ∨ d.snd = v from hz) with h | h <;>
        rcases (show f.fst = v ∨ f.snd = v from hw) with g | g
      · rw [tag_here k h, tag_here l g, Tag.here.injEq, pos_inj (h.trans g.symm)] at he
        rw [he.1,he.2]
      · rw [tag_here k h, tag_there l g] at he
        contradiction
      · rw [tag_there k h, tag_here l g] at he
        contradiction
      · have hf : d.symm.fst = f.symm.fst := h.trans g.symm
        rw [tag_there k h, tag_there l g, Tag.there.injEq, pos_inj hf] at he
        rw [he.1, SimpleGraph.Dart.symm_involutive.injective he.2]

def star (z : X N) := z :: N.xList z

theorem near_star {z w : X N} (h : w ∈ star z) : Near (host z) w := by
  cases z with
  | center v =>
    simp only [star, xList, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨d,hd,rfl⟩
    · exact rfl
    · exact Or.inl (N.mem_dartsAt.mp hd)
  | node k d =>
    revert w
    have hr : (N.rotPerm.symm d).fst = d.fst := rfl
    cases k <;> simp [star,xList,Near,host,hr]

def tags (l : LocIn n) : List Tag :=
  let i := l.pos
  let j := inc l.marks.length i
  let t := dec l.marks.length i
  match l.role with
  | none => []
  | some none => ctr :: (List.range l.marks.length).map (here corner)
  | some (some corner) => [here corner i, ctr, here m1 i, here r1 i, here r2 j, here m2 j]
  | some (some m1) => [here m1 i, here corner i, here m2 i]
  | some (some m2) => [here m2 i, here m1 i, here corner t]
  | some (some r1) => [here r1 i, here corner i, there r2 i]
  | some (some r2) => [here r2 i, there r1 i, here corner t]

def Seen (a : Fin n) (l : LocIn n) (t : Tag) (u : Fin n) : Prop :=
  ∃ i : ℕ, (tags l)[i]? = some t ∧ (a :: l.nbrs)[i]? = some u

variable (cap : N.G.Dart → ℤ)

theorem input_node (d : N.G.Dart) (k : Kind) :
    R.locIn e cap (idx N e k d) =
      ⟨(N.xList (node k d)).map (xPad N e).ι, some (some k),
       (N.dartsAt d.fst).map R.mark, pos d,
       if k = corner then (cap d).toNat else 0, idx N e corner (R.a 0)⟩ := by
  rw [← rot_node]
  simp only [RPath.locIn, idx, Equiv.symm_apply_apply, if_pos d.adj, dif_pos d.adj]
  <;> rfl

theorem tags_eq (z : X N) :
    tags (R.locIn e cap ((xPad N e).ι z)) = (star z).map (tag (host z)) := by
  cases z with
  | center v =>
    change tags (R.locIn e cap (e (v,v,corner))) = _
    have hn := N.G.loopless.irrefl v
    simp [tags, RPath.locIn, hn, star, xList, host, tag, Function.comp_def, length_dartsAt]
    apply List.ext_getElem
    · simp [length_dartsAt]
    intro i hi hj
    have hl : i < (N.dartsAt v).length := by simpa using hj
    have he := N.mem_dartsAt.mp (List.getElem_mem hl)
    have hp : pos (N.dartsAt v)[i] = i := by
      have h := at_pos (N.dartsAt v)[i]
      rw [he] at h
      obtain ⟨_, hh⟩ := List.getElem?_eq_some_iff.mp h
      exact (N.dartsAt_nodup v).getElem_inj_iff.mp hh
    simp [he,hp]
  | node k d =>
    change tags (R.locIn e cap (idx N e k d)) = _
    rw [input_node]
    have hn : d.snd ≠ d.fst := d.adj.ne'
    have h₁ : inc (N.rotList d.fst).length (pos d) = _ := pos_rot d
    have h₂ : dec (N.rotList d.fst).length (pos d) = _ := pos_rev d
    have hr : (N.rotPerm.symm d).fst = d.fst := rfl
    cases k <;> simp [tags,star,host,xList,tag,hn,hr,length_dartsAt,h₁,h₂]

theorem star_ids (z : X N) :
    ∃ tail, (xPad N e).ι z :: (dualNet N e).rotList ((xPad N e).ι z) =
      (star z).map (xPad N e).ι ++ tail := by
  change ∃ tail, (xPad N e).ι z :: padList (xPad N e) N.xNet ((xPad N e).ι z) =
    (star z).map (xPad N e).ι ++ tail
  rw [padList_ι]
  exact ⟨(xPad N e).order ((xPad N e).extras z),rfl⟩

theorem seen_iff (z : X N) (t : Tag) (u : Fin n) :
    Seen ((xPad N e).ι z) (R.locIn e cap ((xPad N e).ι z)) t u ↔
      ∃ w ∈ star z, tag (host z) w = t ∧ (xPad N e).ι w = u := by
  obtain ⟨tail, ht⟩ := star_ids e z
  unfold Seen
  rw [tags_eq]
  change (∃ i : ℕ, ((star z).map (tag (host z)))[i]? = some t ∧ (((xPad N e).ι z :: (dualNet N e).rotList ((xPad N e).ι z))[i]? = some u)) ↔ _
  rw [ht]
  constructor
  · rintro ⟨i,hi,hu⟩
    obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp hi
    have hl : i < (star z).length := by simpa using hi
    refine ⟨(star z)[i], List.getElem_mem hl, by simpa using he, ?_⟩
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_append_left (by simpa using hl),
      List.getElem_map] at hu
    exact Option.some.inj hu
  · rintro ⟨w,hw,rfl,rfl⟩
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hw
    refine ⟨i, by simp [hi], ?_⟩
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_append_left (by simpa using hi),
      List.getElem_map]

theorem seen_at (z w : X N) (hw : Near (host z) w) (u : Fin n) :
    Seen ((xPad N e).ι z) (R.locIn e cap ((xPad N e).ι z)) (tag (host z) w) u ↔
      w ∈ star z ∧ (xPad N e).ι w = u := by
  rw [seen_iff]
  constructor
  · rintro ⟨q,hq,ht,hu⟩
    cases tag_inj (near_star hq) hw ht
    exact ⟨hq,hu⟩
  · exact fun h => ⟨_,h.1,rfl,h.2⟩

section Pairs

variable {α : Type}

def Hits (T : α → α → Prop) (l : List α) : Prop := ¬ l.IsChain (fun a b => ¬ T a b)

def Crown (T : α → α → Prop) (s : Bool) (a b c d : α) : Prop :=
  a ≠ d ∧ if s then T d c ∨ T c b ∨ T b a else T a b ∨ T b c ∨ T c d

def Bridge (T : α → α → Prop) (a c b r : α) : Prop :=
  (a ≠ b ∧ (T a c ∨ T c b)) ∨ T b r

def bank (s : Bool) (a b : α) := if s then b else a
def ring (s : Bool) := if s then r2 else r1

end Pairs

def first (d : N.G.Dart) (s : Bool) : X N :=
  node corner (bank s d (N.rotPerm.symm d))

def crown (T : X N → X N → Prop) (d : N.G.Dart) (s : Bool) : Prop :=
  Crown T s (node corner d) (node m1 d) (node m2 d) (node corner (N.rotPerm.symm d))

def bridge (T : X N → X N → Prop) (d f : N.G.Dart) (s : Bool) : Prop :=
  Bridge T (first d (!s)) (center d.fst) (first f s) (node (ring s) f)

def cross (T : X N → X N → Prop) (d : N.G.Dart) (s : Bool) : Prop :=
  T (node (ring (!s)) d.symm) (node (ring s) d)

def enter (T : X N → X N → Prop) (d : N.G.Dart) (s : Bool) : Prop :=
  T (node (ring s) d) (first d s)

theorem hit_seg (T : X N → X N → Prop) (d : N.G.Dart) (s : Bool) :
    Hits T (N.seg d s) ↔ crown T d s := by
  by_cases h : N.rotPerm.symm d = d
  · cases s <;> simp [Hits,seg,crown,Crown,h]
  · cases s <;> simp [Hits,seg,crown,Crown,h,Ne.symm h,List.isChain_cons_cons] <;> tauto

theorem hit_con (T : X N → X N → Prop) (d f : N.G.Dart) (s : Bool) (l : List (X N))
    (hl : l.head? = some (first f (!s))) :
    Hits T (N.seg d s ++ N.con d f s ++ l) ↔
      crown T d s ∨ bridge T d f.symm s ∨ cross T f (!s) ∨ enter T f (!s) ∨ Hits T l := by
  have hend : (N.seg d s).getLast? = some (first d (!s)) := by
    have := (seg_link d s).2.2
    cases s <;> exact this
  rw [← hit_seg]
  unfold Hits
  rw [List.isChain_append, List.isChain_append, List.getLast?_append, hend, hl]
  cases s
  · by_cases h : f.symm = N.rotPerm.symm d
    · simp [con, Option.mem_def, h, bridge, Bridge, cross, enter, first, bank, ring, List.isChain_cons_cons] <;> tauto
    · simp [con, Option.mem_def, h, Ne.symm h, bridge, Bridge, cross, enter, first, bank, ring,
        List.isChain_cons_cons] <;> tauto
  · by_cases h : N.rotPerm.symm f.symm = d
    · simp [con, Option.mem_def, h, bridge, Bridge, cross, enter, first, bank, ring, List.isChain_cons_cons] <;> tauto
    · simp [con, Option.mem_def, h, Ne.symm h, bridge, Bridge, cross, enter, first, bank, ring,
        List.isChain_cons_cons] <;> tauto

def Across (T : X N → X N → Prop) (k : ℕ) : Prop :=
  bridge T (R.a k) (R.a (k+1)).symm (oddB k) ∨
    cross T (R.a (k+1)) (oddB (k+1)) ∨ enter T (R.a (k+1)) (oddB (k+1))

theorem hit_from (T : X N → X N → Prop) (m k : ℕ) (hm : k + m < R.L) :
    Hits T (N.zigFrom R.a m k (oddB k)) ↔
      (∃ i, k ≤ i ∧ i ≤ k+m ∧ crown T (R.a i) (oddB i)) ∨
      (∃ i, k ≤ i ∧ i < k+m ∧ Across R T i) := by
  induction m generalizing k with
  | zero =>
    rw [zigFrom, hit_seg]
    constructor
    · exact fun h => .inl ⟨k,le_rfl,le_rfl,h⟩
    · rintro (⟨i,hi,hj,h⟩ | ⟨i,hi,hj,h⟩)
      · obtain rfl : i = k := by omega
        exact h
      · omega
  | succ m ih =>
    obtain ⟨y,hy⟩ := zigFrom_link (N := N) R.a m (k+1) (!(oddB k)) fun j _ hj => by
      rw [R.snd _ (by omega), R.fst _ (by omega)]
    have hl : (N.zigFrom R.a m (k+1) (!(oddB k))).head? =
        some (first (R.a (k+1)) (!(oddB k))) := by
      have hf : ∀ s, N.zfirst (R.a (k+1)) s = first (R.a (k+1)) s := by intro s; cases s <;> rfl
      rw [hy.2.1,hf]
    rw [zigFrom, hit_con T _ _ _ _ hl, ← flip, ih (k+1) (by omega)]
    constructor
    · rintro (h | h | h | h | ⟨i,hi,hj,h⟩ | ⟨i,hi,hj,h⟩)
      · exact .inl ⟨k,le_rfl,by omega,h⟩
      · exact .inr ⟨k,le_rfl,by omega,.inl h⟩
      · exact .inr ⟨k,le_rfl,by omega,.inr (.inl h)⟩
      · exact .inr ⟨k,le_rfl,by omega,.inr (.inr h)⟩
      · exact .inl ⟨i,by omega,by omega,h⟩
      · exact .inr ⟨i,by omega,by omega,h⟩
    · rintro (⟨i,hi,hj,h⟩ | ⟨i,hi,hj,h⟩) <;> rcases eq_or_lt_of_le hi with rfl | hh
      · exact .inl h
      · exact .inr (.inr (.inr (.inr (.inl ⟨i,hh,by omega,h⟩))))
      · unfold Across at h
        tauto
      · exact .inr (.inr (.inr (.inr (.inr ⟨i,hh,by omega,h⟩))))

theorem hit_zig (hL : 1 ≤ R.L) (T : X N → X N → Prop) :
    Hits T R.zig ↔ (∃ k, k < R.L ∧ crown T (R.a k) (oddB k)) ∨
      (∃ k, k+1 < R.L ∧ Across R T k) := by
  change Hits T (N.zigFrom R.a (R.L-1) 0 (oddB 0)) ↔ _
  rw [hit_from R T _ _ (by omega)]
  simp only [Nat.zero_le, true_and, Nat.zero_add]
  exact or_congr (exists_congr fun _ => and_congr (by omega) Iff.rfl)
    (exists_congr fun _ => and_congr (by omega) Iff.rfl)

def tc (m i : ℕ) (s : Bool) := here corner (bank s i (dec m i))
def tCrown (T : Tag → Tag → Prop) (m i : ℕ) (s : Bool) :=
  Crown T s (here corner i) (here m1 i) (here m2 i) (here corner (dec m i))
def tBridge (T : Tag → Tag → Prop) (m i j : ℕ) (s : Bool) :=
  Bridge T (tc m i (!s)) ctr (tc m j s) (here (ring s) j)
def tOut (T : Tag → Tag → Prop) (j : ℕ) (s : Bool) :=
  T (here (ring s) j) (there (ring (!s)) j)
def tIn (T : Tag → Tag → Prop) (m i : ℕ) (s : Bool) :=
  T (there (ring (!s)) i) (here (ring s) i) ∨ T (here (ring s) i) (tc m i s)

def Pairs (l : List (Option PMark)) (G : ℕ → Prop) (T : Tag → Tag → Prop) : Prop :=
  ∃ i s, M l i true s ∧ (tCrown T l.length i s ∨
    (∃ j, M l j false (!s) ∧ (tBridge T l.length i j s ∨ tOut T j s)) ∨
    (G i ∧ tIn T l.length i s))

def liftT (v : V) (T : Tag → Tag → Prop) (a b : X N) :=
  (host a = v ∨ host b = v) ∧ T (tag v a) (tag v b)

variable (v : V) (T : Tag → Tag → Prop)

theorem crown_eq (d : N.G.Dart) (s : Bool) :
    crown (liftT v T) d s ↔ d.fst = v ∧ tCrown T (deg d) (pos d) s := by
  have hr : (N.rotPerm.symm d).fst = d.fst := rfl
  by_cases h : d.fst = v
  · have he := pos_inj (x := d) (y := N.rotPerm.symm d) rfl
    simp [crown,Crown,tCrown,liftT,host,tag,hr,h,pos_rev,he]
  · cases s <;> simp [crown,Crown,liftT,host,hr,h]

theorem bridge_eq (d f : N.G.Dart) (hf : f.fst = d.fst) (s : Bool) :
    bridge (liftT v T) d f s ↔ d.fst = v ∧ tBridge T (deg d) (pos d) (pos f) s := by
  have hr : (N.rotPerm.symm d).fst = d.fst := rfl
  have hr' : (N.rotPerm.symm f).fst = d.fst := hf
  have hp : dec (deg d) (pos f) = pos (N.rotPerm.symm f) := by
    have he : deg d = deg f := by unfold deg; rw [hf]
    rw [he,pos_rev]
  have h₁ := pos_inj (x := N.rotPerm.symm d) (y := f) hf.symm
  have h₂ := pos_inj (x := d) (y := N.rotPerm.symm f) hf.symm
  by_cases h : d.fst = v
  · cases s <;> simp [bridge,Bridge,first,tBridge,tc,bank,liftT,host,tag,hr,hr',hf,h,hp,pos_rev,h₁,h₂]
  · cases s <;> simp [bridge,Bridge,first,bank,liftT,host,hr,hr',hf,h]

theorem cross_out (d : N.G.Dart) (h : d.snd = v) (s : Bool) :
    cross (liftT v T) d (!s) ↔ tOut T (pos d.symm) s := by
  have hx : d.symm.fst = v := h
  unfold cross liftT tOut
  rw [Bool.not_not,tag_here _ hx,tag_there _ h]
  exact and_iff_right (Or.inl hx)

theorem incoming_eq (d : N.G.Dart) (h : d.fst = v) (s : Bool) :
    (cross (liftT v T) d s ∨ enter (liftT v T) d s) ↔ tIn T (deg d) (pos d) s := by
  subst v
  have hr : (N.rotPerm.symm d).fst = d.fst := rfl
  cases s <;> simp [cross,enter,liftT,first,host,tag,tIn,tc,bank,hr,d.adj.ne',pos_rev]

theorem across_hosts (d : N.G.Dart) (s : Bool)
    (h : cross (liftT v T) d s ∨ enter (liftT v T) d s) :
    d.fst = v ∨ (d.snd = v ∧ cross (liftT v T) d s) := by
  rcases h with h | h
  · exact h.1.elim (fun he => Or.inr ⟨he,h⟩) Or.inl
  · have he : host (first d s) = d.fst := by cases s <;> rfl
    exact Or.inl (h.1.elim id fun e => he.symm.trans e)

theorem pairs_iff (hL : 1 ≤ R.L) (G : ℕ → Prop)
    (hG : ∀ k, k < R.L → (R.a k).fst = v →
      tIn T (deg (R.a k)) (pos (R.a k)) (oddB k) → (G (pos (R.a k)) ↔ k ≠ 0)) :
    Pairs ((N.dartsAt v).map R.mark) G T ↔ Hits (liftT (N := N) v T) R.zig := by
  have link : ∀ k, k+1 < R.L → (R.a (k+1)).symm.fst = (R.a k).fst := by
    intro k hk
    exact (R.snd _ hk).trans (R.fst _ (by omega)).symm
  rw [hit_zig R hL]
  unfold Pairs
  rw [List.length_map,N.length_dartsAt]
  constructor
  · rintro ⟨i,s,hi,h⟩
    obtain ⟨k,hk,hv,hp,hs⟩ := (index_iff R _ _ _ _).mp hi
    change (R.a k).fst = v at hv
    change pos (R.a k) = i at hp
    subst i s
    rw [← hv] at h
    rcases h with hc | ⟨j,hj,hb⟩ | ⟨hg,ht⟩
    · exact .inl ⟨k,hk,(crown_eq v T _ _).mpr ⟨hv,hc⟩⟩
    · obtain ⟨l,hl,he,hp,_⟩ := (index_iff R _ _ _ _).mp hj
      change (R.a l).snd = (R.a k).fst at he
      change pos (R.a l).symm = j at hp
      have eq := R.inj l (k+1) hl.le hk (by rw [← R.snd _ hl, ← R.fst _ hk,he])
      subst l j
      refine .inr ⟨k,hl,?_⟩
      rcases hb with hb | hb
      · exact .inl ((bridge_eq v T _ _ (link k hl) _).mpr ⟨hv,hb⟩)
      · right; left
        rw [flip]
        exact (cross_out v T _ (he.trans hv) _).mpr hb
    · have hne := (hG k hk hv ht).mp hg
      cases k with
      | zero => contradiction
      | succ k => exact .inr ⟨k,hk,.inr ((incoming_eq v T _ hv _).mpr ht)⟩
  · have back : ∀ k, k < R.L → (R.a k).fst = v →
        M ((N.dartsAt v).map R.mark) (pos (R.a k)) true (oddB k) :=
      fun k hk hv => (index_iff R _ _ _ _).mpr ⟨k,hk,hv,rfl,rfl⟩
    have fwd : ∀ k, k+1 < R.L → (R.a k).fst = v →
        M ((N.dartsAt v).map R.mark) (pos (R.a (k+1)).symm) false (!(oddB k)) :=
      fun k hk hv => (index_iff R _ _ _ _).mpr ⟨k+1,hk,(link k hk).trans hv,rfl,flip _⟩
    rintro (⟨k,hk,hc⟩ | ⟨k,hk,h⟩)
    · obtain ⟨hv,ht⟩ := (crown_eq v T _ _).mp hc
      exact ⟨_,_,back k hk hv,.inl (by rw [← hv]; exact ht)⟩
    · rcases h with hb | h
      · obtain ⟨hv,ht⟩ := (bridge_eq v T _ _ (link k hk) _).mp hb
        exact ⟨_,_,back k (by omega) hv,.inr (.inl ⟨_,fwd k hk hv,.inl (by rw [← hv]; exact ht)⟩)⟩
      · rcases across_hosts v T _ _ h with hv | ⟨hs,hc⟩
        · have ht := (incoming_eq v T _ hv _).mp h
          refine ⟨_,_,back _ hk hv,.inr (.inr ⟨(hG _ hk hv ht).mpr (by omega),?_⟩)⟩
          rw [← hv]
          exact ht
        · have hv := (link k hk).symm.trans hs
          rw [flip] at hc
          exact ⟨_,_,back k (by omega) hv,.inr (.inl ⟨_,fwd k hk hv,
            .inr ((cross_out v T _ hs _).mp hc)⟩)⟩

def Check (a : Fin n) (l : LocIn n) (b c : Fin n) (x y : Tag) :=
  Seen a l x b ∧ Seen a l y c

def Link (a : Fin n) (l : LocIn n) (b c : Fin n) :=
  Pairs l.marks (fun i => ¬ Seen a l (here corner i) l.root) (Check a l b c)

def Edge {D : Net (Fin n)} (Q : SPath D) (b c : Fin n) :=
  ∃ j, j < Q.m ∧ Q.s j = b ∧ Q.s (j+1) = c

theorem zig_edge (hL : 1 ≤ R.L) (b c : Fin n) :
    Edge (R.zigPath hL e) b c ↔
      Hits (fun x y => (xPad N e).ι x = b ∧ (xPad N e).ι y = c) R.zig := by
  let l := R.zig.map (xPad N e).ι
  have hl : l.length = R.zig.length := by simp only [l,List.length_map]
  have hne : l ≠ [] := by
    intro he
    have hh := (R.zig_spec hL).2.2.2.1
    rw [List.map_eq_nil_iff.mp he] at hh
    contradiction
  change (∃ j, j < l.length - 1 ∧ l.getD j (l.head hne) = b ∧ l.getD (j+1) (l.head hne) = c) ↔ _
  constructor
  · rintro ⟨j,hj,hb,hc⟩ h
    rw [getD_of_lt _ _ (by omega)] at hb
    rw [getD_of_lt _ _ (by omega)] at hc
    exact h.getElem j (by omega) ⟨by simpa [l] using hb, by simpa [l] using hc⟩
  · intro h
    obtain ⟨j,hj,he⟩ := List.exists_not_getElem_of_not_isChain h
    have he' := not_not.mp he
    refine ⟨j,by omega,?_,?_⟩ <;> rw [getD_of_lt _ _ (by omega)] <;>
      simp only [l, List.getElem_map] <;> first | exact he'.1 | exact he'.2

theorem seen_self (z : X N) (t : Tag) :
    Seen ((xPad N e).ι z) (R.locIn e cap ((xPad N e).ι z)) t ((xPad N e).ι z) ↔
      tag (host z) z = t := by
  rw [seen_iff]
  constructor
  · rintro ⟨w,_,ht,he⟩
    cases (Function.LeftInverse.injective (xPad N e).back_ι) he
    exact ht
  · exact fun h => ⟨z,List.mem_cons_self,h,rfl⟩

theorem hit_check (hL : 1 ≤ R.L) (z : X N) (b c : Fin n)
    (ha : b = (xPad N e).ι z ∨ c = (xPad N e).ι z) :
    Hits (liftT (host z) (Check ((xPad N e).ι z) (R.locIn e cap ((xPad N e).ι z)) b c)) R.zig ↔
      Edge (R.zigPath hL e) b c := by
  rw [zig_edge R e hL]
  unfold Hits
  apply not_congr
  rw [List.isChain_iff_getElem, List.isChain_iff_getElem]
  refine forall_congr' fun i => forall_congr' fun hi => not_congr ?_
  have step : ∀ x y : X N, N.xNet.G.Adj x y →
      (liftT (host z) (Check ((xPad N e).ι z) (R.locIn e cap ((xPad N e).ι z)) b c) x y ↔
        (xPad N e).ι x = b ∧ (xPad N e).ι y = c) := by
    intro x y hxy
    have inj := Function.LeftInverse.injective (xPad N e).back_ι
    constructor
    · rintro ⟨hx | hy,hs⟩
      · have nx : Near (host z) x := hx ▸ near_star (z := x) (w := x) List.mem_cons_self
        have ny : Near (host z) y := hx ▸ near_star (z := x) (w := y) (List.mem_cons_of_mem _ hxy)
        exact ⟨((seen_at R e cap z x nx b).mp hs.1).2, ((seen_at R e cap z y ny c).mp hs.2).2⟩
      · have nx : Near (host z) x := hy ▸ near_star (z := y) (w := x) (List.mem_cons_of_mem _ hxy.symm)
        have ny : Near (host z) y := hy ▸ near_star (z := y) (w := y) List.mem_cons_self
        exact ⟨((seen_at R e cap z x nx b).mp hs.1).2, ((seen_at R e cap z y ny c).mp hs.2).2⟩
    · rintro ⟨hb,hc⟩
      have hh : x = z ∨ y = z := ha.imp (fun h => inj (hb.trans h)) (fun h => inj (hc.trans h))
      have hx : x ∈ star z := by
        rcases hh with rfl | rfl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ hxy.symm
      have hy : y ∈ star z := by
        rcases hh with rfl | rfl
        · exact List.mem_cons_of_mem _ hxy
        · exact List.mem_cons_self
      exact ⟨hh.imp (congrArg host) (congrArg host),
        (seen_iff R e cap z _ _).mpr ⟨x,hx,rfl,hb⟩,(seen_iff R e cap z _ _).mpr ⟨y,hy,rfl,hc⟩⟩
  exact step _ _ ((R.zig_spec hL).2.1.getElem i hi)

theorem root_test (hL : 1 ≤ R.L) (z : X N) (b c : Fin n)
    (ha : b = (xPad N e).ι z ∨ c = (xPad N e).ι z) (k : ℕ) (hk : k < R.L)
    (hv : (R.a k).fst = host z)
    (ht : tIn (Check ((xPad N e).ι z) (R.locIn e cap ((xPad N e).ι z)) b c)
      (deg (R.a k)) (pos (R.a k)) (oddB k)) :
    (¬ Seen ((xPad N e).ι z) (R.locIn e cap ((xPad N e).ι z))
      (here corner (pos (R.a k))) (idx N e corner (R.a 0))) ↔ k ≠ 0 := by
  rw [← tag_here corner hv, seen_at R e cap z (node corner (R.a k)) (Or.inl hv)]
  apply not_congr
  constructor
  · rintro ⟨_,he⟩
    have he' : (node corner (R.a k) : X N) = node corner (R.a 0) :=
      Function.LeftInverse.injective (xPad N e).back_ι he
    have hd := (XNode.node.inj he').2
    exact R.inj _ _ hk.le (Nat.zero_le _) (by rw [← R.snd _ hk, ← R.snd _ hL,hd])
  · rintro rfl
    refine ⟨?_,rfl⟩
    have h := (incoming_eq (host z) _ (R.a 0) hv (oddB 0)).mpr ht
    have inj : ∀ {w : X N}, Near (host z) w → tag (host z) z = tag (host z) w → z = w :=
      fun hw he => tag_inj (near_star (z := z) (w := z) List.mem_cons_self) hw he
    have h₁ : Near (host z) (node r2 (R.a 0).symm : X N) := Or.inr hv
    have h₂ : Near (host z) (node r1 (R.a 0) : X N) := Or.inl hv
    have h₃ : Near (host z) (node corner (R.a 0) : X N) := Or.inl hv
    have hz : z = node r2 (R.a 0).symm ∨ z = node r1 (R.a 0) ∨ z = node corner (R.a 0) := by
      rcases h with h | h <;> rcases ha with rfl | rfl
      · exact .inl (inj h₁ ((seen_self R e cap z _).mp h.2.1))
      · exact .inr (.inl (inj h₂ ((seen_self R e cap z _).mp h.2.2)))
      · exact .inr (.inl (inj h₂ ((seen_self R e cap z _).mp h.2.1)))
      · exact .inr (.inr (inj h₃ ((seen_self R e cap z _).mp h.2.2)))
    rcases hz with hz | hz | hz
    · rw [hz] at hv
      exact absurd hv (R.a 0).adj.ne
    · rw [hz]; simp [star,xList]
    · rw [hz]; exact List.mem_cons_self

theorem marks_host (z : X N) :
    (R.locIn e cap ((xPad N e).ι z)).marks = (N.dartsAt (host z)).map R.mark := by
  cases z with
  | center v => change (N.dartsAt (e.symm (e (v,v,corner))).1).map R.mark = _; rw [Equiv.symm_apply_apply] <;> rfl
  | node k d => change (R.locIn e cap (idx N e k d)).marks = _; rw [input_node] <;> rfl

theorem link_real (hL : 1 ≤ R.L) (z : X N) (b c : Fin n)
    (ha : b = (xPad N e).ι z ∨ c = (xPad N e).ι z) :
    Link ((xPad N e).ι z) (R.locIn e cap ((xPad N e).ι z)) b c ↔ Edge (R.zigPath hL e) b c := by
  unfold Link
  rw [marks_host, ← hit_check R e cap hL z b c ha]
  exact pairs_iff R (host z) _ hL _ (root_test R e cap hL z b c ha)

theorem link_iff (hL : 1 ≤ R.L) (a b c : Fin n) (ha : b = a ∨ c = a) :
    Link a (R.locIn e cap a) b c ↔ Edge (R.zigPath hL e) b c := by
  by_cases hr : ∃ z, a = (xPad N e).ι z
  · obtain ⟨z,rfl⟩ := hr
    exact link_real R e cap hL z b c ha
  have hn : (R.locIn e cap a).role = none := by
    obtain ⟨⟨v,w,k⟩,rfl⟩ := e.surjective a
    have h : ¬ N.G.Adj v w := fun h => hr ⟨node k ⟨(v,w),h⟩,rfl⟩
    have g : ¬(w = v ∧ k = corner) := by
      rintro ⟨rfl,rfl⟩
      exact hr ⟨center _,rfl⟩
    simp [RPath.locIn,h,g]
  rw [zig_edge R e hL]
  constructor
  · rintro ⟨i,s,_,h⟩
    simp [tCrown,Crown,tBridge,Bridge,tOut,tIn,Check,Seen,tags,hn] at h
  · intro h
    obtain ⟨j,hj,hp⟩ := List.exists_not_getElem_of_not_isChain h
    obtain ⟨hb,hc⟩ := not_not.mp hp
    exact False.elim (hr (ha.elim (fun h => ⟨_,(hb.trans h).symm⟩) (fun h => ⟨_,(hc.trans h).symm⟩)))

open Classical in
def pick (P : Fin n → Prop) : Option (Fin n) :=
  if h : ∃ u, P u then some h.choose else none

section Path

variable {D : Net (Fin n)} (Q : SPath D) (a : Fin n)

open Classical in
def predQ := if h : ∃ j, j < Q.m ∧ Q.s (j+1) = a then some (Q.s h.choose) else none

open Classical in
def succQ := if h : ∃ j, j < Q.m ∧ Q.s j = a then some (Q.s (h.choose+1)) else none

theorem pick_pred : pick (fun u => Edge Q u a) = predQ Q a := by
  classical
  unfold pick predQ
  split
  · rename_i h
    obtain ⟨j,hj,hb,hc⟩ := h.choose_spec
    have H : ∃ i, i < Q.m ∧ Q.s (i+1) = a := ⟨_,hj,hc⟩
    rw [dif_pos H, ← hb]
    have := Q.inj _ _ hj H.choose_spec.1 (hc.trans H.choose_spec.2.symm)
    rw [show j = H.choose by omega]
  · rename_i h
    rw [dif_neg (show ¬ ∃ i, i < Q.m ∧ Q.s (i+1) = a from by
      rintro ⟨j,hj,hc⟩
      exact h ⟨_,j,hj,rfl,hc⟩)]

theorem pick_succ : pick (Edge Q a) = succQ Q a := by
  classical
  unfold pick succQ
  split
  · rename_i h
    obtain ⟨j,hj,hb,hc⟩ := h.choose_spec
    have H : ∃ i, i < Q.m ∧ Q.s i = a := ⟨_,hj,hb⟩
    rw [dif_pos H, ← hc, Q.inj _ _ hj.le H.choose_spec.1.le (hb.trans H.choose_spec.2.symm)]
  · rename_i h
    rw [dif_neg (show ¬ ∃ i, i < Q.m ∧ Q.s i = a from by
      rintro ⟨j,hj,hb⟩
      exact h ⟨_,j,hj,hb,rfl⟩)]

def Last (r : Fin n) (E : Fin n → Fin n → Prop) (a : Fin n) :=
  (r = a ∨ ∃ u, E u a) ∧ ¬ ∃ u, E a u

theorem last_iff : Last (Q.s 0) (Edge Q) a ↔ Q.s Q.m = a := by
  constructor
  · rintro ⟨h,hn⟩
    have hm : ∀ i, i ≤ Q.m → Q.s i = a → i = Q.m := by
      intro i hi he
      exact hi.eq_or_lt.resolve_right fun hl => hn ⟨_,i,hl,he,rfl⟩
    rcases h with h | ⟨u,j,hj,_,he⟩
    · exact (congrArg Q.s (hm 0 (Nat.zero_le _) h)).symm.trans h
    · exact (congrArg Q.s (hm _ hj he)).symm.trans he
  · rintro rfl
    constructor
    · by_cases h : Q.m = 0
      · exact .inl (congrArg Q.s h.symm)
      · exact .inr ⟨_, Q.m-1, by omega, rfl, congrArg Q.s (by omega)⟩
    · rintro ⟨u,j,hj,he,_⟩
      exact hj.ne (Q.inj _ _ hj.le le_rfl he)

theorem cut_iff {t : Fin n} {x : D.G.Dart × Bool} (hx : D.IsCut t x) (y : Fin n × Bool) :
    (t = a ∧ (D.rotList a).head? = some y.1 ∧ y.2 = true) ↔ x.1.fst = a ∧ D.locN x = y := by
  rcases hx with ⟨hf,hh,hb⟩
  rw [hf]
  apply and_congr_right
  rintro rfl
  cases y
  simp [hh,Net.locN,hb,eq_comm]

end Path

theorem zero_eq (hL : 1 ≤ R.L) : (R.zigPath hL e).s 0 = idx N e corner (R.a 0) := by
  unfold RPath.zigPath
  apply SPath.ofList_zero
  rw [List.head?_map,(R.zig_spec hL).2.2.2.1] <;> rfl

open Classical in
def flagAt (l : LocIn n) (p : Prop) (u : Fin n × Bool) :=
  decide (p ∧ l.nbrs.head? = some u.1 ∧ u.2 = true)

open Classical in
def flags (a : Fin n) (l : LocIn n) : Option (Fin n × Bool → Bool × Bool) :=
  some fun u => (flagAt l (Last l.root (Link a l) a) u, flagAt l (l.root = a) u)

theorem flags_eq (hL : 1 ≤ R.L) (x y : (dualNet N e).G.Dart × Bool)
    (hx : (dualNet N e).IsCut ((R.zigPath hL e).s (R.zigPath hL e).m) x)
    (hy : (dualNet N e).IsCut ((R.zigPath hL e).s 0) y) (a : Fin n) :
    flags a (R.locIn e cap a) = (dualNet N e).flN (some (x,y)) a := by
  have hr : (R.locIn e cap a).root = (R.zigPath hL e).s 0 := (zero_eq R e hL).symm
  have he : Last (R.locIn e cap a).root (Link a (R.locIn e cap a)) a ↔
      (R.zigPath hL e).s (R.zigPath hL e).m = a := by
    rw [← last_iff,hr]
    unfold Last
    have hp := fun u => link_iff R e cap hL a u a (.inr rfl)
    have hs := fun u => link_iff R e cap hL a a u (.inl rfl)
    simp only [hp,hs]
  unfold flags Net.flN
  simp only [Option.map_some]
  congr 1
  funext u
  apply Prod.ext <;> rw [Bool.eq_iff_iff] <;> simp only [flagAt, decide_eq_true_eq]
  · rw [he]; exact cut_iff a hx u
  · rw [hr]; exact cut_iff a hy u

open Classical in
def special (a : Fin n) (l : LocIn n) (u : Fin n) := decide (Link a l a u ∨ Link a l u a)

theorem special_eq (hL : 1 ≤ R.L) (a : Fin n) :
    special a (R.locIn e cap a) = (R.zigPath hL e).sp a := by
  classical
  funext u
  rw [Bool.eq_iff_iff, special, decide_eq_true_eq, SPath.sp_iff,
    link_iff R e cap hL a a u (.inl rfl),link_iff R e cap hL a u a (.inr rfl)]
  unfold Edge
  constructor
  · rintro (⟨j,hj,hb,hc⟩ | ⟨j,hj,hb,hc⟩)
    · exact ⟨j,hj,.inl ⟨hb.symm,hc.symm⟩⟩
    · exact ⟨j,hj,.inr ⟨hb.symm,hc.symm⟩⟩
  · rintro ⟨j,hj,⟨hb,hc⟩ | ⟨hb,hc⟩⟩
    · exact .inl ⟨j,hj,hb.symm,hc.symm⟩
    · exact .inr ⟨j,hj,hb.symm,hc.symm⟩

def kindOf : Tag → Option Kind
  | ctr => none
  | here k _ | there k _ => some k

open Classical in
def other (a : Fin n) (l : LocIn n) (u : Fin n) :=
  if h : ∃ t, Seen a l t u then kindOf h.choose else none

theorem other_eq (z w : X N) (hw : w ∈ star z) :
    other ((xPad N e).ι z) (R.locIn e cap ((xPad N e).ι z)) ((xPad N e).ι w) =
      kindOf (tag (host z) w) := by
  classical
  have h : ∃ t, Seen ((xPad N e).ι z) (R.locIn e cap ((xPad N e).ι z)) t ((xPad N e).ι w) :=
    ⟨_,(seen_iff R e cap z _ _).mpr ⟨w,hw,rfl,rfl⟩⟩
  rw [other,dif_pos h]
  obtain ⟨q,_,ht,he⟩ := (seen_iff R e cap z _ _).mp h.choose_spec
  have eq := Function.LeftInverse.injective (xPad N e).back_ι he
  rw [← ht,eq]

def arc (a : Fin n) (l : LocIn n) (rev : Bool) (u : Fin n) : Option Bool :=
  if u ∈ l.nbrs then
    l.role.join.bind fun k => (other a l u).bind fun j =>
      (if rev then kindW 1 j k else kindW 1 k j).map fun w => decide (w = 1)
  else none

theorem arc_eq (a : Fin n) (rev : Bool) (u : Fin n) :
    arc a (R.locIn e cap a) rev u =
      if u ∈ (dualNet N e).rotList a then
        (if rev then dualW e (fun _ _ => 1) u a else dualW e (fun _ _ => 1) a u).map
          (fun w => decide (w = 1))
      else none := by
  have hn : (R.locIn e cap a).nbrs = (dualNet N e).rotList a := rfl
  unfold arc
  rw [hn]
  split
  · rename_i hu
    obtain ⟨⟨v,w,k⟩,rfl⟩ := e.surjective a
    by_cases h : N.G.Adj v w
    · let d : N.G.Dart := ⟨(v,w),h⟩
      change u ∈ (dualNet N e).rotList (idx N e k d) at hu
      rw [rot_node] at hu
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hu
      have hr : (R.locIn e cap (e (v,w,k))).role = some (some k) := by
        change (R.locIn e cap (idx N e k d)).role = _
        rw [input_node]
      have ho : other (e (v,w,k)) (R.locIn e cap (e (v,w,k))) ((xPad N e).ι z) =
          kindOf (tag d.fst z) := other_eq R e cap (node k d) z (List.mem_cons_of_mem _ hz)
      rw [hr,ho]
      cases z with
      | center t =>
        have hc : (xPad N e).ι (center t) = e (t,t,corner) := rfl
        rw [hc]
        simp [tag,kindOf,dualW]
      | node j f =>
        have ht : kindOf (tag d.fst (node j f : X N)) = some j := by
          by_cases h : f.fst = d.fst <;> simp [tag,h,kindOf]
        have hc : (xPad N e).ι (node j f) = idx N e j f := rfl
        have ha : e (v,w,k) = idx N e k d := rfl
        rw [ht,hc,ha]
        simp only [dualW_idx]
        rfl
    · have hrole : (R.locIn e cap (e (v,w,k))).role.join = none := by
        by_cases g : w = v ∧ k = corner <;> simp [RPath.locIn,h,g]
      rw [hrole]
      by_cases hw : w = v
      · subst w
        simp [dualW]
      · have hk : ¬ (w = v ∧ k = corner) := fun g => hw g.1
        rw [dualNet_rotList] at hu
        unfold vRot at hu
        rw [ite_eq_right (mt (N.mem_rotList _ _).mp h), ite_eq_right hk, List.mem_singleton] at hu
        subst u
        simp [dualW]
  · rfl

def Back (l : List (Option PMark)) (i : ℕ) := ∃ s, M l i true s

theorem back_eq (d : N.G.Dart) :
    Back ((N.dartsAt d.fst).map R.mark) (pos d) ↔ ∃ k, k < R.L ∧ d = R.a k := by
  unfold Back M
  simp only [mark_pos,Option.some.injEq,mark_iff]
  constructor
  · rintro ⟨s,k,hk,hd,_⟩
    exact ⟨k,hk,hd⟩
  · rintro ⟨k,hk,hd⟩
    exact ⟨_,k,hk,hd,rfl⟩

theorem back_rot (d : N.G.Dart) :
    Back ((N.dartsAt d.fst).map R.mark) (inc ((N.dartsAt d.fst).map R.mark).length (pos d)) ↔
      ∃ k, k < R.L ∧ d = N.rotPerm.symm (R.a k) := by
  rw [List.length_map,N.length_dartsAt]
  change Back _ (inc (deg d) _) ↔ _
  rw [pos_rot]
  have h := back_eq R (N.rotPerm d)
  refine h.trans (exists_congr fun k => and_congr Iff.rfl ?_)
  exact N.rotPerm.apply_eq_iff_eq_symm_apply

open Classical in
def signAt (l : List (Option PMark)) (i : ℕ) : ℤ :=
  if ∃ s, M l i false s then 1 else if Back l i then -1 else 0

theorem sign_eq (d : N.G.Dart) :
    signAt ((N.dartsAt d.fst).map R.mark) (pos d) = R.sig d := by
  have hf : (∃ s, M ((N.dartsAt d.fst).map R.mark) (pos d) false s) ↔
      ∃ k, k < R.L ∧ d = (R.a k).symm := by
    unfold M
    simp only [mark_pos,Option.some.injEq,mark_iff]
    constructor
    · rintro ⟨s,k,hk,hd,_⟩
      exact ⟨k,hk,hd⟩
    · rintro ⟨k,hk,hd⟩
      exact ⟨_,k,hk,hd,rfl⟩
  simp only [signAt,hf,back_eq,RPath.sig]

structure Static (n : ℕ) where
  opp : Option (Fin n)
  sym : Option (Fin n)
  src : Option (Fin n)
  isC : Bool
  sign : ℤ
  p : Option (Fin n)
  q : Bool
  capacity : ℕ

def fields (d : DualLoc n) : Static n :=
  ⟨d.oppF,d.symF,d.cFrom,d.isCorner,d.sig,d.pA,d.pB,d.cap⟩

open Classical in
def readFields (l : LocIn n) (p : Fin n) : Static n :=
  match l.role.join with
  | none => ⟨none,none,none,false,0,none,false,l.cap⟩
  | some k =>
    { opp := match k with
        | corner | m1 | m2 => l.nbrs[1]?
        | _ => none
      sym := match k with
        | corner => l.nbrs[3]?
        | r2 | r1 => l.nbrs[0]?
        | _ => none
      src := if k = m1 then l.nbrs[0]? else none
      isC := decide (k = corner)
      sign := signAt l.marks l.pos
      p := if k = corner then (if Back l.marks l.pos then some p else none) else none
      q := decide (k = corner ∧ Back l.marks (inc l.marks.length l.pos))
      capacity := l.cap }

def triple (N : Net V) (e : V × V × Kind ≃ Fin n) (a : Fin n) :=
  snd1 (dualNet N e) (snd1 (dualNet N e) (snd1 (dualNet N e) a))

set_option maxHeartbeats 800000 in
theorem static_node (Q : SPath (dualNet N e)) (x y : (dualNet N e).G.Dart × Bool)
    (d : N.G.Dart) (k : Kind) :
    readFields (R.locIn e cap (idx N e k d)) (triple N e (idx N e k d)) =
      fields (R.dlocR e Q x y cap (idx N e k d)) := by
  classical
  have hrot := back_rot R d
  rw [List.length_map] at hrot
  have hh : triple N e (idx N e corner d) = idx N e corner (N.rotPerm.symm d) := hops e d
  rw [input_node]
  cases k <;> try rw [hh]
  all_goals
    simp [readFields,fields,RPath.dlocR,RPath.dloc,idx,d.adj,Option.mem_def,
      sign_eq,hrot,back_eq]
  case corner =>
    exact ⟨⟨node m1 d,rfl,rfl⟩, ⟨node r2 (N.rotPerm d),rfl,rfl⟩, exists_congr fun _ => and_comm⟩
  case m1 => exact ⟨⟨node m2 d,rfl,rfl⟩, ⟨node corner d,rfl,rfl⟩⟩
  case m2 => exact ⟨node corner (N.rotPerm.symm d),rfl,rfl⟩
  case r1 => exact ⟨node corner d,rfl,rfl⟩
  case r2 => exact ⟨node r1 d.symm,rfl,rfl⟩

theorem static_eq (Q : SPath (dualNet N e)) (x y : (dualNet N e).G.Dart × Bool) (a : Fin n) :
    readFields (R.locIn e cap a) (triple N e a) = fields (R.dlocR e Q x y cap a) := by
  obtain ⟨⟨v,w,k⟩,rfl⟩ := e.surjective a
  by_cases h : N.G.Adj v w
  · exact static_node R e cap Q x y ⟨(v,w),h⟩ k
  · have hr : (R.locIn e cap (e (v,w,k))).role.join = none := by
      by_cases g : w = v ∧ k = corner <;> simp [RPath.locIn,h,g]
    unfold readFields
    rw [hr]
    cases k <;> simp [fields,RPath.dlocR,RPath.dloc,RPath.locIn,h,Option.mem_def]

def assemble (l : LocIn n) (a : Fin n) (s : Static n) : DualLoc n :=
  { nbrs := l.nbrs
    arcOut := arc a l false
    arcIn := arc a l true
    r := l.root
    sp := special a l
    fl := flags a l
    prev := pick (fun u => Link a l u a)
    next := pick (Link a l a)
    oppF := s.opp
    symF := s.sym
    cFrom := s.src
    isCorner := s.isC
    sig := s.sign
    pA := s.p
    pB := s.q
    cap := s.capacity }

def decode (a : Fin n) (l : LocIn n) (p : Fin n) := assemble l a (readFields l p)

theorem decode_eq (hL : 1 ≤ R.L) (x y : (dualNet N e).G.Dart × Bool)
    (hx : (dualNet N e).IsCut ((R.zigPath hL e).s (R.zigPath hL e).m) x)
    (hy : (dualNet N e).IsCut ((R.zigPath hL e).s 0) y) (a : Fin n) :
    decode a (R.locIn e cap a) (triple N e a) = R.dlocR e (R.zigPath hL e) x y cap a := by
  let Q := R.zigPath hL e
  have hp : (fun u => Link a (R.locIn e cap a) u a) = (fun u => Edge Q u a) :=
    funext fun u => propext (link_iff R e cap hL a u a (.inr rfl))
  have hs : Link a (R.locIn e cap a) a = Edge Q a :=
    funext fun u => propext (link_iff R e cap hL a a u (.inl rfl))
  have hr : (R.locIn e cap a).root = Q.r := (zero_eq R e hL).symm
  rw [decode,static_eq R e cap Q x y,assemble,hp,hs,pick_pred,pick_succ,hr,
    special_eq R e cap hL,flags_eq R e cap hL x y hx hy, funext (arc_eq R e cap a false),
    funext (arc_eq R e cap a true)]
  rfl

end

end LocalFun

/-- b1: `dloc` is one fixed function of the identifier, the local input and the pointer `pA`. -/
theorem dloc_of_locIn (n : ℕ) : ∃ f : Fin n → LocIn n → Fin n → DualLoc n,
    ∀ {V : Type} [Fintype V] [DecidableEq V] (N : Net V) (e : V × V × Kind ≃ Fin n) (R : N.RPath)
      (hL1 : 1 ≤ R.L) (x y : (dualNet N e).G.Dart × Bool),
      Net.IsCut (dualNet N e) ((R.zigPath hL1 e).s (R.zigPath hL1 e).m) x →
      Net.IsCut (dualNet N e) ((R.zigPath hL1 e).s 0) y →
      ∀ (cap : N.G.Dart → ℤ) (a : Fin n),
        f a (R.locIn e cap a) (snd1 (dualNet N e) (snd1 (dualNet N e) (snd1 (dualNet N e) a))) =
          R.dlocR e (R.zigPath hL1 e) x y cap a := by
  refine ⟨LocalFun.decode, ?_⟩
  intro V _ _ N e R hL1 x y hx hy cap a
  exact LocalFun.decode_eq R e cap hL1 x y hx hy a

open PortalRoot

private theorem tri_exists_isCut (a : Fin 45) :
    ∃ x, Net.IsCut (dualNet triNet triIds) a x := by
  have hi := (triPath_wire triIds).2.2.1
  obtain ⟨b,hb⟩ := padNet_noIso (P := xPad triNet triIds) (N₀ := triNet.xNet)
    (triNet.xNet_noIso hi) a
  let D := dualNet triNet triIds
  have hm := (D.mem_rotList a b).mpr hb
  cases h : D.rotList a with
  | nil => simp [h] at hm
  | cons c cs =>
    have hc : D.G.Adj a c := (D.mem_rotList _ _).mp (by rw [h]; exact List.mem_cons_self)
    refine ⟨(⟨(a,c),hc⟩,true),rfl,?_,rfl⟩
    change (D.rotList a).head? = some c
    simp only [h,List.head?_cons]

theorem pA_three_hops_nonvacuous :
    let Q := triPath.zigPath triPath_zig.1 triIds
    ∃ (x y : (dualNet triNet triIds).G.Dart × Bool) (a p : Fin 45),
      Net.IsCut (dualNet triNet triIds) (Q.s Q.m) x ∧
      Net.IsCut (dualNet triNet triIds) (Q.s 0) y ∧
      (triPath.dlocR triIds Q x y (fun _ => 3) a).pA = some p := by
  intro Q
  obtain ⟨x,hx⟩ := tri_exists_isCut (Q.s Q.m)
  obtain ⟨y,hy⟩ := tri_exists_isCut (Q.s 0)
  refine ⟨x,y,idx triNet triIds corner (triPath.a 0),
    idx triNet triIds corner (triNet.rotPerm.symm (triPath.a 0)),hx,hy,?_⟩
  exact (OnePass.marks triPath triIds Q x y (fun _ => 3) (triPath.a 0)).1.mpr
    ⟨0,triPath_zig.1,rfl⟩

theorem dloc_of_locIn_nonvacuous :
    let Q := triPath.zigPath triPath_zig.1 triIds
    let f := (dloc_of_locIn 45).choose
    ∃ (x y : (dualNet triNet triIds).G.Dart × Bool) (a : Fin 45),
      Net.IsCut (dualNet triNet triIds) (Q.s Q.m) x ∧
      Net.IsCut (dualNet triNet triIds) (Q.s 0) y ∧
      let d := f a (triPath.locIn triIds (fun _ => 3) a) (LocalFun.triple triNet triIds a)
      d = triPath.dlocR triIds Q x y (fun _ => 3) a ∧ (d.next ≠ none ∨ d.sig ≠ 0) := by
  intro Q f
  obtain ⟨x,hx⟩ := tri_exists_isCut (Q.s Q.m)
  obtain ⟨y,hy⟩ := tri_exists_isCut (Q.s 0)
  let a := idx triNet triIds corner (triPath.a 0)
  refine ⟨x,y,a,hx,hy,?_⟩
  intro d
  have he : d = triPath.dlocR triIds Q x y (fun _ => 3) a :=
    (dloc_of_locIn 45).choose_spec triNet triIds triPath triPath_zig.1 x y hx hy (fun _ => 3) a
  refine ⟨he,.inr ?_⟩
  rw [he]
  have hs : (triPath.dlocR triIds Q x y (fun _ => 3) a).sig = triPath.sig (triPath.a 0) :=
    (OnePass.links triPath triIds Q x y (fun _ => 3) (triPath.a 0)).2.2.2.2.2.2.2.2
  rw [hs,triPath.sig_a (k := 0) triPath_zig.1]
  decide


end SsspFlow.Congest
