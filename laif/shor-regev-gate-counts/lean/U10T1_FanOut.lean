import U10T1_Circuit
import U10T1_AnyFn
import U10T1_Prog

/-!
# Fan-out at most 2 by copy gates

Every circuit in which each input is read at most once is equivalent to a circuit in which every
wire has at most two consumers (gate inputs plus output designations), with at most
`3 * size + (number of outputs)` gates; a general circuit first receives one copy gate per input.
-/

namespace U10T1

/-- Number of gate inputs equal to `u` among the gates `gs`. -/
def srcCount (gs : List Gate) (u : ℕ) : ℕ := (gs.map (fun g => g.srcs.count u)).sum

/-- Number of consumers of wire `u`: gate inputs and output designations. -/
def tr (gs : List Gate) (outs : List ℕ) (u : ℕ) : ℕ := srcCount gs u + outs.count u

lemma srcCount_nil (u : ℕ) : srcCount [] u = 0 := rfl

lemma srcCount_cons (g : Gate) (gs : List Gate) (u : ℕ) :
    srcCount (g :: gs) u = g.srcs.count u + srcCount gs u := by simp [srcCount]

lemma srcCount_append (gs hs : List Gate) (u : ℕ) :
    srcCount (gs ++ hs) u = srcCount gs u + srcCount hs u := by simp [srcCount]

/-- Chain of copy gates broadcasting wire `L` (the last wire) to `K` consumers, each wire of the
chain being read at most twice.  Returns the copy gates and the `K` wires to be read. -/
def chain : ℕ → ℕ → List Gate × List ℕ
  | _, 0 => ([], [])
  | L, 1 => ([], [L])
  | L, 2 => ([], [L, L])
  | L, K + 3 =>
    (Gate.un id L :: (chain (L + 1) (K + 2)).1, L :: (chain (L + 1) (K + 2)).2)
termination_by _ K => K

lemma chain_props : ∀ (K L : ℕ),
    (chain L K).2.length = K ∧ (chain L K).1.length = K - 2 ∧
    (∀ o ∈ (chain L K).2, L ≤ o ∧ o ≤ L + (K - 2)) ∧
    (∀ g ∈ (chain L K).1, ∀ s ∈ g.srcs, L ≤ s) ∧
    (∀ u, srcCount (chain L K).1 u + (chain L K).2.count u ≤ 2) ∧
    GWF (L + 1) (chain L K).1 ∧
    (∀ w : List Bool, w.length = L + 1 → ∀ o ∈ (chain L K).2,
      (wires w (chain L K).1).getD o false = w.getD L false) := by
  intro K
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    intro L
    match K, ih with
    | 0, _ => simp [chain, GWF, srcCount_nil]
    | 1, _ =>
      refine ⟨by simp [chain], by simp [chain], ?_, by simp [chain], ?_, by simp [chain, GWF], ?_⟩
      · intro o ho; simp [chain] at ho; omega
      · intro u; simp [chain, srcCount_nil, List.count_singleton']; split_ifs <;> omega
      · intro w hw o ho; simp [chain] at ho; subst ho; simp [chain, wires_nil]
    | 2, _ =>
      refine ⟨by simp [chain], by simp [chain], ?_, by simp [chain], ?_, by simp [chain, GWF], ?_⟩
      · intro o ho; simp [chain] at ho; omega
      · intro u; simp [chain, srcCount_nil, List.count_cons]; split_ifs <;> omega
      · intro w hw o ho; simp [chain] at ho; subst ho; simp [chain, wires_nil]
    | K + 3, ih =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih (K + 2) (by omega) (L + 1)
      have e : chain L (K + 3) =
          (Gate.un id L :: (chain (L + 1) (K + 2)).1, L :: (chain (L + 1) (K + 2)).2) := by
        simp [chain]
      rw [e]
      refine ⟨by simp [h1], by simp [h2], ?_, ?_, ?_, ?_, ?_⟩
      · intro o ho
        simp only [List.mem_cons] at ho
        rcases ho with h | ho
        · rw [h]; omega
        · have := h3 o ho; omega
      · intro g hg s hs
        simp only [List.mem_cons] at hg
        rcases hg with rfl | hg
        · simp [Gate.srcs] at hs; omega
        · have := h4 g hg s hs; omega
      · intro u
        simp only [srcCount_cons, List.count_cons]
        by_cases hu : L = u
        · subst hu
          have a1 : srcCount (chain (L + 1) (K + 2)).1 L = 0 := by
            unfold srcCount
            apply List.sum_eq_zero
            intro k hk
            obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hk
            apply List.count_eq_zero.mpr
            intro hm; have := h4 g hg L hm; omega
          have a2 : (chain (L + 1) (K + 2)).2.count L = 0 := by
            apply List.count_eq_zero.mpr
            intro hm; have := (h3 L hm).1; omega
          simp [Gate.srcs, a1, a2]
        · have := h5 u
          simp [Gate.srcs, hu]
          omega
      · intro i hi s hs
        cases i with
        | zero => simp [Gate.srcs] at hs; omega
        | succ i =>
          have hi' : i < (chain (L + 1) (K + 2)).1.length := by simpa using hi
          have := h6 i hi' s (by simpa using hs)
          simpa using (by omega : s < L + 1 + (i + 1))
      · intro w hw o ho
        simp only [List.mem_cons] at ho
        have hc : wires w (Gate.un id L :: (chain (L + 1) (K + 2)).1) =
            wires (w ++ [w.getD L false]) (chain (L + 1) (K + 2)).1 := rfl
        rw [hc]
        have hw' : (w ++ [w.getD L false]).length = L + 1 + 1 := by simp [hw]
        have hsub := h7 (w ++ [w.getD L false]) hw'
        have hL : w.getD L false = (w ++ [w.getD L false]).getD (L + 1) false := by
          simp [List.getD_eq_getElem?_getD, hw]
        rcases ho with h | ho
        · rw [h, wires_getD_lt (w ++ [w.getD L false]) (chain (L + 1) (K + 2)).1
            (i := L) (by simp [hw])]
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : L < w.length)]
        · rw [hsub o ho, ← hL]

/-! ### Merging output lists -/

/-- Interleave `rest` (for the positions of `outs` different from `ℓ`) and `ch`
(for the positions equal to `ℓ`). -/
def merge (ℓ : ℕ) : List ℕ → List ℕ → List ℕ → List ℕ
  | [], _, _ => []
  | o :: os, rest, ch =>
    if o = ℓ then ch.headD 0 :: merge ℓ os rest ch.tail
    else rest.headD 0 :: merge ℓ os rest.tail ch

/-- The outputs other than `ℓ`. -/
def others (ℓ : ℕ) (outs : List ℕ) : List ℕ := outs.filter (fun o => !decide (o = ℓ))

lemma others_length (ℓ : ℕ) (outs : List ℕ) :
    (others ℓ outs).length + outs.count ℓ = outs.length := by
  induction outs with
  | nil => simp [others]
  | cons o os ih =>
    by_cases h : o = ℓ
    · subst h; simp [others, List.count_cons] at ih ⊢; omega
    · simp [others, h, List.count_cons, h] at ih ⊢; omega

lemma merge_perm (ℓ : ℕ) : ∀ (outs rest ch : List ℕ),
    rest.length = (others ℓ outs).length → ch.length = outs.count ℓ →
    (merge ℓ outs rest ch).Perm (rest ++ ch) := by
  intro outs
  induction outs with
  | nil =>
    intro rest ch h1 h2
    simp [others] at h1; simp at h2
    simp [merge, h1, h2]
  | cons o os ih =>
    intro rest ch h1 h2
    by_cases h : o = ℓ
    · subst h
      obtain ⟨c, ch', rfl⟩ : ∃ c ch', ch = c :: ch' := by
        cases ch with
        | nil => simp [List.count_cons] at h2
        | cons c ch' => exact ⟨c, ch', rfl⟩
      have := ih rest ch' (by simpa [others] using h1) (by simpa [List.count_cons] using h2)
      simp only [merge, if_true, List.headD_cons, List.tail_cons]
      exact (this.cons c).trans List.perm_middle.symm
    · obtain ⟨r, rest', rfl⟩ : ∃ r rest', rest = r :: rest' := by
        cases rest with
        | nil => simp [others, h] at h1
        | cons r rest' => exact ⟨r, rest', rfl⟩
      have := ih rest' ch (by simpa [others, h] using h1) (by simpa [List.count_cons, h] using h2)
      simp only [merge, h, if_false, List.headD_cons, List.tail_cons]
      simpa using this.cons r

lemma merge_map (ℓ : ℕ) (f f' : ℕ → Bool) : ∀ (outs rest ch : List ℕ),
    rest.map f' = (others ℓ outs).map f → (∀ c ∈ ch, f' c = f ℓ) → ch.length = outs.count ℓ →
    (merge ℓ outs rest ch).map f' = outs.map f := by
  intro outs
  induction outs with
  | nil => intro rest ch _ _ _; simp [merge]
  | cons o os ih =>
    intro rest ch h1 h2 h3
    by_cases h : o = ℓ
    · subst h
      obtain ⟨c, ch', rfl⟩ : ∃ c ch', ch = c :: ch' := by
        cases ch with
        | nil => simp [List.count_cons] at h3
        | cons c ch' => exact ⟨c, ch', rfl⟩
      simp only [merge, if_true, List.headD_cons, List.tail_cons, List.map_cons]
      rw [h2 c (by simp), ih rest ch' (by simpa [others] using h1)
        (fun c' hc' => h2 c' (by simp [hc'])) (by simpa [List.count_cons] using h3)]
    · obtain ⟨r, rest', rfl⟩ : ∃ r rest', rest = r :: rest' := by
        cases rest with
        | nil => simp [others, h] at h1
        | cons r rest' => exact ⟨r, rest', rfl⟩
      simp only [others, List.filter_cons, h, decide_false, Bool.not_false, if_true,
        List.map_cons, List.cons.injEq] at h1
      simp only [merge, h, if_false, List.headD_cons, List.tail_cons, List.map_cons]
      rw [h1.1, ih rest' ch (by simpa [others] using h1.2) h2
        (by simpa [List.count_cons, h] using h3)]

/-- Rebuild a gate with new sources. -/
def Gate.rewire : Gate → List ℕ → Gate
  | .const b, _ => .const b
  | .un f _, l => .un f (l.getD 0 0)
  | .bin f _ _, l => .bin f (l.getD 0 0) (l.getD 1 0)

lemma Gate.srcs_length_le (g : Gate) : g.srcs.length ≤ 2 := by cases g <;> simp [Gate.srcs]

lemma Gate.rewire_srcs (g : Gate) (l : List ℕ) (h : l.length = g.srcs.length) :
    (g.rewire l).srcs = l := by
  cases g with
  | const b => simp [Gate.srcs] at h; simp [Gate.rewire, Gate.srcs, h]
  | un f a =>
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (by simpa [Gate.srcs] using h)
    simp [Gate.rewire, Gate.srcs]
  | bin f a b =>
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp (by simpa [Gate.srcs] using h)
    simp [Gate.rewire, Gate.srcs]

lemma Gate.rewire_eval (g : Gate) (l : List ℕ) (h : l.length = g.srcs.length)
    (w w' : List Bool)
    (hv : l.map (fun i => w'.getD i false) = g.srcs.map (fun i => w.getD i false)) :
    (g.rewire l).eval w' = g.eval w := by
  cases g with
  | const b => simp [Gate.rewire, Gate.eval]
  | un f a =>
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (by simpa [Gate.srcs] using h)
    simp [Gate.srcs] at hv
    simp [Gate.rewire, Gate.eval, hv]
  | bin f a b =>
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp (by simpa [Gate.srcs] using h)
    simp [Gate.srcs] at hv
    simp [Gate.rewire, Gate.eval, hv.1, hv.2]

lemma GWF_left {k : ℕ} {gs hs : List Gate} (h : GWF k (gs ++ hs)) : GWF k gs := by
  intro i hi s hs'
  have := h i (by simp; omega) s (by simpa [List.getElem_append_left hi] using hs')
  exact this

lemma srcCount_zero_of_GWF {k : ℕ} {gs : List Gate} (h : GWF k gs) {u : ℕ}
    (hu : k + gs.length ≤ u) : srcCount gs u = 0 := by
  unfold srcCount
  apply List.sum_eq_zero
  intro m hm
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
  apply List.count_eq_zero.mpr
  intro hmem
  have := h i hi u hmem
  omega

lemma count_others {ℓ u : ℕ} (hu : u ≠ ℓ) (outs : List ℕ) :
    (others ℓ outs).count u = outs.count u := by
  induction outs with
  | nil => simp [others]
  | cons o os ih =>
    by_cases h : o = ℓ
    · subst h; simp [others, List.count_cons, hu, Ne.symm hu] at ih ⊢; try omega
    · simp [others, h, List.count_cons] at ih ⊢; omega

lemma mem_others {ℓ o : ℕ} {outs : List ℕ} (h : o ∈ others ℓ outs) : o ∈ outs ∧ o ≠ ℓ := by
  simpa [others] using h

theorem fo_main (n : ℕ) : ∀ (gs : List Gate) (outs : List ℕ), GWF n gs →
    (∀ o ∈ outs, o < n + gs.length) → (∀ v, v < n → tr gs outs v ≤ 1) →
    ∃ gs' outs', GWF n gs' ∧ (∀ o ∈ outs', o < n + gs'.length) ∧ outs'.length = outs.length ∧
      (∀ x : List Bool, x.length = n →
        outs'.map (fun o => (wires x gs').getD o false) =
          outs.map (fun o => (wires x gs).getD o false)) ∧
      (∀ u, tr gs' outs' u ≤ 2) ∧ gs'.length ≤ 3 * gs.length + outs.length := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro outs _ hW htr
    refine ⟨[], outs, fun i hi => by simp at hi, hW, rfl, fun x _ => rfl, ?_, by simp⟩
    intro u
    by_cases hu : u < n
    · have := htr u hu; simpa [tr, srcCount_nil] using this.trans (by omega)
    · have : outs.count u = 0 := List.count_eq_zero.mpr (fun h => by have := hW u h; simp at this; omega)
      simp [tr, srcCount_nil, this]
  | append_singleton gs0 g ih =>
    intro outs hG hW htr
    have hG0 : GWF n gs0 := GWF_left hG
    set ℓ := n + gs0.length with hℓ
    have hgs : ∀ t ∈ g.srcs, t < ℓ := by
      intro t ht
      have := hG gs0.length (by simp) t (by simpa using ht)
      omega
    set K := outs.count ℓ with hK
    set rest := others ℓ outs with hrest
    have hrestlt : ∀ o ∈ rest, o < ℓ := by
      intro o ho
      obtain ⟨h1, h2⟩ := mem_others ho
      have := hW o h1; simp at this; omega
    have hW0 : ∀ o ∈ rest ++ g.srcs, o < n + gs0.length := by
      intro o ho
      rcases List.mem_append.mp ho with h | h
      · exact hrestlt o h
      · exact hgs o h
    have htr0 : ∀ v, v < n → tr gs0 (rest ++ g.srcs) v ≤ 1 := by
      intro v hv
      have h1 := htr v hv
      have hvl : v ≠ ℓ := by omega
      have hc : rest.count v = outs.count v := count_others hvl outs
      simp only [tr, srcCount_append, srcCount_cons, srcCount_nil, List.count_append, hc] at h1 ⊢
      omega
    obtain ⟨gs0', outs0', hG', hW', hl', hev', htr', hsz'⟩ := ih (rest ++ g.srcs) hG0 hW0 htr0
    have hrl : rest.length + g.srcs.length = outs0'.length := by simp [hl']
    set rest' := outs0'.take rest.length with hrest'
    set srcs' := outs0'.drop rest.length with hsrcs'
    have hout0 : outs0' = rest' ++ srcs' := (List.take_append_drop _ _).symm
    have hrest'l : rest'.length = rest.length := by simp [hrest']; omega
    have hsrcs'l : srcs'.length = g.srcs.length := by simp [hsrcs']; omega
    set L0 := n + gs0'.length with hL0
    set g' := g.rewire srcs' with hg'
    have hg's : g'.srcs = srcs' := Gate.rewire_srcs g srcs' hsrcs'l
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := chain_props K L0
    set ch := chain L0 K with hch
    have hsrcs'lt : ∀ t ∈ srcs', t < L0 := fun t ht =>
      hW' t (by rw [hout0]; exact List.mem_append_right _ ht)
    have hrest'lt : ∀ t ∈ rest', t < L0 := fun t ht =>
      hW' t (by rw [hout0]; exact List.mem_append_left _ ht)
    have hGg : GWF L0 [g'] := by
      intro i hi s hs
      have : i = 0 := by simpa using hi
      subst this
      simp [hg's] at hs
      have := hsrcs'lt s hs; omega
    have hlen' : n + (gs0' ++ [g']).length = L0 + 1 := by simp [hL0]; try omega
    have hGnew : GWF n (gs0' ++ [g'] ++ ch.1) := by
      refine GWF_append (GWF_append hG' hGg) ?_
      rw [hlen']; exact c6
    have hgl : (gs0' ++ [g'] ++ ch.1).length = gs0'.length + 1 + (K - 2) := by simp [c2]; try omega
    have hperm : (merge ℓ outs rest' ch.2).Perm (rest' ++ ch.2) :=
      merge_perm ℓ outs rest' ch.2 (by rw [hrest'l]) (by rw [c1])
    refine ⟨gs0' ++ [g'] ++ ch.1, merge ℓ outs rest' ch.2, hGnew, ?_, ?_, ?_, ?_, ?_⟩
    · intro o ho
      rcases List.mem_append.mp (hperm.mem_iff.mp ho) with h | h
      · have := hrest'lt o h; rw [hgl]; omega
      · have := (c3 o h).2; rw [hgl]; omega
    · rw [hperm.length_eq]
      have := others_length ℓ outs
      simp [c1, hrest'l, hK, hrest]; omega
    · intro x hx
      have hxl : (wires x gs0').length = L0 := by simp [wires_length, hx, hL0]
      have hxl0 : (wires x gs0).length = ℓ := by simp [wires_length, hx, hℓ]
      have hval0 : (rest' ++ srcs').map (fun o => (wires x gs0').getD o false) =
          (rest ++ g.srcs).map (fun o => (wires x gs0).getD o false) := by
        rw [← hout0]; exact hev' x hx
      simp only [List.map_append] at hval0
      obtain ⟨hr1, hs1⟩ := List.append_inj hval0 (by simp [hrest'l])
      have hlast : g'.eval (wires x gs0') = g.eval (wires x gs0) :=
        Gate.rewire_eval g srcs' hsrcs'l (wires x gs0) (wires x gs0') hs1
      have hvalx : (wires x (gs0 ++ [g])).getD ℓ false = g.eval (wires x gs0) := by
        rw [wires_concat]
        simp [List.getD_eq_getElem?_getD, hxl0]
      have hW1 : wires x (gs0' ++ [g']) = wires x gs0' ++ [g'.eval (wires x gs0')] :=
        wires_concat _ _ _
      have hW1l : (wires x (gs0' ++ [g'])).length = L0 + 1 := by simp [wires_length, hx, hL0]; try omega
      apply merge_map ℓ (fun o => (wires x (gs0 ++ [g])).getD o false)
        (fun o => (wires x (gs0' ++ [g'] ++ ch.1)).getD o false) outs rest' ch.2
      · have h1 : ∀ o ∈ rest', (wires x (gs0' ++ [g'] ++ ch.1)).getD o false =
            (wires x gs0').getD o false := by
          intro o ho
          have := hrest'lt o ho
          rw [wires_append, wires_getD_lt _ _ (by rw [hW1l]; omega), hW1,
            List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
          simp [List.getD_eq_getElem?_getD]
        have h2 : ∀ o ∈ rest, (wires x (gs0 ++ [g])).getD o false =
            (wires x gs0).getD o false := by
          intro o ho
          have := hrestlt o ho
          rw [wires_append]
          exact wires_getD_lt (wires x gs0) [g] (i := o) (by rw [hxl0]; exact this)
        rw [List.map_congr_left h1, hr1]
        exact (List.map_congr_left h2).symm
      · intro c hc
        have := c7 (wires x (gs0' ++ [g'])) hW1l c hc
        rw [wires_append, this, hvalx, ← hlast, hW1]
        simp [List.getD_eq_getElem?_getD, hxl]
      · rw [c1]
    · intro u
      have hcnt : (merge ℓ outs rest' ch.2).count u = rest'.count u + ch.2.count u := by
        rw [hperm.count_eq, List.count_append]
      have hsc1 : srcCount [g'] u = srcs'.count u := by
        simp [srcCount_cons, srcCount_nil, hg's]
      have h' := htr' u
      simp only [tr, hout0, List.count_append] at h'
      simp only [tr, srcCount_append, hsc1, hcnt]
      by_cases hu : u < L0
      · have a1 : srcCount ch.1 u = 0 := by
          unfold srcCount
          apply List.sum_eq_zero
          intro m hm
          obtain ⟨gg, hgg, rfl⟩ := List.mem_map.mp hm
          apply List.count_eq_zero.mpr
          intro hmem; have := c4 gg hgg u hmem; omega
        have a2 : ch.2.count u = 0 := by
          apply List.count_eq_zero.mpr
          intro hmem; have := (c3 u hmem).1; omega
        rw [a1, a2]; omega
      · have a1 : srcCount gs0' u = 0 := srcCount_zero_of_GWF hG' (by omega)
        have a2 : srcs'.count u = 0 := List.count_eq_zero.mpr (fun h => by
          have := hsrcs'lt u h; omega)
        have a3 : rest'.count u = 0 := List.count_eq_zero.mpr (fun h => by
          have := hrest'lt u h; omega)
        have := c5 u
        rw [a1, a2, a3]; omega
    · have h1 := Gate.srcs_length_le g
      have h2 : rest.length + K = outs.length := others_length ℓ outs
      have h3 : gs0'.length ≤ 3 * gs0.length + (rest.length + g.srcs.length) := by
        simpa using hsz'
      rw [hgl]
      simp only [List.length_append, List.length_singleton]
      omega


/-! ### Top level -/

/-- One copy gate per input. -/
def copies (m : ℕ) : List Gate := (List.range m).map (fun i => Gate.un id i)

lemma copies_length (m : ℕ) : (copies m).length = m := by simp [copies]

lemma srcCount_copies (m v : ℕ) : srcCount (copies m) v = if v < m then 1 else 0 := by
  induction m with
  | zero => simp [copies, srcCount_nil]
  | succ m ih =>
    have e : copies (m + 1) = copies m ++ [Gate.un id m] := by simp [copies, List.range_succ]
    rw [e, srcCount_append, ih]
    simp [srcCount_cons, srcCount_nil, Gate.srcs, List.count_singleton']
    split_ifs <;> omega

lemma wires_copies (x : List Bool) : ∀ m, m ≤ x.length →
    wires x (copies m) = x ++ x.take m := by
  intro m
  induction m with
  | zero => intro _; simp [copies, wires_nil]
  | succ m ih =>
    intro hm
    have e : copies (m + 1) = copies m ++ [Gate.un id m] := by simp [copies, List.range_succ]
    rw [e, wires_concat, ih (by omega)]
    simp only [Gate.eval, id]
    rw [List.take_succ_eq_append_getElem (by omega)]
    simp [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by omega : m < x.length), List.take_succ,
      List.getElem?_eq_getElem (by omega : m < x.length)]
    simp

lemma GWF_copies (m : ℕ) : GWF m (copies m) := by
  intro i hi s hs
  simp [copies, Gate.srcs] at hi hs
  omega

lemma Gate.srcs_remap (φ : ℕ → ℕ) (g : Gate) : (g.remap φ).srcs = g.srcs.map φ := by
  cases g <;> simp [Gate.remap, Gate.srcs]


/-- Every wire has at most two consumers (gate inputs and output designations). -/
def FanOut2 {n : ℕ} (C : Circuit n) : Prop := ∀ u, tr C.gates C.outs u ≤ 2

/-- Lemma 2 (fan-out at most 2).  A circuit with `s` gates, `n` inputs and `o` outputs is
equivalent to a circuit with fan-in at most 2, fan-out at most 2 and at most `3 (s + n) + o`
gates (one copy gate per input first, then at most `s'` copy gates for the `s' = s + n` gates). -/
theorem fanout_two {n : ℕ} (C : Circuit n) (hC : C.WF) :
    ∃ C' : Circuit n, C'.WF ∧ FanOut2 C' ∧ C'.outs.length = C.outs.length ∧
      C'.size ≤ 3 * (C.size + n) + C.outs.length ∧
      ∀ x : List Bool, x.length = n → C'.eval x = C.eval x := by
  set ins : List ℕ := (List.range n).map (· + n) with hins
  have hinsl : ins.length = n := by simp [hins]
  have hinsge : ∀ j ∈ ins, n ≤ j ∧ j < 2 * n := by
    intro j hj
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hj
    simp at ha; omega
  set gs1 : List Gate := copies n ++ inst C.gates ins (2 * n) with hgs1def
  set outs1 : List ℕ := C.outs.map (instMap ins (2 * n)) with houts1def
  have hlen1 : gs1.length = n + C.size := by
    simp [hgs1def, copies_length, inst_length, Circuit.size]
  have hge : ∀ t, n ≤ instMap ins (2 * n) t := by
    intro t
    unfold instMap
    split_ifs with h
    · have hm : ins.getD t 0 ∈ ins := by
        have : ins.getD t 0 = ins[t] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
        rw [this]; exact List.getElem_mem h
      exact (hinsge _ hm).1
    · omega
  have hgwf : GWF n gs1 := by
    refine GWF_append (GWF_copies n) ?_
    rw [copies_length, show n + n = 2 * n by ring]
    exact GWF_inst hinsl hC.1 (fun j hj => (hinsge j hj).2)
  have hW : ∀ o ∈ outs1, o < n + gs1.length := by
    intro o ho
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ho
    have := instMap_lt (off := 2 * n) (ins := ins) (fun j hj => (hinsge j hj).2) hinsl
      (m := C.size) (by have := hC.2 t ht; simpa [Circuit.size] using this)
    rw [hlen1]; omega
  have htr : ∀ v, v < n → tr gs1 outs1 v ≤ 1 := by
    intro v hv
    have a1 : srcCount (inst C.gates ins (2 * n)) v = 0 := by
      unfold srcCount
      apply List.sum_eq_zero
      intro m hm
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm
      obtain ⟨g0, _, rfl⟩ := List.mem_map.mp hg
      apply List.count_eq_zero.mpr
      intro hmem
      rw [Gate.srcs_remap] at hmem
      obtain ⟨t, _, ht⟩ := List.mem_map.mp hmem
      have := hge t; omega
    have a2 : outs1.count v = 0 := by
      apply List.count_eq_zero.mpr
      intro hmem
      obtain ⟨t, _, ht⟩ := List.mem_map.mp hmem
      have := hge t; omega
    simp only [tr, hgs1def, srcCount_append, srcCount_copies, a1, a2, if_pos hv]
    omega
  obtain ⟨gs', outs', hG, hW', hl, hev, htr', hsz⟩ := fo_main n gs1 outs1 hgwf hW htr
  refine ⟨⟨gs', outs'⟩, ⟨hG, hW'⟩, htr', ?_, ?_, ?_⟩
  · simpa [houts1def] using hl
  · have h1 : gs'.length ≤ 3 * gs1.length + outs1.length := hsz
    have h2 : outs1.length = C.outs.length := by simp [houts1def]
    show gs'.length ≤ 3 * (C.size + n) + C.outs.length
    omega
  · intro x hx
    have hw : wires x gs1 = (x ++ x) ++ (wires x C.gates).drop n := by
      have e1 : wires x (copies n) = x ++ x := by
        rw [wires_copies x n (by omega), List.take_of_length_le (by omega)]
      have hxx : (x ++ x).length = 2 * n := by simp [hx]; ring
      have hv : ins.map (fun j => (x ++ x).getD j false) = x := by
        apply List.ext_getElem
        · simp [hinsl, hx]
        · intro i h1 h2
          have hi : i < n := by simpa [hinsl] using h1
          simp [hins, List.getD_eq_getElem?_getD, List.getElem?_append_right, hx, hi]
      have hcs := call_spec C hC (x ++ x) ins hinsl (by
        intro j hj; have := hinsge j hj; omega)
      rw [hxx, hv] at hcs
      rw [hgs1def, wires_append, e1]
      exact hcs.1
    have hcs2 : C.outs.map (fun o => (wires x gs1).getD (instMap ins (2 * n) o) false) =
        C.eval x := by
      have hxx : (x ++ x).length = 2 * n := by simp [hx]; ring
      have hv : ins.map (fun j => (x ++ x).getD j false) = x := by
        apply List.ext_getElem
        · simp [hinsl, hx]
        · intro i h1 h2
          have hi : i < n := by simpa [hinsl] using h1
          simp [hins, List.getD_eq_getElem?_getD, List.getElem?_append_right, hx, hi]
      have hcs := call_spec C hC (x ++ x) ins hinsl (by
        intro j hj; have := hinsge j hj; omega)
      rw [hxx, hv] at hcs
      have e1 : wires x (copies n) = x ++ x := by
        rw [wires_copies x n (by omega), List.take_of_length_le (by omega)]
      have : wires x gs1 = wires (x ++ x) (inst C.gates ins (2 * n)) := by
        rw [hgs1def, wires_append, e1]
      rw [this]; exact hcs.2
    show outs'.map (fun o => (wires x gs').getD o false) = C.eval x
    rw [hev x hx, ← hcs2]
    simp [houts1def, List.map_map, Function.comp_def]

end U10T1
