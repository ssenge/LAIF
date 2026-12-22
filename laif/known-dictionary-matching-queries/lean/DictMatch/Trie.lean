import DictMatch.IdealModel
import QueryModel

/-!
# Lemma 2: longest match in a trie

For a finite set `Z` of strings and a string `u` of length `U`, the longest prefix of `u` that is a prefix of some
string of `Z` is found by walking down the trie along heavy paths. The state is the matched prefix `pre`; the set of
strings below the current node is `sub Z pre`. At a node the heavy-path string is searched for its first difference with
`u`; a node off the heavy path has at most half of the weight of its parent, so the number of rounds is at most
`⌊log₂ |Z|⌋ + 1`.
-/

namespace DictMatch

open QueryModel Classical

variable {β : Type}

/-- `π` is the length of a longest prefix of `u` (of length `U`) that is a prefix of a string of `Z`. -/
def IsMatchLen {β : Type} (Z : Finset (List β)) (u : ℕ → β) (U π : ℕ) : Prop :=
  (∃ z ∈ Z, π ≤ z.length ∧ π ≤ U ∧ ∀ i < π, z[i]? = some (u i)) ∧
  ∀ π', (∃ z ∈ Z, π' ≤ z.length ∧ π' ≤ U ∧ ∀ i < π', z[i]? = some (u i)) → π' ≤ π

/-- The strings of `Z` having `pre` as a prefix. -/
noncomputable def sub (Z : Finset (List β)) (pre : List β) : Finset (List β) :=
  Z.filter (fun z => z.take pre.length = pre)

theorem mem_sub {Z : Finset (List β)} {pre z : List β} :
    z ∈ sub Z pre ↔ z ∈ Z ∧ z.take pre.length = pre := by simp [sub]

/-- `z` is a heavy-path string of `S` below depth `p0`: it is a leaf of `S` and every branching off it
at depth at least `p0` carries at most half of the strings sharing the prefix. -/
def Heavy (S : Finset (List β)) (p0 : ℕ) (z : List β) : Prop :=
  z ∈ S ∧ (∀ z' ∈ S, z <+: z' → z' = z) ∧
  ∀ p, p0 ≤ p → ∀ c, z[p]? ≠ some c →
    2 * (S.filter (fun z' => z'.take p = z.take p ∧ z'[p]? = some c)).card ≤
      (S.filter (fun z' => z'.take p = z.take p)).card

theorem take_take_le {l : List β} {a b : ℕ} (h : a ≤ b) : (l.take b).take a = l.take a := by
  rw [List.take_take, min_eq_left h]

theorem heavy_base (Z : Finset (List β)) (pre : List β) (hne : (sub Z pre).Nonempty)
    (hB : ∀ z0 ∈ sub Z pre, z0.length ≤ pre.length) : Heavy (sub Z pre) pre.length pre := by
  have hall : ∀ z0 ∈ sub Z pre, z0 = pre := by
    intro z0 hz0
    have := (mem_sub.1 hz0).2
    rwa [List.take_of_length_le (hB z0 hz0)] at this
  obtain ⟨z1, hz1⟩ := hne
  have hpre : pre ∈ sub Z pre := by
    have h1 := hall z1 hz1
    rw [h1] at hz1; exact hz1
  refine ⟨hpre, fun z' hz' _ => hall z' hz', ?_⟩
  intro p _ c hc
  have : (sub Z pre).filter (fun z' => z'.take p = pre.take p ∧ z'[p]? = some c) = ∅ := by
    apply Finset.filter_eq_empty_iff.2
    intro z' hz' ⟨_, h2⟩
    rw [hall z' hz'] at h2
    exact hc h2
  rw [this]; simp

theorem exists_heavy (Z : Finset (List β)) (H : ℕ) (hH : ∀ z ∈ Z, z.length ≤ H) :
    ∀ n (pre : List β), H - pre.length ≤ n → (sub Z pre).Nonempty →
      ∃ z, Heavy (sub Z pre) pre.length z := by
  intro n
  induction n with
  | zero =>
    intro pre hn hne
    refine ⟨pre, heavy_base Z pre hne ?_⟩
    intro z0 hz0
    have := hH z0 (mem_sub.1 hz0).1
    omega
  | succ m ih =>
    intro pre hn hne
    by_cases hA : ∃ z0 ∈ sub Z pre, pre.length < z0.length
    · set S := sub Z pre with hS
      set T := S.filter (fun z => pre.length < z.length) with hT
      have hTne : T.Nonempty := by
        obtain ⟨z0, h0, h1⟩ := hA
        exact ⟨z0, by simp [hT, h0, h1]⟩
      obtain ⟨z0, hz0T, hmax⟩ := Finset.exists_max_image T
        (fun (z0 : List β) => (S.filter (fun (z' : List β) => z'.take (pre.length+1) = z0.take (pre.length+1))).card) hTne
      have hz0S : z0 ∈ S := (Finset.mem_filter.1 hz0T).1
      have hz0len : pre.length < z0.length := (Finset.mem_filter.1 hz0T).2
      obtain ⟨hz0Z, hz0t⟩ := mem_sub.1 hz0S
      obtain ⟨pre', hpre'⟩ : ∃ q, q = z0.take (pre.length+1) := ⟨_, rfl⟩
      have hlen' : pre'.length = pre.length + 1 := by simp [hpre']; omega
      have hsubeq : ∀ z', z' ∈ sub Z pre' ↔ z' ∈ S ∧ z'.take (pre.length+1) = pre' := by
        intro z'
        rw [mem_sub, hlen', hS, mem_sub]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨⟨h1, ?_⟩, h2⟩
          rw [← take_take_le (l := z') (Nat.le_succ pre.length), h2, hpre',
            take_take_le (Nat.le_succ pre.length), hz0t]
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      have hne' : (sub Z pre').Nonempty := ⟨z0, (hsubeq z0).2 ⟨hz0S, hpre'.symm⟩⟩
      obtain ⟨z, hz⟩ := ih pre' (by omega) hne'
      have hzS' := (hsubeq z).1 hz.1
      have hzS : z ∈ S := hzS'.1
      have hzt : z.take (pre.length+1) = pre' := hzS'.2
      refine ⟨z, hzS, ?_, ?_⟩
      · intro z' hz' hpf
        have hz'S' : z' ∈ sub Z pre' := by
          rw [hsubeq]
          refine ⟨hz', ?_⟩
          obtain ⟨t, ht⟩ := hpf
          have hl : pre.length + 1 ≤ z.length := by
            have := congrArg List.length hzt
            simp at this; omega
          rw [← ht, List.take_append_of_le_length hl, hzt]
        exact hz.2.1 z' hz'S' hpf
      · intro p hp c hc
        rcases Nat.eq_or_lt_of_le hp with hp | hp
        · subst hp
          have hzp : z.take pre.length = pre := (mem_sub.1 hzS).2
          have htot : S.filter (fun z' => z'.take pre.length = z.take pre.length) = S := by
            apply Finset.filter_true_of_mem
            intro z' hz'
            rw [hzp]; exact (mem_sub.1 hz').2
          rw [htot]
          set C := S.filter (fun z' => z'.take pre.length = z.take pre.length ∧
            z'[pre.length]? = some c) with hC
          set W := S.filter (fun z' => z'.take (pre.length+1) = z0.take (pre.length+1)) with hW
          have hCW : C.card ≤ W.card := by
            rcases C.eq_empty_or_nonempty with h | ⟨z1, hz1⟩
            · rw [h]; simp
            · have hz1' := Finset.mem_filter.1 hz1
              have hz1S := hz1'.1
              have hz1c := hz1'.2.2
              have hz1len : pre.length < z1.length := by
                by_contra hcon
                rw [List.getElem?_eq_none (by omega)] at hz1c
                simp at hz1c
              have hz1T : z1 ∈ T := by simp [hT, hz1S, hz1len]
              have hm := hmax z1 hz1T
              refine le_trans (Finset.card_le_card ?_) hm
              intro z' hz'
              have hz'' := Finset.mem_filter.1 hz'
              simp only [Finset.mem_filter]
              refine ⟨hz''.1, ?_⟩
              rw [List.take_succ, List.take_succ, hz''.2.2, hz1c,
                hz''.2.1, hzp, (mem_sub.1 hz1S).2]
          have hdisj : Disjoint C W := by
            rw [Finset.disjoint_left]
            intro z' hzC hzW
            have h1 := Finset.mem_filter.1 hzC
            have h2 := (Finset.mem_filter.1 hzW).2
            rw [← hpre', ← hzt, List.take_succ, List.take_succ, h1.2.1] at h2
            have h3 : z'[pre.length]? = z[pre.length]? := by
              have := List.append_cancel_left h2
              cases h4 : z'[pre.length]? <;> cases h5 : z[pre.length]? <;> simp_all
            exact hc (h3 ▸ h1.2.2)
          have hsub : C ∪ W ⊆ S := by
            intro x hx
            rcases Finset.mem_union.1 hx with h | h <;> exact (Finset.mem_filter.1 h).1
          have := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj] at this
          omega
        · have hS'S : ∀ z', z' ∈ sub Z pre' → z' ∈ S := fun z' h => ((hsubeq z').1 h).1
          have key : ∀ z' ∈ S, z'.take p = z.take p → z' ∈ sub Z pre' := by
            intro z' hz' h
            rw [hsubeq]
            refine ⟨hz', ?_⟩
            rw [← take_take_le (l := z') (a := pre.length+1) (b := p) (by omega), h,
              take_take_le (by omega), hzt]
          have e : ∀ (P : List β → Prop) [DecidablePred P], (∀ z', P z' → z'.take p = z.take p) →
              S.filter P = (sub Z pre').filter P := by
            intro P _ hP
            ext z'
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨key z' h1 (hP z' h2), h2⟩
            · rintro ⟨h1, h2⟩; exact ⟨hS'S z' h1, h2⟩
          have h3 := hz.2.2 p (by omega) c hc
          have h1 := e (fun z' => z'.take p = z.take p ∧ z'[p]? = some c) (fun z' h => h.1)
          have h2 := e (fun z' => z'.take p = z.take p) (fun z' h => h)
          rw [h1, h2]; exact h3
    · push Not at hA
      exact ⟨pre, heavy_base Z pre hne (fun z0 hz0 => hA z0 hz0)⟩

/-- The heavy-path string chosen at the node `pre`. -/
noncomputable def label (Z : Finset (List β)) (pre : List β) : List β :=
  if h : ∃ z, Heavy (sub Z pre) pre.length z then Classical.choose h else []

theorem label_heavy (Z : Finset (List β)) (pre : List β) (hne : (sub Z pre).Nonempty) :
    Heavy (sub Z pre) pre.length (label Z pre) := by
  obtain ⟨z, hz⟩ := exists_heavy Z (Z.sup List.length)
    (fun z hz => Finset.le_sup (f := List.length) hz) _ pre le_rfl hne
  have h : ∃ z, Heavy (sub Z pre) pre.length z := ⟨z, hz⟩
  simp only [label, dif_pos h]
  exact Classical.choose_spec h

/-- The walk with fuel `f` from the node `pre`. -/
noncomputable def walk (Z : Finset (List β)) (U : ℕ) : ℕ → List β → Prog (FDQ β) (FDR β) (List β)
  | 0, pre => .pure pre
  | f+1, pre =>
    .query (.fd (label Z pre) pre.length) fun (r : Option ℕ) =>
      match r with
      | none => .pure (label Z pre)
      | some p =>
        if p < pre.length ∨ (label Z pre).length ≤ p then .pure []
        else if U ≤ p then .pure ((label Z pre).take U)
        else .query (.letter p) fun (c : β) =>
          if ∃ z' ∈ Z, ((label Z pre).take p ++ [c]) <+: z' then
            walk Z U f ((label Z pre).take p ++ [c])
          else .pure ((label Z pre).take p)

/-- The trie walk of Lemma 2. -/
noncomputable def walkProg {β : Type} (Z : Finset (List β)) (U : ℕ) : Prog (FDQ β) (FDR β) (List β) :=
  walk Z U (Nat.log 2 Z.card + 1) []

theorem pre_get (z : List β) (u : ℕ → β) (p : ℕ) (hz : ∀ i < p, z[i]? = some (u i))
    (hpz : p ≤ z.length) : ∀ i < p + 1, (z.take p ++ [u p])[i]? = some (u i) := by
  intro i hi
  have hl : (z.take p).length = p := by simp; omega
  rcases Nat.lt_or_ge i p with h | h
  · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt h]; exact hz i h
  · have : i = p := by omega
    subst this
    rw [List.getElem?_append_right (by omega)]; simp [hl]

theorem ideal_fd_some (u : ℕ → β) (U : ℕ) (z : List β) (p0 : ℕ)
    (h : ∃ p, p0 ≤ p ∧ p < z.length ∧ IsDiff u U z p) :
    (idealAns u U (.fd z p0) : Option ℕ) = some (Nat.find h) := by
  simp only [idealAns]
  exact dif_pos h

theorem ideal_fd_none (u : ℕ → β) (U : ℕ) (z : List β) (p0 : ℕ)
    (h : ¬ ∃ p, p0 ≤ p ∧ p < z.length ∧ IsDiff u U z p) :
    (idealAns u U (.fd z p0) : Option ℕ) = none := by
  simp only [idealAns]
  exact dif_neg h

theorem walk_ok (Z : Finset (List β)) (u : ℕ → β) (U : ℕ) : ∀ f (pre : List β),
    pre.length ≤ U → (∀ i < pre.length, pre[i]? = some (u i)) → (sub Z pre).Nonempty →
    Nat.log 2 (sub Z pre).card + 1 ≤ f →
    IsMatchLen Z u U (runIdeal (idealAns u U) (walk Z U f pre)).length ∧
      ∀ i < (runIdeal (idealAns u U) (walk Z U f pre)).length,
        (runIdeal (idealAns u U) (walk Z U f pre))[i]? = some (u i) := by
  intro f
  induction f with
  | zero => intro pre _ _ _ hf; omega
  | succ f ih =>
    intro pre hpU hpu hne hf
    have hH := label_heavy Z pre hne
    obtain ⟨hzZ, hzt⟩ := mem_sub.1 hH.1
    simp only [walk, runIdeal]
    set z := label Z pre with hzdef
    have hzpre : ∀ i < pre.length, z[i]? = some (u i) := by
      intro i hi
      rw [← List.getElem?_take_of_lt hi, hzt]; exact hpu i hi
    have hp0z : pre.length ≤ z.length := by
      have := congrArg List.length hzt; simp at this; omega
    by_cases hex : ∃ p, pre.length ≤ p ∧ p < z.length ∧ IsDiff u U z p
    · rw [ideal_fd_some u U z pre.length hex]
      dsimp only
      obtain ⟨hp0, hpz, hpd⟩ := Nat.find_spec hex
      set p := Nat.find hex with hpdef
      have hmin : ∀ i < p, ¬ (pre.length ≤ i ∧ i < z.length ∧ IsDiff u U z i) :=
        fun i hi => Nat.find_min hex hi
      have hmatch : ∀ i < p, i < U ∧ z[i]? = some (u i) := by
        intro i hi
        by_cases h : i < pre.length
        · exact ⟨by omega, hzpre i h⟩
        · have h1 := hmin i hi
          have h2 : ¬ IsDiff u U z i := fun hd => h1 ⟨by omega, by omega, hd⟩
          simp only [IsDiff, not_or, not_le, not_not] at h2
          exact h2
      rw [if_neg (show ¬ (p < pre.length ∨ z.length ≤ p) by omega)]
      by_cases hU : U ≤ p
      · rw [if_pos hU]
        simp only [runIdeal]
        have hlen : (z.take U).length = U := by simp; omega
        rw [hlen]
        refine ⟨⟨⟨z, hzZ, by omega, le_rfl, fun i hi => (hmatch i (by omega)).2⟩, fun π' h => ?_⟩, ?_⟩
        · obtain ⟨_, _, _, h3, _⟩ := h; exact h3
        · intro i hi
          rw [List.getElem?_take_of_lt hi]; exact (hmatch i (by omega)).2
      · rw [if_neg hU]
        simp only [runIdeal, idealAns]
        have hpU : p < U := by omega
        have hdiff : z[p]? ≠ some (u p) := by
          rcases hpd with h | h
          · omega
          · exact h
        have hl : (z.take p ++ [u p]).length = p + 1 := by simp; omega
        have hget := pre_get z u p (fun i hi => (hmatch i hi).2) (by omega)
        by_cases hex2 : ∃ z' ∈ Z, (z.take p ++ [u p]) <+: z'
        · simp only [hex2, if_true]
          have hne' : (sub Z (z.take p ++ [u p])).Nonempty := by
            obtain ⟨z', hz'Z, hpf⟩ := hex2
            exact ⟨z', mem_sub.2 ⟨hz'Z, (List.prefix_iff_eq_take.1 hpf).symm⟩⟩
          refine ih _ (by omega) (fun i hi => hget i (by omega)) hne' ?_
          have hsubset : sub Z (z.take p ++ [u p]) ⊆
              (sub Z pre).filter (fun z' => z'.take p = z.take p ∧ z'[p]? = some (u p)) := by
            intro z' hz'
            obtain ⟨hZ, ht⟩ := mem_sub.1 hz'
            rw [hl] at ht
            have h1 : z'.take p = z.take p := by
              rw [← take_take_le (l := z') (Nat.le_succ p), ht,
                List.take_append_of_le_length (by simp; omega), take_take_le le_rfl]
            refine Finset.mem_filter.2 ⟨mem_sub.2 ⟨hZ, ?_⟩, h1, ?_⟩
            · rw [← take_take_le (l := z') (a := pre.length) (b := p) hp0, h1,
                take_take_le hp0, hzt]
            · rw [← List.getElem?_take_of_lt (Nat.lt_succ_self p), ht]
              exact hget p (Nat.lt_succ_self p)
          have h2 := hH.2.2 p hp0 (u p) hdiff
          have h3 := Finset.card_le_card hsubset
          have h4 : (Finset.filter (fun z' => z'.take p = z.take p) (sub Z pre)).card ≤
              (sub Z pre).card := Finset.card_le_card (Finset.filter_subset _ _)
          have hpos := Finset.card_pos.2 hne'
          have h5 : (sub Z (z.take p ++ [u p])).card * 2 ≤ (sub Z pre).card := by omega
          have h6 := Nat.log_mul_base (b := 2) (n := (sub Z (z.take p ++ [u p])).card)
            (by norm_num) (by omega)
          have h7 := Nat.log_mono_right (b := 2) h5
          omega
        · simp only [hex2, if_false, runIdeal]
          have hlen : (z.take p).length = p := by simp; omega
          rw [hlen]
          refine ⟨⟨⟨z, hzZ, by omega, by omega, fun i hi => (hmatch i hi).2⟩, fun π' h => ?_⟩, ?_⟩
          · obtain ⟨z'', hz''Z, h1, h2, h3⟩ := h
            by_contra hlt
            apply hex2
            refine ⟨z'', hz''Z, ?_⟩
            rw [List.prefix_iff_getElem?]
            intro i hi
            rw [hl] at hi
            have e : (z.take p ++ [u p])[i]? = some (z.take p ++ [u p])[i] :=
              List.getElem?_eq_getElem (by rw [hl]; exact hi)
            have heq := Option.some.inj (e.symm.trans (hget i hi))
            rw [heq]; exact h3 i (by omega)
          · intro i hi
            rw [List.getElem?_take_of_lt hi]; exact (hmatch i hi).2
    · rw [ideal_fd_none u U z pre.length hex]
      dsimp only
      simp only [runIdeal]
      have hall : ∀ i < z.length, i < U ∧ z[i]? = some (u i) := by
        intro i hi
        by_cases h : i < pre.length
        · exact ⟨by omega, hzpre i h⟩
        · have h2 : ¬ IsDiff u U z i := fun hd => hex ⟨i, by omega, hi, hd⟩
          simp only [IsDiff, not_or, not_le, not_not] at h2
          exact h2
      have hzU : z.length ≤ U := by
        by_contra h
        exact absurd (hall U (by omega)).1 (lt_irrefl _)
      refine ⟨⟨⟨z, hzZ, le_rfl, hzU, fun i hi => (hall i hi).2⟩, fun π' h => ?_⟩,
        fun i hi => (hall i hi).2⟩
      obtain ⟨z'', hz''Z, h1, h2, h3⟩ := h
      by_contra hlt
      have hpf : z <+: z'' := by
        rw [List.prefix_iff_getElem?]
        intro i hi
        have e : z[i]? = some z[i] := List.getElem?_eq_getElem hi
        have heq := Option.some.inj (e.symm.trans (hall i hi).2)
        rw [heq]; exact h3 i (by omega)
      have hz''S : z'' ∈ sub Z pre := by
        refine mem_sub.2 ⟨hz''Z, ?_⟩
        obtain ⟨t, ht⟩ := hpf
        rw [← ht, List.take_append_of_le_length hp0z, hzt]
      have := hH.2.1 z'' hz''S hpf
      rw [this] at h1
      omega

/-- The longest match of `u` against `Z` is found by `walkProg`, and the answer is the matched prefix. -/
theorem walk_correct {β : Type} {Z : Finset (List β)} (hZ : Z.Nonempty) (u : ℕ → β) (U : ℕ) :
    IsMatchLen Z u U (runIdeal (idealAns u U) (walkProg Z U)).length ∧
      ∀ i < (runIdeal (idealAns u U) (walkProg Z U)).length,
        (runIdeal (idealAns u U) (walkProg Z U))[i]? = some (u i) := by
  have hsub : sub Z [] = Z := by ext z; simp [mem_sub]
  refine walk_ok Z u U _ [] (by simp) (by simp) (by rw [hsub]; exact hZ) (by rw [hsub])

theorem IdealCost.mono' {β α : Type} {p : Prog (FDQ β) (FDR β) α} {n : ℕ}
    (h : IdealCost p n) : ∀ m, n ≤ m → IdealCost p m := by
  induction h with
  | pure a n => intro m _; exact IdealCost.pure a m
  | query q k n hq hk ih =>
    intro m hm
    exact IdealCost.query q k m (fun r => le_trans (hq r) hm) (fun r => ih r _ (by omega))

/-- Cauchy-Schwarz for integer square roots. -/
theorem cs_nat (f g r s t : ℕ) (hs : s * s ≤ g) (ht : t * t ≤ f * (r - g)) (hg : g ≤ r) :
    (s + t) * (s + t) ≤ (f + 1) * r := by
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · have : t = 0 := by simp at ht; exact ht
    subst this; simp; nlinarith
  · obtain ⟨R, rfl⟩ : ∃ R, r = g + R := ⟨r - g, by omega⟩
    simp only [Nat.add_sub_cancel_left] at ht
    have key : f * ((s + t) * (s + t)) ≤ f * ((f + 1) * (g + R)) := by
      zify at *
      have h1 : (f:ℤ) * ((s + t) * (s + t)) ≤ (f + 1) * (f * (s * s) + t * t) := by
        nlinarith [sq_nonneg ((t : ℤ) - f * s)]
      have h2 : ((f:ℤ) + 1) * (f * (s * s) + t * t) ≤ (f + 1) * (f * g + f * R) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
      nlinarith
    exact Nat.le_of_mul_le_mul_left key hf

theorem label_len (Z : Finset (List β)) (h : ℕ) (hh : ∀ z ∈ Z, z.length ≤ h) (pre : List β) :
    (label Z pre).length ≤ h := by
  unfold label
  split_ifs with hx
  · exact hh _ (mem_sub.1 (Classical.choose_spec hx).1).1
  · simp

theorem walk_cost_aux (Z : Finset (List β)) (U h : ℕ) (hh : ∀ z ∈ Z, z.length ≤ h) :
    ∀ f (pre : List β),
      IdealCost (walk Z U f pre) (2 * f + Nat.sqrt (f * (h - pre.length))) := by
  intro f
  induction f with
  | zero => intro pre; simp only [walk]; exact IdealCost.pure _ _
  | succ f ih =>
    intro pre
    have hzl := label_len Z h hh pre
    simp only [walk]
    set z := label Z pre with hzdef
    set B := 2 * (f + 1) + Nat.sqrt ((f + 1) * (h - pre.length)) with hB
    have hrt : ∀ m, m ≤ h - pre.length → rt m ≤ B := by
      intro m hm
      have : Nat.sqrt m ≤ Nat.sqrt ((f + 1) * (h - pre.length)) :=
        Nat.sqrt_le_sqrt (le_trans hm (Nat.le_mul_of_pos_left _ (by omega)))
      simp only [rt, hB]; omega
    refine IdealCost.query _ _ _ ?_ ?_
    · intro r
      cases r with
      | none => simp only [fdCost]; exact hrt _ (by omega)
      | some p => simp only [fdCost]; exact hrt _ (le_trans (min_le_right _ _) (by omega))
    · intro r
      cases r with
      | none => exact IdealCost.pure _ _
      | some p =>
        dsimp only
        by_cases h1 : p < pre.length ∨ z.length ≤ p
        · simp only [h1, if_true]; exact IdealCost.pure _ _
        · simp only [h1, if_false]
          by_cases hU : U ≤ p
          · simp only [hU, if_true]; exact IdealCost.pure _ _
          · simp only [hU, if_false]
            have hp0 : pre.length ≤ p := by omega
            have hpz : p < z.length := by omega
            have hg : min (p + 1 - pre.length) (z.length - pre.length) = p + 1 - pre.length := by
              omega
            have hcost : fdCost (FDQ.fd z pre.length) (some p) = Nat.sqrt (p + 1 - pre.length) + 1 := by
              simp only [fdCost, rt, hg]
            rw [hcost]
            refine IdealCost.query _ _ _ ?_ ?_
            · intro (c : β)
              have := Nat.sqrt_le_sqrt (le_trans (show p + 1 - pre.length ≤ h - pre.length by omega)
                (Nat.le_mul_of_pos_left (h - pre.length) (by omega : 0 < f + 1)))
              simp only [fdCost]; omega
            · intro (c : β)
              simp only [fdCost]
              by_cases hx : ∃ z' ∈ Z, (z.take p ++ [c]) <+: z'
              · simp only [hx, if_true]
                refine IdealCost.mono' (ih _) _ ?_
                have hl : (z.take p ++ [c]).length = p + 1 := by simp; omega
                rw [hl]
                set g := p + 1 - pre.length with hgdef
                have e : h - (p + 1) = h - pre.length - g := by omega
                rw [e]
                have hs := Nat.sqrt_le_self g
                have h2 := cs_nat f g (h - pre.length) (Nat.sqrt g) (Nat.sqrt (f * (h - pre.length - g)))
                  (Nat.sqrt_le g) (Nat.sqrt_le _) (by omega)
                have h3 := Nat.le_sqrt.2 h2
                simp only [hB] at *
                omega
              · simp only [hx, if_false]; exact IdealCost.pure _ _

/-- Cost of the trie walk: at most `⌊log₂ |Z|⌋ + 1` rounds, with gaps adding up to at most `h`. -/
theorem walk_cost {β : Type} {Z : Finset (List β)} (hZ : Z.Nonempty) (U h : ℕ)
    (hh : ∀ z ∈ Z, z.length ≤ h) :
    IdealCost (walkProg Z U) (2 * (Nat.log 2 Z.card + 1) + Nat.sqrt ((Nat.log 2 Z.card + 1) * h)) := by
  have := walk_cost_aux Z U h hh (Nat.log 2 Z.card + 1) []
  simpa [walkProg] using this

end DictMatch
