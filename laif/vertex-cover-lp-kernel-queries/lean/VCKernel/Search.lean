import VCKernel.Prim

/-!
# The programs for steps 4 and 6 and their analysis

`phase1` is the first phase of the alternating search, `bfs` the second phase (a worklist search by
fuel), `readPairs` queries a list of pairs.
-/

namespace VCKernel

open QueryModel QueryModel.Prog
open scoped Classical ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

variable {V : Type} [Fintype V]

/-- Programs over the query alphabet. -/
abbrev QProg (V : Type) (α : Type) := Prog (Query V) (Ans V) α

/-- First phase: for each matched right vertex `w` in the list, search `U` for a neighbour. -/
noncomputable def phase1 (U : Finset V) (m : ℕ) : List V → Finset V → QProg V (Finset V)
  | [], acc => Prog.pure acc
  | w :: ws, acc => Prog.query (Query.search U w m) fun r =>
      phase1 U m ws (if r.isSome then insert w acc else acc)

/-- Second phase: a worklist search. For the left vertex `u` at the head of the queue, find all matched
right vertices not yet added that are adjacent to `u`; add them and queue their partners. The cost of the
search, `c √(N (t + 1)) log m` with `t` the number of accepted elements, is charged afterwards. -/
noncomputable def bfs (c : ℕ) (M : Finset (V × V)) (m : ℕ) :
    ℕ → Finset V → List V → QProg V (Finset V)
  | 0, added, _ => Prog.pure added
  | _ + 1, added, [] => Prog.pure added
  | f + 1, added, u :: q =>
    Prog.query (Query.findAll (rm M \ added) u m) fun T =>
      Prog.query (Query.charge (c * (Nat.sqrt ((rm M \ added).card * ((T ∩ (rm M \ added)).card + 1)) + 1)
          * (Nat.log 2 m + 1))) fun _ =>
        bfs c M m f (added ∪ T ∩ (rm M \ added)) (q ++ (T ∩ (rm M \ added)).toList.map (ptn M))

/-- Query a list of pairs and collect those that are edges. -/
noncomputable def readPairs : List (V × V) → Finset (V × V) → QProg V (Finset (V × V))
  | [], acc => Prog.pure acc
  | e :: es, acc => Prog.query (Query.adj e.1 e.2) fun r =>
      readPairs es (if r = true then insert e acc else acc)

/-! ## Failure analysis -/

theorem phase1_safe (adj : V → V → Prop) (U : Finset V) (m : ℕ) :
    ∀ (ws : List V) (acc : Finset V),
      SafeW (good adj) qδ (fun Z => Z = acc ∪ ws.toFinset.filter (fun w => ∃ v ∈ U, adj w v))
        (phase1 U m ws acc) (ws.length * (m : ℝ≥0∞)⁻¹) := by
  intro ws
  induction ws with
  | nil =>
    intro acc
    exact SafeW.pure acc (by simp) _
  | cons w ws ih =>
    intro acc
    refine SafeW.query (Query.search U w m) _ _ (ws.length * (m : ℝ≥0∞)⁻¹) ?_ ?_
    · simp only [qδ, List.length_cons]
      push_cast
      rw [add_mul, one_mul, add_comm]
    · intro r hr
      refine (ih _).imp ?_
      intro Z hZ
      rw [hZ]
      obtain ⟨h1, h2⟩ := hr
      have key : (r.isSome = true) ↔ ∃ v ∈ U, adj w v := by
        constructor
        · intro h
          cases r with
          | none => simp at h
          | some v => exact ⟨v, (h1 v rfl).1, (h1 v rfl).2⟩
        · intro h
          cases r with
          | none => exact absurd rfl (h2 h)
          | some v => rfl
      ext z
      simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset, List.mem_cons]
      by_cases hp : ∃ v ∈ U, adj w v
      · have : r.isSome = true := key.2 hp
        simp only [this, if_true, Finset.mem_insert]
        constructor
        · rintro ((rfl | h) | ⟨h, h'⟩)
          · exact Or.inr ⟨Or.inl rfl, hp⟩
          · exact Or.inl h
          · exact Or.inr ⟨Or.inr h, h'⟩
        · rintro (h | ⟨(rfl | h), h'⟩)
          · exact Or.inl (Or.inr h)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨h, h'⟩
      · have : ¬ r.isSome = true := fun h => hp (key.1 h)
        simp only [this, if_false]
        constructor
        · rintro (h | ⟨h, h'⟩)
          · exact Or.inl h
          · exact Or.inr ⟨Or.inr h, h'⟩
        · rintro (h | ⟨(rfl | h), h'⟩)
          · exact Or.inl h
          · exact absurd h' (by simpa using hp)
          · exact Or.inr ⟨h, h'⟩

theorem readPairs_safe (adj : V → V → Prop) :
    ∀ (es : List (V × V)) (acc : Finset (V × V)),
      SafeW (good adj) qδ (fun E => E = acc ∪ es.toFinset.filter (fun e => adj e.1 e.2))
        (readPairs es acc) 0 := by
  intro es
  induction es with
  | nil =>
    intro acc
    exact SafeW.pure acc (by simp) _
  | cons e es ih =>
    intro acc
    refine SafeW.query (Query.adj e.1 e.2) _ _ 0 (by simp [qδ]) ?_
    intro r hr
    refine (ih _).imp ?_
    intro E hE
    rw [hE]
    have hr' : r = decide (adj e.1 e.2) := hr
    subst hr'
    ext z
    simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset, List.mem_cons]
    by_cases hp : adj e.1 e.2
    · simp only [decide_eq_true hp, if_true, Finset.mem_insert]
      constructor
      · rintro ((rfl | h) | ⟨h, h'⟩)
        · exact Or.inr ⟨Or.inl rfl, hp⟩
        · exact Or.inl h
        · exact Or.inr ⟨Or.inr h, h'⟩
      · rintro (h | ⟨(rfl | h), h'⟩)
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨h, h'⟩
    · simp only [decide_eq_false hp, Bool.false_eq_true, if_false]
      constructor
      · rintro (h | ⟨h, h'⟩)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inr h, h'⟩
      · rintro (h | ⟨(rfl | h), h'⟩)
        · exact Or.inl h
        · exact absurd h' hp
        · exact Or.inr ⟨h, h'⟩


/-! ## The worklist search: invariant and failure analysis -/

/-- Result of the second phase on a good path. -/
structure BPost (adj : V → V → Prop) (M : Finset (V × V)) (base₀ Z : Finset V) : Prop where
  sub : Z ⊆ rm M
  base : base₀ ⊆ Z
  closed : ∀ w ∈ Z, ∀ w' ∈ rm M, adj (ptn M w) w' → w' ∈ Z
  least : ∀ S : Finset V, base₀ ⊆ S → (∀ w₀ ∈ S, ∀ w ∈ rm M, adj (ptn M w₀) w → w ∈ S) → Z ⊆ S

/-- Loop invariant of the worklist search. -/
structure BInv (adj : V → V → Prop) (M : Finset (V × V)) (base₀ : Finset V) (fuel : ℕ)
    (added : Finset V) (queue : List V) : Prop where
  sub : added ⊆ rm M
  base : base₀ ⊆ added
  proc : ∀ w ∈ added, ptn M w ∈ queue ∨ ∀ w' ∈ rm M, adj (ptn M w) w' → w' ∈ added
  qsrc : ∀ u ∈ queue, ∃ w ∈ added, ptn M w = u
  fuel : queue.length + (rm M \ added).card ≤ fuel
  least : ∀ S : Finset V, base₀ ⊆ S → (∀ w₀ ∈ S, ∀ w ∈ rm M, adj (ptn M w₀) w → w ∈ S) → added ⊆ S

theorem BInv.finish {adj : V → V → Prop} {M : Finset (V × V)} {base₀ : Finset V} {fuel : ℕ}
    {added : Finset V} (h : BInv adj M base₀ fuel added []) : BPost adj M base₀ added :=
  ⟨h.sub, h.base, fun w hw w' hw' ha => by
    rcases h.proc w hw with h1 | h1
    · simp at h1
    · exact h1 w' hw' ha, h.least⟩

theorem BInv.step {adj : V → V → Prop} {M : Finset (V × V)} {base₀ : Finset V} {f : ℕ}
    {added : Finset V} {u : V} {q : List V} (hI : BInv adj M base₀ (f + 1) added (u :: q))
    (T : Finset V) (hT : T = (rm M \ added).filter (adj u)) :
    BInv adj M base₀ f (added ∪ T) (q ++ T.toList.map (ptn M)) := by
  have hmemT : ∀ w, w ∈ T ↔ (w ∈ rm M ∧ w ∉ added) ∧ adj u w := by
    intro w; rw [hT]; simp
  have hTsub : T ⊆ rm M \ added := by
    intro w hw; exact ((hmemT w).1 hw).1 |> fun h => Finset.mem_sdiff.2 h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.union_subset hI.sub (fun w hw => (Finset.mem_sdiff.1 (hTsub hw)).1)
  · exact hI.base.trans Finset.subset_union_left
  · intro w hw
    rcases Finset.mem_union.1 hw with hw | hw
    · rcases hI.proc w hw with h | h
      · rcases List.mem_cons.1 h with h | h
        · right
          intro w' hw' hadj
          by_cases hw'a : w' ∈ added
          · exact Finset.mem_union_left _ hw'a
          · exact Finset.mem_union_right _ ((hmemT w').2 ⟨⟨hw', hw'a⟩, by rwa [h] at hadj⟩)
        · exact Or.inl (List.mem_append_left _ h)
      · right
        intro w' hw' hadj
        exact Finset.mem_union_left _ (h w' hw' hadj)
    · exact Or.inl (List.mem_append_right _ (List.mem_map.2 ⟨w, Finset.mem_toList.2 hw, rfl⟩))
  · intro u' hu'
    rcases List.mem_append.1 hu' with h | h
    · obtain ⟨w, hw, hp⟩ := hI.qsrc u' (List.mem_cons_of_mem _ h)
      exact ⟨w, Finset.mem_union_left _ hw, hp⟩
    · obtain ⟨w, hw, hp⟩ := List.mem_map.1 h
      exact ⟨w, Finset.mem_union_right _ (Finset.mem_toList.1 hw), hp⟩
  · have e : rm M \ (added ∪ T) = (rm M \ added) \ T := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
    have e2 := Finset.card_sdiff_add_card_eq_card hTsub
    have := hI.fuel
    simp only [List.length_cons] at this
    rw [e]
    simp only [List.length_append, List.length_map, Finset.length_toList]
    omega
  · intro S hS1 hS2
    refine Finset.union_subset (hI.least S hS1 hS2) ?_
    intro w hw
    obtain ⟨⟨hwr, _⟩, hadj⟩ := (hmemT w).1 hw
    obtain ⟨w₀, hw₀, hp⟩ := hI.qsrc u (List.mem_cons_self)
    exact hS2 w₀ (hI.least S hS1 hS2 hw₀) w hwr (by rw [hp]; exact hadj)

theorem bfs_safe (adj : V → V → Prop) (c : ℕ) (M : Finset (V × V)) (m : ℕ) (base₀ : Finset V) :
    ∀ (fuel : ℕ) (added : Finset V) (queue : List V), BInv adj M base₀ fuel added queue →
      SafeW (good adj) qδ (BPost adj M base₀) (bfs c M m fuel added queue)
        (fuel * (m : ℝ≥0∞)⁻¹) := by
  intro fuel
  induction fuel with
  | zero =>
    intro added queue hI
    cases queue with
    | nil => rw [bfs]; exact SafeW.pure _ hI.finish _
    | cons u q => have := hI.fuel; simp at this
  | succ f ih =>
    intro added queue hI
    cases queue with
    | nil => rw [bfs]; exact SafeW.pure _ hI.finish _
    | cons u q =>
      rw [bfs]
      refine SafeW.query (Query.findAll (rm M \ added) u m) _ _ (f * (m : ℝ≥0∞)⁻¹) ?_ ?_
      · simp only [qδ]; push_cast; rw [add_mul, one_mul, add_comm]
      · intro T hT
        have hT' : T = (rm M \ added).filter (adj u) := hT
        have hTT : T ∩ (rm M \ added) = T := Finset.inter_eq_left.2 (hT' ▸ Finset.filter_subset _ _)
        simp only [hTT]
        refine SafeW.query (Query.charge _) _ _ (f * (m : ℝ≥0∞)⁻¹) (by simp [qδ]) ?_
        intro _ _
        exact ih _ _ (hI.step T hT')


/-! ## Cost analysis (worst case over all answers) -/

theorem phase1_cost (c n : ℕ) (U : Finset V) (m : ℕ) :
    ∀ (ws : List V) (acc : Finset V),
      CostLE (qcost c n) (phase1 U m ws acc)
        (ws.length * (c * (Nat.sqrt U.card + 1) * (Nat.log 2 m + 1))) := by
  intro ws
  induction ws with
  | nil => intro acc; rw [phase1]; exact CostLE.pure _ _
  | cons w ws ih =>
    intro acc
    rw [phase1]
    refine CostLE.query _ _ _ ?_ ?_
    · simp only [qcost, List.length_cons]; nlinarith [Nat.zero_le (c * (Nat.sqrt U.card + 1) * (Nat.log 2 m + 1))]
    · intro r
      have e : (ws.length + 1) * (c * (Nat.sqrt U.card + 1) * (Nat.log 2 m + 1)) -
          qcost c n (Query.search U w m) = ws.length * (c * (Nat.sqrt U.card + 1) * (Nat.log 2 m + 1)) := by
        simp only [qcost]; rw [Nat.succ_mul]; omega
      simp only [List.length_cons]
      rw [e]
      exact ih _

theorem readPairs_cost (c n : ℕ) :
    ∀ (es : List (V × V)) (acc : Finset (V × V)),
      CostLE (qcost c n) (readPairs es acc) es.length := by
  intro es
  induction es with
  | nil => intro acc; rw [readPairs]; exact CostLE.pure _ _
  | cons e es ih =>
    intro acc
    rw [readPairs]
    refine CostLE.query _ _ _ (by simp [qcost]) ?_
    intro r
    simp only [qcost, List.length_cons, Nat.add_sub_cancel]
    exact ih _

theorem sqrt_step_le (N p t : ℕ) (hN : N ≤ p) :
    Nat.sqrt (N * (t + 1)) + 1 ≤ (Nat.sqrt p + 1) * (t + 1) := by
  have h1 : N * (t + 1) < ((Nat.sqrt p + 1) * (t + 1)) ^ 2 := by
    have : p < (Nat.sqrt p + 1) ^ 2 := Nat.lt_succ_sqrt' p
    calc N * (t + 1) ≤ p * (t + 1) := Nat.mul_le_mul_right _ hN
      _ < (Nat.sqrt p + 1) ^ 2 * (t + 1) := by
          apply Nat.mul_lt_mul_of_pos_right this (Nat.succ_pos t)
      _ ≤ (Nat.sqrt p + 1) ^ 2 * (t + 1) ^ 2 := by
          apply Nat.mul_le_mul_left; nlinarith
      _ = _ := by ring
  exact Nat.sqrt_lt'.2 h1

theorem bfs_cost (c n m p : ℕ) (M : Finset (V × V)) (hp : (rm M).card ≤ p) :
    ∀ (fuel : ℕ) (added : Finset V) (queue : List V),
      CostLE (qcost c n) (bfs c M m fuel added queue)
        (c * (Nat.sqrt p + 1) * (Nat.log 2 m + 1) * fuel +
          c * (Nat.sqrt p + 1) * (Nat.log 2 m + 1) * (rm M \ added).card) := by
  set α := c * (Nat.sqrt p + 1) * (Nat.log 2 m + 1) with hα
  clear_value α
  intro fuel
  induction fuel with
  | zero => intro added queue; rw [bfs]; exact CostLE.pure _ _
  | succ f ih =>
    intro added queue
    cases queue with
    | nil => rw [bfs]; exact CostLE.pure _ _
    | cons u q =>
      rw [bfs]
      refine CostLE.query _ _ _ (by simp [qcost]) ?_
      intro T
      simp only [qcost, Nat.sub_zero]
      generalize hT' : T ∩ (rm M \ added) = T'
      have hT'A : T' ⊆ rm M \ added := hT' ▸ Finset.inter_subset_right
      have hcard : (rm M \ (added ∪ T')).card + T'.card = (rm M \ added).card := by
        have e : rm M \ (added ∪ T') = (rm M \ added) \ T' := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
        rw [e]; exact Finset.card_sdiff_add_card_eq_card hT'A
      have hAp : (rm M \ added).card ≤ p := (Finset.card_le_card Finset.sdiff_subset).trans hp
      have hx : c * (Nat.sqrt ((rm M \ added).card * (T'.card + 1)) + 1) * (Nat.log 2 m + 1)
          ≤ α + α * T'.card := by
        have := sqrt_step_le (rm M \ added).card p T'.card hAp
        calc c * (Nat.sqrt ((rm M \ added).card * (T'.card + 1)) + 1) * (Nat.log 2 m + 1)
            ≤ c * ((Nat.sqrt p + 1) * (T'.card + 1)) * (Nat.log 2 m + 1) := by gcongr
          _ = α + α * T'.card := by rw [hα]; ring
      have hT'c : T'.card ≤ (rm M \ added).card := Finset.card_le_card hT'A
      have hαt : α * T'.card ≤ α * (rm M \ added).card := Nat.mul_le_mul_left α hT'c
      have hαe : α * (rm M \ added).card = α * (rm M \ (added ∪ T')).card + α * T'.card := by
        rw [← Nat.mul_add, hcard]
      refine CostLE.query _ _ _ ?_ ?_
      · simp only [qcost]; nlinarith
      · intro _
        refine CostLE.mono _ (ih (added ∪ T') (q ++ T'.toList.map (ptn M))) ?_
        simp only [qcost]
        apply Nat.le_sub_of_add_le
        nlinarith

end VCKernel
