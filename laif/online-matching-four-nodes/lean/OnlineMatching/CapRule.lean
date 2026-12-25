import OnlineMatching.Model
import OnlineMatching.FourNodes

/-!
# Four nodes: the value `2/3` is attained (the cap rule)

The cap rule gives each new edge `uv` the value `min (1 - load u) (1 - load v) (2/3)`. We work in thirds
with natural numbers: `capStep` is `3 * x_e`. The finite check is that on every sequence of distinct edges of the
complete graph on the four nodes `0,1,2,3` (1957 sequences, listed by `allSeqs4`) the total value is at least
`2/3` of the maximum matching size. It is run by kernel evaluation (`decide +kernel`), which adds no axiom.
Together with `n4_bound` this gives the exact value `2/3` for the four-node game.
-/

namespace OnlineMatching

/-- The six edges of the complete graph on the nodes `0,1,2,3`. -/
def edges4 : List Edge := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- State of the cap rule in thirds: the load of every node and the total value. -/
abbrev CapState := (ℕ → ℕ) × ℕ

/-- The value (in thirds) the cap rule gives to the new edge `e`. -/
def capStep (l : ℕ → ℕ) (e : Edge) : ℕ := min (3 - l e.1) (min (3 - l e.2) 2)

/-- The loads after giving `x` thirds to the edge `e`. -/
def bump (l : ℕ → ℕ) (e : Edge) (x : ℕ) : ℕ → ℕ :=
  fun v => l v + if e.1 = v ∨ e.2 = v then x else 0

/-- Run the cap rule along `s`. -/
def capRun (s : List Edge) : CapState :=
  s.foldl (fun st e => (bump st.1 e (capStep st.1 e), st.2 + capStep st.1 e)) (fun _ => 0, 0)

/-- All sequences of distinct edges of `edges4`, by length. -/
def ext (L : List (List Edge)) : List (List Edge) :=
  L.flatMap fun s => (edges4.filter fun e => e ∉ s).map fun e => s ++ [e]

def layer : ℕ → List (List Edge)
  | 0 => [[]]
  | k + 1 => ext (layer k)

/-- Every sequence of distinct edges of the complete graph on four nodes (1957 of them). -/
def allSeqs4 : List (List Edge) := (List.range 7).flatMap layer

theorem layer_complete : ∀ (n : ℕ) (s : List Edge), s.length = n → s.Nodup →
    (∀ e ∈ s, e ∈ edges4) → s ∈ layer n
  | 0, s, hl, _, _ => by
      have : s = [] := List.length_eq_zero_iff.mp hl
      subst this
      simp [layer]
  | n + 1, s, hl, hn, he => by
      rcases List.eq_nil_or_concat s with h | ⟨t, e, rfl⟩
      · subst h; simp at hl
      · have htl : t.length = n := by simpa using hl
        have hn' : t.Nodup ∧ e ∉ t := by
          rw [List.concat_eq_append] at hn
          have h := List.nodup_append.mp hn
          refine ⟨h.1, fun hm => ?_⟩
          first
          | exact h.2.2 hm (by simp)
          | exact h.2.2 e hm e (by simp) rfl
        have ht : ∀ x ∈ t, x ∈ edges4 := fun x hx => he x (by simp [hx])
        have ih := layer_complete n t htl hn'.1 ht
        have hen : e ∈ edges4 := he e (by simp)
        simp only [layer, ext, List.mem_flatMap, List.mem_map, List.mem_filter]
        exact ⟨t, ih, e, ⟨hen, by simpa using hn'.2⟩, by simp⟩

theorem allSeqs4_complete (s : List Edge) (hn : s.Nodup) (he : ∀ e ∈ s, e ∈ edges4) :
    s ∈ allSeqs4 := by
  have hsub : s ⊆ edges4 := fun e h => he e h
  have hlen : s.length ≤ edges4.length := (List.subperm_of_subset hn hsub).length_le
  have h6 : edges4.length = 6 := by decide
  unfold allSeqs4
  rw [List.mem_flatMap]
  exact ⟨s.length, by rw [List.mem_range]; omega, layer_complete _ s rfl hn he⟩

/-! ### The cap rule as a real algorithm -/

/-- The cap rule as an algorithm of the model of `Model.lean`. -/
noncomputable def capAlg : Alg := fun p =>
  match p.getLast? with
  | none => 0
  | some e => (capStep (capRun p.dropLast).1 e : ℝ) / 3

theorem length_prefixes (s : List Edge) : (prefixes s).length = s.length := by
  simp [prefixes]

theorem prefixes_concat (s : List Edge) (e : Edge) :
    prefixes (s ++ [e]) = prefixes s ++ [s ++ [e]] := by
  unfold prefixes
  rw [List.length_append, List.length_singleton, List.range_succ, List.map_append]
  congr 1
  · apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    rw [List.take_append_of_le_length (by omega)]
  · simp [List.take_append]

theorem capAlg_concat (s : List Edge) (e : Edge) :
    capAlg (s ++ [e]) = (capStep (capRun s).1 e : ℝ) / 3 := by
  simp [capAlg]

theorem capRun_concat (s : List Edge) (e : Edge) :
    capRun (s ++ [e]) =
      (bump (capRun s).1 e (capStep (capRun s).1 e), (capRun s).2 + capStep (capRun s).1 e) := by
  simp [capRun, List.foldl_append]

theorem algValue_cap (s : List Edge) : algValue capAlg s = ((capRun s).2 : ℝ) / 3 := by
  induction s using List.reverseRecOn with
  | nil => simp [algValue, prefixes, capRun]
  | append_singleton s e ih =>
      rw [algValue, prefixes_concat, List.map_append, List.sum_append, ← algValue, ih,
        capRun_concat]
      simp [capAlg_concat]
      ring

theorem load_cap (s : List Edge) (v : ℕ) : load capAlg s v = ((capRun s).1 v : ℝ) / 3 := by
  induction s using List.reverseRecOn with
  | nil => simp [load, prefixes, capRun]
  | append_singleton s e ih =>
      have hz : (s ++ [e]).zip (prefixes (s ++ [e])) = s.zip (prefixes s) ++ [(e, s ++ [e])] := by
        rw [prefixes_concat, List.zip_append (by rw [length_prefixes])]
        rfl
      rw [load, hz, List.map_append, List.sum_append, ← load, ih, capRun_concat]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, capAlg_concat, bump,
        touches]
      by_cases h : e.1 = v ∨ e.2 = v
      · simp [h]
        ring
      · simp [h]

theorem cap_le_three (s : List Edge) (v : ℕ) : (capRun s).1 v ≤ 3 := by
  induction s using List.reverseRecOn generalizing v with
  | nil => simp [capRun]
  | append_singleton s e ih =>
      rw [capRun_concat]
      simp only [bump, capStep]
      have h1 := ih e.1
      have h2 := ih e.2
      have h3 := ih v
      by_cases h : e.1 = v ∨ e.2 = v
      · simp only [h, if_true]
        rcases h with h | h
        · subst h; omega
        · subst h; omega
      · simp only [h, if_false]; omega

/-- The finite check, by kernel evaluation: on all 1957 sequences the cap rule collects at least `2/3` of the
maximum matching. -/
theorem cap_check : ∀ s ∈ allSeqs4, 2 * matchingNumber s ≤ (capRun s).2 := by
  decide +kernel

theorem capAlg_competitive : Competitive capAlg (2 / 3) allSeqs4 where
  nonneg := by
    intro p
    unfold capAlg
    split
    · exact le_refl _
    · positivity
  capacity := by
    intro s _ v
    rw [load_cap]
    have : ((capRun s).1 v : ℝ) ≤ 3 := by exact_mod_cast cap_le_three s v
    linarith
  ratio := by
    intro s hs
    rw [algValue_cap]
    have h := cap_check s hs
    have h' : (2 : ℝ) * (matchingNumber s : ℝ) ≤ ((capRun s).2 : ℝ) := by exact_mod_cast h
    linarith

theorem T4_sub : ∀ s ∈ T4, s ∈ allSeqs4 := by
  intro s hs
  simp only [T4, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact allSeqs4_complete _ (by decide) (by decide)
  · exact allSeqs4_complete _ (by decide) (by decide)

/-- The value of the four-node game is exactly `2/3`: the cap rule attains it on all sequences, and no
algorithm beats it on the two-stop menu `T4`. -/
theorem c4_exact :
    (∃ A : Alg, Competitive A (2 / 3) allSeqs4) ∧
    (∀ (A : Alg) (c : ℝ), Competitive A c allSeqs4 → c ≤ 2 / 3) := by
  refine ⟨⟨capAlg, capAlg_competitive⟩, ?_⟩
  intro A c h
  exact n4_bound A c ⟨h.nonneg, fun s hs => h.capacity s (T4_sub s hs),
    fun s hs => h.ratio s (T4_sub s hs)⟩

/-- Non-vacuity: the family `allSeqs4` contains sequences with maximum matching size 1 and 2, so the
bound `2/3` of `c4_exact` is not decided by a trivial menu. -/
theorem c4_nonvacuous :
    (∃ s ∈ allSeqs4, matchingNumber s = 1) ∧ (∃ s ∈ allSeqs4, matchingNumber s = 2) :=
  ⟨⟨S4a, T4_sub S4a (by simp [T4]), by decide⟩, ⟨S4b, T4_sub S4b (by simp [T4]), by decide⟩⟩

end OnlineMatching
