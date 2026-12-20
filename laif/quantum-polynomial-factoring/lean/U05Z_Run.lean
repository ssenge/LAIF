import U05Z_BuildWf

/-!
# The trace of a run and the depth bound

The input of a run is the list of squarefree pieces, each given by the irreducible degrees of its factors.
The fast recursion runs the executable recursion on every piece with threshold `0`, the slow recursion runs it
on the degrees greater than `t`. The pair is a `U05CM.Trace`, and the levels of every tree of the run are empty
from generation `2 * log2 n + 1` on.
-/

namespace U05Z.Rec
open PolyFactor U05T1 U05CM

/-- The pieces of a run: nonempty lists of positive irreducible degrees of total at most `n`. -/
structure RunInput (n : ℕ) where
  pieces : List (List ℕ)
  ne : ∀ l ∈ pieces, l ≠ []
  pos : ∀ l ∈ pieces, ∀ x ∈ l, 0 < x
  sum_le : (pieces.map List.sum).sum ≤ n

theorem RunInput.sum_piece_le {n : ℕ} (I : RunInput n) {l : List ℕ} (hl : l ∈ I.pieces) : l.sum ≤ n :=
  (List.le_sum_of_mem (List.mem_map.2 ⟨l, hl, rfl⟩)).trans I.sum_le

theorem RunInput.one_le {n : ℕ} (I : RunInput n) {l : List ℕ} (hl : l ∈ I.pieces) : 1 ≤ n := by
  have hne := I.ne l hl
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l hne
  have h1 := I.pos l hl x hx
  have h2 := List.le_sum_of_mem hx
  have := I.sum_piece_le hl
  omega

theorem degSum_map_build (n : ℕ) (L : List (List ℕ)) :
    degSum (L.map (buildTree n)) = (L.map List.sum).sum := by
  induction L with
  | nil => simp [degSum]
  | cons l L ih =>
    simp only [List.map_cons, degSum, List.sum_cons] at ih ⊢
    rw [ih]
    simp [buildTree, build_degs]

/-- The roots of the slow recursion: the pieces restricted to the degrees greater than `t`, without empty ones. -/
def slowRoots (n t : ℕ) : List (List ℕ) → List RT
  | [] => []
  | l :: L =>
    (if l.filter (fun x => decide (t < x)) = [] then [] else [buildTree n (l.filter fun x => decide (t < x))]) ++
      slowRoots n t L

theorem filter_sum_le (t : ℕ) (l : List ℕ) : (l.filter fun x => decide (t < x)).sum ≤ l.sum := by
  have := (List.filter_append_perm (fun x => decide (t < x)) l).sum_eq
  rw [List.sum_append] at this
  omega

theorem slowRoots_mem {n t : ℕ} {T : RT} : ∀ {L : List (List ℕ)}, T ∈ slowRoots n t L →
    ∃ l ∈ L, (l.filter fun x => decide (t < x)) ≠ [] ∧ T = buildTree n (l.filter fun x => decide (t < x))
  | [], h => by simp [slowRoots] at h
  | l :: L, h => by
    simp only [slowRoots, List.mem_append] at h
    rcases h with h | h
    · by_cases hl : (l.filter fun x => decide (t < x)) = []
      · simp [hl] at h
      · simp only [hl, ite_false, List.mem_singleton] at h
        exact ⟨l, List.mem_cons_self, hl, h⟩
    · obtain ⟨l', hl', h1, h2⟩ := slowRoots_mem h
      exact ⟨l', List.mem_cons_of_mem _ hl', h1, h2⟩

theorem degSum_slowRoots_le (n t : ℕ) : ∀ L : List (List ℕ), degSum (slowRoots n t L) ≤ (L.map List.sum).sum
  | [] => by simp [slowRoots, degSum]
  | l :: L => by
    have ih := degSum_slowRoots_le n t L
    have hf := filter_sum_le t l
    simp only [slowRoots, degSum, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at ih ⊢
    by_cases hl : (l.filter fun x => decide (t < x)) = []
    · simp only [hl, ite_true, List.map_nil, List.sum_nil]; omega
    · simp only [hl, ite_false, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, buildTree, build_degs]
      omega

/-- The trace of a run on the pieces `I`, for any order bound `M` divisible by all the degrees. -/
def runTrace (n t M : ℕ) (I : RunInput n) (hM0 : 0 < M) (hM : ∀ l ∈ I.pieces, ∀ x ∈ l, x ∣ M) :
    Trace n t M where
  pieces := I.pieces.map List.sum
  positive := by
    intro m hm
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hm
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l (I.ne l hl)
    have := List.le_sum_of_mem hx
    have := I.pos l hl x hx
    omega
  sum_le := I.sum_le
  fast :=
    { roots := I.pieces.map (buildTree n)
      valid := by
        intro a ha
        obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
        exact build_wf n 0 _ 1 l ⟨one_pos, I.one_le hl, I.ne l hl, fun x hx => I.pos l hl x hx,
          I.sum_piece_le hl⟩
      total := by rw [degSum_map_build]; exact I.sum_le }
  slow :=
    { roots := slowRoots n t I.pieces
      valid := by
        intro a ha
        obtain ⟨l, hl, hne, rfl⟩ := slowRoots_mem ha
        refine build_wf n t _ 1 _ ⟨one_pos, I.one_le hl, hne, fun x hx => ?_,
          (filter_sum_le t l).trans (I.sum_piece_le hl)⟩
        simpa using (List.mem_filter.1 hx).2
      total := (degSum_slowRoots_le n t I.pieces).trans I.sum_le }
  order_pos := hM0
  divides := by
    intro a ha
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
    simp only [buildTree, build_d, pord]
    refine lcmList_dvd fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact (ord_dvd 1 x).trans (hM l hl x hx)

/-! ## The depth bound -/

/-- The nonempty levels among the first `N` generations of the tree `T`, as lists of degree lists. -/
def recLevels (T : RT) (N : ℕ) : List (List (List ℕ)) := (levels T N).filter fun lv => !lv.isEmpty

theorem count_range_le (P : ℕ → Bool) (D : ℕ) (hP : ∀ k, D ≤ k → P k = false) :
    ∀ N, ((List.range N).filter P).length ≤ D
  | 0 => by simp
  | N + 1 => by
    rw [List.range_succ, List.filter_append]
    by_cases hN : D ≤ N
    · simp [hP N hN, count_range_le P D hP N]
    · have := (List.length_filter_le P (List.range (N + 1)))
      rw [List.range_succ, List.filter_append] at this
      have h2 := List.length_filter_le P (List.range (N + 1))
      simp only [List.length_range] at h2
      rw [List.range_succ, List.filter_append, List.length_append] at h2
      simp only [List.length_append, List.length_range, List.length_cons, List.length_nil] at h2 ⊢
      omega

/-- **Depth bound (hdepth).** For a well-formed tree whose root lists degrees of total at most `n`, at most
`2 * log2 n + 1` of its generations are nonempty, however many generations are examined. -/
theorem recLevels_length_le {n t : ℕ} {T : RT} (hT : Wf n t T) (hroot : T.degs.sum ≤ n) (N : ℕ) :
    (recLevels T N).length ≤ 2 * Nat.log 2 n + 1 := by
  have key : ((List.range N).filter fun k => !(levelAt k [T]).isEmpty).length ≤ 2 * Nat.log 2 n + 1 :=
    count_range_le _ _ (fun k hk => by
      have := levels_cover hT hroot k hk
      simp [this]) N
  have e : recLevels T N = ((List.range N).filter fun k => !(levelAt k [T]).isEmpty).map
      fun k => (levelAt k [T]).map RT.degs := by
    unfold recLevels levels
    rw [List.filter_map]
    congr 1
    simp [Function.comp_def, List.isEmpty_iff]
  rw [e, List.length_map]
  exact key

/-- No generation is lost: the levels from `2 * log2 n + 1` on are empty. -/
theorem recLevels_complete {n t : ℕ} {T : RT} (hT : Wf n t T) (hroot : T.degs.sum ≤ n) :
    ∀ k, 2 * Nat.log 2 n + 1 ≤ k → levelAt k [T] = [] := levels_cover hT hroot

/-- Every level of the run is a valid level of the cost model. -/
theorem recLevels_valid {n t : ℕ} {T : RT} (hT : Wf n t T) (hroot : T.degs.sum ≤ n) (N : ℕ) :
    ∀ lv ∈ recLevels T N, ValidLevel n t lv := by
  intro lv hlv
  exact levels_valid hT hroot N lv (List.mem_filter.1 hlv).1

end U05Z.Rec
