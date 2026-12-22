import U05V2_Chain

namespace U05V2
open scoped ENNReal
open U05W3 U05CM PolyFactor U05C2

/-- Nonnegativity of the priced primitives that enter the fast stage and the fallback. -/
def CostsNonneg (P : Prims) (A : Small) {n t M : ℕ} (R : Trace n t M) (L : ℝ) : Prop :=
  (∀ m, 0 ≤ P.Cord m (bits n) L) ∧ (∀ m, 0 ≤ P.Cstep m (bits n) L) ∧ 0 ≤ P.Csq n L ∧
    0 ≤ slowCost P A R L

theorem node_nonneg {P : Prims} {n : ℕ} {L : ℝ} (h1 : ∀ m, 0 ≤ P.Cord m (bits n) L)
    (h2 : ∀ m, 0 ≤ P.Cstep m (bits n) L) (m : ℕ) :
    0 ≤ node P n (bits n) (trials n) L m := by
  unfold node
  have := h1 m
  have := h2 m
  positivity

/-- Block costs of the nodes of the fast forest, level by level in the order of `degrees`. -/
noncomputable def costList (P : Prims) {n t M : ℕ} (R : Trace n t M) (L : ℝ) : List ℝ≥0∞ :=
  (List.range (depth n)).flatMap fun k =>
    (degrees R.fast k).map fun m => ENNReal.ofReal (node P n (bits n) (trials n) L m)

theorem ofReal_list_sum {α : Type*} (l : List α) (f : α → ℝ) (h : ∀ x ∈ l, 0 ≤ f x) :
    ENNReal.ofReal (l.map f).sum = (l.map fun x => ENNReal.ofReal (f x)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ENNReal.ofReal_add (h a (by simp)) (List.sum_nonneg (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact h x (by simp [hx]))), ih (fun x hx => h x (by simp [hx]))]

theorem charge_nonneg {n t : ℕ} (F : Forest n t) {X : ℕ → ℝ} (hX : ∀ m, 0 ≤ X m) :
    0 ≤ charge F X := by
  unfold charge
  refine List.sum_nonneg ?_
  intro y hy
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hy
  exact List.sum_nonneg (fun z hz => by
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hz
    exact hX m)

theorem flat_sum (D : ℕ → List ℕ) (X : ℕ → ℝ) (hX : ∀ m, 0 ≤ X m) (ks : List ℕ) :
    (ks.flatMap fun k => (D k).map fun m => ENNReal.ofReal (X m)).sum =
      ENNReal.ofReal (ks.map fun k => ((D k).map X).sum).sum := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have hnn : 0 ≤ ((D k).map X).sum := List.sum_nonneg (fun z hz => by
      obtain ⟨m, _, rfl⟩ := List.mem_map.mp hz
      exact hX m)
    have hnn2 : 0 ≤ (ks.map fun k => ((D k).map X).sum).sum := List.sum_nonneg (fun z hz => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
      exact List.sum_nonneg (fun z hz => by
        obtain ⟨m, _, rfl⟩ := List.mem_map.mp hz
        exact hX m))
    rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons,
      ENNReal.ofReal_add hnn hnn2, ofReal_list_sum _ _ (fun m _ => hX m)]

/-- The flattened list of node costs sums to the real charge of the forest. -/
theorem fastSum_eq {P : Prims} {n t M : ℕ} (R : Trace n t M) (L : ℝ)
    (h1 : ∀ m, 0 ≤ P.Cord m (bits n) L) (h2 : ∀ m, 0 ≤ P.Cstep m (bits n) L) :
    (costList P R L).sum =
      ENNReal.ofReal (charge R.fast (node P n (bits n) (trials n) L)) :=
  flat_sum (degrees R.fast) _ (node_nonneg h1 h2) _

theorem costList_length {P : Prims} {n t M : ℕ} (R : Trace n t M) (L : ℝ) :
    (costList P R L).length = nodes R.fast := by
  simp only [costList, nodes, List.length_flatMap, List.length_map]

/-- Success probability of one block of `k` independent trials of success probability `p`. -/
noncomputable def blockProb (p : ℝ) (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1 - (1 - p) ^ k)

theorem blockProb_le_one {p : ℝ} (hp1 : p ≤ 1) (k : ℕ) : blockProb p k ≤ 1 := by
  unfold blockProb
  rw [ENNReal.ofReal_le_one]
  exact sub_le_self _ (pow_nonneg (by linarith) _)

/-- `1 - s ^ M = miss p k M` for the block success probability `s = 1 - (1 - p) ^ k`. -/
theorem miss_eq {p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) (k M : ℕ) :
    1 - blockProb p k ^ M = ENNReal.ofReal (miss p k M) := by
  have ha : 0 ≤ (1 - p) ^ k := pow_nonneg (by linarith) _
  have hb : (1 - p) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hc : 0 ≤ (1 - (1 - p) ^ k) ^ M := pow_nonneg (by linarith) _
  unfold blockProb miss
  rw [← ENNReal.ofReal_pow (by linarith), ENNReal.ofReal_sub _ hc, ENNReal.ofReal_one]

/-- The program of the capped recursion with abort and fallback. -/
noncomputable def fullProg (P : Prims) (A : Small) {n t M : ℕ} (R : Trace n t M) (L : ℝ)
    (hp1 : P.pc1 ≤ 1) : Prog :=
  if M < 2 ^ bits n then
    .seq (.charge (ENNReal.ofReal (P.Csq n L)))
      (chainProg (blockProb P.pc1 (trials n)) (blockProb_le_one hp1 _)
        (ENNReal.ofReal (slowCost P A R L)) (costList P R L))
  else .charge (ENNReal.ofReal (slowCost P A R L))

theorem sum_fin_getElem (l : List ℝ≥0∞) : (∑ i : Fin l.length, l[i]) = l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons, ← ih]
    exact Fin.sum_univ_succ (fun i : Fin (l.length + 1) => (a :: l)[i])

theorem chain_sum_le {s : ℝ≥0∞} (hs : s ≤ 1) (l : List ℝ≥0∞) :
    (∑ i : Fin l.length, s ^ (i : ℕ) * l[i]) ≤ l.sum := by
  rw [← sum_fin_getElem]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_of_le_one_left' (pow_le_one' hs _)

theorem ert_chain_le {s : ℝ≥0∞} (hs : s ≤ 1) (φ : ℝ≥0∞) (l : List ℝ≥0∞) :
    ert (chainProg s hs φ l) ≤ l.sum + (1 - s ^ l.length) * φ := by
  rw [ert_chainProg]
  gcongr
  exact chain_sum_le hs l

theorem ert_chain_ge {s : ℝ≥0∞} (hs : s ≤ 1) (φ : ℝ≥0∞) (l : List ℝ≥0∞) :
    (1 - s ^ l.length) * φ ≤ ert (chainProg s hs φ l) := by
  rw [ert_chainProg]
  exact le_add_self

/-- The expected charge of the program is at most the accounting formula.
The aggregate `expected` is the expected cost of the program that runs the priced primitives
`Cord`, `Cstep`, `Csq` and the fallback cost, which remain the primitive costs of the cited
statements; the theorem identifies the weight with the abort probability of the independent
blocks. -/
theorem ert_fullProg_le {P : Prims} {A : Small} {n t M : ℕ} (R : Trace n t M) (L : ℝ)
    (hp : 1 / 2 ≤ P.pc1) (hp1 : P.pc1 ≤ 1) (hnn : CostsNonneg P A R L) :
    ert (fullProg P A R L hp1) ≤ ENNReal.ofReal (expected P A R L) := by
  obtain ⟨h1, h2, h3, h4⟩ := hnn
  have hch : 0 ≤ charge R.fast (node P n (bits n) (trials n) L) :=
    charge_nonneg _ (node_nonneg h1 h2)
  obtain ⟨hm0, hm1, _⟩ := miss_bounds hp hp1 (trials n) (nodes R.fast)
  unfold fullProg expected fastCost weight
  split_ifs with hM
  · rw [ENNReal.ofReal_add (by positivity) (by exact mul_nonneg hm0 h4),
      ENNReal.ofReal_add h3 hch, ENNReal.ofReal_mul hm0, ← fastSum_eq R L h1 h2]
    simp only [ert]
    rw [add_assoc]
    gcongr
    refine (ert_chain_le (blockProb_le_one hp1 _) _ _).trans ?_
    rw [costList_length, miss_eq hp hp1]
  · simp only [ert, one_mul]
    rw [ENNReal.ofReal_add (by positivity) h4]
    exact le_add_left le_rfl

/-- Lower half: the program falls back with the probability of the formula. -/
theorem ert_fullProg_ge_fallback {P : Prims} {A : Small} {n t M : ℕ} (R : Trace n t M) (L : ℝ)
    (hp : 1 / 2 ≤ P.pc1) (hp1 : P.pc1 ≤ 1) :
    ENNReal.ofReal (miss P.pc1 (trials n) (nodes R.fast)) * ENNReal.ofReal (slowCost P A R L) ≤
      ert (fullProg P A R L hp1) := by
  obtain ⟨hm0, hm1, _⟩ := miss_bounds hp hp1 (trials n) (nodes R.fast)
  unfold fullProg
  split_ifs with hM
  · simp only [ert]
    refine le_trans ?_ (le_add_left (ert_chain_ge (blockProb_le_one hp1 _) _ _))
    rw [costList_length, miss_eq hp hp1]
  · simp only [ert]
    calc _ ≤ 1 * ENNReal.ofReal (slowCost P A R L) := by
          gcongr; exact ENNReal.ofReal_le_one.mpr hm1
      _ = _ := one_mul _

end U05V2
