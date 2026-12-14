import Mathlib
import GsAdaptive.Fact1
import GsAdaptive.Gnp

/-!
# Large nullities are rare in `G(n, p)`

A graph on `Fin n` is a configuration `G : Pair n → Bool` on unordered pairs of distinct
vertices. For a setting `(W, Y)` (qubits `W` measured in X or Y, those in `Y` in Y), the
measurement matrix is `A_G[W, W] + Λ` over `ZMod 2`, with `Λ` the indicator of `Y` on the
diagonal, and `nul G W Y` its nullity.

* `mem_event_of_nul`: if `nul G W Y ≥ s`, there are disjoint `B`, `S` with `#S = s` and `YB ⊆ B`
  such that every off-diagonal entry of `A_G[S, S]` equals `rec G B YB i j`, an expression in
  the pairs that meet `B`.
* `wt_event_le`: such an event has weight at most `(1 - p)^C(s, 2)` under `G(n, p)`.
* `gnp_nul_bound`: `P_{G(n,p)}(∃ W Y, nul G W Y ≥ s) ≤ 3^n · C(n, s) · (1 - p)^C(s, 2)` for
  `0 ≤ p ≤ 1/2`.
-/

namespace GsAdaptive

open Finset Matrix

variable {n : ℕ}

/-- Unordered pairs of distinct vertices. -/
abbrev Pair (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

/-- Graphs on `Fin n` as configurations on pairs. -/
abbrev Graph (n : ℕ) := Pair n → Bool

/-- The pair `{i, j}` for `i ≠ j`. -/
def pr {i j : Fin n} (h : ¬ i = j) : Pair n := ⟨s(i, j), by simpa [Sym2.mk_isDiag_iff] using h⟩

/-- Adjacency matrix over `ZMod 2`. -/
def adj (G : Graph n) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i j => if h : i = j then 0 else if G (pr h) then 1 else 0

theorem adj_symm (G : Graph n) (i j : Fin n) : adj G i j = adj G j i := by
  unfold adj
  by_cases h : i = j
  · subst h; rfl
  · have h' : ¬ j = i := fun e => h e.symm
    rw [dif_neg h, dif_neg h']
    have : pr h = pr h' := Subtype.ext Sym2.eq_swap
    rw [this]

/-- The measurement matrix `A_G[W, W] + Λ_Y`. -/
def setMat (G : Graph n) (W Y : Finset (Fin n)) : Matrix W W (ZMod 2) :=
  fun i j => adj G i j + if i = j ∧ (i : Fin n) ∈ Y then 1 else 0

/-- Nullity of the measurement matrix of the setting `(W, Y)`. -/
noncomputable def nul (G : Graph n) (W Y : Finset (Fin n)) : ℕ :=
  W.card - (setMat G W Y).rank

theorem setMat_isSymm (G : Graph n) (W Y : Finset (Fin n)) : (setMat G W Y).IsSymm := by
  ext i j
  simp only [transpose_apply, setMat]
  rw [adj_symm G j i]
  congr 1
  by_cases h : i = j
  · subst h; rfl
  · have h' : ¬ j = i := fun e => h e.symm
    simp [h, h']

/-- The principal block on `B` with the diagonal `Λ_{YB}`. -/
def mB (G : Graph n) (B YB : Finset (Fin n)) : Matrix B B (ZMod 2) :=
  fun b b' => adj G b b' + if b = b' ∧ (b : Fin n) ∈ YB then 1 else 0

/-- The reconstructed entry `A[i, B] M[B, B]⁻¹ A[B, j]`. -/
noncomputable def rec (G : Graph n) (B YB : Finset (Fin n)) (i j : Fin n) : ZMod 2 :=
  ∑ b : B, ((fun b : B => adj G i b) ᵥ* (mB G B YB)⁻¹) b * adj G b j

/-- `rec` reads only pairs that meet `B`. -/
theorem rec_congr (G G' : Graph n) (B YB : Finset (Fin n))
    (h : ∀ x y (hxy : ¬ x = y), (x ∈ B ∨ y ∈ B) → G (pr hxy) = G' (pr hxy)) (i j : Fin n) :
    rec G B YB i j = rec G' B YB i j := by
  have hadj : ∀ x y, (x ∈ B ∨ y ∈ B) → adj G x y = adj G' x y := fun x y hxy => by
    unfold adj; by_cases e : x = y
    · simp [e]
    · rw [dif_neg e, dif_neg e, h x y e hxy]
  have hm : mB G B YB = mB G' B YB := by
    ext b b'; simp only [mB]; rw [hadj b b' (Or.inl b.2)]
  unfold rec
  rw [hm]
  refine sum_congr rfl fun b _ => ?_
  congr 1
  · congr 1; funext b'; exact hadj i b' (Or.inr b'.2)
  · exact hadj b j (Or.inl b.2)

open Classical in
/-- Graphs whose entries inside `S` are reconstructed from the pairs meeting `B`. -/
noncomputable def event (B YB S : Finset (Fin n)) : Finset (Graph n) :=
  univ.filter fun G => ∀ i ∈ S, ∀ j ∈ S, (h : ¬ i = j) → adj G i j = rec G B YB i j

theorem mem_event_of_nul (G : Graph n) (W Y : Finset (Fin n)) (s : ℕ) (hs : s ≤ nul G W Y) :
    ∃ B YB S : Finset (Fin n), YB ⊆ B ∧ S.card = s ∧ Disjoint S B ∧ G ∈ event B YB S := by
  classical
  set M := setMat G W Y
  obtain ⟨B', hB'c, hU⟩ := exists_principal_isUnit M (setMat_isSymm G W Y)
  have hcard : s ≤ (univ \ B').card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_coe, hB'c]
    exact hs
  obtain ⟨S', hS'sub, hS'c⟩ := exists_subset_card_eq hcard
  let ι : W ↪ Fin n := Function.Embedding.subtype _
  let B := B'.map ι
  let S := S'.map ι
  let YB := B.filter (· ∈ Y)
  refine ⟨B, YB, S, filter_subset _ _, by rw [card_map, hS'c], ?_, ?_⟩
  · rw [disjoint_iff_ne]
    intro x hx y hy hxy
    obtain ⟨x', hx', rfl⟩ := mem_map.1 hx
    obtain ⟨y', hy', rfl⟩ := mem_map.1 hy
    have hx'B : x' ∉ B' := (mem_sdiff.1 (hS'sub hx')).2
    exact hx'B (by rw [Subtype.ext hxy]; exact hy')
  · rw [event, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    intro i hi j hj hij
    obtain ⟨i', hi', rfl⟩ := mem_map.1 hi
    obtain ⟨j', hj', rfl⟩ := mem_map.1 hj
    have hi'B : i' ∉ B' := (mem_sdiff.1 (hS'sub hi')).2
    have hij' : i' ≠ j' := fun e => hij (by rw [e])
    -- the entry of `M` is the adjacency entry
    have hMij : M i' j' = adj G i' j' := by
      simp [M, setMat, hij']
    -- reindexing `B'` (inside `W`) as `B` (inside `Fin n`)
    let e : B' ≃ B :=
      { toFun := fun b => ⟨ι b, mem_map_of_mem ι b.2⟩
        invFun := fun b => ⟨(mem_map.1 b.2).choose, (mem_map.1 b.2).choose_spec.1⟩
        left_inv := fun b => by
          apply Subtype.ext
          have := (mem_map.1 (mem_map_of_mem ι b.2)).choose_spec.2
          exact ι.injective this
        right_inv := fun b => Subtype.ext (mem_map.1 b.2).choose_spec.2 }
    have hpsub : psub M B' = (mB G B YB).submatrix e e := by
      ext b b'
      simp only [psub, submatrix_apply, M, setMat, mB, YB, e, ι, Equiv.coe_fn_mk,
        Function.Embedding.coe_subtype]
      congr 1
      by_cases hb : b = b'
      · subst hb
        have hbB : ((b : W) : Fin n) ∈ B := mem_map_of_mem ι b.2
        simp [hbB]
      · have : ¬ ((b : W) : Fin n) = ((b' : W) : Fin n) := fun h =>
          hb (Subtype.ext (Subtype.ext h))
        simp [hb, this]
    have hrow : (fun b : B' => M i' b) = (fun b : B => adj G i' b) ∘ e := by
      funext b
      have hne : i' ≠ (b : W) := fun h => hi'B (h ▸ b.2)
      simp [M, setMat, hne, e, ι]
    show adj G (i' : Fin n) (j' : Fin n) = rec G B YB i' j'
    rw [← hMij, entry_eq M B' hB'c.symm hU i' j', hpsub, inv_submatrix_equiv, hrow, rec]
    rw [← Equiv.sum_comp e]
    refine sum_congr rfl fun b _ => ?_
    congr 1
    · simp only [vecMul, dotProduct, submatrix_apply, Function.comp]
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    · have hbj : (b : W) ≠ j' := fun h => (mem_sdiff.1 (hS'sub hj')).2 (h ▸ b.2)
      have heb : ((e b : B) : Fin n) = ((b : W) : Fin n) := rfl
      simp [M, setMat, hbj, heb]

open Classical in
/-- Pairs with both ends in `S`. -/
noncomputable def inside (S : Finset (Fin n)) : Finset (Pair n) :=
  univ.filter fun e => ∀ x ∈ e.1, x ∈ S

theorem card_inside (S : Finset (Fin n)) : (inside S).card = S.card.choose 2 := by
  classical
  rw [← Sym2.card_image_offDiag S, ← card_map (Function.Embedding.subtype _)]
  congr 1
  ext z
  simp only [inside, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype,
    mem_image, mem_offDiag]
  constructor
  · rintro ⟨⟨z, hz⟩, hS, rfl⟩
    induction z using Sym2.ind with
    | h a b =>
      refine ⟨(a, b), ⟨hS a (Sym2.mem_mk_left a b), hS b (Sym2.mem_mk_right a b), ?_⟩, rfl⟩
      simpa [Sym2.mk_isDiag_iff] using hz
  · rintro ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩
    refine ⟨⟨s(a, b), by simpa [Sym2.mk_isDiag_iff] using hab⟩, ?_, rfl⟩
    intro x hx
    rcases Sym2.mem_iff.1 hx with rfl | rfl <;> assumption

theorem wt_event_le {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (B YB S : Finset (Fin n))
    (hBS : Disjoint S B) :
    ∑ G ∈ event B YB S, wt p G ≤ (1 - p) ^ (S.card.choose 2) := by
  classical
  let Φ : Graph n → Graph n := fun G e =>
    if e ∈ inside S then decide (rec G B YB e.1.out.1 e.1.out.2 = 1) else G e
  have hout : ∀ e : Pair n, s(e.1.out.1, e.1.out.2) = e.1 := fun e => by
    rw [Sym2.mk, Prod.mk.eta, Quot.out_eq]
  have hne : ∀ e : Pair n, ¬ e.1.out.1 = e.1.out.2 := fun e h => by
    have := e.2; rw [← hout e, h] at this; exact this (Sym2.mk_isDiag_iff.2 rfl)
  have hpr : ∀ e : Pair n, pr (hne e) = e := fun e => Subtype.ext (hout e)
  rw [← card_inside S]
  apply wt_determined hp0 hp (inside S) Φ
  · intro G G' hoff
    funext e
    simp only [Φ]
    split_ifs with he
    · have hrec : rec G B YB e.1.out.1 e.1.out.2 = rec G' B YB e.1.out.1 e.1.out.2 := by
        apply rec_congr
        intro x y hxy hB
        apply hoff
        intro hin
        have hx := (mem_filter.1 hin).2 x (Sym2.mem_mk_left x y)
        have hy := (mem_filter.1 hin).2 y (Sym2.mem_mk_right x y)
        rcases hB with hB | hB
        · exact disjoint_left.1 hBS hx hB
        · exact disjoint_left.1 hBS hy hB
      rw [hrec]
    · exact hoff e he
  · intro G hG e he
    simp only [Φ, if_pos he]
    have hin := (mem_filter.1 he).2
    have hi : e.1.out.1 ∈ S := hin _ (Sym2.out_fst_mem e.1)
    have hj : e.1.out.2 ∈ S := hin _ (Sym2.out_snd_mem e.1)
    have h := (mem_filter.1 hG).2 _ hi _ hj (hne e)
    rw [← h]
    unfold adj
    rw [dif_neg (hne e), hpr e]
    cases G e <;> decide

open Classical in
/-- Graphs with some setting of nullity at least `s`. -/
noncomputable def bigNul (n s : ℕ) : Finset (Graph n) :=
  univ.filter fun G => ∃ W Y : Finset (Fin n), s ≤ nul G W Y

theorem gnp_nul_bound {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (s : ℕ) :
    ∑ G ∈ bigNul n s, wt p G ≤ 3 ^ n * (n.choose s : ℝ) * (1 - p) ^ (s.choose 2) := by
  classical
  -- triples `(B, (YB, S))`
  let T : Finset (Σ _ : Finset (Fin n), Finset (Fin n) × Finset (Fin n)) :=
    (univ : Finset (Finset (Fin n))).sigma fun B => B.powerset ×ˢ (univ.powersetCard s)
  let ev : (Σ _ : Finset (Fin n), Finset (Fin n) × Finset (Fin n)) → Finset (Graph n) :=
    fun t => if Disjoint t.2.2 t.1 then event t.1 t.2.1 t.2.2 else ∅
  have hT : (T.card : ℝ) = 3 ^ n * n.choose s := by
    have h1 : T.card = ∑ B : Finset (Fin n), 2 ^ B.card * n.choose s := by
      simp only [T, card_sigma, card_product, card_powerset, card_powersetCard, card_univ,
        Fintype.card_fin]
    have h2 : ∑ B : Finset (Fin n), 2 ^ B.card = 3 ^ n := by
      have := sum_pow_mul_eq_add_pow (2 : ℕ) 1 (univ : Finset (Fin n))
      simp only [one_pow, mul_one, card_univ, Fintype.card_fin] at this
      rw [← powerset_univ]; norm_num at this ⊢; exact this
    rw [h1, ← sum_mul, h2]; push_cast; ring
  have hcover : ∀ G ∈ bigNul n s, ∃ t ∈ T, G ∈ ev t := by
    intro G hG
    obtain ⟨W, Y, hs⟩ := (mem_filter.1 hG).2
    obtain ⟨B, YB, S, hYB, hSc, hd, hev⟩ := mem_event_of_nul G W Y s hs
    refine ⟨⟨B, YB, S⟩, ?_, ?_⟩
    · simp only [T, mem_sigma, mem_univ, true_and, mem_product, mem_powerset, mem_powersetCard,
        subset_univ]
      exact ⟨hYB, hSc⟩
    · simp only [ev, if_pos hd]; exact hev
  have hev : ∀ t ∈ T, ∑ G ∈ ev t, wt p G ≤ (1 - p) ^ (s.choose 2) := by
    intro t ht
    simp only [ev]
    split_ifs with hd
    · have hc : t.2.2.card = s := by
        simp only [T, mem_sigma, mem_product, mem_powersetCard] at ht; exact ht.2.2.2
      rw [← hc]; exact wt_event_le hp0 hp _ _ _ hd
    · simp only [sum_empty]; exact pow_nonneg (by linarith) _
  have hw0 : ∀ G : Graph n, 0 ≤ wt p G := wt_nonneg hp0 (by linarith)
  calc ∑ G ∈ bigNul n s, wt p G
      ≤ ∑ G ∈ bigNul n s, ∑ t ∈ T, if G ∈ ev t then wt p G else 0 := by
        refine sum_le_sum fun G hG => ?_
        obtain ⟨t, ht, hGt⟩ := hcover G hG
        calc wt p G = if G ∈ ev t then wt p G else 0 := by rw [if_pos hGt]
          _ ≤ ∑ t ∈ T, if G ∈ ev t then wt p G else 0 :=
            single_le_sum (f := fun t => if G ∈ ev t then wt p G else 0)
              (fun t _ => by split_ifs <;> simp [hw0 G]) ht
    _ = ∑ t ∈ T, ∑ G ∈ bigNul n s, if G ∈ ev t then wt p G else 0 := sum_comm
    _ ≤ ∑ t ∈ T, ∑ G ∈ ev t, wt p G := by
        refine sum_le_sum fun t _ => ?_
        rw [← sum_filter]
        exact sum_le_sum_of_subset_of_nonneg (fun G hG => (mem_filter.1 hG).2)
          (fun G _ _ => hw0 G)
    _ ≤ ∑ t ∈ T, (1 - p) ^ (s.choose 2) := sum_le_sum hev
    _ = 3 ^ n * (n.choose s : ℝ) * (1 - p) ^ (s.choose 2) := by
        rw [sum_const, nsmul_eq_mul, hT]

end GsAdaptive
