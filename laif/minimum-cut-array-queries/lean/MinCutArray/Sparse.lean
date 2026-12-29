import MinCutArray.Family
import MinCutArray.Listing
import MinCutArray.Circulant

/-!
# The sparse graph family

Each of the four classes carries the circulant of degree `d = 2r` and weight `τ`, and the 4-cycles are those of the
cells `(i, j)` with `j` among the first `d` elements of `ZMod t`, where `d < t`.
-/

open Finset

namespace MinCutArray

variable {t : ℕ} [NeZero t] {r : ℕ}

/-- The input bits: `t d` cells. -/
abbrev SCell (t r : ℕ) := ZMod t × Fin (2 * r)

/-- The offset of a cell. -/
def ofs (j : Fin (2 * r)) : ZMod t := (j.val : ZMod t)

theorem ofs_injective (hr : 2 * r < t) : Function.Injective (ofs : Fin (2 * r) → ZMod t) := by
  intro a b h
  exact Fin.ext (natCast_inj_lt (a.isLt.trans hr) (b.isLt.trans hr) h)

/-- The entry of a row at an offset. -/
def atOfs (f : Fin (2 * r) → ℕ) (z : ZMod t) : ℕ := ∑ j, if (ofs j : ZMod t) = z then f j else 0

theorem atOfs_ofs (hr : 2 * r < t) (f : Fin (2 * r) → ℕ) (j : Fin (2 * r)) : atOfs f (ofs j : ZMod t) = f j := by
  unfold atOfs
  rw [sum_eq_single j]
  · simp
  · intro b _ hb
    exact if_neg fun h => hb (ofs_injective hr h)
  · simp

theorem atOfs_pos {f : Fin (2 * r) → ℕ} {z : ZMod t} (h : 0 < atOfs f z) :
    ∃ j, (ofs j : ZMod t) = z ∧ 0 < f j := by
  unfold atOfs at h
  obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
  by_cases hz : (ofs j : ZMod t) = z
  · rw [if_pos hz] at hj
    exact ⟨j, hz, Nat.pos_of_ne_zero hj⟩
  · simp [hz] at hj

theorem sum_atOfs (f : Fin (2 * r) → ℕ) : ∑ z : ZMod t, atOfs f z = ∑ j, f j := by
  unfold atOfs
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [sum_ite_eq]; simp

/-- The weights between different classes. -/
def scross (x : SCell t r → Bool) : Cls → Cls → ZMod t → ZMod t → ℕ
  | .A, .B, i, l => atOfs (fun j => ind (x (i, j))) (l - i)
  | .B, .A, l, i => atOfs (fun j => ind (x (i, j))) (l - i)
  | .A, .C, i, c => atOfs (fun j => nind (x (i, j))) c
  | .C, .A, c, i => atOfs (fun j => nind (x (i, j))) c
  | .B, .D, l, i => atOfs (fun j => nind (x (i, j))) (l - i)
  | .D, .B, i, l => atOfs (fun j => nind (x (i, j))) (l - i)
  | .D, .C, i, c => atOfs (fun j => ind (x (i, j))) c
  | .C, .D, c, i => atOfs (fun j => ind (x (i, j))) c
  | _, _, _, _ => 0

/-- The graph of an input. -/
def sgraph (τ : ℕ) (hr : 2 * r < t) (x : SCell t r → Bool) : WGraph (Vx t) where
  w u v := if u.1 = v.1 then circ r τ u.2 v.2 else scross x u.1 v.1 u.2 v.2
  symm := by
    rintro ⟨c, i⟩ ⟨c', j⟩
    cases c <;> cases c' <;> simp [scross, circ_symm r τ i j]
  loopless := by
    rintro ⟨c, i⟩
    simp [circ_self r τ hr]

def swtX (x : SCell t r → Bool) : ℕ := ∑ e, ind (x e)

def swtY (x : SCell t r → Bool) : ℕ := ∑ e, nind (x e)

theorem swtX_add_swtY (x : SCell t r → Bool) : swtX x + swtY x = t * (2 * r) := by
  unfold swtX swtY
  rw [← sum_add_distrib]
  have h : ∀ e, ind (x e) + nind (x e) = 1 := by
    intro e
    cases x e <;> rfl
  simp [h, ZMod.card]

def smass (x : SCell t r → Bool) (c c' : Cls) : ℕ := ∑ i, ∑ j, scross x c c' i j

theorem smass_symm (x : SCell t r → Bool) (c c' : Cls) : smass x c c' = smass x c' c := by
  unfold smass
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  cases c <;> cases c' <;> rfl

theorem sum_rows_shift (f : ZMod t → Fin (2 * r) → ℕ) :
    ∑ i : ZMod t, ∑ l : ZMod t, atOfs (f i) (l - i) = ∑ e : SCell t r, f e.1 e.2 := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  exact ((Equiv.subRight i).sum_comp fun z => atOfs (f i) z).trans (sum_atOfs _)

theorem sum_rows (f : ZMod t → Fin (2 * r) → ℕ) :
    ∑ i : ZMod t, ∑ c : ZMod t, atOfs (f i) c = ∑ e : SCell t r, f e.1 e.2 := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => sum_atOfs _

theorem smass_ab (x : SCell t r → Bool) : smass x .A .B = swtX x :=
  sum_rows_shift fun i j => ind (x (i, j))

theorem smass_bd (x : SCell t r → Bool) : smass x .B .D = swtY x := by
  rw [smass_symm]
  exact sum_rows_shift fun i j => nind (x (i, j))

theorem smass_ac (x : SCell t r → Bool) : smass x .A .C = swtY x := sum_rows fun i j => nind (x (i, j))

theorem smass_dc (x : SCell t r → Bool) : smass x .D .C = swtX x := sum_rows fun i j => ind (x (i, j))

theorem smass_ad (x : SCell t r → Bool) : smass x .A .D = 0 := by simp [smass, scross]

theorem smass_bc (x : SCell t r → Bool) : smass x .B .C = 0 := by simp [smass, scross]

/-- A cut that splits a class has weight at least `τ d`. -/
theorem scut_ge_split (τ : ℕ) (hr : 2 * r < t) (x : SCell t r → Bool) (X : Finset (Vx t)) (c : Cls) (i j : ZMod t)
    (hi : (c, i) ∈ X) (hj : (c, j) ∉ X) : τ * (2 * r) ≤ (sgraph τ hr x).cut X := by
  classical
  let e : ZMod t ↪ Vx t := ⟨fun a => (c, a), fun a b h => (Prod.ext_iff.1 h).2⟩
  let A : Finset (ZMod t) := univ.filter fun a => (c, a) ∈ X
  have hsub : A.map e ⊆ X := by
    intro u hu
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hu
    exact (mem_filter.1 ha).2
  have hsub' : Aᶜ.map e ⊆ Xᶜ := by
    intro u hu
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hu
    rw [mem_compl] at ha ⊢
    intro hX
    exact ha (mem_filter.2 ⟨mem_univ _, hX⟩)
  have h := circ_cut r τ hr A ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩
    ⟨j, mem_compl.2 fun h => hj (mem_filter.1 h).2⟩
  have hw : ∀ a b, (sgraph τ hr x).w (e a) (e b) = circ r τ a b := fun a b => if_pos rfl
  calc τ * (2 * r) ≤ ∑ a ∈ A, ∑ b ∈ Aᶜ, (sgraph τ hr x).w (e a) (e b) := by simpa only [hw] using h
    _ = ∑ u ∈ A.map e, ∑ v ∈ Aᶜ.map e, (sgraph τ hr x).w u v := by simp only [sum_map]
    _ ≤ ∑ u ∈ A.map e, ∑ v ∈ Xᶜ, (sgraph τ hr x).w u v :=
      sum_le_sum fun u _ => sum_le_sum_of_subset hsub'
    _ ≤ (sgraph τ hr x).cut X := sum_le_sum_of_subset hsub

omit [NeZero t] in
theorem cut_ite {V : Type} [Fintype V] [DecidableEq V] (G : WGraph V) (X : Finset V) :
    G.cut X = ∑ u, ∑ v, if u ∈ X ∧ v ∉ X then G.w u v else 0 := by
  unfold WGraph.cut
  simp only [ite_and]
  symm
  calc (∑ u, ∑ v, if u ∈ X then (if v ∉ X then G.w u v else 0) else 0)
      = ∑ u, if u ∈ X then ∑ v ∈ Xᶜ, G.w u v else 0 := by
        refine sum_congr rfl fun u _ => ?_
        split_ifs
        · rw [← sum_filter]
          refine sum_congr ?_ fun _ _ => rfl
          ext v
          simp
        · simp
    _ = ∑ u ∈ X, ∑ v ∈ Xᶜ, G.w u v := by rw [sum_ite_mem, univ_inter]

/-- The weight of a cut that contains or avoids each class. -/
theorem scut_union (τ : ℕ) (hr : 2 * r < t) (x : SCell t r → Bool) (X : Finset (Vx t)) (S : Cls → Bool)
    (hX : ∀ c i, (c, i) ∈ X ↔ S c = true) :
    (sgraph τ hr x).cut X = ∑ c, ∑ c', if S c = true ∧ S c' = false then smass x c c' else 0 := by
  have key : ∀ c i c' j, (if (c, i) ∈ X ∧ (c', j) ∉ X then (sgraph τ hr x).w (c, i) (c', j) else 0)
      = if S c = true ∧ S c' = false then scross x c c' i j else 0 := by
    intro c i c' j
    by_cases h : S c = true ∧ S c' = false
    · have hc : c ≠ c' := by
        rintro rfl
        simp [h.1] at h
      simp [sgraph, hX, h, hc]
    · have h' : ¬ ((c, i) ∈ X ∧ (c', j) ∉ X) := by
        rw [hX, hX]
        simpa using h
      simp [h, h']
  rw [cut_ite]
  simp only [Fintype.sum_prod_type, key]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c' _ => ?_
  by_cases h : S c = true ∧ S c' = false
  · simp [h, smass]
  · simp [h]

/-- For few one bits, the weight of a minimum cut is `2|x|`. -/
theorem sIsMinCut (τ : ℕ) (hr : 2 * r < t) (hτt : τ ≤ t) (x : SCell t r → Bool)
    (h1 : 2 * swtX x ≤ τ * (2 * r)) : (sgraph τ hr x).IsMinCut (2 * swtX x) := by
  classical
  have hsum := swtX_add_swtY x
  have h2 : 2 * swtX x ≤ t * (2 * r) := h1.trans (Nat.mul_le_mul_right _ hτt)
  refine ⟨⟨univ.filter fun v => v.1 = .A ∨ v.1 = .C, ⟨(.A, 0), by simp⟩, ⟨(.B, 0), by simp⟩, ?_⟩, ?_⟩
  · rw [scut_union τ hr x _ (fun c => decide (c = .A ∨ c = .C)) (by intro c i; simp)]
    simp [Cls.sum_univ, smass_ab, smass_ad, smass_symm x .C .B, smass_bc, smass_symm x .C .D, smass_dc]
    omega
  · intro X hX hX'
    by_cases hsplit : ∃ c i j, (c, i) ∈ X ∧ (c, j) ∉ X
    · obtain ⟨c, i, j, hi, hj⟩ := hsplit
      exact h1.trans (scut_ge_split τ hr x X c i j hi hj)
    · push Not at hsplit
      let S : Cls → Bool := fun c => decide ((c, (0 : ZMod t)) ∈ X)
      have hS : ∀ c i, (c, i) ∈ X ↔ S c = true := by
        intro c i
        simp only [S, decide_eq_true_eq]
        exact ⟨fun h => hsplit c i 0 h, fun h => hsplit c 0 i h⟩
      obtain ⟨⟨c₁, i₁⟩, hu⟩ := hX
      obtain ⟨⟨c₂, i₂⟩, hv⟩ := hX'
      have hT : S c₁ = true := (hS c₁ i₁).1 hu
      have hF : S c₂ = false := by
        have : ¬ S c₂ = true := fun h => (mem_compl.1 hv) ((hS c₂ i₂).2 h)
        simpa using this
      rw [scut_union τ hr x X S hS]
      simp only [Cls.sum_univ, smass_symm x .B .A, smass_symm x .C .A, smass_symm x .D .B, smass_symm x .C .D,
        smass_symm x .D .A, smass_symm x .C .B, smass_ab, smass_ac, smass_bd, smass_dc, smass_ad, smass_bc]
      generalize t * (2 * r) = N at *
      generalize swtX x = W at *
      generalize swtY x = Y at *
      have hTF : (S .A = true ∨ S .B = true ∨ S .D = true ∨ S .C = true) ∧
          (S .A = false ∨ S .B = false ∨ S .D = false ∨ S .C = false) := by
        constructor
        · cases c₁ <;> simp [hT]
        · cases c₂ <;> simp [hF]
      generalize S .A = sa at *
      generalize S .B = sb at *
      generalize S .D = sd at *
      generalize S .C = sc at *
      cases sa <;> cases sb <;> cases sd <;> cases sc <;> simp at hTF ⊢ <;> omega

/-! ## The neighbour listing -/

/-- The 4-cycle positions of a vertex. -/
abbrev SK : Vx t → Type
  | (.C, c) => {e : SCell t r // ofs e.2 = c}
  | _ => Fin (2 * r)

instance (v : Vx t) : Fintype (SK (r := r) v) := by
  obtain ⟨c, i⟩ := v
  cases c <;> dsimp only [SK] <;> infer_instance

def snb (x : SCell t r → Bool) : (v : Vx t) → SK (r := r) v → Vx t × ℕ
  | (.A, i), j => (if x (i, j) then (.B, i + ofs j) else (.C, ofs j), 1)
  | (.B, l), j => (if x (l - ofs j, j) then (.A, l - ofs j) else (.D, l - ofs j), 1)
  | (.D, i), j => (if x (i, j) then (.C, ofs j) else (.B, i + ofs j), 1)
  | (.C, _), e => (if x e.1 then (.D, e.1.1) else (.A, e.1.1), 1)

def sbit : (v : Vx t) → SK (r := r) v → SCell t r
  | (.A, i), j => (i, j)
  | (.B, l), j => (l - ofs j, j)
  | (.D, i), j => (i, j)
  | (.C, _), e => e.1

theorem snb_weight (τ : ℕ) (hr : 2 * r < t) (x : SCell t r → Bool) (v : Vx t) (p : SK v) :
    (sgraph τ hr x).w v (snb x v p).1 = (snb x v p).2 ∧ 0 < (snb x v p).2 := by
  obtain ⟨c, i⟩ := v
  refine ⟨?_, by cases c <;> exact Nat.one_pos⟩
  cases c
  case A =>
    change Fin (2 * r) at p
    simp only [snb]
    split_ifs with hx <;> simp [sgraph, scross, atOfs_ofs hr, ind, nind, hx]
  case B =>
    change Fin (2 * r) at p
    simp only [snb]
    split_ifs with hx <;> simp [sgraph, scross, atOfs_ofs hr, ind, nind, hx]
  case D =>
    change Fin (2 * r) at p
    simp only [snb]
    split_ifs with hx <;> simp [sgraph, scross, atOfs_ofs hr, ind, nind, hx]
  case C =>
    obtain ⟨⟨a, j⟩, he⟩ := p
    subst he
    simp only [snb]
    split_ifs with hx <;> simp [sgraph, scross, atOfs_ofs hr, ind, nind, hx]

theorem snb_inj (hr : 2 * r < t) (x : SCell t r → Bool) (v : Vx t) (p p' : SK v)
    (h : (snb x v p).1 = (snb x v p').1) : p = p' := by
  obtain ⟨c, i⟩ := v
  have hi := ofs_injective (t := t) (r := r) hr
  cases c
  case A =>
    change Fin (2 * r) at p p'
    simp only [snb] at h
    split_ifs at h <;> simp at h <;> exact hi h
  case B =>
    change Fin (2 * r) at p p'
    simp only [snb] at h
    split_ifs at h <;> simp at h <;> exact hi h
  case D =>
    change Fin (2 * r) at p p'
    simp only [snb] at h
    split_ifs at h <;> simp at h <;> exact hi h
  case C =>
    obtain ⟨⟨a, j⟩, he⟩ := p
    obtain ⟨⟨a', j'⟩, he'⟩ := p'
    have hj : j = j' := hi (he.trans he'.symm)
    have ha : a = a' := by
      simp only [snb] at h
      split_ifs at h <;> simp at h <;> exact h
    subst hj ha
    rfl

/-- The listing positions: the circulant neighbours and the 4-cycles. -/
abbrev SSlot (v : Vx t) := (Fin r × Bool) ⊕ SK (r := r) v

/-- The listing of the sparse family. -/
def slisting (τ : ℕ) (hτ : 1 ≤ τ) (hr : 2 * r < t) : Listing (V := Vx t) (sgraph (r := r) τ hr) where
  K := SSlot (r := r)
  nb x v p := Sum.elim (fun q => ((v.1, v.2 + off q), τ)) (snb x v) p
  bit v p := Sum.elim (fun _ => none) (fun k => some (sbit v k)) p
  weight x v p := by
    rcases p with q | k
    · refine ⟨?_, hτ⟩
      simp only [Sum.elim_inl, sgraph, circ, if_true]
      exact if_pos ⟨q, rfl⟩
    · exact snb_weight τ hr x v k
  inj x v p p' h := by
    have hne : ∀ k : SK (r := r) v, (snb x v k).1.1 ≠ v.1 := by
      intro k
      obtain ⟨c, i⟩ := v
      cases c <;> simp only [snb] <;> split_ifs <;> simp
    rcases p with q | k <;> rcases p' with q' | k' <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · rw [off_injective hr (add_left_cancel (Prod.ext_iff.1 h).2)]
    · exact absurd (Prod.ext_iff.1 h).1.symm (hne k')
    · exact absurd (Prod.ext_iff.1 h).1 (hne k)
    · rw [snb_inj hr x v k k' h]
  surj x v u h := by
    obtain ⟨c, i⟩ := v
    obtain ⟨c', l⟩ := u
    by_cases hc : c = c'
    · subst hc
      have h' : 0 < circ r τ i l := by simpa [sgraph] using h
      unfold circ at h'
      split_ifs at h' with hq
      · obtain ⟨q, hq⟩ := hq
        exact ⟨.inl q, by simp [hq]⟩
      · exact absurd h' (lt_irrefl 0)
    · have hcr : 0 < scross x c c' i l := by simpa [sgraph, hc] using h
      cases c <;> cases c' <;> simp only [scross] at hcr <;>
        first
          | exact absurd rfl hc
          | exact absurd hcr (lt_irrefl 0)
          | obtain ⟨j, hj, hb⟩ := atOfs_pos hcr
      · have hx := ind_pos hb
        have hl : i + ofs j = l := by rw [hj]; ring
        exact ⟨.inr (show SK (r := r) (Cls.A, i) from j), by simp [snb, hx, hl]⟩
      · have hx := nind_pos hb
        exact ⟨.inr (show SK (r := r) (Cls.A, i) from j), by simp [snb, hx, hj]⟩
      · have hx := ind_pos hb
        have hl : i - ofs j = l := by rw [hj]; ring
        exact ⟨.inr (show SK (r := r) (Cls.B, i) from j), by simp [snb, hl, hx]⟩
      · have hx := nind_pos hb
        have hl : i - ofs j = l := by rw [hj]; ring
        exact ⟨.inr (show SK (r := r) (Cls.B, i) from j), by simp [snb, hl, hx]⟩
      · have hx := nind_pos hb
        have hl : i + ofs j = l := by rw [hj]; ring
        exact ⟨.inr (show SK (r := r) (Cls.D, i) from j), by simp [snb, hx, hl]⟩
      · have hx := ind_pos hb
        exact ⟨.inr (show SK (r := r) (Cls.D, i) from j), by simp [snb, hx, hj]⟩
      · have hx := nind_pos hb
        exact ⟨.inr (show SK (r := r) (Cls.C, i) from ⟨(l, j), hj⟩), by simp [snb, hx]⟩
      · have hx := ind_pos hb
        exact ⟨.inr (show SK (r := r) (Cls.C, i) from ⟨(l, j), hj⟩), by simp [snb, hx]⟩
  dep x y v p h := by
    rcases p with q | k
    · rfl
    · have hb := h (sbit v k) rfl
      obtain ⟨c, i⟩ := v
      cases c <;> simp only [sbit] at hb <;> simp only [Sum.elim_inr, snb, hb]

theorem sgraph_ratio (τ : ℕ) (hτ : 1 ≤ τ) (hr : 2 * r < t) (x : SCell t r → Bool) :
    (sgraph τ hr x).RatioAtMost τ := by
  intro u v
  by_cases h : (sgraph τ hr x).w u v = 0
  · exact Or.inl h
  refine Or.inr ⟨Nat.pos_of_ne_zero h, ?_⟩
  obtain ⟨p, hp⟩ := (slisting τ hτ hr).surj x u v (Nat.pos_of_ne_zero h)
  have hw := ((slisting τ hτ hr).weight x u p).1
  rw [hp] at hw
  rw [hw]
  rcases p with q | k
  · exact le_rfl
  · obtain ⟨c, i⟩ := u
    cases c <;> exact hτ

/-- There are `n d` edges. -/
theorem sgraph_edges (τ : ℕ) (hτ : 1 ≤ τ) (hr : 2 * r < t) (x : SCell t r → Bool) :
    (univ.filter fun p : Vx t × Vx t => (sgraph τ hr x).w p.1 p.2 ≠ 0).card ≤ 2 * (4 * t * (2 * r)) := by
  refine ((slisting τ hτ hr).card_edges_le x).trans (le_of_eq ?_)
  have hC : ∑ c : ZMod t, Fintype.card {e : SCell t r // ofs e.2 = c} = t * (2 * r) := by
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv fun e : SCell t r => (ofs e.2 : ZMod t))]
    simp [ZMod.card]
  have hK : ∀ v, Fintype.card ((slisting τ hτ hr).K v) = 2 * r + Fintype.card (SK (r := r) v) := by
    intro v
    rw [show Fintype.card ((slisting τ hτ hr).K v) = Fintype.card ((Fin r × Bool) ⊕ SK (r := r) v) from
      Fintype.card_congr (Equiv.refl _), Fintype.card_sum]
    simp [mul_comm]
  simp only [hK]
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_prod, ZMod.card, Fintype.sum_prod_type, Cls.sum_univ]
  have h4 : Fintype.card Cls = 4 := rfl
  have hF : ∀ c : Cls, c ≠ .C → ∑ i : ZMod t, Fintype.card (SK (r := r) (c, i)) = t * (2 * r) := by
    intro c hc
    have : ∀ i : ZMod t, Fintype.card (SK (r := r) (c, i)) = 2 * r := by
      intro i
      cases c
      case C => exact absurd rfl hc
      all_goals exact (Fintype.card_congr (Equiv.refl _)).trans (Fintype.card_fin _)
    simp [this, ZMod.card]
  have hC' : ∑ i : ZMod t, Fintype.card (SK (r := r) (Cls.C, i)) = t * (2 * r) :=
    (sum_congr rfl fun i _ => Fintype.card_congr (Equiv.refl _)).trans hC
  rw [hC', h4, smul_eq_mul]
  simp only [hF .A (by decide), hF .B (by decide), hF .D (by decide)]
  ring

end MinCutArray
