import Expectiminimax.Adversary
import Expectiminimax.Basic

/-!
# The layer functions and their adversary bounds

The deterministic layers are OR and AND, the chance layers are the exact-weight functions. All three
satisfy the weighted bound `√((d - t)(t + Δ))/Δ` of the relation "contains, with weight `t` against
`t + Δ`" [4, 5].
-/

namespace Expectiminimax

open Finset
open Classical

/-- The Hamming weight of a Boolean vector. -/
def wt {d : ℕ} (x : Fin d → Bool) : ℕ := (univ.filter fun i => x i = true).card

/-- The set of high positions. -/
def hi {d : ℕ} (x : Fin d → Bool) : Finset (Fin d) := univ.filter fun i => x i = true

theorem hi_injective {d : ℕ} : Function.Injective (hi : (Fin d → Bool) → Finset (Fin d)) := by
  intro x y h
  funext i
  have := congrArg (fun s => i ∈ s) h
  simp only [hi, mem_filter, mem_univ, true_and, eq_iff_iff] at this
  cases hx : x i <;> cases hy : y i <;> simp_all

/-- The layers of the hard instance: OR, AND, and the exact-weight function with weights `t` and `t + Δ`. -/
inductive Layer
  | orL
  | andL
  | ew (t Δ : ℕ)

/-- The kind of tree layer that a layer function belongs to. -/
def Layer.kind : Layer → Kind
  | Layer.orL => Kind.max
  | Layer.andL => Kind.min
  | Layer.ew _ _ => Kind.chance

/-- The partial Boolean function of a layer. -/
noncomputable def layerPF (d : ℕ) : Layer → PFun (Fin d)
  | Layer.orL => ⟨univ, fun x => decide (∃ i, x i = true)⟩
  | Layer.andL => ⟨univ, fun x => decide (∀ i, x i = true)⟩
  | Layer.ew t Δ => ⟨univ.filter fun x => wt x = t ∨ wt x = t + Δ, fun x => decide (wt x = t + Δ)⟩

/-- The identity on one input: the function of an empty list of layers. -/
def idPF : PFun Unit := ⟨univ, fun x => x ()⟩

/-- The layer function that a kind of tree layer uses, given the parameter list of the chance layers: the
first pair is `(t, Δ)` of the next chance layer. -/
def layerFor : Kind → List (ℕ × ℕ) → Layer
  | Kind.chance, ps => Layer.ew (ps.headD (0, 0)).1 (ps.headD (0, 0)).2
  | Kind.max, _ => Layer.orL
  | Kind.min, _ => Layer.andL

/-- The parameter list that remains below a layer of the given kind. -/
def restPs : Kind → List (ℕ × ℕ) → List (ℕ × ℕ)
  | Kind.chance, ps => ps.tail
  | _, ps => ps

/-- The composed partial Boolean function of the layers `ks` (root layer first) with chance parameters `ps`. -/
noncomputable def Fpf (d : ℕ) : (ks : List Kind) → List (ℕ × ℕ) → PFun (Idx d ks)
  | [], _ => idPF
  | k :: r, ps => (layerPF d (layerFor k ps)).comp (Fpf d r (restPs k ps))

/-- The relation "weight `t` contained in weight `t + Δ`". -/
def contRel (d t Δ : ℕ) (x y : Fin d → Bool) : Prop := wt x = t ∧ wt y = t + Δ ∧ hi x ⊆ hi y

theorem wt_eq_card_hi {d : ℕ} (x : Fin d → Bool) : wt x = (hi x).card := rfl

theorem hi_ofSet {d : ℕ} (S : Finset (Fin d)) : hi (fun j => decide (j ∈ S)) = S := by
  ext j; simp [hi]

theorem cnt_m (d t Δ : ℕ) (htd : t + Δ ≤ d) (x : Fin d → Bool) (hx : wt x = t) :
    (d - t).choose Δ ≤
      ((univ.filter fun y : Fin d → Bool => wt y = t + Δ).filter (contRel d t Δ x)).card := by
  have hcx : (hi x).card = t := hx
  have hcomp : ((hi x)ᶜ).card = d - t := by rw [Finset.card_compl, Fintype.card_fin, hcx]
  rw [← hcomp, ← Finset.card_powersetCard]
  refine Finset.card_le_card_of_injOn (fun U j => decide (j ∈ hi x ∪ U)) ?_ ?_
  · intro U hU
    have hU' := Finset.mem_powersetCard.1 hU
    have h : hi (fun j => decide (j ∈ hi x ∪ U)) = hi x ∪ U := hi_ofSet _
    have hdisj : Disjoint (hi x) U := by
      rw [Finset.disjoint_left]
      intro a ha haU
      exact (Finset.mem_compl.1 (hU'.1 haU)) ha
    have hw : wt (fun j => decide (j ∈ hi x ∪ U)) = t + Δ := by
      rw [wt_eq_card_hi, h, Finset.card_union_of_disjoint hdisj, hcx, hU'.2]
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _, hw⟩, hx, hw, by rw [h]; exact Finset.subset_union_left⟩
  · intro U hU U' hU' hUU
    have hU1 := Finset.mem_powersetCard.1 (Finset.mem_coe.1 hU)
    have hU2 := Finset.mem_powersetCard.1 (Finset.mem_coe.1 hU')
    have e := congrArg hi hUU
    have e1 : hi (fun j => decide (j ∈ hi x ∪ U)) = hi x ∪ U := hi_ofSet _
    have e2 : hi (fun j => decide (j ∈ hi x ∪ U')) = hi x ∪ U' := hi_ofSet _
    simp only at e
    rw [e1, e2] at e
    ext a
    constructor
    · intro ha
      have : a ∈ hi x ∪ U' := by rw [← e]; exact Finset.mem_union_right _ ha
      rcases Finset.mem_union.1 this with h | h
      · exact absurd h (Finset.mem_compl.1 (hU1.1 ha))
      · exact h
    · intro ha
      have : a ∈ hi x ∪ U := by rw [e]; exact Finset.mem_union_right _ ha
      rcases Finset.mem_union.1 this with h | h
      · exact absurd h (Finset.mem_compl.1 (hU2.1 ha))
      · exact h


theorem cnt_m' (d t Δ : ℕ) (y : Fin d → Bool) (hy : wt y = t + Δ) :
    (t + Δ).choose Δ ≤
      ((univ.filter fun x : Fin d → Bool => wt x = t).filter (fun x => contRel d t Δ x y)).card := by
  have hcy : (hi y).card = t + Δ := hy
  rw [← Nat.choose_symm_add, ← hcy, ← Finset.card_powersetCard]
  refine Finset.card_le_card_of_injOn (fun V j => decide (j ∈ V)) ?_ ?_
  · intro V hV
    have hV' := Finset.mem_powersetCard.1 hV
    have h : hi (fun j => decide (j ∈ V)) = V := hi_ofSet _
    have hw : wt (fun j => decide (j ∈ V)) = t := by rw [wt_eq_card_hi, h, hV'.2]
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _, hw⟩, hw, hy, by rw [h]; exact hV'.1⟩
  · intro V _ V' _ hVV
    have e := congrArg hi hVV
    simpa only [hi_ofSet] using e

theorem cnt_lx (d t Δ : ℕ) (hΔ : 1 ≤ Δ) (x : Fin d → Bool) (hx : wt x = t) (i : Fin d) :
    (((univ.filter fun y : Fin d → Bool => wt y = t + Δ).filter (contRel d t Δ x)).filter
        (fun y => x i ≠ y i)).card ≤ (d - t - 1).choose (Δ - 1) := by
  have hcx : (hi x).card = t := hx
  by_cases hxi : x i = true
  · have : ((((univ.filter fun y : Fin d → Bool => wt y = t + Δ).filter (contRel d t Δ x)).filter
        (fun y => x i ≠ y i))) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro y hy
      have hy1 := (Finset.mem_filter.1 hy)
      have hy2 := (Finset.mem_filter.1 hy1.1)
      have hsub : hi x ⊆ hi y := hy2.2.2.2
      have : y i = true := by
        have := hsub (by simp [hi, hxi] : i ∈ hi x)
        simpa [hi] using this
      exact hy1.2 (by rw [hxi, this])
    rw [this]; simp
  · have hxi' : x i = false := by simpa using hxi
    have hi_not : i ∉ hi x := by simp [hi, hxi']
    have hcomp : (((hi x)ᶜ).erase i).card = d - t - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_compl.2 hi_not), Finset.card_compl, Fintype.card_fin, hcx]
    rw [← hcomp, ← Finset.card_powersetCard]
    refine Finset.card_le_card_of_injOn (fun y => (hi y \ hi x).erase i) ?_ ?_
    · intro y hy
      have hy1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hy))
      have hy2 := (Finset.mem_filter.1 hy1.1)
      have hsub : hi x ⊆ hi y := hy2.2.2.2
      have hwy : (hi y).card = t + Δ := hy2.2.2.1
      have hyi : y i = true := by
        cases h : y i
        · exact absurd (by rw [hxi', h]) hy1.2
        · rfl
      have hiy : i ∈ hi y \ hi x := Finset.mem_sdiff.2 ⟨by simp [hi, hyi], hi_not⟩
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro a ha
        have ha' := Finset.mem_erase.1 ha
        exact Finset.mem_erase.2 ⟨ha'.1, Finset.mem_compl.2 (Finset.mem_sdiff.1 ha'.2).2⟩
      · rw [Finset.card_erase_of_mem hiy, Finset.card_sdiff_of_subset hsub, hwy, hcx]; omega
    · intro y hy y' hy' hyy
      have hy1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hy))
      have hy2 := (Finset.mem_filter.1 hy1.1)
      have hy1' := (Finset.mem_filter.1 (Finset.mem_coe.1 hy'))
      have hy2' := (Finset.mem_filter.1 hy1'.1)
      have hyi : y i = true := by
        cases h : y i
        · exact absurd (by rw [hxi', h]) hy1.2
        · rfl
      have hyi' : y' i = true := by
        cases h : y' i
        · exact absurd (by rw [hxi', h]) hy1'.2
        · rfl
      have hiy : i ∈ hi y \ hi x := Finset.mem_sdiff.2 ⟨by simp [hi, hyi], hi_not⟩
      have hiy' : i ∈ hi y' \ hi x := Finset.mem_sdiff.2 ⟨by simp [hi, hyi'], hi_not⟩
      have e : hi y \ hi x = hi y' \ hi x := by
        have := congrArg (insert i) hyy
        simpa [Finset.insert_erase hiy, Finset.insert_erase hiy'] using this
      apply hi_injective
      have s1 : hi x ⊆ hi y := hy2.2.2.2
      have s2 : hi x ⊆ hi y' := hy2'.2.2.2
      rw [← Finset.sdiff_union_of_subset s1, ← Finset.sdiff_union_of_subset s2, e]

theorem cnt_ly (d t Δ : ℕ) (hΔ : 1 ≤ Δ) (y : Fin d → Bool) (hy : wt y = t + Δ) (i : Fin d) :
    (((univ.filter fun x : Fin d → Bool => wt x = t).filter (fun x => contRel d t Δ x y)).filter
        (fun x => x i ≠ y i)).card ≤ (t + Δ - 1).choose (Δ - 1) := by
  have hcy : (hi y).card = t + Δ := hy
  by_cases hyi : y i = true
  · have hiy : i ∈ hi y := by simp [hi, hyi]
    have hcomp : ((hi y).erase i).card = t + Δ - 1 := by
      rw [Finset.card_erase_of_mem hiy, hcy]
    have hsymm : (t + Δ - 1).choose (Δ - 1) = (t + Δ - 1).choose t := by
      rw [← Nat.choose_symm (by omega : t ≤ t + Δ - 1)]
      congr 1; omega
    rw [hsymm, ← hcomp, ← Finset.card_powersetCard]
    refine Finset.card_le_card_of_injOn (fun x => hi x) ?_ ?_
    · intro x hx
      have hx1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hx))
      have hx2 := (Finset.mem_filter.1 hx1.1)
      have hsub : hi x ⊆ hi y := hx2.2.2.2
      have hxi : x i = false := by
        cases h : x i
        · rfl
        · exact absurd (by rw [h, hyi]) hx1.2
      have hinot : i ∉ hi x := by simp [hi, hxi]
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      exact ⟨fun a ha => Finset.mem_erase.2 ⟨fun h => hinot (h ▸ ha), hsub ha⟩, hx2.2.1⟩
    · intro x _ x' _ h
      exact hi_injective h
  · have : (((univ.filter fun x : Fin d → Bool => wt x = t).filter (fun x => contRel d t Δ x y)).filter
        (fun x => x i ≠ y i)) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      have hx1 := (Finset.mem_filter.1 hx)
      have hx2 := (Finset.mem_filter.1 hx1.1)
      have hsub : hi x ⊆ hi y := hx2.2.2.2
      have hyi' : y i = false := by simpa using hyi
      have : x i = false := by
        cases h : x i
        · rfl
        · have := hsub (by simp [hi, h] : i ∈ hi x)
          simp [hi, hyi'] at this
      exact hx1.2 (by rw [this, hyi'])
    rw [this]; simp


/-- Weighted bound for a layer function whose value is `false` on weight `t` and `true` on weight `t + Δ`. -/
theorem adv_layer (d : ℕ) (F : PFun (Fin d)) (t Δ : ℕ) (hΔ : 1 ≤ Δ) (htd : t + Δ ≤ d)
    (hX : ∀ x, wt x = t → x ∈ F.dom ∧ F.f x = false)
    (hY : ∀ y, wt y = t + Δ → y ∈ F.dom ∧ F.f y = true) :
    AdvAtLeast F (Real.sqrt (((d : ℝ) - t) * (t + Δ)) / Δ) := by
  have hdle : t ≤ d := by omega
  have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  set X := univ.filter (fun x : Fin d → Bool => wt x = t) with hXdef
  set Y := univ.filter (fun y : Fin d → Bool => wt y = t + Δ) with hYdef
  have hm : 0 < (d - t).choose Δ := Nat.choose_pos (by omega)
  have hm' : 0 < (t + Δ).choose Δ := Nat.choose_pos (by omega)
  have hlx : 0 < (d - t - 1).choose (Δ - 1) := Nat.choose_pos (by omega)
  have hly : 0 < (t + Δ - 1).choose (Δ - 1) := Nat.choose_pos (by omega)
  have hXn : X.Nonempty := by
    obtain ⟨S, hS⟩ := (Finset.powersetCard_nonempty (s := (univ : Finset (Fin d))) (n := t)).2
      (by simpa using hdle)
    have hS' := Finset.mem_powersetCard.1 hS
    refine ⟨fun j => decide (j ∈ S), ?_⟩
    simp only [hXdef, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [wt_eq_card_hi, hi_ofSet, hS'.2]
  have key := adv_of_relation F X Y (contRel d t Δ)
    (fun x hx => (hX x (Finset.mem_filter.1 hx).2).1)
    (fun y hy => (hY y (Finset.mem_filter.1 hy).2).1)
    (fun x hx => (hX x (Finset.mem_filter.1 hx).2).2)
    (fun y hy => (hY y (Finset.mem_filter.1 hy).2).2)
    (fun x y h => ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h.2.1⟩⟩)
    ((d - t).choose Δ : ℕ) ((t + Δ).choose Δ : ℕ) ((d - t - 1).choose (Δ - 1) : ℕ)
    ((t + Δ - 1).choose (Δ - 1) : ℕ)
    (by exact_mod_cast hm) (by exact_mod_cast hm') (by exact_mod_cast hlx) (by exact_mod_cast hly) hXn
    (fun x hx => by exact_mod_cast cnt_m d t Δ htd x (Finset.mem_filter.1 hx).2)
    (fun y hy => by exact_mod_cast cnt_m' d t Δ y (Finset.mem_filter.1 hy).2)
    (fun x hx i => by exact_mod_cast cnt_lx d t Δ hΔ x (Finset.mem_filter.1 hx).2 i)
    (fun y hy i => by exact_mod_cast cnt_ly d t Δ hΔ y (Finset.mem_filter.1 hy).2 i)
  have r1 := choose_ratio (d - t) Δ (by omega) hΔ
  have r2 := choose_ratio (t + Δ) Δ (by omega) hΔ
  have r1' : (((d - t).choose Δ : ℕ) : ℝ) * Δ = (((d - t - 1).choose (Δ - 1) : ℕ) : ℝ) * ((d : ℝ) - t) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) r1
    simp only [Nat.cast_mul] at this
    rw [this, Nat.cast_sub hdle]
  have r2' : (((t + Δ).choose Δ : ℕ) : ℝ) * Δ = (((t + Δ - 1).choose (Δ - 1) : ℕ) : ℝ) * ((t : ℝ) + Δ) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) r2
    simp only [Nat.cast_mul] at this
    rw [this]; push_cast; rfl
  have hlxr : (0 : ℝ) < (((d - t - 1).choose (Δ - 1) : ℕ) : ℝ) := by exact_mod_cast hlx
  have hlyr : (0 : ℝ) < (((t + Δ - 1).choose (Δ - 1) : ℕ) : ℝ) := by exact_mod_cast hly
  have eq : (((d - t).choose Δ : ℕ) : ℝ) * (((t + Δ).choose Δ : ℕ) : ℝ) /
      ((((d - t - 1).choose (Δ - 1) : ℕ) : ℝ) * (((t + Δ - 1).choose (Δ - 1) : ℕ) : ℝ))
      = (((d : ℝ) - t) * (t + Δ)) / (Δ : ℝ) ^ 2 := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    have : (((d - t).choose Δ : ℕ) : ℝ) * (((t + Δ).choose Δ : ℕ) : ℝ) * (Δ : ℝ) ^ 2
        = ((((d - t).choose Δ : ℕ) : ℝ) * Δ) * ((((t + Δ).choose Δ : ℕ) : ℝ) * Δ) := by ring
    rw [this, r1', r2']; ring
  rw [eq, Real.sqrt_div (by nlinarith [show (0:ℝ) ≤ d - t by linarith [(by exact_mod_cast hdle : (t:ℝ) ≤ d)]]), Real.sqrt_sq hΔr.le] at key
  exact key

end Expectiminimax
