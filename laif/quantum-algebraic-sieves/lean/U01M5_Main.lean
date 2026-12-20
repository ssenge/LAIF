import Mathlib
import U01M5_Walks
import QuantumSieveRun

/-!
# Existence of an admissible labelling of a path
-/

namespace U01M5

open Finset
open scoped Classical

variable {V : Type*} {t : ℕ}

theorem getD_ofFn {n : ℕ} (σ : Fin n → Bool) (j : ℕ) :
    (List.ofFn σ).getD j true = if h : j < n then σ ⟨j, h⟩ else true := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : j < n
  · simp [h]
  · simp [h]

theorem ffC_true_ofFn {n : ℕ} (σ : Fin n → Bool) :
    U01ZB.ffC true (List.ofFn σ) =
      (Finset.univ.filter (fun i : Fin n => ∃ h : i.1 + 1 < n,
        σ i = false ∧ σ ⟨i.1 + 1, h⟩ = false)).card := by
  rw [ffC_eq, List.length_ofFn, Finset.sum_range, Finset.card_filter]
  simp only [Bool.true_eq_false, false_and, if_false, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [getD_ofFn, getD_ofFn]
  by_cases h : i.1 + 1 < n
  · simp [h]
  · simp [h]


/-- **Existence of an admissible labelling.** -/
theorem kpath_adm_real [NeZero t] (G : SimpleGraph V) (s : V) (p : Fin (6 * t) ↪ V)
    (h0 : p 0 = s) (hadj : ∀ i (h : i.1 + 1 < 6 * t), G.Adj (p i) (p ⟨i.1 + 1, h⟩)) :
    ∀ π : V → Bool, U01ZB.kpAdm t (π ∘ p) →
      ∃ x : LWalk V t, x.w = p ∧ SolW G s x ∧ Adm t π x := by
  intro π hπ
  obtain ⟨hc1, hc2⟩ := hπ
  have c1 : (V1pos π ⟨p, fun _ => none, fun _ => none⟩ : Finset (Fin (6 * t))).card = 3 * t := by
    exact (count_true_ofFn (π ∘ p)).symm.trans hc1
  have c2 : (E2pos π ⟨p, fun _ => none, fun _ => none⟩ : Finset (Fin (6 * t))).card = t := by
    exact (ffC_true_ofFn (π ∘ p)).symm.trans hc2
  let x0 : LWalk V t := ⟨p, fun _ => none, fun _ => none⟩
  let x : LWalk V t := ⟨p, rankLab (V1pos π x0) c1, rankLab (E2pos π x0) c2⟩
  have e1 : V1pos π x = V1pos π x0 := rfl
  have e2 : E2pos π x = E2pos π x0 := rfl
  refine ⟨x, rfl, ⟨p.injective, h0, ?_⟩, ?_⟩
  · intro i h; exact hadj ⟨i, by omega⟩ h
  · refine ⟨c1, c2, ?_, ?_, ?_, ?_⟩
    · intro i; exact rankLab_isSome (V1pos π x0) c1 i
    · intro i; exact rankLab_isSome (E2pos π x0) c2 i
    · exact rankLab_injOn (V1pos π x0) c1
    · exact rankLab_injOn (E2pos π x0) c2

/-- **Fraction of admissible colourings for real labelled walks.** -/
theorem kpath_frac_real [NeZero t] [Fintype V] (G : SimpleGraph V) (s : V) (p : Fin (6 * t) ↪ V)
    (h0 : p 0 = s) (hadj : ∀ i (h : i.1 + 1 < 6 * t), G.Adj (p i) (p ⟨i.1 + 1, h⟩))
    (hcount : (Finset.univ.filter (fun π : V → Bool => U01ZB.kpAdm t (π ∘ p))).card * 2 ^ (6 * t) =
      Fintype.card (V → Bool) * (Finset.univ.filter (U01ZB.kpAdm t)).card) :
    QuantumSieveRun.kpathP t * (Fintype.card (V → Bool) : ℝ) ≤
      (Finset.univ.filter (fun π : V → Bool => ∃ x : LWalk V t, SolW G s x ∧ Adm t π x)).card := by
  have hsub : Finset.univ.filter (fun π : V → Bool => U01ZB.kpAdm t (π ∘ p)) ⊆
      Finset.univ.filter (fun π : V → Bool => ∃ x : LWalk V t, SolW G s x ∧ Adm t π x) := by
    intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    obtain ⟨x, -, hx, ha⟩ := kpath_adm_real G s p h0 hadj π hπ
    exact ⟨x, hx, ha⟩
  have hk := U01ZB.kpathP_eq t
  rw [U01ZB.kpAdm_card] at hcount
  have hcR : ((Finset.univ.filter (fun π : V → Bool => U01ZB.kpAdm t (π ∘ p))).card : ℝ) *
      2 ^ (6 * t) = (Fintype.card (V → Bool) : ℝ) *
        (((3 * t + 1).choose (2 * t) * (3 * t - 1).choose t : ℕ) : ℝ) := by
    exact_mod_cast hcount
  have hcard : (Fintype.card (Fin (6 * t) → Bool) : ℝ) = 2 ^ (6 * t) := by simp
  rw [hcard] at hk
  have hpos : (0 : ℝ) < 2 ^ (6 * t) := by positivity
  have heq : QuantumSieveRun.kpathP t * (Fintype.card (V → Bool) : ℝ) =
      (Finset.univ.filter (fun π : V → Bool => U01ZB.kpAdm t (π ∘ p))).card := by
    refine mul_right_cancel₀ hpos.ne' ?_
    calc QuantumSieveRun.kpathP t * (Fintype.card (V → Bool) : ℝ) * 2 ^ (6 * t)
        = (Fintype.card (V → Bool) : ℝ) * (QuantumSieveRun.kpathP t * 2 ^ (6 * t)) := by ring
      _ = _ := by rw [hk]; exact hcR.symm
  rw [heq]
  exact_mod_cast Finset.card_le_card hsub


/-! ### Non-vacuity: the path graph on six vertices, `t = 1` -/

instance : NeZero (1 : ℕ) := ⟨one_ne_zero⟩

/-- The embedding of the six positions as the six vertices of the path graph. -/
def pEmb : Fin (6 * 1) ↪ Fin 6 := Function.Embedding.refl _

/-- A colouring with colour 1 at positions `0, 3, 4` and colour 2 at positions `1, 2, 5`;
the only edge inside colour 2 is `{1, 2}`. -/
def piEx : Fin 6 → Bool := ![true, false, false, true, true, false]

/-- The explicit labelling. -/
def xEx : LWalk (Fin 6) 1 where
  w := id
  κ := ![some 0, none, none, some 1, some 2, none]
  lam := ![none, some 0, none, none, none, none]

theorem xEx_w : xEx.w = id := rfl

theorem piEx_adm : U01ZB.kpAdm 1 (piEx ∘ pEmb) := by
  unfold U01ZB.kpAdm; decide

theorem V1pos_ex : V1pos piEx xEx = {0, 3, 4} := by
  ext ⟨i, hi⟩
  simp only [V1pos, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff]
  interval_cases i <;> simp [piEx, xEx_w]

theorem E2pos_ex : E2pos piEx xEx = {1} := by
  ext ⟨i, hi⟩
  simp only [E2pos, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Fin.ext_iff]
  by_cases h5 : i = 5
  · subst h5
    constructor
    · rintro ⟨h, _⟩; omega
    · intro h; exact absurd h (by decide)
  · have hi5 : i < 5 := by omega
    interval_cases i <;> simp [piEx, xEx_w]

theorem xEx_sol : SolW (SimpleGraph.pathGraph 6) 0 xEx := by
  refine ⟨fun a b h => h, rfl, ?_⟩
  intro i h
  simp only [xEx, id, SimpleGraph.pathGraph_adj]
  exact Or.inl trivial

theorem xEx_adm : Adm 1 piEx xEx := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [V1pos_ex]; decide
  · rw [E2pos_ex]; decide
  · intro i; rw [V1pos_ex]; fin_cases i <;> simp [xEx]
  · intro i; rw [E2pos_ex]; fin_cases i <;> simp [xEx]
  · rw [V1pos_ex]; intro i hi j hj h
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> simp_all [xEx]
  · rw [E2pos_ex]; intro i hi j hj h
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hi hj
    rw [hi, hj]

/-- Hypotheses of `kpath_adm_real` hold for the path graph and the theorem returns a labelling. -/
theorem kpath_adm_real_inst :
    ∃ x : LWalk (Fin 6) 1, x.w = pEmb ∧ SolW (SimpleGraph.pathGraph 6) 0 x ∧ Adm 1 piEx x :=
  kpath_adm_real (SimpleGraph.pathGraph 6) 0 pEmb rfl
    (fun i h => by simp [pEmb, SimpleGraph.pathGraph_adj]) piEx piEx_adm

/-- Failing case: a colouring with the wrong number of colour 1 positions is not admissible
for any labelling. -/
theorem not_adm_const_true (x : LWalk (Fin 6) 1) : ¬ Adm 1 (fun _ => true) x := by
  intro h
  have : V1pos (fun _ => true) x = Finset.univ := by
    ext i; simp [V1pos]
  have h1 := h.1
  rw [this] at h1
  simp at h1

end U01M5
