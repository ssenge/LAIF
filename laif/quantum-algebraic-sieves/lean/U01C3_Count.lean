import Mathlib

/-!
# Counting two-colourings of a path by number of ones and adjacent pairs of twos

A word is a list of booleans, `true` standing for a position coloured 1 and `false` for a
position coloured 2. The number of words of length `a + c` with `a` ones, `c` twos and exactly `b`
indices `i` with positions `i` and `i + 1` both coloured 2 is
`C(a + 1, c - b) * C(c - 1, b)` for `c ≥ 1`, and `1` or `0` according to `b = 0` or not for `c = 0`.
-/

open Finset
open scoped Classical
namespace U01C3

/-- The number of indices at which two consecutive entries are both `false`. -/
def adj : List Bool → ℕ
  | x :: y :: t => (if x = false ∧ y = false then 1 else 0) + adj (y :: t)
  | _ => 0

/-- All words of length `k`. -/
def words : ℕ → Finset (List Bool)
  | 0 => {[]}
  | k + 1 => (words k).image (List.cons true) ∪ (words k).image (List.cons false)

theorem mem_words (k : ℕ) (l : List Bool) : l ∈ words k ↔ l.length = k := by
  induction k generalizing l with
  | zero => simp [words]
  | succ k ih =>
    cases l with
    | nil => simp [words]
    | cons x t => cases x <;> simp [words, ih]

theorem adj_cons_true (l : List Bool) : adj (true :: l) = adj l := by
  cases l <;> simp [adj]

theorem adj_cons_false (l : List Bool) :
    adj (false :: l) = adj l + (if l.head? = some false then 1 else 0) := by
  cases l with
  | nil => simp [adj]
  | cons y t => cases y <;> simp [adj] <;> omega


theorem card_words_succ (k : ℕ) (P : List Bool → Prop) [DecidablePred P] :
    ((words (k + 1)).filter P).card =
      ((words k).filter (fun l => P (true :: l))).card
        + ((words k).filter (fun l => P (false :: l))).card := by
  have hd : Disjoint ((words k).image (List.cons true)) ((words k).image (List.cons false)) := by
    rw [Finset.disjoint_left]
    intro l h1 h2
    simp only [mem_image] at h1 h2
    obtain ⟨a, -, rfl⟩ := h1
    obtain ⟨b, -, hb⟩ := h2
    simp at hb
  have e : words (k + 1) = (words k).image (List.cons true) ∪ (words k).image (List.cons false) := rfl
  rw [e, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd),
    Finset.filter_image, Finset.filter_image,
    Finset.card_image_of_injective _ (List.cons_injective),
    Finset.card_image_of_injective _ (List.cons_injective)]

/-- Words with `a` ones and `b` adjacent pairs of twos. -/
noncomputable def Tc (n a b : ℕ) : ℕ :=
  ((words n).filter (fun l => l.count true = a ∧ adj l = b)).card

/-- Those starting with a two. -/
noncomputable def Fc (n a b : ℕ) : ℕ :=
  ((words n).filter (fun l => l.count true = a ∧ adj l = b ∧ l.head? = some false)).card

/-- Those not starting with a two. -/
noncomputable def Nc (n a b : ℕ) : ℕ :=
  ((words n).filter (fun l => l.count true = a ∧ adj l = b ∧ l.head? ≠ some false)).card

theorem Tc_eq (n a b : ℕ) : Tc n a b = Nc n a b + Fc n a b := by
  unfold Tc Nc Fc
  rw [add_comm, ← Finset.card_union_of_disjoint]
  · congr 1
    ext l; simp only [mem_filter, mem_union]; tauto
  · rw [Finset.disjoint_left]
    intro l h1 h2
    simp only [mem_filter] at h1 h2
    exact h2.2.2.2 h1.2.2.2

theorem Nc_succ (n a b : ℕ) :
    Nc (n + 1) a b = if a = 0 then 0 else Tc n (a - 1) b := by
  unfold Nc
  rw [card_words_succ]
  have h2 : ((words n).filter (fun l => (false :: l).count true = a ∧ adj (false :: l) = b ∧
      (false :: l).head? ≠ some false)) = ∅ := by
    ext l; simp
  rw [h2, Finset.card_empty, add_zero]
  cases a with
  | zero => simp
  | succ a' =>
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, Tc]
    congr 1
    apply Finset.filter_congr
    intro l _
    simp [List.count_cons, adj_cons_true]

theorem Fc_succ (n a b : ℕ) :
    Fc (n + 1) a b = Nc n a b + (if b = 0 then 0 else Fc n a (b - 1)) := by
  unfold Fc
  rw [card_words_succ]
  have h1 : ((words n).filter (fun l => (true :: l).count true = a ∧ adj (true :: l) = b ∧
      (true :: l).head? = some false)) = ∅ := by
    ext l; simp
  rw [h1, Finset.card_empty, zero_add]
  have : ((words n).filter (fun l => (false :: l).count true = a ∧ adj (false :: l) = b ∧
      (false :: l).head? = some false)) =
      ((words n).filter (fun l => l.count true = a ∧ adj l = b ∧ l.head? ≠ some false)) ∪
      (if b = 0 then ∅ else
        (words n).filter (fun l => l.count true = a ∧ adj l = b - 1 ∧ l.head? = some false)) := by
    ext l
    simp only [mem_filter, mem_union, adj_cons_false, List.count_cons]
    by_cases hb : b = 0
    · subst hb
      by_cases hh : l.head? = some false <;> simp [hh]
    · by_cases hh : l.head? = some false
      · simp [hb, hh]; omega
      · simp [hb, hh]
  rw [this, Finset.card_union_of_disjoint]
  · rw [add_comm]; unfold Nc
    split_ifs <;> simp [add_comm]
  · split_ifs
    · simp
    · rw [Finset.disjoint_left]
      intro l h1 h2
      simp only [mem_filter] at h1 h2
      exact h1.2.2.2 h2.2.2.2


/-- Closed form for words starting with a two (`a` ones, `c` twos, `b` adjacent twos). -/
def Fcl (a c b : ℕ) : ℕ := if c = 0 then 0 else a.choose (c - b - 1) * (c - 1).choose b

/-- Closed form for all words. -/
def Tcl (a c b : ℕ) : ℕ :=
  if c = 0 then (if b = 0 then 1 else 0) else (a + 1).choose (c - b) * (c - 1).choose b

/-- Closed form for words not starting with a two. -/
def Ncl (a c b : ℕ) : ℕ :=
  if a = 0 then (if c = 0 ∧ b = 0 then 1 else 0) else Tcl (a - 1) c b

theorem Tcl_eq (a c b : ℕ) : Tcl a c b = Ncl a c b + Fcl a c b := by
  unfold Ncl
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [Tcl, Fcl]
    · simp [Nat.pos_iff_ne_zero.1 ha, Tcl, Fcl]
  · have hc0 : c ≠ 0 := Nat.pos_iff_ne_zero.1 hc
    by_cases hb : b < c
    · obtain ⟨m, hm⟩ : ∃ m, c - b = m + 1 := ⟨c - b - 1, by omega⟩
      have hm' : c - b - 1 = m := by omega
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp only [Tcl, Fcl, hc0, if_false, hm, hm', true_and, Nat.choose_succ_succ', zero_add,
          Nat.choose_zero_right, Nat.choose_zero_succ, if_true]
        rcases m with _ | m <;> simp
      · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        simp only [Tcl, Fcl, hc0, if_false, Nat.succ_ne_zero, Nat.add_sub_cancel, hm, hm',
          Nat.choose_succ_succ' (a' + 1) m]
        ring
    · have : (c - 1).choose b = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp [Tcl, Fcl, hc0, this]
      · simp [Nat.pos_iff_ne_zero.1 ha, Tcl, Fcl, hc0, this]

theorem Ncl_pos (a c b : ℕ) : Ncl a (c + 1) b = a.choose (c + 1 - b) * c.choose b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [Ncl, if_true, Nat.add_one_ne_zero, false_and, if_false]
    by_cases hb : b ≤ c
    · rw [Nat.choose_eq_zero_of_lt (show 0 < c + 1 - b by omega)]; simp
    · rw [Nat.choose_eq_zero_of_lt (show c < b by omega)]; simp
  · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    simp [Ncl, Tcl]

theorem Fcl_succ (a c b : ℕ) :
    Fcl a (c + 1) b = Ncl a c b + (if b = 0 then 0 else Fcl a c (b - 1)) := by
  rcases c with _ | c
  · rcases b with _ | b
    · rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp [Fcl, Ncl]
      · simp [Fcl, Ncl, Nat.pos_iff_ne_zero.1 ha, Tcl]
    · rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp [Fcl, Ncl]
      · simp [Fcl, Ncl, Nat.pos_iff_ne_zero.1 ha, Tcl]
  · rw [Ncl_pos]
    rcases b with _ | b
    · simp [Fcl]
    · have e1 : c + 1 + 1 - (b + 1) - 1 = c - b := by omega
      have e2 : c + 1 - (b + 1) = c - b := by omega
      have e3 : c + 1 - b - 1 = c - b := by omega
      simp only [Fcl, e1, e2, e3, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel,
        Nat.choose_succ_succ' c b]
      ring


theorem count_le_of_mem {n : ℕ} {l : List Bool} (h : l ∈ words n) : l.count true ≤ n := by
  rw [mem_words] at h
  rw [← h]; exact List.count_le_length

theorem Tc_zero_of_gt (n a b : ℕ) (h : n < a) : Tc n a b = 0 := by
  unfold Tc
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro l hl hh
  have := count_le_of_mem hl
  omega

theorem Nc_Fc_zero_of_gt (n a b : ℕ) (h : n < a) : Nc n a b = 0 ∧ Fc n a b = 0 := by
  have := Tc_zero_of_gt n a b h
  rw [Tc_eq] at this
  omega

theorem closed_forms : ∀ n a c b, a + c = n → Fc n a b = Fcl a c b ∧ Nc n a b = Ncl a c b := by
  intro n
  induction n with
  | zero =>
    intro a c b h
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ c = 0 := by omega
    constructor
    · simp [Fc, Fcl, words]
    · simp only [Nc, Ncl, words]
      by_cases hb : b = 0
      · subst hb; simp [Finset.filter_singleton, adj]
      · simp [Finset.filter_singleton, adj, hb, Ne.symm hb]
  | succ n ih =>
    intro a c b h
    constructor
    · rw [Fc_succ]
      rcases c with _ | c
      · have hn : n < a := by omega
        have h1 := Nc_Fc_zero_of_gt n a b hn
        have h2 := Nc_Fc_zero_of_gt n a (b - 1) hn
        rw [h1.1, h2.2]; simp [Fcl]
      · have := ih a c b (by omega)
        have h2 : (if b = 0 then 0 else Fc n a (b - 1)) = (if b = 0 then 0 else Fcl a c (b - 1)) := by
          split_ifs
          · rfl
          · exact (ih a c (b - 1) (by omega)).1
        rw [h2, this.2, Fcl_succ]
    · rw [Nc_succ]
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · have : c ≠ 0 := by omega
        simp [Ncl, this]
      · have hih := ih (a - 1) c b (by omega)
        have : Tc n (a - 1) b = Tcl (a - 1) c b := by
          rw [Tc_eq, hih.1, hih.2, Tcl_eq]
        rw [if_neg (Nat.pos_iff_ne_zero.1 ha), this]
        simp [Ncl, Nat.pos_iff_ne_zero.1 ha]

/-- The number of words with `a` ones, `c` twos and `b` adjacent pairs of twos. -/
theorem count_words (a c b : ℕ) : Tc (a + c) a b = Tcl a c b := by
  have h := closed_forms (a + c) a c b rfl
  rw [Tc_eq, h.1, h.2, Tcl_eq]

end U01C3
