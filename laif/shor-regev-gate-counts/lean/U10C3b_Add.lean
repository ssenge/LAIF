import Mathlib
import U10C3b_Scan
/-! Carry scans, adders, subtraction, selection. -/
namespace U10C3b

/-- Scan of a finite-state cell over interleaved pairs, with one bit of carry state. -/
def scanI (δ : Bool → Bool → Bool → Bool × Bool) : Bool → List Bool → List Bool
  | c, p :: q :: r => (δ c p q).2 :: scanI δ (δ c p q).1 r
  | c, _ => [c]

/-- The function computed by one cell, as a list function. -/
def cellFn (δ : Bool → Bool → Bool → Bool × Bool) (l : List Bool) : List Bool :=
  [(δ (l.getD 0 false) (l.getD 1 false) (l.getD 2 false)).1,
   (δ (l.getD 0 false) (l.getD 1 false) (l.getD 2 false)).2]

lemma cell_hasC (δ : Bool → Bool → Bool → Bool × Bool) : HasC 3 2 (2 * (3 * 2 ^ 3)) (cellFn δ) :=
  HasC.univ 3 2 _ (by intro x hx; simp [cellFn])

lemma HasC.scan (δ : Bool → Bool → Bool → Bool × Bool) (κ : ℕ) (hδ : HasC 3 2 κ (cellFn δ)) (w : ℕ) :
    HasC (1 + 2 * w) (w + 1) (w * κ) (fun x => scanI δ (x.getD 0 false) (x.drop 1)) := by
  induction w with
  | zero =>
    have h := HasC.wire' 1 1 [2] rfl (by simp)
    refine (h.mono (by simp)).congr ?_
    intro x hx
    match x, hx with
    | [c], _ => simp [scanI]
  | succ w ih =>
    have hA := hδ.par (HasC.id (2 * w))
    have hB := HasC.wire' (2 + 2 * w) (1 + (1 + 2 * w)) ([3, 2] ++ (List.range (2 * w)).map (· + 2 + 2))
      (by simp; omega) (by intro t ht; simp at ht; omega)
    have hC := (HasC.id 1).par ih
    have hD := (hA.comp hB).comp hC
    rw [show 1 + 2 * (w + 1) = 3 + 2 * w by ring, show w + 1 + 1 = 1 + (w + 1) by ring]
    refine (hD.mono ?_).congr ?_
    · nlinarith
    · intro x hx
      rcases x with _ | ⟨c, _ | ⟨p, _ | ⟨q, r⟩⟩⟩
      · exfalso; simp at hx <;> omega
      · exfalso; simp at hx <;> omega
      · exfalso; simp at hx <;> omega
      · have hr : r.length = 2 * w := by simp at hx; omega
        simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
        have hW : List.map (fun t => (false :: true :: (cellFn δ [c, p, q] ++ r)).getD t false)
            ([3, 2] ++ List.map (fun x => x + 2 + 2) (List.range (2 * w))) =
            [(δ c p q).2, (δ c p q).1] ++ r := by
          have hs := sel_eval (cellFn δ [c, p, q] ++ r) 2 (2 * w) (by simp [cellFn, hr]; omega)
          rw [List.map_append, hs]
          simp [cellFn, List.getD_eq_getElem?_getD, List.drop_append]
          omega
        rw [hW]
        simp [scanI]

/-- Interleave two words. -/
def ilv : List Bool → List Bool → List Bool
  | p :: ps, q :: qs => p :: q :: ilv ps qs
  | _, _ => []

/-- Wire indices that read the interleaving of the slices `[o1, o1+w)` and `[o2, o2+w)` of the input. -/
def ilvIdx : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | w + 1, o1, o2 => (2 + o1) :: (2 + o2) :: ilvIdx w (o1 + 1) (o2 + 1)

lemma ilvIdx_length (w o1 o2 : ℕ) : (ilvIdx w o1 o2).length = 2 * w := by
  induction w generalizing o1 o2 with
  | zero => rfl
  | succ w ih => simp [ilvIdx, ih]; ring

lemma ilvIdx_lt (w o1 o2 a : ℕ) (h1 : o1 + w ≤ a) (h2 : o2 + w ≤ a) : ∀ t ∈ ilvIdx w o1 o2, t < 2 + a := by
  induction w generalizing o1 o2 with
  | zero => simp [ilvIdx]
  | succ w ih =>
    intro t ht
    simp only [ilvIdx, List.mem_cons] at ht
    rcases ht with rfl | rfl | ht
    · omega
    · omega
    · exact ih (o1 + 1) (o2 + 1) (by omega) (by omega) t ht

lemma ilvIdx_eval (x : List Bool) (w : ℕ) : ∀ (o1 o2 : ℕ), o1 + w ≤ x.length → o2 + w ≤ x.length →
    (ilvIdx w o1 o2).map (fun t => (false :: true :: x).getD t false)
      = ilv ((x.drop o1).take w) ((x.drop o2).take w) := by
  induction w with
  | zero => intros; simp [ilvIdx, ilv]
  | succ w ih =>
    intro o1 o2 h1 h2
    have e1 : x.drop o1 = x[o1] :: x.drop (o1 + 1) := List.drop_eq_getElem_cons (by omega)
    have e2 : x.drop o2 = x[o2] :: x.drop (o2 + 1) := List.drop_eq_getElem_cons (by omega)
    rw [e1, e2]
    simp only [ilvIdx, List.map_cons, List.take_succ_cons, ilv]
    rw [ih (o1 + 1) (o2 + 1) (by omega) (by omega)]
    have g1 : (false :: true :: x).getD (2 + o1) false = x[o1] := by
      rw [show 2 + o1 = o1 + 2 by ring, getD_cons2']; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show o1 < x.length by omega)]
    have g2 : (false :: true :: x).getD (2 + o2) false = x[o2] := by
      rw [show 2 + o2 = o2 + 2 by ring, getD_cons2']; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show o2 < x.length by omega)]
    rw [g1, g2]

/-- Full adder cell, with the second operand optionally complemented. -/
def addCell (nq : Bool) (c p q : Bool) : Bool × Bool :=
  ((c && p) || (c && xor q nq) || (p && xor q nq), xor (xor c p) (xor q nq))

lemma ofBits_scan_add (nq : Bool) : ∀ (p q : List Bool) (c : Bool), p.length = q.length →
    ofBits (scanI (addCell nq) c (ilv p q)) = c.toNat + ofBits p + ofBits (q.map (fun b => xor b nq)) := by
  intro p
  induction p with
  | nil => intro q c h; cases q <;> simp_all [ilv, scanI, ofBits]
  | cons a p ih =>
    intro q c h
    cases q with
    | nil => simp at h
    | cons b q =>
      simp only [List.length_cons, add_left_inj] at h
      simp only [ilv, scanI, ofBits, List.map_cons, ih q _ h, addCell]
      cases a <;> cases b <;> cases c <;> cases nq <;> simp <;> omega

lemma scan_length (δ) : ∀ (p q : List Bool) (c : Bool), p.length = q.length →
    (scanI δ c (ilv p q)).length = p.length + 1 := by
  intro p
  induction p with
  | nil => intro q c h; cases q <;> simp_all [ilv, scanI]
  | cons a p ih =>
    intro q c h
    cases q with
    | nil => simp at h
    | cons b q =>
      simp only [List.length_cons, add_left_inj] at h
      simp [ilv, scanI, ih q _ h]

/-- Adder (or, with `nq` and carry-in, subtractor) circuit on two `w`-bit words. -/
lemma HasC.addw (w : ℕ) (nq c0 : Bool) :
    HasC (w + w) (w + 1) (w * (2 * (3 * 2 ^ 3)))
      (fun l => scanI (addCell nq) c0 (ilv (l.take w) (l.drop w))) := by
  have hA := HasC.wire' (w + w) (1 + 2 * w) ((if c0 then 1 else 0) :: ilvIdx w 0 w)
    (by simp [ilvIdx_length]; omega)
    (by
      intro t ht
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · split_ifs <;> omega
      · exact ilvIdx_lt w 0 w (w + w) (by omega) (by omega) t ht)
  have hB := HasC.scan (addCell nq) _ (cell_hasC _) w
  refine ((hA.comp hB).mono (by omega)).congr ?_
  intro x hx
  have hl : (x.take w).length = w := by simp; omega
  have := ilvIdx_eval x w 0 w (by omega) (by omega)
  simp only [List.map_cons, this]
  simp [List.drop_zero]
  have h2 : List.take w (List.drop w x) = List.drop w x := List.take_of_length_le (by simp; omega)
  rw [h2]
  cases c0 <;> simp

end U10C3b
