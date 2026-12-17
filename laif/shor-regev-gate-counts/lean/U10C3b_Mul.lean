import Mathlib
import U10C3b_Add
/-! The multiplier interface and number-level circuits. -/
namespace U10C3b

/-- `s` gates compute the product of two `k`-bit integers as a `2k`-bit integer. -/
def MulC (k s : ℕ) : Prop :=
  HasC (k + k) (k + k) s (fun l => toBits (k + k) (ofBits (l.take k) * ofBits (l.drop k)))

lemma map_getD_replicate (x : List Bool) (r : ℕ) :
    (List.replicate r 0).map (fun t => (false :: true :: x).getD t false) = List.replicate r false := by
  simp [List.map_replicate]

/-- Product of a `j`-bit and a `j'`-bit integer from a `k`-bit multiplier, `j, j' ≤ k`. -/
lemma MulC.gen {k s : ℕ} (h : MulC k s) (j j' : ℕ) (hj : j ≤ k) (hj' : j' ≤ k) :
    HasC (j + j') (j + j') s (fun l => toBits (j + j') (ofBits (l.take j) * ofBits (l.drop j))) := by
  have hA := HasC.wire' (j + j') (k + k)
    ((List.range j).map (· + 2 + 0) ++ List.replicate (k - j) 0 ++
      (List.range j').map (· + 2 + j) ++ List.replicate (k - j') 0)
    (by simp; omega)
    (by intro t ht; simp at ht; omega)
  have hC := HasC.wire' (k + k) (j + j') ((List.range (j + j')).map (· + 2 + 0)) (by simp)
    (by intro t ht; simp at ht; omega)
  refine (((hA.comp h).comp hC).mono (by omega)).congr ?_
  intro x hx
  have hxj : (x.take j).length = j := by simp; omega
  have hxj' : (x.drop j).length = j' := by simp; omega
  have h1 := sel_eval x 0 j (by omega)
  have h2 := sel_eval x j j' (by omega)
  simp only [List.drop_zero] at h1
  rw [List.map_append, List.map_append, List.map_append, h1, h2]
  simp only [map_getD_replicate]
  set A := x.take j with hA'
  set B := List.replicate (k - j) false with hB'
  set C := (x.drop j).take j' with hC'
  set D := List.replicate (k - j') false with hD'
  have hCl : C = x.drop j := List.take_of_length_le (by simp; omega)
  have hAB : (A ++ B).length = k := by simp [hA', hB']; omega
  have hL : (A ++ B ++ C ++ D).take k = A ++ B := by
    rw [List.append_assoc, List.take_left' hAB]
  have hR : (A ++ B ++ C ++ D).drop k = C ++ D := by
    rw [List.append_assoc, List.drop_left' hAB]
  rw [sel_eval _ 0 (j + j') (by simp; omega), List.drop_zero, hL, hR]
  have o1 : ofBits (A ++ B) = ofBits A := by simp [ofBits_append, hB', ofBits_replicate_false]
  have o2 : ofBits (C ++ D) = ofBits C := by simp [ofBits_append, hD', ofBits_replicate_false]
  rw [o1, o2, hCl, show k + k = (j + j') + (k + k - (j + j')) by omega, toBits_take]

lemma ofBits_map_not (q : List Bool) : ofBits (q.map (fun b => xor b true)) = 2 ^ q.length - 1 - ofBits q := by
  induction q with
  | nil => simp [ofBits]
  | cons b q ih =>
    have h1 := ofBits_lt q
    rw [List.map_cons, ofBits, ih]
    simp only [List.length_cons, ofBits, pow_succ]
    have : 1 ≤ 2 ^ q.length := Nat.one_le_two_pow
    cases b <;> simp <;> omega

/-- Subtraction: `X + 2^w - Y` on `w`-bit words, as a `(w+1)`-bit word whose top bit is `[Y ≤ X]`. -/
lemma HasC.subNum (w : ℕ) :
    HasC (w + w) (w + 1) (w * (2 * (3 * 2 ^ 3)))
      (fun l => toBits (w + 1) (ofBits (l.take w) + 2 ^ w - ofBits (l.drop w))) := by
  refine (HasC.addw w true true).congr ?_
  intro x hx
  have hp : (x.take w).length = w := by simp; omega
  have hq : (x.drop w).length = w := by simp; omega
  have hv := ofBits_scan_add true (x.take w) (x.drop w) true (by rw [hp, hq])
  have hlen := scan_length (addCell true) (x.take w) (x.drop w) true (by rw [hp, hq])
  rw [ofBits_map_not, hq] at hv
  have h1 := ofBits_lt (x.take w)
  have h2 := ofBits_lt (x.drop w)
  rw [hp] at h1; rw [hq] at h2
  have := toBits_ofBits (scanI (addCell true) true (ilv (x.take w) (x.drop w)))
  rw [hlen, hp, hv] at this
  rw [← this]
  congr 1
  simp
  have : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  omega

/-- The multiplexer cell: the state is the selector. -/
def muxCell (c p q : Bool) : Bool × Bool := (c, if c then p else q)

lemma scan_mux : ∀ (p q : List Bool) (c : Bool), p.length = q.length →
    scanI muxCell c (ilv p q) = (if c then p else q) ++ [c] := by
  intro p
  induction p with
  | nil => intro q c h; cases q <;> simp_all [ilv, scanI]
  | cons a p ih =>
    intro q c h
    cases q with
    | nil => simp at h
    | cons b q =>
      simp only [List.length_cons, add_left_inj] at h
      simp only [ilv, scanI, muxCell, ih q c h]
      cases c <;> simp

/-- Scan with the carry taken from the first input bit. -/
lemma HasC.scanw (δ : Bool → Bool → Bool → Bool × Bool) (κ : ℕ) (hδ : HasC 3 2 κ (cellFn δ)) (w : ℕ) :
    HasC (1 + (w + w)) (w + 1) (w * κ)
      (fun x => scanI δ (x.getD 0 false) (ilv ((x.drop 1).take w) ((x.drop 1).drop w))) := by
  have hA := HasC.wire' (1 + (w + w)) (1 + 2 * w) (2 :: ilvIdx w 1 (1 + w))
    (by simp [ilvIdx_length]; omega)
    (by
      intro t ht
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · omega
      · exact ilvIdx_lt w 1 (1 + w) (1 + (w + w)) (by omega) (by omega) t ht)
  refine ((hA.comp (HasC.scan δ κ hδ w)).mono (by omega)).congr ?_
  intro x hx
  have h1 := ilvIdx_eval x w 1 (1 + w) (by omega) (by omega)
  simp only [List.map_cons, h1]
  have e : (false :: true :: x).getD 2 false = x.getD 0 false := by simpa using getD_cons2' x 0
  rw [e]
  simp only [List.getD_cons_zero, List.drop_succ_cons, List.drop_zero]
  have hd : List.drop (1 + w) x = List.drop w (List.drop 1 x) := by
    rw [List.drop_drop]
  rw [hd, List.take_of_length_le (show (List.drop w (List.drop 1 x)).length ≤ w by simp only [List.length_drop]; omega)]

end U10C3b
