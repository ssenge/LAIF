import WMNP.Defs

/-!
# Reading the codes: header, length and matrix entries
-/

namespace WeightMatching

theorem blk_rep (n : ℕ) (r : List Bool) : blk (List.replicate n true ++ false :: r) = n := by
  induction n with
  | zero => simp [blk]
  | succ n ih => simp [List.replicate_succ, blk] at ih ⊢

theorem rest_rep (n : ℕ) (r : List Bool) : rest (List.replicate n true ++ false :: r) = r := by
  induction n with
  | zero => simp [rest]
  | succ n ih => simp [List.replicate_succ, rest] at ih ⊢

theorem blk_unary (n : ℕ) (r : List Bool) : blk (unary n ++ r) = n := by
  simpa [unary] using blk_rep n r
theorem rest_unary (n : ℕ) (r : List Bool) : rest (unary n ++ r) = r := by
  simpa [unary] using rest_rep n r

theorem length_rows {m l : ℕ} (M : Fin m → Fin l → Bool) : (rows M).length = m * l := by
  simp [rows, List.length_flatMap]

theorem rows_succ {m l : ℕ} (M : Fin (m+1) → Fin l → Bool) :
    rows M = (List.finRange l).map (M 0) ++ rows (fun a : Fin m => M a.succ) := by
  simp [rows, List.finRange_succ, List.flatMap_cons, List.flatMap_map]

theorem getD_rows {m l : ℕ} (M : Fin m → Fin l → Bool) (a : Fin m) (b : Fin l) :
    (rows M).getD (a.val * l + b.val) false = M a b := by
  induction m with
  | zero => exact a.elim0
  | succ m ih =>
    rw [rows_succ]
    refine Fin.cases ?_ (fun a' => ?_) a
    · have hb : b.val < ((List.finRange l).map (M 0)).length := by simp
      simp only [Fin.val_zero, zero_mul, zero_add]
      rw [List.getD_append _ _ _ _ hb]
      simp [List.getD_eq_getElem?_getD]
    · have : ¬ (a'.succ.val * l + b.val < ((List.finRange l).map (M 0)).length) := by
        simp [Fin.val_succ, Nat.succ_mul]; omega
      rw [List.getD_append_right _ _ _ _ (by simpa using this)]
      have h2 : a'.succ.val * l + b.val - ((List.finRange l).map (M 0)).length = a'.val * l + b.val := by
        simp [Fin.val_succ, Nat.succ_mul]; omega
      rw [h2]; exact ih _ a'

theorem rows_surj {m l : ℕ} (x : List Bool) (h : x.length = m * l) : ∃ M : Fin m → Fin l → Bool, rows M = x := by
  refine ⟨fun a b => x.getD (a.val * l + b.val) false, ?_⟩
  apply List.ext_getElem
  · rw [length_rows, h]
  · intro p h1 h2
    have hl : 0 < l := by
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · exfalso; rw [h] at h2; simp at h2
      · exact hl
    have hpl : p / l < m := by
      rw [Nat.div_lt_iff_lt_mul hl]; rw [length_rows] at h1; simpa using h1
    have hp : (⟨p / l, hpl⟩ : Fin m).val * l + (⟨p % l, Nat.mod_lt _ hl⟩ : Fin l).val = p := by
      simp [Nat.div_add_mod']
    have := getD_rows (fun (a : Fin m) (b : Fin l) => x.getD (a.val * l + b.val) false)
      ⟨p / l, hpl⟩ ⟨p % l, Nat.mod_lt _ hl⟩
    rw [hp] at this
    try simp only [hp] at this
    rw [List.getD_eq_getElem _ _ h1] at this
    rw [this, List.getD_eq_getElem _ _ h2]

theorem unary_split (x : List Bool) (h : blk x < x.length) : x = unary (blk x) ++ rest x := by
  have hx : x = x.takeWhile id ++ x.dropWhile id := (List.takeWhile_append_dropWhile).symm
  have hne : x.dropWhile id ≠ [] := by
    intro hn
    have h3 := hx
    rw [hn, List.append_nil] at h3
    apply absurd h
    unfold blk
    rw [← h3]; omega
  have hhd := List.head_dropWhile_not id hne
  rcases hd : x.dropWhile id with _ | ⟨a, r⟩
  · exact absurd hd hne
  · have ha : a = false := by
      simp [hd] at hhd; exact hhd
    have hall : ∀ b ∈ x.takeWhile id, b = true := fun b hb => by simpa using List.mem_takeWhile_imp hb
    have hrep : x.takeWhile id = List.replicate (blk x) true := by
      rw [blk]; exact (List.eq_replicate_iff.2 ⟨rfl, hall⟩)
    have hr : rest x = r := by simp [rest, hd]
    conv_lhs => rw [hx]
    rw [hrep, hd, ha, hr]; simp [unary]

theorem length_header (x : List Bool) : x.length ≤ blk x + 1 + (rest x).length := by
  have h1 : x.length = (x.takeWhile id).length + (x.dropWhile id).length := by
    rw [← List.length_append, List.takeWhile_append_dropWhile]
  have h2 : (x.dropWhile id).length ≤ 1 + (rest x).length := by
    simp [rest]; omega
  rw [h1]; unfold blk; omega

theorem rows_inj {m l : ℕ} {M M' : Fin m → Fin l → Bool} (h : rows M = rows M') : M = M' := by
  funext a b
  rw [← getD_rows M a b, ← getD_rows M' a b, h]

theorem unary_inj {n n' : ℕ} {r r' : List Bool} (h : unary n ++ r = unary n' ++ r') : n = n' ∧ r = r' := by
  refine ⟨?_, ?_⟩
  · simpa [blk_unary] using congrArg blk h
  · simpa [rest_unary] using congrArg rest h

theorem WM01.enc_injective : Function.Injective WM01.enc := by
  rintro ⟨n, d, o, t, W1, W1', W2, W2', W3, W3'⟩ ⟨n', d', o', t', V1, V1', V2, V2', V3, V3'⟩ h0
  simp only [WM01.enc, List.append_assoc] at h0
  obtain ⟨rfl, h1⟩ := unary_inj h0
  obtain ⟨rfl, h2⟩ := unary_inj h1
  obtain ⟨rfl, h3⟩ := unary_inj h2
  obtain ⟨rfl, h4⟩ := unary_inj h3
  obtain ⟨e1, h5⟩ := List.append_inj h4 (by simp [length_rows])
  obtain ⟨e2, h6⟩ := List.append_inj h5 (by simp [length_rows])
  obtain ⟨e3, h7⟩ := List.append_inj h6 (by simp [length_rows])
  obtain ⟨e4, h8⟩ := List.append_inj h7 (by simp [length_rows])
  obtain ⟨e5, e6⟩ := List.append_inj h8 (by simp [length_rows])
  obtain rfl := rows_inj e1
  obtain rfl := rows_inj e2
  obtain rfl := rows_inj e3
  obtain rfl := rows_inj e4
  obtain rfl := rows_inj e5
  obtain rfl := rows_inj e6
  rfl

theorem Bip.enc_injective : Function.Injective Bip.enc := by
  rintro ⟨m, l, k, A⟩ ⟨m', l', k', A'⟩ h0
  simp only [Bip.enc, List.append_assoc] at h0
  obtain ⟨rfl, h1⟩ := unary_inj h0
  obtain ⟨rfl, h2⟩ := unary_inj h1
  obtain ⟨rfl, h3⟩ := unary_inj h2
  obtain rfl := rows_inj h3
  rfl

end WeightMatching
