import Mathlib
import U10C3b_Mul
/-! Number-level circuit calculus: `NF a b s G` says that `s` gates compute `x ↦ G x` from an `a`-bit
integer to a `b`-bit integer (the value is read modulo `2^b`). -/
namespace U10C3b

/-- `s` gates compute `G` from `a` input bits to `b` output bits. -/
def NF (a b s : ℕ) (G : ℕ → ℕ) : Prop := HasC a b s (fun l => toBits b (G (ofBits l)))

lemma ofBits_take (l : List Bool) (k : ℕ) : ofBits (l.take k) = ofBits l % 2 ^ k := by
  induction l generalizing k with
  | nil => simp [ofBits]
  | cons b l ih =>
    cases k with
    | zero => simp [ofBits, Nat.mod_one]
    | succ k =>
      simp only [List.take_succ_cons, ofBits, ih, pow_succ']
      rw [Nat.mod_mul]
      have e1 : (b.toNat + 2 * ofBits l) % 2 = b.toNat := by cases b <;> simp <;> omega
      have e2 : (b.toNat + 2 * ofBits l) / 2 = ofBits l := by cases b <;> simp <;> omega
      rw [e1, e2]

lemma ofBits_drop (l : List Bool) (k : ℕ) : ofBits (l.drop k) = ofBits l / 2 ^ k := by
  induction l generalizing k with
  | nil => simp [ofBits]
  | cons b l ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.drop_succ_cons, ofBits, ih, pow_succ']
      rw [← Nat.div_div_eq_div_mul]
      have e2 : (b.toNat + 2 * ofBits l) / 2 = ofBits l := by cases b <;> simp <;> omega
      rw [e2]

lemma toBits_zero (w : ℕ) : toBits w 0 = List.replicate w false := by
  induction w with
  | zero => rfl
  | succ w ih => simp [toBits, ih, List.replicate_succ]

lemma toBits_pack (b b' A B : ℕ) (hA : A < 2 ^ b) :
    toBits (b + b') (A + 2 ^ b * B) = toBits b A ++ toBits b' B := by
  rw [toBits_add]
  have h1 : (A + 2 ^ b * B) % 2 ^ b = A % 2 ^ b := by simp [Nat.add_mul_mod_self_left]
  have h2 : (A + 2 ^ b * B) / 2 ^ b = B := by
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hA]; simp
  rw [toBits_congr h1, h2]

lemma toBits_take_ofBits (m : List Bool) (len : ℕ) (h : len ≤ m.length) :
    toBits len (ofBits m) = m.take len := by
  have e := toBits_ofBits m
  have h2 := toBits_take len (m.length - len) (ofBits m)
  rw [show len + (m.length - len) = m.length by omega, e] at h2
  exact h2.symm

lemma NF.congr {a b s : ℕ} {G G' : ℕ → ℕ} (h : NF a b s G) (hG : ∀ v < 2 ^ a, G v = G' v) :
    NF a b s G' :=
  HasC.congr h (fun x hx => by
    have := ofBits_lt x
    rw [hx] at this
    rw [hG _ this])

lemma NF.mono {a b s s' : ℕ} {G : ℕ → ℕ} (h : NF a b s G) (hs : s ≤ s') : NF a b s' G :=
  HasC.mono h hs

lemma NF.comp {a b c s t : ℕ} {G H : ℕ → ℕ} (hf : NF a b s G) (hg : NF b c t H) :
    NF a c (s + t) (fun v => H (G v % 2 ^ b)) := by
  refine (HasC.comp hf hg).congr ?_
  intro x hx
  simp only [ofBits_toBits]

lemma NF.id (a : ℕ) : NF a a 0 (fun v => v) :=
  (HasC.id a).congr (fun x hx => by rw [← hx]; exact (toBits_ofBits x).symm)

lemma NF.slice (a off len : ℕ) (h : off + len ≤ a) : NF a len 0 (fun v => v / 2 ^ off % 2 ^ len) := by
  refine (HasC.wire' a len ((List.range len).map (· + 2 + off)) (by simp) (by
    intro t ht; simp at ht; omega)).congr ?_
  intro x hx
  rw [sel_eval x off len (by omega), toBits_mod, ← ofBits_drop,
    toBits_take_ofBits _ _ (by simp; omega)]

lemma NF.fan {a b b' s t : ℕ} {G H : ℕ → ℕ} (hG : NF a b s G) (hH : NF a b' t H) :
    NF a (b + b') (s + t) (fun v => G v % 2 ^ b + 2 ^ b * (H v % 2 ^ b')) := by
  refine (HasC.fan hG hH).congr ?_
  intro x hx
  rw [toBits_pack _ _ _ _ (Nat.mod_lt _ (by positivity)), toBits_mod, toBits_mod]

lemma NF.par {a₁ a₂ b₁ b₂ s t : ℕ} {G H : ℕ → ℕ} (hG : NF a₁ b₁ s G) (hH : NF a₂ b₂ t H) :
    NF (a₁ + a₂) (b₁ + b₂) (s + t)
      (fun v => G (v % 2 ^ a₁) % 2 ^ b₁ + 2 ^ b₁ * (H (v / 2 ^ a₁) % 2 ^ b₂)) := by
  refine (HasC.par hG hH).congr ?_
  intro x hx
  rw [ofBits_take, ofBits_drop, toBits_pack _ _ _ _ (Nat.mod_lt _ (by positivity)), toBits_mod, toBits_mod]

lemma NF.const (a b c : ℕ) : NF a b 0 (fun _ => c) := by
  refine (HasC.wire' a b ((toBits b c).map (fun x => if x then 1 else 0)) (by simp) (by
    intro t ht
    simp only [List.mem_map] at ht
    obtain ⟨y, _, rfl⟩ := ht
    split_ifs <;> omega)).congr ?_
  intro x hx
  rw [List.map_map]
  conv_rhs => rw [← List.map_id (toBits b c)]
  apply List.map_congr_left
  intro y _
  cases y <;> simp

lemma NF.zext (a b : ℕ) (h : a ≤ b) : NF a b 0 (fun v => v) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  refine (HasC.wire' a (a + c) ((List.range a).map (· + 2 + 0) ++ List.replicate c 0) (by simp) (by
    intro t ht; simp at ht; omega)).congr ?_
  intro x hx
  rw [List.map_append, sel_eval x 0 a (by omega), map_getD_replicate, List.drop_zero,
    List.take_of_length_le (by omega), toBits_add]
  have h1 : toBits a (ofBits x) = x := by rw [← hx]; exact toBits_ofBits x
  have h2 : ofBits x / 2 ^ a = 0 := Nat.div_eq_of_lt (by have := ofBits_lt x; rwa [hx] at this)
  rw [h1, h2, toBits_zero]

lemma pack_mod (j A B : ℕ) (hA : A < 2 ^ j) : (A + 2 ^ j * B) % 2 ^ j = A := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hA]

lemma pack_div (j A B : ℕ) (hA : A < 2 ^ j) : (A + 2 ^ j * B) / 2 ^ j = B := by
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hA]; simp

lemma pack_lt (j j' A B : ℕ) (hA : A < 2 ^ j) (hB : B < 2 ^ j') : A + 2 ^ j * B < 2 ^ (j + j') := by
  rw [pow_add]
  have : 2 ^ j * (B + 1) ≤ 2 ^ j * 2 ^ j' := Nat.mul_le_mul_left _ hB
  nlinarith

lemma NF.mulGen {k s : ℕ} (h : MulC k s) (j j' : ℕ) (hj : j ≤ k) (hj' : j' ≤ k) :
    NF (j + j') (j + j') s (fun v => (v % 2 ^ j) * (v / 2 ^ j)) := by
  refine (MulC.gen h j j' hj hj').congr ?_
  intro x hx
  rw [ofBits_take, ofBits_drop]

lemma NF.sq {k s : ℕ} (h : MulC k s) : NF k (k + k) s (fun v => v * v) := by
  have := (NF.fan (NF.id k) (NF.id k)).comp (NF.mulGen h k k le_rfl le_rfl)
  refine (this.mono (by omega)).congr ?_
  intro v hv
  have h1 : v % 2 ^ k = v := Nat.mod_eq_of_lt hv
  simp only [h1]
  rw [Nat.mod_eq_of_lt (pack_lt k k v v hv hv), pack_mod k v v hv, pack_div k v v hv]

lemma NF.mulConst {k s : ℕ} (h : MulC k s) (j j' : ℕ) (hj : j ≤ k) (hj' : j' ≤ k) (c : ℕ)
    (hc : c < 2 ^ j') : NF j (j + j') s (fun v => v * c) := by
  have := (NF.fan (NF.id j) (NF.const j j' c)).comp (NF.mulGen h j j' hj hj')
  refine (this.mono (by omega)).congr ?_
  intro v hv
  have h1 : v % 2 ^ j = v := Nat.mod_eq_of_lt hv
  have h2 : c % 2 ^ j' = c := Nat.mod_eq_of_lt hc
  simp only [h1, h2]
  rw [Nat.mod_eq_of_lt (pack_lt j j' v c hv hc), pack_mod j v c hv, pack_div j v c hv]

lemma NF.mulPair {k s : ℕ} (h : MulC k s) (j j' : ℕ) (hj : j ≤ k) (hj' : j' ≤ k) :
    NF (j + j') (j + j') s (fun v => (v % 2 ^ j) * (v / 2 ^ j)) := NF.mulGen h j j' hj hj'

lemma NF.subNum (w : ℕ) :
    NF (w + w) (w + 1) (w * (2 * (3 * 2 ^ 3))) (fun v => v % 2 ^ w + 2 ^ w - v / 2 ^ w) := by
  refine (HasC.subNum w).congr ?_
  intro x hx
  rw [ofBits_take, ofBits_drop]

lemma NF.muxNum (w : ℕ) :
    NF (1 + (w + w)) (w + 1) (w * (2 * (3 * 2 ^ 3)))
      (fun v => (if v % 2 = 1 then v / 2 % 2 ^ w else v / 2 / 2 ^ w) + 2 ^ w * (v % 2)) := by
  refine ((HasC.scanw muxCell _ (cell_hasC muxCell) w)).congr ?_
  intro x hx
  rcases x with _ | ⟨c, xs⟩
  · exfalso; simp only [List.length_nil] at hx; omega
  simp only [List.length_cons] at hx
  have hxs : xs.length = w + w := by omega
  have hP : (xs.take w).length = w := by simp; omega
  have hQ : (xs.drop w).length = w := by simp; omega
  simp only [List.getD_cons_zero, List.drop_succ_cons, List.drop_zero]
  rw [scan_mux _ _ _ (by rw [hP, hQ])]
  have e0 : ofBits (c :: xs) % 2 = c.toNat := by
    simp only [ofBits]; cases c <;> simp <;> omega
  have e1 : ofBits (c :: xs) / 2 = ofBits xs := by
    simp only [ofBits]; cases c <;> simp <;> omega
  rw [e0, e1]
  have hl : ∀ L : List Bool, L.length = w → toBits w (ofBits L) = L := fun L hL => by
    rw [← hL]; exact toBits_ofBits L
  have hS : toBits (w + 1) ((if c.toNat = 1 then ofBits xs % 2 ^ w else ofBits xs / 2 ^ w) + 2 ^ w * c.toNat) =
      (if c = true then xs.take w else xs.drop w) ++ [c] := by
    have hlt : (if c.toNat = 1 then ofBits xs % 2 ^ w else ofBits xs / 2 ^ w) < 2 ^ w := by
      split_ifs
      · exact Nat.mod_lt _ (by positivity)
      · have := ofBits_lt xs
        rw [hxs] at this
        apply Nat.div_lt_of_lt_mul
        rw [← pow_add]; exact this
    rw [toBits_pack _ _ _ _ hlt]
    cases c
    · simp [toBits, ← ofBits_drop, hl _ hQ]
    · simp [toBits, ← ofBits_take, hl _ hP]
  rw [hS]

end U10C3b
