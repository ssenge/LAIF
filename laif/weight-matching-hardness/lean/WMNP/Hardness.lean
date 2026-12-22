import WMNP.Toolkit
import WMNP.Codes

/-!
# The balanced biclique problem reduces to weight matching in polynomial time
-/

namespace WeightMatching

open PEqualNP.Library

/-! ### The instance attached to a bipartite graph -/

/-- The biadjacency matrix padded with zeros to a square matrix of size `m + l`. -/
def padA (J : Bip) : Fin (J.m + J.l) → Fin (J.m + J.l) → Bool := fun a b =>
  if h : a.val < J.m ∧ b.val < J.l then J.A ⟨a.val, h.1⟩ ⟨b.val, h.2⟩ else false

/-- The `k × k` block of ones in the upper left corner of an `n × n` matrix. -/
def blkM (n k : ℕ) : Fin n → Fin n → Bool := fun a b => decide (a.val < k ∧ b.val < k)

/-- The weight matching instance with all-ones outer layers, the padded matrix in the first network and the block in
the second network. -/
def instOf (J : Bip) : WM01 where
  n := J.m + J.l
  d := 1
  o := 1
  t := (J.m + J.l) + (J.m + J.l) + J.k * J.k
  W1 := fun _ _ => true
  W1' := fun _ _ => true
  W2 := padA J
  W2' := blkM (J.m + J.l) J.k
  W3 := fun _ _ => true
  W3' := fun _ _ => true

/-- The same instance as a balanced biclique instance of the library. -/
def bbcOf (J : Bip) : BBCInstance where
  n := J.m + J.l
  A := fun a b => (padA J a b).toNat
  h01 := fun a b => by cases padA J a b <;> simp
  k := J.k

theorem toInst_instOf (J : Bip) : (instOf J).toInst = toWM (bbcOf J) := by
  have h : ∀ a b : Fin (J.m + J.l), (blkM (J.m + J.l) J.k a b).toNat = block (J.m + J.l) J.k a b := by
    intro a b
    unfold blkM block
    by_cases h : a.val < J.k ∧ b.val < J.k <;> simp [h]
  simp only [WM01.toInst, toWM, instOf, bbcOf, Bool.toNat_true, h]

theorem exists_sub {N m : ℕ} (hm : m ≤ N) (S : Finset (Fin N)) (h : ∀ x ∈ S, x.val < m) :
    ∃ S0 : Finset (Fin m), S0.card = S.card ∧ ∀ a ∈ S0, Fin.castLE hm a ∈ S := by
  refine ⟨Finset.univ.filter fun a => Fin.castLE hm a ∈ S, ?_, fun a ha => (Finset.mem_filter.1 ha).2⟩
  have : (Finset.univ.filter fun a : Fin m => Fin.castLE hm a ∈ S).map (Fin.castLEEmb hm) = S := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.castLEEmb_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hx
      exact ⟨⟨x.val, h x hx⟩, by simpa using hx, by ext; simp⟩
  have h2 := congrArg Finset.card this
  rwa [Finset.card_map] at h2

theorem bbc_holds_iff (J : Bip) : (bbcOf J).Holds ↔ J.Holds := by
  have hm : J.m ≤ J.m + J.l := Nat.le_add_right _ _
  have hl : J.l ≤ J.m + J.l := Nat.le_add_left _ _
  constructor
  · rintro ⟨S, T, hS, hT, h⟩
    have hk : ∀ a ∈ S, ∀ b ∈ T, padA J a b = true := fun a ha b hb => by
      have := h a ha b hb
      simpa [bbcOf] using this
    rcases Nat.eq_zero_or_pos J.k with h0 | hpos
    · have h0' : J.k = 0 := h0
      refine ⟨∅, ∅, ?_, ?_, by simp⟩ <;> simp [h0']
    · have hSne : S.Nonempty := Finset.card_pos.1 (by have : S.card = J.k := hS; omega)
      have hTne : T.Nonempty := Finset.card_pos.1 (by have : T.card = J.k := hT; omega)
      have hSm : ∀ a ∈ S, a.val < J.m := fun a ha => by
        obtain ⟨b, hb⟩ := hTne
        have := hk a ha b hb
        unfold padA at this
        by_contra hc
        simp [hc] at this
      have hTl : ∀ b ∈ T, b.val < J.l := fun b hb => by
        obtain ⟨a, ha⟩ := hSne
        have := hk a ha b hb
        unfold padA at this
        by_contra hc
        simp [hc] at this
      obtain ⟨S0, hS0, hS0'⟩ := exists_sub hm S hSm
      obtain ⟨T0, hT0, hT0'⟩ := exists_sub hl T hTl
      refine ⟨S0, T0, hS0.trans hS, hT0.trans hT, fun a ha b hb => ?_⟩
      have := hk _ (hS0' a ha) _ (hT0' b hb)
      simpa [padA] using this
  · rintro ⟨S, T, hS, hT, h⟩
    refine ⟨S.map (Fin.castLEEmb hm), T.map (Fin.castLEEmb hl), ?_, ?_, ?_⟩
    · simpa [bbcOf] using hS
    · simpa [bbcOf] using hT
    · intro a ha b hb
      simp only [Finset.mem_map, Fin.castLEEmb_apply] at ha hb
      obtain ⟨a0, ha0, rfl⟩ := ha
      obtain ⟨b0, hb0, rfl⟩ := hb
      have := h a0 ha0 b0 hb0
      have e1 : ((Fin.castLEEmb hm) a0).val < J.m := a0.2
      have e2 : ((Fin.castLEEmb hl) b0).val < J.l := b0.2
      show ((if h : ((Fin.castLEEmb hm) a0).val < J.m ∧ ((Fin.castLEEmb hl) b0).val < J.l then
        J.A ⟨_, h.1⟩ ⟨_, h.2⟩ else false).toNat) = 1
      rw [dif_pos (And.intro e1 e2)]
      show (J.A a0 b0).toNat = 1
      rw [this]; rfl

theorem holds_iff (J : Bip) : (instOf J).toInst.Holds ↔ J.Holds := by
  rw [toInst_instOf, toWM_iff, bbc_holds_iff]


/-! ### Reading the header of a string -/

theorem blk_nil : blk ([] : List Bool) = 0 := by simp [blk]
theorem rest_nil : rest ([] : List Bool) = [] := by simp [rest]

theorem blk_le (x : List Bool) : blk x ≤ x.length := by
  have h1 := congrArg List.length (List.takeWhile_append_dropWhile (p := id) (l := x))
  simp only [List.length_append] at h1
  unfold blk; omega

theorem rest_eq_nil {x : List Bool} (h : ¬ blk x < x.length) : rest x = [] := by
  have h1 := congrArg List.length (List.takeWhile_append_dropWhile (p := id) (l := x))
  simp only [List.length_append] at h1
  have : (x.dropWhile id).length = 0 := by unfold blk at h; omega
  simp [rest, List.length_eq_zero_iff.1 this]

theorem len_step {x : List Bool} (h : blk x < x.length) : x.length = blk x + 1 + (rest x).length := by
  have h2 := congrArg List.length (unary_split x h)
  simp only [unary, List.length_append, List.length_replicate, List.length_singleton] at h2
  omega

theorem exists_code {x : List Bool}
    (h : x.length = blk x + blk (rest x) + blk (rest (rest x)) + 3 + blk x * blk (rest x)) :
    ∃ J : Bip, J.enc = x := by
  by_cases h1 : blk x < x.length
  swap
  · exfalso
    rw [rest_eq_nil h1] at h
    simp only [rest_nil, blk_nil] at h
    omega
  by_cases h2 : blk (rest x) < (rest x).length
  swap
  · exfalso
    have e := rest_eq_nil h2
    rw [e] at h
    simp only [blk_nil] at h
    have := len_step h1
    omega
  by_cases h3 : blk (rest (rest x)) < (rest (rest x)).length
  swap
  · exfalso
    have := len_step h1
    have := len_step h2
    omega
  have l1 := len_step h1
  have l2 := len_step h2
  have l3 := len_step h3
  obtain ⟨M, hM⟩ := rows_surj (m := blk x) (l := blk (rest x)) (rest (rest (rest x))) (by
    have : (rest (rest (rest x))).length = (rest (rest (rest x))).length := rfl
    rw [Nat.mul_comm]; nlinarith [l1, l2, l3, h])
  refine ⟨⟨blk x, blk (rest x), blk (rest (rest x)), M⟩, ?_⟩
  have e1 := unary_split x h1
  have e2 := unary_split (rest x) h2
  have e3 := unary_split (rest (rest x)) h3
  show unary (blk x) ++ unary (blk (rest x)) ++ unary (blk (rest (rest x))) ++ rows M = x
  rw [hM]
  calc unary (blk x) ++ unary (blk (rest x)) ++ unary (blk (rest (rest x))) ++ rest (rest (rest x))
      = unary (blk x) ++ (unary (blk (rest x)) ++ (unary (blk (rest (rest x))) ++ rest (rest (rest x)))) := by
        simp only [List.append_assoc]
    _ = unary (blk x) ++ (unary (blk (rest x)) ++ rest (rest x)) := by rw [← e3]
    _ = unary (blk x) ++ rest x := by rw [← e2]
    _ = x := e1.symm


/-! ### The reduction function -/

/-- The parameters read from the header of `c`. -/
def mm (c : List Bool) : ℕ := blk c
def ll (c : List Bool) : ℕ := blk (rest c)
def kk (c : List Bool) : ℕ := blk (rest (rest c))
def yy (c : List Bool) : List Bool := rest (rest (rest c))
def NN (c : List Bool) : ℕ := mm c + ll c

/-- The cell `(a, b)` of the padded matrix. -/
def g1 (c : List Bool) (a b : ℕ) : Bool :=
  decide (a < mm c) && decide (b < ll c) && (yy c).getD (a * ll c + b) false

/-- The cell `(a, b)` of the block of ones. -/
def g2 (c : List Bool) (a b : ℕ) : Bool := decide (a < kk c) && decide (b < kk c)

def psi1 (c : List Bool) (p : ℕ) : Bool := g1 c (p / NN c) (p % NN c)
def psi2 (c : List Bool) (p : ℕ) : Bool := g2 c (p / NN c) (p % NN c)

/-- The image of a well-formed string. -/
def img (c : List Bool) : List Bool :=
  unary (NN c) ++ unary 1 ++ unary 1 ++ unary (NN c + NN c + kk c * kk c) ++ List.replicate (NN c) true ++
    List.replicate (NN c) true ++ (List.range (NN c * NN c)).map (psi1 c) ++
    (List.range (NN c * NN c)).map (psi2 c) ++ List.replicate (NN c) true ++ List.replicate (NN c) true

/-- **The reduction function.** -/
def red (c : List Bool) : List Bool :=
  if decide (c.length = mm c + ll c + kk c + 3 + mm c * ll c) then img c else []

/-! ### Correctness on codes -/

theorem eq_rows {m l : ℕ} (L : List Bool) (M : Fin m → Fin l → Bool) (hL : L.length = m * l)
    (h : ∀ a b : Fin _, L.getD (a.val * l + b.val) false = M a b) : L = rows M := by
  apply List.ext_getElem (by rw [hL, length_rows])
  intro i h1 h2
  have h1' : i < m * l := hL ▸ h1
  have hl : 0 < l := by
    rcases Nat.eq_zero_or_pos l with h0 | h0
    · subst h0; simp at h1'
    · exact h0
  have ha : i / l < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm] at h1'; exact h1')
  have hb : i % l < l := Nat.mod_lt _ hl
  have e := h ⟨i / l, ha⟩ ⟨i % l, hb⟩
  rw [← getD_rows M ⟨i / l, ha⟩ ⟨i % l, hb⟩] at e
  simp only [Nat.div_add_mod'] at e
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ (by rw [length_rows]; exact h1')] at e
  exact e

theorem tab_rows {n : ℕ} (g : ℕ → ℕ → Bool) :
    (List.range (n * n)).map (fun p => g (p / n) (p % n)) = rows (fun a b : Fin n => g a.val b.val) := by
  apply eq_rows _ _ (by simp)
  intro a b
  have hn : 0 < n := by have := a.2; omega
  have hi : a.val * n + b.val < n * n := by
    calc a.val * n + b.val < a.val * n + n := by have := b.2; omega
      _ = (a.val + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right _ a.2
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp only [List.getElem_map, List.getElem_range]
  have e1 : (a.val * n + b.val) / n = a.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt b.2]; simp
  have e2 : (a.val * n + b.val) % n = b.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt b.2
  rw [e1, e2]

theorem rows_const_col (n : ℕ) : rows (fun (_ : Fin n) (_ : Fin 1) => true) = List.replicate n true := by
  symm
  apply eq_rows _ _ (by simp)
  intro a b
  have hb : b.val = 0 := by omega
  simp [hb]

theorem rows_const_row (n : ℕ) : rows (fun (_ : Fin 1) (_ : Fin n) => true) = List.replicate n true := by
  symm
  apply eq_rows _ _ (by simp)
  intro a b
  have ha : a.val = 0 := by omega
  simp [ha]

theorem enc_eq (J : Bip) : J.enc = unary J.m ++ (unary J.l ++ (unary J.k ++ rows J.A)) := by
  simp [Bip.enc, List.append_assoc]

theorem enc_len (J : Bip) : J.enc.length = J.m + J.l + J.k + 3 + J.m * J.l := by
  simp only [Bip.enc, unary, List.length_append, List.length_replicate, List.length_singleton, length_rows]
  ring

theorem mm_enc (J : Bip) : mm J.enc = J.m := by rw [mm, enc_eq, blk_unary]
theorem ll_enc (J : Bip) : ll J.enc = J.l := by rw [ll, enc_eq, rest_unary, blk_unary]
theorem kk_enc (J : Bip) : kk J.enc = J.k := by rw [kk, enc_eq, rest_unary, rest_unary, blk_unary]
theorem yy_enc (J : Bip) : yy J.enc = rows J.A := by rw [yy, enc_eq, rest_unary, rest_unary, rest_unary]
theorem NN_enc (J : Bip) : NN J.enc = J.m + J.l := by rw [NN, mm_enc, ll_enc]

theorem red_enc (J : Bip) : red J.enc = (instOf J).enc := by
  have hlen : J.enc.length = mm J.enc + ll J.enc + kk J.enc + 3 + mm J.enc * ll J.enc := by
    rw [mm_enc, ll_enc, kk_enc, enc_len]
  unfold red
  rw [if_pos (by simpa using hlen)]
  have p1 : (List.range (NN J.enc * NN J.enc)).map (psi1 J.enc) = rows (padA J) := by
    rw [NN_enc]
    have := tab_rows (n := J.m + J.l) (g1 J.enc)
    unfold psi1
    rw [NN_enc] at *
    rw [this]
    congr 1
    funext a b
    unfold g1 padA
    rw [mm_enc, ll_enc, yy_enc]
    by_cases h : a.val < J.m ∧ b.val < J.l
    · rw [dif_pos h]
      have := getD_rows J.A ⟨a.val, h.1⟩ ⟨b.val, h.2⟩
      simp only at this
      simp only [decide_eq_true h.1, decide_eq_true h.2, Bool.true_and]
      exact this
    · rw [dif_neg h]
      by_cases h1 : a.val < J.m
      · have h2 : ¬ b.val < J.l := fun h2 => h ⟨h1, h2⟩
        simp [h2]
      · simp [h1]
  have p2 : (List.range (NN J.enc * NN J.enc)).map (psi2 J.enc) = rows (blkM (J.m + J.l) J.k) := by
    have := tab_rows (n := J.m + J.l) (g2 J.enc)
    unfold psi2
    rw [NN_enc] at *
    rw [this]
    congr 1
    funext a b
    unfold g2 blkM
    rw [kk_enc]
    simp
  unfold img
  rw [p1, p2, NN_enc, kk_enc]
  unfold WM01.enc instOf
  simp only [rows_const_col, rows_const_row]


/-! ### Polynomial time -/

theorem bt_lt {a b : List Bool → ℕ} (ha : UT a) (hb : UT b) : BT fun c => decide (a c < b c) :=
  bt_le (ut_add ha (ut_const 1)) hb

theorem pt_unary {e : List Bool → ℕ} (he : UT e) : PT fun c => unary (e c) :=
  pt_append he (pt_const [false])

theorem pt_yy : PT yy := by
  show PT fun c => rest (rest (rest c))
  exact pt_comp (pt_comp pt_rest pt_rest) pt_rest
theorem ut_mm : UT mm := ut_blk
theorem ut_ll : UT ll := by
  show UT fun c => blk (rest c)
  exact ut_comp pt_rest ut_blk
theorem ut_kk : UT kk := by
  show UT fun c => blk (rest (rest c))
  exact ut_comp (pt_comp pt_rest pt_rest) ut_blk
theorem ut_NN : UT NN := ut_add ut_mm ut_ll

theorem bt_psi1 : BT fun s => psi1 (env s) (arg s).length := by
  have pa : UT fun s => (arg s).length := ut_length pt_arg
  have uN : UT fun s => NN (env s) := ut_comp pt_env ut_NN
  have um : UT fun s => mm (env s) := ut_comp pt_env ut_mm
  have ul : UT fun s => ll (env s) := ut_comp pt_env ut_ll
  have ua : UT fun s => (arg s).length / NN (env s) := ut_div pa uN
  have ub : UT fun s => (arg s).length % NN (env s) := ut_mod pa uN
  have hy : PT fun s => yy (env s) := pt_comp pt_env pt_yy
  exact bt_and (bt_and (bt_lt ua um) (bt_lt ub ul)) (bt_getD hy (ut_add (ut_mul ua ul) ub))

theorem bt_psi2 : BT fun s => psi2 (env s) (arg s).length := by
  have pa : UT fun s => (arg s).length := ut_length pt_arg
  have uN : UT fun s => NN (env s) := ut_comp pt_env ut_NN
  have uk : UT fun s => kk (env s) := ut_comp pt_env ut_kk
  have ua : UT fun s => (arg s).length / NN (env s) := ut_div pa uN
  have ub : UT fun s => (arg s).length % NN (env s) := ut_mod pa uN
  exact bt_and (bt_lt ua uk) (bt_lt ub uk)

theorem pt_img : PT img := by
  have uNN : UT fun c => NN c * NN c := ut_mul ut_NN ut_NN
  have t1 := pt_tab (ψ := psi1) (N := fun c => NN c * NN c) bt_psi1 uNN
  have t2 := pt_tab (ψ := psi2) (N := fun c => NN c * NN c) bt_psi2 uNN
  have u1 : UT fun c => 1 := ut_const 1
  have uT : UT fun c => NN c + NN c + kk c * kk c := ut_add (ut_add ut_NN ut_NN) (ut_mul ut_kk ut_kk)
  exact pt_append (pt_append (pt_append (pt_append (pt_append (pt_append (pt_append
    (pt_append (pt_append (pt_unary ut_NN) (pt_unary u1)) (pt_unary u1)) (pt_unary uT)) ut_NN) ut_NN) t1) t2) ut_NN)
    ut_NN

theorem pt_red : PT red := by
  have hp : BT fun c => decide (c.length = mm c + ll c + kk c + 3 + mm c * ll c) :=
    bt_eq (ut_length pt_id) (ut_add (ut_add (ut_add (ut_add ut_mm ut_ll) ut_kk) (ut_const 3)) (ut_mul ut_mm ut_ll))
  exact pt_guard hp pt_img

theorem enc_ne_nil (I : WM01) : I.enc ≠ [] := by
  simp [WM01.enc, unary]

/-- **The reduction**, computed by a polynomial-time Turing machine. -/
theorem biclique_reducible : PolyTimeReducible BicliqueLang WMLang := by
  refine ⟨red, pt_red, fun x => ?_⟩
  by_cases hx : x.length = blk x + blk (rest x) + blk (rest (rest x)) + 3 + blk x * blk (rest x)
  · obtain ⟨J, rfl⟩ := exists_code hx
    rw [red_enc]
    constructor
    · rintro ⟨J', hJ', hH⟩
      have := Bip.enc_injective hJ'
      subst this
      exact ⟨instOf J', rfl, (holds_iff J').2 hH⟩
    · rintro ⟨I, hI, hH⟩
      have := WM01.enc_injective hI
      subst this
      exact ⟨J, rfl, (holds_iff J).1 hH⟩
  · have hr : red x = [] := by
      unfold red
      exact if_neg (fun h => hx (of_decide_eq_true h))
    rw [hr]
    constructor
    · rintro ⟨J, rfl, _⟩
      exfalso
      apply hx
      have := enc_len J
      rw [← mm_enc J, ← ll_enc J, ← kk_enc J] at this
      exact this
    · rintro ⟨I, hI, _⟩
      exact absurd hI (enc_ne_nil I)

end WeightMatching
