import WildQuery.Model

/-!
# The block decision (README Section 1 and steps 1 to 4 of the proof of Theorem 1)

For a block starting at `b` the program identifies the middle `M` of the anchor run, checks it, finds the breaks
`λ`, `ρ`, decides the consistent starts that are not exposed with no further query, and searches the admissible
exposed starts.
-/

namespace WildQuery

open QueryModel QueryModel.Prog KnownPattern
open scoped ENNReal

open Classical

variable {α : Type} [Inhabited α]

/-- The letter of the anchor run at index `i`. -/
def runL (P : ℕ → Option α) (o i : ℕ) : α := (P (o + i)).getD default

/-- Block width `w = max 1 ⌊ℓ/4⌋`. -/
def wBlk (ℓ : ℕ) : ℕ := max 1 (ℓ / 4)
/-- Position `s` of the first letter of the middle. -/
def sBlk (o ℓ b : ℕ) : ℕ := b + o + wBlk ℓ - 1
/-- Length `L = ℓ - w + 1` of the middle. -/
def LBlk (ℓ : ℕ) : ℕ := ℓ - wBlk ℓ + 1
/-- End `h` of the positions read by the block. -/
def hBlk (m n ℓ b : ℕ) : ℕ := min n (b + wBlk ℓ - 1 + m)

/-- First position of the region, from the answer for the left break (clamped to `[b, s]`). -/
def loOf (b s : ℕ) : Option ℕ → ℕ
  | none => b
  | some j => min (max (j + 1) b) s

/-- End of the region, from the answer for the right break (clamped to `[s + L, h]`). -/
def hiOf (s L h : ℕ) : Option ℕ → ℕ
  | none => h
  | some j => max (min j h) (s + L)

/-- The fixed letters of `P` at the start `t` that lie outside `[lo, hi)`, as position and letter pairs. -/
def outPairs (P : ℕ → Option α) (m lo hi t : ℕ) : List (ℕ × α) :=
  (List.range m).filterMap fun i =>
    match P i with
    | none => none
    | some c => if lo ≤ t + i ∧ t + i < hi then none else some (t + i, c)

/-- The consistent starts of the block `[b, b + w)` (with `t + m ≤ n`), for the region `[lo, hi)` and the word `W`. -/
noncomputable def consStarts (P : ℕ → Option α) (m n ℓ b lo hi : ℕ) (W : ℕ → α) : List ℕ :=
  (((List.range (wBlk ℓ)).map (b + ·)).filter (fun t => t + m ≤ n)).filter
    (fun t => decide (Cons W P m lo hi t))

/-- The consistent starts that are admissible on each side where they are exposed. -/
noncomputable def candsOf (P : ℕ → Option α) (m n ℓ b lo hi : ℕ) (W : ℕ → α) : List ℕ :=
  (consStarts P m n ℓ b lo hi W).filter fun t =>
    decide ((t < lo → AdmL W P lo t) ∧ (hi < t + m → AdmR W P hi t))

/-- Steps 3 and 4: the free start, or the search among the admissible exposed starts. -/
noncomputable def finalStep (P : ℕ → Option α) (m n ℓ b lo hi : ℕ) (W : ℕ → α) : Prog (Q1 α) R1 (Option ℕ) :=
  match (consStarts P m n ℓ b lo hi W).find? (fun t => decide (¬ (t < lo ∨ hi < t + m))) with
  | some t => .pure (some t)
  | none =>
    .query (Q1.anyMatch ((candsOf P m n ℓ b lo hi W).map (outPairs P m lo hi))) fun (r : Option ℕ) =>
      .pure (r.bind fun i => (candsOf P m n ℓ b lo hi W)[i]?)

/-- The middle of the anchor run for the window `δ`. -/
def Mwin (P : ℕ → Option α) (o δ : ℕ) : ℕ → α := fun j => runL P o (δ + j)

/-- The word of least period of the middle, equal to it on `[s, s + L)`. -/
noncomputable def Wwin (P : ℕ → Option α) (o ℓ b δ : ℕ) : ℕ → α :=
  periodWord (Mwin P o δ) (leastPeriod (Mwin P o δ) (LBlk ℓ)) (sBlk o ℓ b)

/-- Steps 2 to 4 of the block decision, after the window `δ` of the anchor run was identified. -/
noncomputable def blockRest (P : ℕ → Option α) (m n o ℓ b δ : ℕ) : Prog (Q1 α) R1 (Option ℕ) :=
  .query (Q1.mism ((List.range (LBlk ℓ)).map fun j => (sBlk o ℓ b + j, Mwin P o δ j))) fun (bad : Bool) =>
    if bad = true then .pure none else
    .query (Q1.lastMism b (sBlk o ℓ b) (Wwin P o ℓ b δ)) fun (r1 : Option ℕ) =>
    .query (Q1.firstMism (sBlk o ℓ b + LBlk ℓ) (hBlk m n ℓ b) (Wwin P o ℓ b δ)) fun (r2 : Option ℕ) =>
      finalStep P m n ℓ b (loOf b (sBlk o ℓ b) r1) (hiOf (sBlk o ℓ b) (LBlk ℓ) (hBlk m n ℓ b) r2)
        (Wwin P o ℓ b δ)

/-- The decision of the block starting at `b`: the start of an occurrence in the block, if there is one. -/
noncomputable def blockProg (P : ℕ → Option α) (m n o ℓ b : ℕ) : Prog (Q1 α) R1 (Option ℕ) :=
  .query (Q1.ident (wBlk ℓ) (sBlk o ℓ b) (LBlk ℓ) fun δ j => runL P o (δ.val + j))
    fun (r : Option (Fin (wBlk ℓ))) =>
      match r with
      | none => .pure none
      | some δ => blockRest P m n o ℓ b δ.val

/-- Hypotheses on the anchor run and the block. -/
structure BlkOK (P : ℕ → Option α) (o ℓ m n b : ℕ) : Prop where
  run : ∀ i < ℓ, ∃ c, P (o + i) = some c
  ℓ1 : 1 ≤ ℓ
  om : o + ℓ ≤ m
  bn : b + m ≤ n

theorem wBlk_facts (ℓ : ℕ) (h : 1 ≤ ℓ) : 1 ≤ wBlk ℓ ∧ (wBlk ℓ = 1 ∨ 4 * wBlk ℓ ≤ ℓ) ∧ wBlk ℓ ≤ ℓ := by
  unfold wBlk
  rcases Nat.lt_or_ge (ℓ / 4) 1 with h1 | h1
  · rw [max_eq_left (by omega)]; omega
  · rw [max_eq_right h1]; omega

theorem runL_spec {P : ℕ → Option α} {o ℓ : ℕ} (hrun : ∀ i < ℓ, ∃ c, P (o + i) = some c) :
    ∀ i < ℓ, P (o + i) = some (runL P o i) := by
  intro i hi
  obtain ⟨c, hc⟩ := hrun i hi
  simp [runL, hc]

/-- Output specification of a block decision. -/
def BlockPost (x : ℕ → α) (P : ℕ → Option α) (m n b w : ℕ) (out : Option ℕ) : Prop :=
  (∀ t, out = some t → b ≤ t ∧ t < b + w ∧ t + m ≤ n ∧ WOcc x P m t) ∧
  (out = none → ∀ t, b ≤ t → t < b + w → t + m ≤ n → ¬ WOcc x P m t)

/-- An occurrence in the block copies the anchor window `δ = s - t - o` onto the middle. -/
theorem occ_mid {x : ℕ → α} {P : ℕ → Option α} {o ℓ m n b t : ℕ} (hok : BlkOK P o ℓ m n b)
    (hb : b ≤ t) (ht : t < b + wBlk ℓ) (hocc : WOcc x P m t) :
    sBlk o ℓ b - t - o < wBlk ℓ ∧
      ∀ j < LBlk ℓ, x (sBlk o ℓ b + j) = runL P o (sBlk o ℓ b - t - o + j) := by
  obtain ⟨hw1, hw4, hwℓ⟩ := wBlk_facts ℓ hok.ℓ1
  have hrun := runL_spec hok.run
  have hom := hok.om
  unfold sBlk LBlk
  refine ⟨by omega, fun j hj => ?_⟩
  have := hocc (b + o + wBlk ℓ - 1 - t + j) (by omega) _ (by
    have := hrun (b + o + wBlk ℓ - 1 - t - o + j) (by omega)
    rwa [show o + (b + o + wBlk ℓ - 1 - t - o + j) = b + o + wBlk ℓ - 1 - t + j by omega] at this)
  rw [show t + (b + o + wBlk ℓ - 1 - t + j) = b + o + wBlk ℓ - 1 + j by omega] at this
  exact this

theorem outPairs_mem {P : ℕ → Option α} {m lo hi t : ℕ} {p : ℕ × α} :
    p ∈ outPairs P m lo hi t ↔
      ∃ i < m, ∃ c, P i = some c ∧ ¬ (lo ≤ t + i ∧ t + i < hi) ∧ p = (t + i, c) := by
  unfold outPairs
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨i, hm, h⟩
    cases hP : P i with
    | none => simp [hP] at h
    | some c =>
      simp only [hP] at h
      by_cases hc : lo ≤ t + i ∧ t + i < hi
      · simp [hc] at h
      · simp only [hc, ite_false, Option.some.injEq] at h
        exact ⟨i, hm, c, hP, hc, h.symm⟩
  · rintro ⟨i, hm, c, hP, hc, rfl⟩
    exact ⟨i, hm, by simp [hP, hc]⟩

theorem outPairs_match_iff {x : ℕ → α} {P : ℕ → Option α} {m lo hi t : ℕ} :
    (∀ p ∈ outPairs P m lo hi t, x p.1 = p.2) ↔
      ∀ i < m, ∀ c, P i = some c → ¬ (lo ≤ t + i ∧ t + i < hi) → x (t + i) = c := by
  constructor
  · intro h i hm c hP hc
    exact h (t + i, c) (outPairs_mem.2 ⟨i, hm, c, hP, hc, rfl⟩)
  · intro h p hp
    obtain ⟨i, hm, c, hP, hc, rfl⟩ := outPairs_mem.1 hp
    exact h i hm c hP hc

theorem outPairs_length (P : ℕ → Option α) (m lo hi t : ℕ) : (outPairs P m lo hi t).length ≤ m := by
  unfold outPairs
  calc _ ≤ (List.range m).length := List.length_filterMap_le _ _
    _ = m := List.length_range

theorem region_eq {x W : ℕ → α} {b s L h : ℕ} {r1 r2 : Option ℕ}
    (hbs : b ≤ s) (hsh : s + L ≤ h) (hxM : ∀ j < L, x (s + j) = W (s + j))
    (g1 : good1 x (Q1.lastMism b s W) r1) (g2 : good1 x (Q1.firstMism (s + L) h W) r2) :
    ∀ j, loOf b s r1 ≤ j → j < hiOf s L h r2 → x j = W j := by
  intro j h1 h2
  by_cases hjs : j < s
  · cases r1 with
    | none =>
      simp only [good1] at g1
      simp only [loOf] at h1
      exact g1 j h1 hjs
    | some j0 =>
      simp only [good1] at g1
      obtain ⟨a1, a2, a3, a4⟩ := g1
      simp only [loOf] at h1
      exact a4 j (by omega) hjs
  · by_cases hjL : j < s + L
    · have := hxM (j - s) (by omega)
      rwa [show s + (j - s) = j by omega] at this
    · cases r2 with
      | none =>
        simp only [good1] at g2
        simp only [hiOf] at h2
        exact g2 j (by omega) h2
      | some j0 =>
        simp only [good1] at g2
        obtain ⟨a1, a2, a3, a4⟩ := g2
        simp only [hiOf] at h2
        exact a4 j (by omega) (by omega)

theorem lo_bounds (b s : ℕ) (hbs : b ≤ s) (r : Option ℕ) : b ≤ loOf b s r ∧ loOf b s r ≤ s := by
  cases r <;> simp only [loOf] <;> omega

theorem hi_bounds (s L h : ℕ) (hsh : s + L ≤ h) (r : Option ℕ) : s + L ≤ hiOf s L h r ∧ hiOf s L h r ≤ h := by
  cases r <;> simp only [hiOf] <;> omega

theorem lo_break {x W : ℕ → α} {b s : ℕ} {r1 : Option ℕ} (hbs : b ≤ s)
    (g1 : good1 x (Q1.lastMism b s W) r1) :
    b < loOf b s r1 → x (loOf b s r1 - 1) ≠ W (loOf b s r1 - 1) := by
  intro h
  cases r1 with
  | none => simp [loOf] at h
  | some j0 =>
    simp only [good1] at g1
    obtain ⟨a1, a2, a3, a4⟩ := g1
    have : loOf b s (some j0) - 1 = j0 := by simp only [loOf]; omega
    rw [this]; exact a3

theorem hi_break {x W : ℕ → α} {s L h : ℕ} {r2 : Option ℕ}
    (g2 : good1 x (Q1.firstMism (s + L) h W) r2) :
    hiOf s L h r2 < h → x (hiOf s L h r2) ≠ W (hiOf s L h r2) := by
  intro hh
  cases r2 with
  | none => simp [hiOf] at hh
  | some j0 =>
    simp only [good1] at g2
    obtain ⟨a1, a2, a3, a4⟩ := g2
    have : hiOf s L h (some j0) = j0 := by simp only [hiOf]; omega
    rw [this]; exact a3


theorem adm_of_occ {x W : ℕ → α} {P : ℕ → Option α} {o ℓ m n b t lo hi : ℕ} (hok : BlkOK P o ℓ m n b)
    (hb : b ≤ t) (ht : t < b + wBlk ℓ) (htn : t + m ≤ n)
    (hlo : lo ≤ sBlk o ℓ b) (hhi : sBlk o ℓ b + LBlk ℓ ≤ hi)
    (hbl : b < lo → x (lo - 1) ≠ W (lo - 1)) (hbr : hi < hBlk m n ℓ b → x hi ≠ W hi)
    (hocc : WOcc x P m t) : (t < lo → AdmL W P lo t) ∧ (hi < t + m → AdmR W P hi t) := by
  obtain ⟨hw1, hw4, hwℓ⟩ := wBlk_facts ℓ hok.ℓ1
  have hom := hok.om
  unfold sBlk at hlo
  unfold sBlk LBlk at hhi
  constructor
  · intro hlt c hc
    have h1 := hbl (by omega)
    have h2 := hocc (lo - 1 - t) (by omega) c hc
    rw [show t + (lo - 1 - t) = lo - 1 by omega] at h2
    exact fun h => h1 (h2.trans h)
  · intro hlt c hc
    have h1 := hbr (by unfold hBlk; omega)
    have h2 := hocc (hi - t) (by omega) c hc
    rw [show t + (hi - t) = hi by omega] at h2
    exact fun h => h1 (h2.trans h)

theorem final_safe {x W : ℕ → α} {P : ℕ → Option α} {o ℓ m n b lo hi : ℕ} (hok : BlkOK P o ℓ m n b)
    (hlo : lo ≤ sBlk o ℓ b) (hhi : sBlk o ℓ b + LBlk ℓ ≤ hi)
    (hreg : ∀ j, lo ≤ j → j < hi → x j = W j)
    (hbl : b < lo → x (lo - 1) ≠ W (lo - 1)) (hbr : hi < hBlk m n ℓ b → x hi ≠ W hi) :
    SafeWithin (good1 x) (BlockPost x P m n b (wBlk ℓ)) (finalStep P m n ℓ b lo hi W) 1 := by
  have hmem : ∀ t ∈ consStarts P m n ℓ b lo hi W,
      b ≤ t ∧ t < b + wBlk ℓ ∧ t + m ≤ n ∧ Cons W P m lo hi t := by
    intro t ht
    simp only [consStarts, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq] at ht
    obtain ⟨⟨⟨a, ha, rfl⟩, hn⟩, hc⟩ := ht
    exact ⟨by omega, by omega, hn, hc⟩
  have hmem' : ∀ t, b ≤ t → t < b + wBlk ℓ → t + m ≤ n → Cons W P m lo hi t →
      t ∈ consStarts P m n ℓ b lo hi W := by
    intro t h1 h2 h3 h4
    simp only [consStarts, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
    exact ⟨⟨⟨t - b, by omega, by omega⟩, h3⟩, h4⟩
  unfold finalStep
  match hf : (consStarts P m n ℓ b lo hi W).find? (fun t => decide (¬ (t < lo ∨ hi < t + m))) with
  | some t =>
    have h1 := List.find?_some hf
    have h2 := List.mem_of_find?_eq_some hf
    obtain ⟨a1, a2, a3, a4⟩ := hmem t h2
    simp only [decide_eq_true_eq] at h1
    have hocc : WOcc x P m t := (occ_iff_outside' hreg).2 ⟨a4, fun i hi' c hP hn => by
      exfalso; apply hn; omega⟩
    exact SafeWithin.pure _ ⟨fun t' h => by
      obtain rfl := Option.some.inj h
      exact ⟨a1, a2, a3, hocc⟩, fun h => by simp at h⟩ 1
  | none =>
    have hexp := List.find?_eq_none.1 hf
    refine SafeWithin.query _ _ 0 (fun r hr => ?_)
    have hcm : ∀ t ∈ candsOf P m n ℓ b lo hi W, t ∈ consStarts P m n ℓ b lo hi W :=
      fun t ht => (List.mem_filter.1 ht).1
    cases r with
    | none =>
      refine SafeWithin.pure _ ⟨fun t h => by simp at h, fun _ t hb ht htn hocc => ?_⟩ 0
      simp only [good1] at hr
      have hh := (occ_iff_outside' hreg).1 hocc
      have hadm := adm_of_occ hok hb ht htn hlo hhi hbl hbr hocc
      have htc : t ∈ candsOf P m n ℓ b lo hi W := by
        simp only [candsOf, List.mem_filter, decide_eq_true_eq]
        exact ⟨hmem' t hb ht htn hh.1, hadm⟩
      obtain ⟨p, hp, hne⟩ := hr _ (List.mem_map_of_mem htc)
      exact hne (outPairs_match_iff.2 hh.2 p hp)
    | some i =>
      simp only [good1] at hr
      obtain ⟨c, hci, hcm'⟩ := hr
      rw [List.getElem?_map, Option.map_eq_some_iff] at hci
      obtain ⟨t, hti, rfl⟩ := hci
      have htc := List.mem_of_getElem? hti
      obtain ⟨a1, a2, a3, a4⟩ := hmem t (hcm t htc)
      have hocc : WOcc x P m t := (occ_iff_outside' hreg).2 ⟨a4, outPairs_match_iff.1 hcm'⟩
      refine SafeWithin.pure _ ⟨fun t' h => ?_, fun h => ?_⟩ 0
      · have : (some i).bind (fun i => (candsOf P m n ℓ b lo hi W)[i]?) = some t := hti
        rw [this] at h
        obtain rfl := Option.some.inj h
        exact ⟨a1, a2, a3, hocc⟩
      · have : (some i).bind (fun i => (candsOf P m n ℓ b lo hi W)[i]?) = some t := hti
        rw [this] at h; simp at h

theorem blk_nums {P : ℕ → Option α} {o ℓ m n b : ℕ} (hok : BlkOK P o ℓ m n b) :
    b ≤ sBlk o ℓ b ∧ sBlk o ℓ b + LBlk ℓ ≤ hBlk m n ℓ b := by
  obtain ⟨hw1, hw4, hwℓ⟩ := wBlk_facts ℓ hok.ℓ1
  have hom := hok.om
  have hbn := hok.bn
  unfold sBlk LBlk hBlk
  omega

theorem Wwin_mid {P : ℕ → Option α} {o ℓ m n b : ℕ} (hok : BlkOK P o ℓ m n b) (δ : ℕ) :
    ∀ j < LBlk ℓ, Wwin P o ℓ b δ (sBlk o ℓ b + j) = Mwin P o δ j := by
  intro j hj
  obtain ⟨hw1, hw4, hwℓ⟩ := wBlk_facts ℓ hok.ℓ1
  have hL : 1 ≤ LBlk ℓ := by unfold LBlk; omega
  obtain ⟨h0, hq, -⟩ := leastPeriod_spec (Mwin P o δ) hL
  exact periodWord_mid h0 hq _ _ hj

theorem block_safe (x : ℕ → α) {P : ℕ → Option α} {o ℓ m n b : ℕ} (hok : BlkOK P o ℓ m n b) :
    SafeWithin (good1 x) (BlockPost x P m n b (wBlk ℓ)) (blockProg P m n o ℓ b) 5 := by
  obtain ⟨hbs, hsh⟩ := blk_nums hok
  unfold blockProg
  refine SafeWithin.query _ _ 4 (fun r hr => ?_)
  cases r with
  | none =>
    refine SafeWithin.pure _ ⟨fun t h => by simp at h, fun _ t hb ht htn hocc => ?_⟩ 4
    obtain ⟨hd, hmid⟩ := occ_mid hok hb ht hocc
    simp only [good1] at hr
    obtain ⟨i, hi, -⟩ := hr ⟨⟨_, hd⟩, fun j hj => hmid j hj⟩
    simp at hi
  | some δ =>
    show SafeWithin _ _ (blockRest P m n o ℓ b δ.val) 4
    unfold blockRest
    refine SafeWithin.query _ _ 3 (fun (bad : Bool) hbad => ?_)
    by_cases hb : bad = true
    · rw [if_pos hb]
      refine SafeWithin.pure _ ⟨fun t h => by simp at h, fun _ t hb' ht htn hocc => ?_⟩ 3
      obtain ⟨hd, hmid⟩ := occ_mid hok hb' ht hocc
      simp only [good1] at hr hbad
      obtain ⟨i, hi, him⟩ := hr ⟨⟨_, hd⟩, fun j hj => hmid j hj⟩
      obtain rfl := Option.some.inj hi
      obtain ⟨p, hp, hne⟩ := hbad.1 hb
      simp only [List.mem_map, List.mem_range] at hp
      obtain ⟨j, hj, rfl⟩ := hp
      exact hne (him j hj)
    · rw [if_neg hb]
      simp only [good1] at hbad
      have hxM : ∀ j < LBlk ℓ, x (sBlk o ℓ b + j) = Mwin P o δ.val j := by
        intro j hj
        by_contra hne
        exact hb (hbad.2 ⟨(sBlk o ℓ b + j, Mwin P o δ.val j),
          List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩, hne⟩)
      have hxW : ∀ j < LBlk ℓ, x (sBlk o ℓ b + j) = Wwin P o ℓ b δ.val (sBlk o ℓ b + j) := by
        intro j hj; rw [Wwin_mid hok δ.val j hj, hxM j hj]
      refine SafeWithin.query _ _ 2 (fun r1 g1 => ?_)
      refine SafeWithin.query _ _ 1 (fun r2 g2 => ?_)
      obtain ⟨hl1, hl2⟩ := lo_bounds b (sBlk o ℓ b) hbs r1
      obtain ⟨hh1, hh2⟩ := hi_bounds (sBlk o ℓ b) (LBlk ℓ) (hBlk m n ℓ b) hsh r2
      exact final_safe hok hl2 hh1 (region_eq hbs hsh hxW g1 g2) (lo_break hbs g1) (hi_break g2)

/-! ## Costs, on every run -/

theorem sq_mono {a b : ℕ} (h : a ≤ b) : sq a ≤ sq b := by
  unfold sq; have := Nat.sqrt_le_sqrt h; omega

theorem costLE_query {Q : Type} {R : Q → Type} {β : Type} (cost : Q → ℕ) (q : Q) (k : R q → Prog Q R β)
    (n n' : ℕ) (hq : cost q + n' ≤ n) (hk : ∀ r, CostLE cost (k r) n') : CostLE cost (.query q k) n :=
  CostLE.query q k n (by omega) fun r => CostLE.mono cost (hk r) (by omega)

theorem maxLen_le {cands : List (List (ℕ × α))} {m : ℕ} (h : ∀ l ∈ cands, l.length ≤ m) : maxLen cands ≤ m := by
  unfold maxLen
  induction cands with
  | nil => simp
  | cons l ls ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact max_le (h l (by simp)) (ih fun l' hl' => h l' (by simp [hl']))

theorem final_cost (C : ℕ) {W M : ℕ → α} {P : ℕ → Option α} {o ℓ m n b lo hi q : ℕ}
    (hok : BlkOK P o ℓ m n b) (hlo : lo ≤ sBlk o ℓ b) (hhi : sBlk o ℓ b + LBlk ℓ ≤ hi)
    (hq0 : 0 < q) (hq : HasPeriod M 0 (LBlk ℓ) q) (hmin : ∀ p, 0 < p → p < q → ¬ HasPeriod M 0 (LBlk ℓ) p)
    (hWp : ∀ j, W (j + q) = W j) (hWM : ∀ j < LBlk ℓ, W (sBlk o ℓ b + j) = M j) :
    CostLE (cost1 C) (finalStep P m n ℓ b lo hi W) (C * sq (2 * (wildCount P m + 1)) * sq m) := by
  obtain ⟨hw1, hw4, hwℓ⟩ := wBlk_facts ℓ hok.ℓ1
  unfold finalStep
  match hf : (consStarts P m n ℓ b lo hi W).find? (fun t => decide (¬ (t < lo ∨ hi < t + m))) with
  | some t => exact CostLE.pure _ _
  | none =>
    have hexp := List.find?_eq_none.1 hf
    refine costLE_query _ _ _ _ 0 ?_ (fun r => CostLE.pure _ _)
    have hnd : (candsOf P m n ℓ b lo hi W).Nodup := by
      unfold candsOf consStarts
      refine (List.Nodup.filter _ (List.Nodup.filter _ (List.Nodup.filter _ ?_)))
      exact (List.nodup_range).map (fun a b h => by simpa using h)
    have hcard : (candsOf P m n ℓ b lo hi W).length ≤ 2 * (wildCount P m + 1) := by
      rw [← List.toFinset_card_of_nodup hnd]
      refine adm_card (R := runL P o) (M := M) (b := b) (hR := runL_spec hok.run) hok.om rfl rfl hw1 hok.ℓ1 hw4
        hlo hhi hWM hq0 hq hmin hWp _ ?_
      intro t ht
      rw [List.mem_toFinset] at ht
      have ht' := ht
      simp only [candsOf, consStarts, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq] at ht'
      obtain ⟨⟨⟨⟨a, ha, rfl⟩, hn⟩, hc⟩, hadm⟩ := ht'
      have hmem : (b + a) ∈ consStarts P m n ℓ b lo hi W := (List.mem_filter.1 ht).1
      have := hexp _ hmem
      simp only [decide_eq_true_eq, not_not] at this
      exact ⟨by omega, by omega, hc, this, hadm.1, hadm.2⟩
    have hlen : maxLen ((candsOf P m n ℓ b lo hi W).map (outPairs P m lo hi)) ≤ m := by
      apply maxLen_le
      intro l hl
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hl
      exact outPairs_length _ _ _ _ _
    have h1 := sq_mono (a := ((candsOf P m n ℓ b lo hi W).map (outPairs P m lo hi)).length)
      (b := 2 * (wildCount P m + 1)) (by simpa using hcard)
    have h2 := sq_mono hlen
    show C * sq _ * sq _ + 0 ≤ _
    simp only [add_zero]
    exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h2

theorem block_cost (C : ℕ) {P : ℕ → Option α} {o ℓ m n b : ℕ} (hok : BlkOK P o ℓ m n b) :
    CostLE (cost1 C) (blockProg P m n o ℓ b)
      (4 * (C * sq m) + C * sq (2 * (wildCount P m + 1)) * sq m) := by
  obtain ⟨hw1, hw4, hwℓ⟩ := wBlk_facts ℓ hok.ℓ1
  have hom := hok.om
  have hbn := hok.bn
  obtain ⟨hbs, hsh⟩ := blk_nums hok
  have hL1 : 1 ≤ LBlk ℓ := by unfold LBlk; omega
  unfold blockProg
  refine costLE_query _ _ _ _ (3 * (C * sq m) + C * sq (2 * (wildCount P m + 1)) * sq m) ?_ (fun r => ?_)
  · show C * sq (wBlk ℓ) + _ ≤ _
    have := Nat.mul_le_mul_left C (sq_mono (a := wBlk ℓ) (b := m) (by omega))
    omega
  cases r with
  | none => exact CostLE.pure _ _
  | some δ =>
    show CostLE _ (blockRest P m n o ℓ b δ.val) _
    unfold blockRest
    refine costLE_query _ _ _ _ (2 * (C * sq m) + C * sq (2 * (wildCount P m + 1)) * sq m) ?_
      (fun (bad : Bool) => ?_)
    · show C * sq ((List.range (LBlk ℓ)).map _).length + _ ≤ _
      rw [List.length_map, List.length_range]
      have := Nat.mul_le_mul_left C (sq_mono (a := LBlk ℓ) (b := m) (by unfold LBlk; omega))
      omega
    by_cases hb : bad = true
    · rw [if_pos hb]; exact CostLE.pure _ _
    · rw [if_neg hb]
      refine costLE_query _ _ _ _ (1 * (C * sq m) + C * sq (2 * (wildCount P m + 1)) * sq m) ?_
        (fun (r1 : Option ℕ) => ?_)
      · show C * sq (sBlk o ℓ b - b) + _ ≤ _
        have := Nat.mul_le_mul_left C (sq_mono (a := sBlk o ℓ b - b) (b := m) (by unfold sBlk; omega))
        omega
      refine costLE_query _ _ _ _ (C * sq (2 * (wildCount P m + 1)) * sq m) ?_ (fun (r2 : Option ℕ) => ?_)
      · show C * sq (hBlk m n ℓ b - (sBlk o ℓ b + LBlk ℓ)) + _ ≤ _
        have := Nat.mul_le_mul_left C (sq_mono (a := hBlk m n ℓ b - (sBlk o ℓ b + LBlk ℓ)) (b := m)
          (by unfold sBlk LBlk hBlk; omega))
        omega
      obtain ⟨h0, hq, hmin⟩ := leastPeriod_spec (Mwin P o δ.val) hL1
      obtain ⟨hl1, hl2⟩ := lo_bounds b (sBlk o ℓ b) hbs r1
      obtain ⟨hh1, hh2⟩ := hi_bounds (sBlk o ℓ b) (LBlk ℓ) (hBlk m n ℓ b) hsh r2
      exact final_cost C hok hl2 hh1 h0 hq hmin (periodWord_period _ h0 _) (Wwin_mid hok δ.val)

end WildQuery
