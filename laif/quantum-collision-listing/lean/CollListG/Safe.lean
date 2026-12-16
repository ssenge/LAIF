import CollListG.Inv

/-!
# Safety of the stages

On good answers a search returns a sound extraction or certifies that no class is left, a find keeps the
invariant of the state, and the run ends with exactly the classes of `D₀` listed.
-/

namespace CollListG

open QueryModel QueryModel.Prog CollList CollListMain
open scoped ENNReal

variable {α β : Type} [DecidableEq α] [DecidableEq β]

section Generic

variable {Q : Type} {R : Q → Type} {σ : Type} {good : (q : Q) → R q → Prop}

theorem SafeWithin.mono' {P : σ → Prop} {p : Prog Q R σ} {m m' : ℕ} (h : SafeWithin good P p m)
    (hm : m ≤ m') : SafeWithin good P p m' := by
  induction h generalizing m' with
  | pure a ha m => exact SafeWithin.pure a ha m'
  | query q k m hk ih =>
    obtain ⟨m'', rfl⟩ : ∃ m'', m' = m'' + 1 := ⟨m' - 1, by omega⟩
    exact SafeWithin.query q k m'' fun r hr => ih r hr (by omega)

theorem SafeWithin.imp' {P P' : σ → Prop} {p : Prog Q R σ} {m : ℕ} (h : SafeWithin good P p m)
    (hP : ∀ a, P a → P' a) : SafeWithin good P' p m := by
  induction h with
  | pure a ha m => exact SafeWithin.pure a (hP a ha) m
  | query q k m hk ih => exact SafeWithin.query q k m fun r hr => ih r hr

end Generic

/-- The context of the finds of a stage: the sizes, and the domain `Dst` at the start of the stage, whose test
has passed. -/
structure Ctx (f : α → β) (D₀ : Finset α) (N r I : ℕ) (Dst : Finset α) : Prop where
  hN : 12 ≤ N
  hNeq : D₀.card = N
  hr2 : 2 ≤ r
  hr4 : 4 * r ≤ N
  hI : (16 * N : ℝ) < r * 2 ^ I
  hDst : Dst ⊆ D₀
  hDstN : N ≤ 2 * Dst.card
  hmark : markedFrac f Dst r ≤ 2 * (1 / 1500)
  hna : NegAssocSample Dst r

/-- The invariant of a find loop: the state of the run, the subset size `s`. -/
structure LoopInv (f : α → β) (D₀ : Finset α) (N r I : ℕ) (Dst : Finset α) (y : St α β) (s : ℕ) : Prop where
  sat : SatInv f D₀ y
  subD : y.D ⊆ Dst
  big : N ≤ 2 * y.D.card
  nf : y.fin = false
  hs2 : 2 ≤ s
  hsr : s ≤ r
  hrs : r ≤ 2 * s

theorem certApp_of_inv {f : α → β} {D₀ : Finset α} {N r I : ℕ} {Dst : Finset α} {y : St α β} {s : ℕ}
    (c : Ctx f D₀ N r I Dst) (h : LoopInv f D₀ N r I Dst y s) : CertApp f N y.D s I := by
  have hsD : s ≤ y.D.card := by have := c.hr4; have := h.big; have := h.hsr; omega
  have hDN : y.D.card ≤ N := by
    rw [← c.hNeq]; exact Finset.card_le_card h.sat.sub
  refine ⟨h.hs2, hsD, hDN, ?_, ?_⟩
  · have h1 : (r : ℝ) ≤ 2 * s := by exact_mod_cast h.hrs
    have h2 : (0 : ℝ) < 2 ^ I := by positivity
    nlinarith [c.hI]
  · have hN12 : (12 : ℝ) ≤ N := by exact_mod_cast c.hN
    have hbig : (N : ℝ) / 2 ≤ y.D.card := by
      have h'' : (N : ℝ) ≤ 2 * y.D.card := by exact_mod_cast h.big
      linarith
    have hDstN : (Dst.card : ℝ) ≤ N := by
      have : Dst.card ≤ N := by rw [← c.hNeq]; exact Finset.card_le_card c.hDst
      exact_mod_cast this
    have h2r : 2 * r ≤ Dst.card := by have := c.hDstN; have := c.hr4; omega
    have hb := search_marked_bound (D := y.D) (D₀ := Dst) (f := f) (N := (N : ℝ)) (r := r) (s := s)
      hN12 hbig hDstN h.subD h2r h.hs2 h.hsr hsD c.hna c.hmark
    linarith

section Search

variable {f : α → β} {N : ℕ} {rr : ℕ → ℕ}

theorem embed_loop_safe (D : Finset α) (s : ℕ) (fuel : ℕ) :
    ∀ i, SafeWithin (goodG f N rr) (fun o : Option (Finset α) => ∀ X, o = some X → Sound f D s X)
      (embed (searchLoop D s i fuel) : GProg α β (Option (Finset α))) (2 * fuel) := by
  induction fuel with
  | zero =>
    intro i
    exact SafeWithin.pure none (fun X h => by cases h) _
  | succ fuel ih =>
    intro i
    rw [show 2 * (fuel + 1) = (2 * fuel + 1) + 1 by ring]
    refine SafeWithin.query (GQ.lvl ⟨D, s, i⟩) _ (2 * fuel + 1) fun r1 hr1 => ?_
    cases r1 with
    | some X => exact SafeWithin.pure (some X) (fun X' h => by cases h; exact hr1 X rfl) _
    | none =>
      refine SafeWithin.query (GQ.lvl ⟨D, s, i⟩) _ (2 * fuel) fun r2 hr2 => ?_
      cases r2 with
      | some X => exact SafeWithin.pure (some X) (fun X' h => by cases h; exact hr2 X rfl) _
      | none => exact ih (i + 1)

/-- The postcondition of a search. -/
def SearchPost (f : α → β) (N : ℕ) (D : Finset α) (s I : ℕ) (o : Option (Finset α)) : Prop :=
  (∀ X, o = some X → Sound f D s X) ∧ (o = none → (classes D f).card = 0 ∨ ¬ CertApp f N D s I)

theorem searchP_safe (D : Finset α) (s I : ℕ) :
    SafeWithin (goodG f N rr) (SearchPost f N D s I) (searchP D s I : GProg α β _) (1 + 2 * I) := by
  refine bind_safe (P := fun o : Option (Finset α) => ∀ X, o = some X → Sound f D s X)
    (embed_loop_safe D s I 1) fun o ho => ?_
  cases o with
  | some X => exact SafeWithin.pure (some X) ⟨ho, fun h => by cases h⟩ _
  | none =>
    refine SafeWithin.query (GQ.cert D s I) _ 0 fun r hr => ?_
    exact SafeWithin.pure r hr _

end Search

section Finds

variable {f : α → β} {D₀ : Finset α} {N r I i : ℕ} {Dst : Finset α} {rr : ℕ → ℕ}

/-- The postcondition of the finds: the invariant, and if the run has not ended, the domain is at least half and
`fuel` more classes are listed. -/
def LoopPost (f : α → β) (D₀ : Finset α) (N : ℕ) (y₀ : St α β) (fuel : ℕ) (z : St α β) : Prop :=
  SatInv f D₀ z ∧ (z.fin = false → N ≤ 2 * z.D.card ∧ y₀.out.card + fuel ≤ z.out.card)

theorem findLoop_safe (c : Ctx f D₀ N r I Dst) (fuel : ℕ) :
    ∀ (y : St α β) (s : ℕ), LoopInv f D₀ N r I Dst y s →
      SafeWithin (goodG f N rr) (LoopPost f D₀ N y fuel) (findLoop f N i r I fuel y s) (fuel * (2 * I + 4)) := by
  induction fuel with
  | zero =>
    intro y s h
    exact SafeWithin.pure y ⟨h.sat, fun _ => ⟨h.big, le_rfl⟩⟩ _
  | succ fuel ih =>
    intro y s h
    have hcert := certApp_of_inv c h
    have hcount : (fuel + 1) * (2 * I + 4) = fuel * (2 * I + 4) + (2 * I + 4) := by ring
    refine SafeWithin.mono' (m := (2 + fuel * (2 * I + 4)) + (1 + 2 * I)) ?_ (by omega)
    rw [findLoop]
    refine bind_safe (searchP_safe y.D s I) fun o ho => ?_
    cases o with
    | none =>
      have hc0 : (classes y.D f).card = 0 := by
        rcases ho.2 rfl with h0 | h0
        · exact h0
        · exact absurd hcert h0
      refine SafeWithin.pure _ ⟨⟨h.sat.sub, h.sat.sat, h.sat.outT, h.sat.comp, h.sat.disj, fun _ => ?_⟩,
        fun h' => by simp at h'⟩ _
      exact Finset.card_eq_zero.1 hc0
    | some X =>
      have hX : Sound f y.D s X := ho.1 X rfl
      dsimp only
      rw [show 2 + fuel * (2 * I + 4) = (1 + fuel * (2 * I + 4)) + 1 by ring]
      refine SafeWithin.query (GQ.grover y.D (X.image f)) _ (1 + fuel * (2 * I + 4)) fun T hT => ?_
      have hT' : T = groverAns y.D f (X.image f) := hT
      subst hT'
      have hinv := stepState_inv h.sat hX
      have hcard := stepState_out_card h.sat hX
      have hpost : ∀ z, LoopPost f D₀ N (stepState f y X) fuel z → LoopPost f D₀ N y (fuel + 1) z := by
        intro z hz
        refine ⟨hz.1, fun hf => ?_⟩
        obtain ⟨h1, h2⟩ := hz.2 hf
        exact ⟨h1, by omega⟩
      by_cases hA : 2 * (y.D \ (groverAns y.D f (X.image f)).biUnion Prod.snd).card < N
      · rw [if_pos hA]
        refine SafeWithin.mono' (m := 0 + 1) ?_ (by omega)
        refine SafeWithin.query (GQ.read _) _ 0 fun T' hT' => ?_
        have hT'' : T' = table (y.D \ (groverAns y.D f (X.image f)).biUnion Prod.snd) f := hT'
        subst hT''
        exact SafeWithin.pure _ ⟨satInv_scan hinv, fun h' => by simp at h'⟩ _
      · rw [if_neg hA]
        have hbig : N ≤ 2 * (stepState f y X).D.card := by
          have : ¬ 2 * (y.D \ (groverAns y.D f (X.image f)).biUnion Prod.snd).card < N := hA
          simp only [stepState]; omega
        have hsub : (stepState f y X).D ⊆ Dst := fun x hx => h.subD (mem_stepD.1 hx).1
        have hXs : X.card ≤ s := hX.2.2
        by_cases hB : s - X.card < 2 ∨ 2 * (s - X.card) < r
        · rw [if_pos hB]
          refine SafeWithin.mono' (m := fuel * (2 * I + 4) + 1) ?_ (by omega)
          refine SafeWithin.query (GQ.setup _ i) _ (fuel * (2 * I + 4)) fun _ _ => ?_
          exact SafeWithin.imp' (ih (stepState f y X) r ⟨hinv, hsub, hbig, rfl, c.hr2, le_rfl, by omega⟩) hpost
        · rw [if_neg hB]
          push_neg at hB
          have := ih (stepState f y X) (s - X.card)
            ⟨hinv, hsub, hbig, rfl, hB.1, by have := h.hsr; omega, hB.2⟩
          exact SafeWithin.mono' (SafeWithin.imp' this hpost) (by omega)

end Finds

end CollListG
