import Mathlib
import U03M3_Comp

/-!
# Equality test of two bit strings

A chain of Toffoli gates computes the conjunction of the bits `¬(aᵢ xor bᵢ)`; the circuit has at most `6 l + 2`
gates on `3 l + 1` qubits.
-/

namespace U03M3
open Targets
open scoped Classical

variable {N : ℕ}

/-- Running conjunction of the wires `ws`, stored in the fresh wires `as`. -/
def chain : Fin N → List (Fin N) → List (Fin N) → List (CG N)
  | _, [], _ => []
  | _, _ :: _, [] => []
  | cur, w :: ws, a :: as => CG.ccx cur w a :: chain a ws as

theorem chain_wf (cur : Fin N) (ws as : List (Fin N)) (hl : ws.length = as.length) (h1 : (cur :: ws).Nodup)
    (h2 : as.Nodup) (h3 : ∀ a ∈ as, a ∉ cur :: ws) : ∀ g ∈ chain cur ws as, g.WF := by
  induction ws generalizing cur as with
  | nil => intro g hg; simp [chain] at hg
  | cons w ws ih =>
    cases as with
    | nil => simp at hl
    | cons a as =>
      intro g hg
      simp only [chain, List.mem_cons] at hg
      rcases hg with rfl | hg
      · have h3a := h3 a (by simp)
        simp only [List.mem_cons, not_or] at h3a
        have := (List.nodup_cons.mp h1).1
        simp only [List.mem_cons, not_or] at this
        exact ⟨this.1, fun h => h3a.1 h.symm, fun h => h3a.2.1 h.symm⟩
      · refine ih a as (by simpa using hl) ?_ (List.nodup_cons.mp h2).2 ?_ g hg
        · have h3a := h3 a (by simp)
          simp only [List.mem_cons, not_or] at h3a
          exact List.nodup_cons.mpr ⟨h3a.2.2, (List.nodup_cons.mp (List.nodup_cons.mp h1).2).2⟩
        · intro a' ha'
          have e1 := h3 a' (by simp [ha'])
          have e2 := (List.nodup_cons.mp h2).1
          simp only [List.mem_cons, not_or] at e1 ⊢
          exact ⟨fun h => e2 (h ▸ ha'), e1.2.2⟩

theorem chain_sem (cur : Fin N) (ws as : List (Fin N)) (hl : ws.length = as.length) (h1 : (cur :: ws).Nodup)
    (h2 : as.Nodup) (h3 : ∀ a ∈ as, a ∉ cur :: ws) (b : Bits N) (hb : ∀ a ∈ as, b a = false) :
    (∀ q, q ∉ as → effC (chain cur ws as) b q = b q) ∧
      effC (chain cur ws as) b (as.getLastD cur) = (b cur && ws.all b) := by
  induction ws generalizing cur as b with
  | nil =>
    have : as = [] := List.length_eq_zero_iff.mp (by simpa using hl.symm)
    subst this
    simp [chain, effC]
  | cons w ws ih =>
    cases as with
    | nil => simp at hl
    | cons a as =>
      have h3a := h3 a (by simp)
      simp only [List.mem_cons, not_or] at h3a
      have hnd := List.nodup_cons.mp h1
      have hnd2 := List.nodup_cons.mp h2
      have hba : b a = false := hb a (by simp)
      set b1 := (CG.ccx cur w a).eff b with hb1
      have hb1' : ∀ q, q ≠ a → b1 q = b q := fun q hq => by
        simp [hb1, CG.eff, Function.update_of_ne hq]
      have hb1a : b1 a = (b cur && b w) := by simp [hb1, CG.eff, hba]
      have key := ih a as (by simpa using hl)
        (List.nodup_cons.mpr ⟨h3a.2.2, (List.nodup_cons.mp hnd.2).2⟩) hnd2.2
        (by
          intro a' ha'
          have e1 := h3 a' (by simp [ha'])
          simp only [List.mem_cons, not_or] at e1 ⊢
          exact ⟨fun h => hnd2.1 (h ▸ ha'), e1.2.2⟩)
        b1 (by
          intro a' ha'
          rw [hb1' a' (fun h => hnd2.1 (h ▸ ha'))]; exact hb a' (by simp [ha']))
      simp only [chain, effC_cons]
      refine ⟨fun q hq => ?_, ?_⟩
      · simp only [List.mem_cons, not_or] at hq
        rw [key.1 q hq.2, hb1' q hq.1]
      · rw [List.getLastD_cons, key.2, hb1a]
        have : ws.all b1 = ws.all b := by
          have hh : ∀ x ∈ ws, b1 x = b x := fun x hx => hb1' x (fun h => h3a.2.2 (h ▸ hx))
          rw [Bool.eq_iff_iff]; simp only [List.all_eq_true]
          exact forall₂_congr (fun x hx => by rw [hh x hx])
        rw [this]; simp [Bool.and_assoc]


theorem chain_in (P : Fin N → Prop) (cur : Fin N) (ws as : List (Fin N)) (hc : P cur) (hw : ∀ w ∈ ws, P w)
    (ha : ∀ a ∈ as, P a) : ∀ g ∈ chain cur ws as, g.In P := by
  induction ws generalizing cur as with
  | nil => intro g hg; simp [chain] at hg
  | cons w ws ih =>
    cases as with
    | nil => intro g hg; simp [chain] at hg
    | cons a as =>
      intro g hg
      simp only [chain, List.mem_cons] at hg
      rcases hg with rfl | hg
      · refine ⟨ha a (by simp), ?_⟩
        intro q hq; simp [CG.ctl] at hq
        rcases hq with rfl | rfl
        · exact hc
        · exact hw _ (by simp)
      · exact ih a as (ha a (by simp)) (fun x hx => hw x (by simp [hx])) (fun x hx => ha x (by simp [hx])) g hg

theorem chain_length (cur : Fin N) (ws as : List (Fin N)) : (chain cur ws as).length ≤ ws.length := by
  induction ws generalizing cur as with
  | nil => simp [chain]
  | cons w ws ih =>
    cases as with
    | nil => simp [chain]
    | cons a as => simp only [chain, List.length_cons]; have := ih a as; omega

theorem cnot_eff_xr (i j : Fin N) (b : Bits N) :
    (CG.cnot i j).eff b = xr (fun _ : Unit => j) (fun _ => b i) b := by
  funext q
  by_cases hq : q = j
  · subst hq; simp [xr, CG.eff]
  · simp [xr, CG.eff, Function.update_of_ne hq, Ne.symm hq]

/-- Equality of two `l`-bit strings. -/
def eqF (l : ℕ) : (Fin l ⊕ Fin l → Bool) → (Unit → Bool) := fun v _ => decide (v ∘ Sum.inl = v ∘ Sum.inr)

theorem Cap.eqs (k : ℕ) : Cap (eqF (k + 1)) (3 * (k + 1)) (6 * (k + 1)) := by
  let l := k + 1
  let T := Fin l ⊕ Fin l ⊕ Unit ⊕ Fin k
  let eT : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  have hT : Fintype.card T = 3 * l := by simp only [T, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, l]; omega
  let A : Fin l → Fin (Fintype.card T) := fun i => eT (Sum.inl i)
  let B : Fin l → Fin (Fintype.card T) := fun i => eT (Sum.inr (Sum.inl i))
  let o : Fin (Fintype.card T) := eT (Sum.inr (Sum.inr (Sum.inl ())))
  let Cc : Fin k → Fin (Fintype.card T) := fun j => eT (Sum.inr (Sum.inr (Sum.inr j)))
  have hA : Function.Injective A := fun a b h => Sum.inl_injective (eT.injective h)
  have hB : Function.Injective B := fun a b h => Sum.inl_injective (Sum.inr_injective (eT.injective h))
  have hC : Function.Injective Cc := fun a b h =>
    Sum.inr_injective (Sum.inr_injective (Sum.inr_injective (eT.injective h)))
  have dAB : ∀ i j, A i ≠ B j := fun i j h => by cases eT.injective h
  have dAo : ∀ i, A i ≠ o := fun i h => by cases eT.injective h
  have dAC : ∀ i j, A i ≠ Cc j := fun i j h => by cases eT.injective h
  have dBo : ∀ i, B i ≠ o := fun i h => by cases eT.injective h
  have dBC : ∀ i j, B i ≠ Cc j := fun i j h => by cases eT.injective h
  have dCo : ∀ j, Cc j ≠ o := fun j h => by cases eT.injective h
  let ws : List (Fin (Fintype.card T)) := List.ofFn (fun i : Fin k => B i.succ)
  let as : List (Fin (Fintype.card T)) := List.ofFn Cc
  let cur : Fin (Fintype.card T) := B 0
  have hcw : cur :: ws = List.ofFn B := (List.ofFn_succ (f := B)).symm
  have hlen : ws.length = as.length := by simp [ws, as]
  have hnd1 : (cur :: ws).Nodup := by rw [hcw]; exact List.nodup_ofFn.mpr hB
  have hnd2 : as.Nodup := List.nodup_ofFn.mpr hC
  have hdis : ∀ a ∈ as, a ∉ cur :: ws := by
    intro a ha hb
    rw [hcw] at hb
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hb
    exact dBC i j hi
  let ch := chain cur ws as
  let D : List (CG (Fintype.card T)) :=
    (List.finRange l).flatMap (fun i => [CG.cnot (A i) (B i), CG.x (B i)])
  let last := as.getLastD cur
  have hlast : last ≠ o := by
    show as.getLastD cur ≠ o
    have := List.getLastD_mem_cons (l := as) (a := cur)
    rcases List.mem_cons.mp this with h | h
    · rw [h]; exact dBo 0
    · obtain ⟨j, hj⟩ := List.mem_ofFn.mp h; rw [← hj]; exact dCo j
  have hwfD : ∀ g ∈ D, g.WF := by
    intro g hg
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact dAB i i
    · trivial
  have hwfch : ∀ g ∈ ch, g.WF := chain_wf cur ws as hlen hnd1 hnd2 hdis
  refine ⟨Fintype.card T, D ++ ch ++ [CG.cnot last o] ++ ch.reverse ++ D.reverse, Sum.elim A B,
    fun _ => o, ?_, hA.sumElim hB dAB, fun _ _ h => by simpa using h, ?_, by omega, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at hg
    rcases hg with (((hg | hg) | rfl) | hg) | hg
    · exact hwfD g hg
    · exact hwfch g hg
    · exact hlast
    · exact hwfch g hg
    · exact hwfD g hg
  · rintro (i | i) _ <;> simp [dAo, dBo]
  · have h1 : D.length ≤ 2 * l := by
      refine (flatMap_length_le _ 2 (fun _ => by simp) _).trans ?_; simp
    have h2 := chain_length cur ws as
    simp only [List.length_append, List.length_reverse, List.length_singleton, ch]
    have : ws.length = k := by simp [ws]
    omega
  · intro b hb
    have hbC : ∀ j, b (Cc j) = false := fun j => hb _ ⟨by rintro (i | i); exacts [dAC i j, dBC i j], fun _ => (dCo j).symm⟩
    -- the diff layer
    have hD : effC D b = xr B (fun i => !(b (A i))) b := by
      have := effC_blocks B hB (fun i => [CG.cnot (A i) (B i), CG.x (B i)]) (fun i b => !(b (A i)))
        (by
          intro i b
          simp only [effC, List.foldl_cons, List.foldl_nil, CG.eff, Function.update_self]
          cases hb1 : b (B i) <;> cases hb2 : b (A i) <;> simp [Function.update_idem])
        (by
          intro i b b' h
          rw [h (A i) (fun j hj => dAB i j hj.symm)])
        (List.finRange l) (List.nodup_finRange l) b
      simpa [D] using this
    obtain ⟨b1, hb1⟩ : ∃ b1, b1 = xr B (fun i => !(b (A i))) b := ⟨_, rfl⟩
    rw [← hb1] at hD
    have hb1C : ∀ a ∈ as, b1 a = false := by
      intro a ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      rw [hb1, xr_of_not (fun i => dBC i j), hbC]
    obtain ⟨b2, hb2⟩ : ∃ b2, b2 = effC ch b1 := ⟨_, rfl⟩
    have key := chain_sem cur ws as hlen hnd1 hnd2 hdis b1 hb1C
    rw [← hb2] at key
    have hP : ∀ g ∈ ch.reverse, g.In (fun q => ∀ j : Unit, (fun _ : Unit => o) j ≠ q) := by
      intro g hg
      refine chain_in _ cur ws as (fun _ => (dBo 0).symm) ?_ ?_ g (List.mem_reverse.mp hg)
      · intro w hw
        have : w ∈ List.ofFn B := hcw ▸ List.mem_cons_of_mem cur hw
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp this
        exact fun _ => (dBo i).symm
      · intro a ha
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
        exact fun _ => (dCo j).symm
    have hQ : ∀ g ∈ D.reverse, g.In (fun q => ∀ j : Unit, (fun _ : Unit => o) j ≠ q) := by
      intro g hg
      obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp (List.mem_reverse.mp hg)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · refine ⟨fun _ => (dBo i).symm, ?_⟩
        intro q hq; simp [CG.ctl] at hq; subst hq; exact fun _ => (dAo i).symm
      · exact ⟨fun _ => (dBo i).symm, fun q hq => by simp [CG.ctl] at hq⟩
    simp only [effC_append]
    rw [hD, ← hb2]
    have e3 : effC [CG.cnot last o] b2 = xr (fun _ : Unit => o) (fun _ => b2 last) b2 := cnot_eff_xr _ _ _
    rw [e3, effC_xr _ _ _ hP, show effC ch.reverse b2 = b1 by rw [hb2]; exact effC_rev ch hwfch b1,
      effC_xr _ _ _ hQ, show effC D.reverse b1 = b by rw [← hD]; exact effC_rev D hwfD b]
    congr 1
    funext _
    have hl2 : b2 last = (b1 cur && ws.all b1) := key.2
    rw [hl2]
    simp only [eqF]
    rw [Bool.eq_iff_iff]
    have : (b1 cur && ws.all b1) = (List.ofFn B).all b1 := by rw [← hcw]; simp
    rw [this]
    simp only [List.all_eq_true, List.forall_mem_ofFn_iff, decide_eq_true_eq, funext_iff, Function.comp]
    refine forall_congr' (fun i => ?_)
    rw [hb1, xr_at hB]
    cases hh1 : b (A i) <;> cases hh2 : b (B i) <;> simp [hh1, hh2]


theorem Cap.eq (l : ℕ) : Cap (eqF l) (3 * l + 1) (6 * l + 2) := by
  cases l with
  | zero =>
    refine (Cap.mono (Cap.const (ι := Fin 0 ⊕ Fin 0) (κ := Unit) (fun _ => true)) (by simp) (by simp)).congr ?_
    funext v u
    have : (v ∘ Sum.inl) = (v ∘ Sum.inr) := funext fun i => i.elim0
    simp [eqF, this]
  | succ k => exact (Cap.eqs k).mono (by omega) (by omega)

/-- Equality of two `l`-bit strings, with explicit registers. -/
theorem eqCirc (l : ℕ) : ∃ (n : ℕ) (cs : List (CG n)) (a b : Fin l → Fin n) (o : Fin 1 → Fin n),
    (∀ g ∈ cs, g.WF) ∧ Function.Injective a ∧ Function.Injective b ∧ Function.Injective o ∧
    (∀ i j, a i ≠ b j) ∧ (∀ i j, a i ≠ o j) ∧ (∀ i j, b i ≠ o j) ∧ n ≤ 3 * l + 1 ∧ cs.length ≤ 6 * l + 2 ∧
    Computes noOracle (cs.map CG.toI) (Fin.append a b) o
      (fun v => fun _ => decide ((fun j => v (Fin.castAdd l j)) = (fun j => v (Fin.natAdd l j)))) := by
  have h := (Cap.eq l).reindex finSumFinEquiv (finOneEquiv.symm : Unit ≃ Fin 1)
  have h2 := Cap.computes (F := fun v : Bits (l + l) => fun _ : Fin 1 =>
      decide ((fun j => v (Fin.castAdd l j)) = (fun j => v (Fin.natAdd l j))))
    (h.congr (by
      funext v u
      simp only [eqF, Function.comp]
      congr 1))
  obtain ⟨m, cs, inp, out, h1, h2, h3, h4, h5, h6, h7⟩ := h2
  have hsplit : Fin.append (fun j => inp (Fin.castAdd l j)) (fun j => inp (Fin.natAdd l j)) = inp := by
    funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
    · rw [Fin.append_right]
  refine ⟨m, cs, fun j => inp (Fin.castAdd l j), fun j => inp (Fin.natAdd l j), out, h1,
    fun a b h => Fin.castAdd_injective _ _ (h2 h), fun a b h => Fin.natAdd_injective _ _ (h2 h), h3,
    fun i j => h2.ne (by
      intro h; have := congrArg Fin.val h; simp at this; have := i.2; omega), fun i j => h4 _ _, fun i j => h4 _ _, h5, h6, ?_⟩
  rw [hsplit]; exact h7

end U03M3
