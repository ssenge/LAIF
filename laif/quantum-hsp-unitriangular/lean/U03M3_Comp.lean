import Mathlib
import Units.T12_Circ

/-!
# Composition of reversible classical circuits with clean ancillas

Gates are X, CNOT and Toffoli. `xr out v b` xors the bits `v` into the positions `out` of the basis state `b`.
`CS cs inp out F C` says that, on basis states that vanish on the set `C`, the gate list `cs` xors `F (b ∘ inp)`
into the register `out` and changes nothing else. `Cap F n L` says that `F` is computed in this way by a gate list of
length at most `L` on at most `n` qubits, with clean ancillas, injective and disjoint registers.
-/

namespace U03M3
open Targets
open scoped Classical

variable {N : ℕ}

/-- Xor a vector of bits into the positions `out`. -/
noncomputable def xr {ι : Type*} (out : ι → Fin N) (v : ι → Bool) (b : Bits N) : Bits N :=
  fun q => xor (b q) (decide (∃ j, out j = q ∧ v j = true))

theorem xr_of_not {ι : Type*} {out : ι → Fin N} {v : ι → Bool} {b : Bits N} {q : Fin N}
    (h : ∀ j, out j ≠ q) : xr out v b q = b q := by
  simp [xr, h]

theorem xr_at {ι : Type*} {out : ι → Fin N} (hi : Function.Injective out) (v : ι → Bool) (b : Bits N) (j : ι) :
    xr out v b (out j) = xor (b (out j)) (v j) := by
  have : (∃ j', out j' = out j ∧ v j' = true) ↔ v j = true := by
    constructor
    · rintro ⟨j', h1, h2⟩; rw [hi h1] at h2; exact h2
    · intro h; exact ⟨j, rfl, h⟩
  simp [xr, this]

theorem xr_xr_self {ι : Type*} (out : ι → Fin N) (v : ι → Bool) (b : Bits N) :
    xr out v (xr out v b) = b := by
  funext q; simp [xr]

theorem xr_xr {ι κ : Type*} (o1 : ι → Fin N) (v1 : ι → Bool) (o2 : κ → Fin N) (v2 : κ → Bool)
    (h : ∀ i j, o1 i ≠ o2 j) (b : Bits N) :
    xr o2 v2 (xr o1 v1 b) = xr (Sum.elim o1 o2) (Sum.elim v1 v2) b := by
  funext q
  have hx : (∃ s : ι ⊕ κ, Sum.elim o1 o2 s = q ∧ Sum.elim v1 v2 s = true) ↔
      (∃ j, o1 j = q ∧ v1 j = true) ∨ (∃ j, o2 j = q ∧ v2 j = true) := by
    simp [Sum.exists]
  simp only [xr, hx]
  by_cases h1 : ∃ j, o1 j = q ∧ v1 j = true
  · have h2 : ¬ ∃ j, o2 j = q ∧ v2 j = true := by
      rintro ⟨j, hj, _⟩; obtain ⟨i, hi, _⟩ := h1; exact h i j (hi.trans hj.symm)
    simp [h1, h2]
  · by_cases h2 : ∃ j, o2 j = q ∧ v2 j = true <;> simp [h1, h2]

/-! ### Gates -/

/-- Target of a gate. -/
def _root_.Targets.CG.tgt : CG N → Fin N | .x i => i | .cnot _ j => j | .ccx _ _ k => k
/-- Control qubits of a gate. -/
def _root_.Targets.CG.ctl : CG N → List (Fin N) | .x _ => [] | .cnot i _ => [i] | .ccx i j _ => [i, j]
/-- The bit xored into the target. -/
def _root_.Targets.CG.val : CG N → Bits N → Bool
  | .x _ => fun _ => true | .cnot i _ => fun b => b i | .ccx i j _ => fun b => b i && b j

theorem CG.eff_eq (g : CG N) (b : Bits N) :
    g.eff b = Function.update b g.tgt (xor (b g.tgt) (g.val b)) := by
  cases g <;> simp [CG.eff, CG.tgt, CG.val]

theorem CG.val_congr (g : CG N) {b b' : Bits N} (h : ∀ q ∈ g.ctl, b q = b' q) : g.val b = g.val b' := by
  cases g <;> simp_all [CG.ctl, CG.val]

theorem CG.wf_imp (g : CG N) (h : g.WF) : g.tgt ∉ g.ctl := by
  cases g <;> simp_all [CG.WF, CG.tgt, CG.ctl, eq_comm]

/-- All qubits touched by the gate satisfy `P`. -/
def _root_.Targets.CG.In (P : Fin N → Prop) (g : CG N) : Prop := P g.tgt ∧ ∀ q ∈ g.ctl, P q

theorem CG.map_tgt {M : ℕ} (e : Fin N → Fin M) (g : CG N) : (g.map e).tgt = e g.tgt := by cases g <;> rfl
theorem CG.map_ctl {M : ℕ} (e : Fin N → Fin M) (g : CG N) : (g.map e).ctl = g.ctl.map e := by cases g <;> rfl

theorem CG.eff_eff (g : CG N) (hg : g.WF) (b : Bits N) : g.eff (g.eff b) = b := by
  have hw := CG.wf_imp g hg
  have hv : g.val (g.eff b) = g.val b := by
    apply CG.val_congr; intro q hq
    rw [CG.eff_eq, Function.update_of_ne]; rintro rfl; exact hw hq
  have e1 := CG.eff_eq g b
  rw [CG.eff_eq g (g.eff b), hv, e1]
  simp

theorem effC_nil (b : Bits N) : effC ([] : List (CG N)) b = b := rfl
theorem effC_cons (c : CG N) (cs : List (CG N)) (b : Bits N) : effC (c :: cs) b = effC cs (c.eff b) := rfl
theorem effC_append (A B : List (CG N)) (b : Bits N) : effC (A ++ B) b = effC B (effC A b) := by
  simp [effC, List.foldl_append]

theorem effC_rev (cs : List (CG N)) (h : ∀ g ∈ cs, g.WF) (b : Bits N) :
    effC cs.reverse (effC cs b) = b := by
  induction cs generalizing b with
  | nil => rfl
  | cons c cs ih =>
    rw [effC_cons, List.reverse_cons, effC_append]
    have := ih (fun g hg => h g (by simp [hg])) (c.eff b)
    rw [this]; exact CG.eff_eff c (h c (by simp)) b

theorem effC_rev' (cs : List (CG N)) (h : ∀ g ∈ cs, g.WF) (b : Bits N) :
    effC cs (effC cs.reverse b) = b := by
  have := effC_rev cs.reverse (fun g hg => h g (by simpa using hg)) b
  simpa using this

theorem CG.eff_xr {ι : Type*} (g : CG N) (out : ι → Fin N) (v : ι → Bool) (b : Bits N)
    (hg : g.In (fun q => ∀ j, out j ≠ q)) : g.eff (xr out v b) = xr out v (g.eff b) := by
  obtain ⟨h1, h2⟩ := hg
  have hv : g.val (xr out v b) = g.val b := by
    apply CG.val_congr; intro q hq; exact xr_of_not (h2 q hq)
  funext q
  rw [CG.eff_eq, CG.eff_eq, hv, xr_of_not h1]
  by_cases hq : q = g.tgt
  · subst hq; simp [xr, h1]
  · simp [Function.update_of_ne hq, xr]

theorem effC_xr {ι : Type*} (cs : List (CG N)) (out : ι → Fin N) (v : ι → Bool)
    (hs : ∀ g ∈ cs, g.In (fun q => ∀ j, out j ≠ q)) (b : Bits N) :
    effC cs (xr out v b) = xr out v (effC cs b) := by
  induction cs generalizing b with
  | nil => rfl
  | cons c cs ih =>
    rw [effC_cons, effC_cons, CG.eff_xr c out v b (hs c (by simp)),
      ih (fun g hg => hs g (by simp [hg]))]

/-! ### Computing with clean ancillas -/

/-- On basis states vanishing on `C`, `cs` xors `F (b ∘ inp)` into `out`. -/
def CS {ι κ : Type*} (cs : List (CG N)) (inp : ι → Fin N) (out : κ → Fin N)
    (F : (ι → Bool) → (κ → Bool)) (C : Set (Fin N)) : Prop :=
  ∀ b : Bits N, (∀ q ∈ C, b q = false) → effC cs b = xr out (F (fun i => b (inp i))) b

theorem CS.mono {ι κ : Type*} {cs : List (CG N)} {inp : ι → Fin N} {out : κ → Fin N}
    {F : (ι → Bool) → (κ → Bool)} {C C' : Set (Fin N)} (h : CS cs inp out F C) (hC : C ⊆ C') :
    CS cs inp out F C' := fun b hb => h b (fun q hq => hb q (hC hq))

/-- Relocation of a circuit along an injective map of positions. -/
theorem CS.map {M : ℕ} {ι κ : Type*} {cs : List (CG N)} {inp : ι → Fin N} {out : κ → Fin N}
    {F : (ι → Bool) → (κ → Bool)} {C : Set (Fin N)} (h : CS cs inp out F C) (e : Fin N → Fin M)
    (he : Function.Injective e) :
    CS (cs.map (CG.map e)) (e ∘ inp) (e ∘ out) F (e '' C) := by
  intro b hb
  obtain ⟨h1, h2⟩ := effC_map e he cs b
  have hc : ∀ q ∈ C, (b ∘ e) q = false := fun q hq => hb _ ⟨q, hq, rfl⟩
  have key := h (b ∘ e) hc
  funext q
  by_cases hq : q ∈ Set.range e
  · obtain ⟨q', rfl⟩ := hq
    have := congrFun h1 q'
    simp only [Function.comp] at this
    rw [this, key]
    have hh : (∃ j, e (out j) = e q' ∧ F (fun i => b (e (inp i))) j = true) ↔
        ∃ j, out j = q' ∧ F (fun i => b (e (inp i))) j = true := by
      simp [he.eq_iff]
    simp [xr, hh]
  · rw [h2 q hq]
    have : ∀ j, e (out j) ≠ q := fun j hj => hq ⟨_, hj⟩
    simp [xr, this]

theorem CS.congr {ι κ : Type*} {cs : List (CG N)} {inp : ι → Fin N} {out : κ → Fin N}
    {F G : (ι → Bool) → (κ → Bool)} {C : Set (Fin N)} (h : CS cs inp out F C) (hFG : F = G) :
    CS cs inp out G C := hFG ▸ h


/-! ### Placement -/

theorem place {A : Type*} [Fintype A] {m M P : ℕ} (g : A → Fin m) (hg : Function.Injective g)
    (t : A → Fin M) (ht : Function.Injective t) (s : Fin P → Fin M) (hs : Function.Injective s)
    (hts : ∀ a j, t a ≠ s j) (hm : m ≤ Fintype.card A + P) :
    ∃ e : Fin m → Fin M, Function.Injective e ∧ (∀ a, e (g a) = t a) ∧
      ∀ q, (∀ a, g a ≠ q) → ∃ j, e q = s j := by
  let U := {q : Fin m // ∀ a, g a ≠ q}
  have hU : Fintype.card U ≤ P := by
    have h1 : Fintype.card (U ⊕ A) ≤ Fintype.card (Fin m) := by
      apply Fintype.card_le_of_injective (Sum.elim Subtype.val g)
      rintro (⟨u, hu⟩ | a) (⟨v, hv⟩ | b) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
      · simp [h]
      · exact absurd h.symm (hu b)
      · exact absurd h (hv a)
      · rw [hg h]
    rw [Fintype.card_sum, Fintype.card_fin] at h1
    omega
  obtain ⟨f⟩ : Nonempty (U ↪ Fin P) := Function.Embedding.nonempty_of_card_le (by simpa using hU)
  refine ⟨fun q => if h : ∃ a, g a = q then t h.choose else s (f ⟨q, fun a ha => h ⟨a, ha⟩⟩), ?_, ?_, ?_⟩
  · intro q q' hqq
    simp only at hqq
    by_cases h : ∃ a, g a = q <;> by_cases h' : ∃ a, g a = q'
    · rw [dif_pos h, dif_pos h'] at hqq
      rw [← h.choose_spec, ← h'.choose_spec, ht hqq]
    · rw [dif_pos h, dif_neg h'] at hqq; exact absurd hqq (hts _ _)
    · rw [dif_neg h, dif_pos h'] at hqq; exact absurd hqq.symm (hts _ _)
    · rw [dif_neg h, dif_neg h'] at hqq
      have := f.injective (hs hqq)
      exact congrArg Subtype.val this
  · intro a
    have h : ∃ a', g a' = g a := ⟨a, rfl⟩
    simp only [dif_pos h]
    rw [hg h.choose_spec]
  · intro q hq
    have h : ¬ ∃ a, g a = q := fun ⟨a, ha⟩ => hq a ha
    exact ⟨_, dif_neg h⟩

section CapDef
variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

/-- `F` is computed by a gate list of length at most `L` on at most `n` qubits, with clean ancillas, injective
disjoint registers, xoring into the output register. -/
def Cap (F : (ι → Bool) → (κ → Bool)) (n L : ℕ) : Prop :=
  ∃ (m : ℕ) (cs : List (CG m)) (inp : ι → Fin m) (out : κ → Fin m), (∀ g ∈ cs, g.WF) ∧
    Function.Injective inp ∧ Function.Injective out ∧ (∀ i j, inp i ≠ out j) ∧ m ≤ n ∧ cs.length ≤ L ∧
    CS cs inp out F {q | (∀ i, inp i ≠ q) ∧ (∀ j, out j ≠ q)}

theorem Cap.mono {F : (ι → Bool) → (κ → Bool)} {n L n' L' : ℕ} (h : Cap F n L) (hn : n ≤ n') (hL : L ≤ L') :
    Cap F n' L' := by
  obtain ⟨m, cs, inp, out, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨m, cs, inp, out, h1, h2, h3, h4, h5.trans hn, h6.trans hL, h7⟩

theorem Cap.congr {F G : (ι → Bool) → (κ → Bool)} {n L : ℕ} (h : Cap F n L) (hFG : F = G) : Cap G n L := hFG ▸ h

theorem Cap.place {F : (ι → Bool) → (κ → Bool)} {n L : ℕ} (hF : Cap F n L) {M P : ℕ}
    (tin : ι → Fin M) (tout : κ → Fin M) (s : Fin P → Fin M) (hi : Function.Injective tin)
    (ho : Function.Injective tout) (hio : ∀ i j, tin i ≠ tout j) (hs : Function.Injective s)
    (his : ∀ i k, tin i ≠ s k) (hos : ∀ j k, tout j ≠ s k) (hn : n ≤ Fintype.card ι + Fintype.card κ + P) :
    ∃ cs : List (CG M), (∀ g ∈ cs, g.WF) ∧ cs.length ≤ L ∧
      (∀ g ∈ cs, g.In (fun q => (∃ i, tin i = q) ∨ (∃ j, tout j = q) ∨ ∃ k, s k = q)) ∧
      CS cs tin tout F (Set.range s) := by
  obtain ⟨m, cs, inp, out, hwf, hi', ho', hd, hm, hl, hcs⟩ := hF
  have hg : Function.Injective (Sum.elim inp out) := hi'.sumElim ho' hd
  have ht : Function.Injective (Sum.elim tin tout) := hi.sumElim ho hio
  have hts : ∀ a j, Sum.elim tin tout a ≠ s j := by
    rintro (a | a) j <;> simp [his, hos]
  obtain ⟨e, he, he1, he2⟩ := U03M3.place (Sum.elim inp out) hg (Sum.elim tin tout) ht s hs hts
    (by rw [Fintype.card_sum]; omega)
  have hall : ∀ q, (∃ i, tin i = e q) ∨ (∃ j, tout j = e q) ∨ ∃ k, s k = e q := by
    intro q
    by_cases hq : ∃ a, Sum.elim inp out a = q
    · obtain ⟨a | a, rfl⟩ := hq
      · left; exact ⟨a, (he1 (Sum.inl a)).symm⟩
      · right; left; exact ⟨a, (he1 (Sum.inr a)).symm⟩
    · push_neg at hq
      obtain ⟨j, hj⟩ := he2 q hq
      right; right; exact ⟨j, hj.symm⟩
  have hein : e ∘ inp = tin := funext fun i => he1 (Sum.inl i)
  have heout : e ∘ out = tout := funext fun j => he1 (Sum.inr j)
  refine ⟨cs.map (CG.map e), ?_, ?_, ?_, ?_⟩
  · intro g hg'
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg'
    exact CG.wf_map e he g0 (hwf g0 hg0)
  · simpa using hl
  · intro g hg'
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg'
    refine ⟨?_, ?_⟩
    · rw [CG.map_tgt]; exact hall _
    · intro q hq; rw [CG.map_ctl] at hq
      obtain ⟨q0, _, rfl⟩ := List.mem_map.mp hq; exact hall _
  · have := (hcs.map e he)
    rw [hein, heout] at this
    refine this.mono ?_
    rintro _ ⟨q, ⟨h1, h2⟩, rfl⟩
    obtain ⟨j, hj⟩ := he2 q (by rintro (a | a) <;> simp [h1 _, h2 _])
    exact ⟨j, hj.symm⟩


theorem CG.In.mono {P Q : Fin N → Prop} {g : CG N} (h : g.In P) (hPQ : ∀ q, P q → Q q) : g.In Q :=
  ⟨hPQ _ h.1, fun q hq => hPQ _ (h.2 q hq)⟩

/-- Sequential composition with uncomputation of the intermediate register. -/
theorem Cap.comp {F : (ι → Bool) → (κ → Bool)} {G : (κ → Bool) → (μ → Bool)} {n1 L1 n2 L2 : ℕ}
    (hF : Cap F n1 L1) (hG : Cap G n2 L2) :
    Cap (G ∘ F) (Fintype.card ι + Fintype.card κ + Fintype.card μ + (n1 + n2)) (2 * L1 + L2) := by
  let P := n1 + n2
  let T := ι ⊕ κ ⊕ μ ⊕ Fin P
  let eT : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  have hT : Fintype.card T = Fintype.card ι + Fintype.card κ + Fintype.card μ + P := by
    simp only [T, Fintype.card_sum, Fintype.card_fin]; omega
  let tin : ι → Fin (Fintype.card T) := fun i => eT (Sum.inl i)
  let tmp : κ → Fin (Fintype.card T) := fun j => eT (Sum.inr (Sum.inl j))
  let tout : μ → Fin (Fintype.card T) := fun k => eT (Sum.inr (Sum.inr (Sum.inl k)))
  let s : Fin P → Fin (Fintype.card T) := fun k => eT (Sum.inr (Sum.inr (Sum.inr k)))
  have hi : Function.Injective tin := fun a b h => Sum.inl_injective (eT.injective h)
  have hm : Function.Injective tmp := fun a b h => Sum.inl_injective (Sum.inr_injective (eT.injective h))
  have ho : Function.Injective tout := fun a b h =>
    Sum.inl_injective (Sum.inr_injective (Sum.inr_injective (eT.injective h)))
  have hs : Function.Injective s := fun a b h =>
    Sum.inr_injective (Sum.inr_injective (Sum.inr_injective (eT.injective h)))
  have d1 : ∀ i j, tin i ≠ tmp j := fun i j h => by cases eT.injective h
  have d2 : ∀ i j, tin i ≠ tout j := fun i j h => by cases eT.injective h
  have d3 : ∀ i j, tmp i ≠ tout j := fun i j h => by cases eT.injective h
  have d4 : ∀ i j, tin i ≠ s j := fun i j h => by cases eT.injective h
  have d5 : ∀ i j, tmp i ≠ s j := fun i j h => by cases eT.injective h
  have d6 : ∀ i j, tout i ≠ s j := fun i j h => by cases eT.injective h
  obtain ⟨cs1, w1, l1, in1, c1⟩ := hF.place tin tmp s hi hm d1 hs d4 d5 (by omega)
  obtain ⟨cs2, w2, l2, in2, c2⟩ := hG.place tmp tout s hm ho d3 hs d5 d6 (by omega)
  refine ⟨Fintype.card T, cs1 ++ cs2 ++ cs1.reverse, tin, tout, ?_, hi, ho, d2, hT.le, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_append, List.mem_reverse] at hg
    rcases hg with (hg | hg) | hg
    · exact w1 g hg
    · exact w2 g hg
    · exact w1 g hg
  · simp only [List.length_append, List.length_reverse]; omega
  · intro b hb
    have hbs : ∀ k, b (s k) = false := fun k => hb _ ⟨fun i => d4 i k, fun j => d6 j k⟩
    have hbt : ∀ j, b (tmp j) = false := fun j => hb _ ⟨fun i => d1 i j, fun j' => (d3 j j').symm⟩
    rw [effC_append, effC_append]
    have h1 : effC cs1 b = xr tmp (F (fun i => b (tin i))) b := c1 b (by rintro q ⟨k, rfl⟩; exact hbs k)
    have hb1s : ∀ k, xr tmp (F (fun i => b (tin i))) b (s k) = false := fun k => by
      rw [xr_of_not (fun j => d5 j k), hbs]
    have h2 := c2 (xr tmp (F (fun i => b (tin i))) b) (by rintro q ⟨k, rfl⟩; exact hb1s k)
    have hb1t : (fun j => xr tmp (F (fun i => b (tin i))) b (tmp j)) = F (fun i => b (tin i)) :=
      funext fun j => by rw [xr_at hm, hbt j]; simp
    have hrev : effC cs1.reverse (xr tmp (F (fun i => b (tin i))) b) = b := by
      rw [← h1]; exact effC_rev cs1 w1 b
    rw [h1, h2, hb1t, effC_xr _ _ _ ?_, hrev]
    · rfl
    · intro g hg
      refine CG.In.mono (in1 g (List.mem_reverse.mp hg)) ?_
      rintro q (⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩) j'
      · exact (d2 i j').symm
      · exact (d3 j j').symm
      · exact d6 j' k

/-- Parallel composition on a common input. -/
theorem Cap.pair {F : (ι → Bool) → (κ → Bool)} {G : (ι → Bool) → (μ → Bool)} {n1 L1 n2 L2 : ℕ}
    (hF : Cap F n1 L1) (hG : Cap G n2 L2) :
    Cap (fun v => Sum.elim (F v) (G v)) (Fintype.card ι + Fintype.card κ + Fintype.card μ + (n1 + n2))
      (L1 + L2) := by
  let P := n1 + n2
  let T := ι ⊕ κ ⊕ μ ⊕ Fin P
  let eT : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  have hT : Fintype.card T = Fintype.card ι + Fintype.card κ + Fintype.card μ + P := by
    simp only [T, Fintype.card_sum, Fintype.card_fin]; omega
  let tin : ι → Fin (Fintype.card T) := fun i => eT (Sum.inl i)
  let oF : κ → Fin (Fintype.card T) := fun j => eT (Sum.inr (Sum.inl j))
  let oG : μ → Fin (Fintype.card T) := fun k => eT (Sum.inr (Sum.inr (Sum.inl k)))
  let s : Fin P → Fin (Fintype.card T) := fun k => eT (Sum.inr (Sum.inr (Sum.inr k)))
  have hi : Function.Injective tin := fun a b h => Sum.inl_injective (eT.injective h)
  have hF' : Function.Injective oF := fun a b h => Sum.inl_injective (Sum.inr_injective (eT.injective h))
  have hG' : Function.Injective oG := fun a b h =>
    Sum.inl_injective (Sum.inr_injective (Sum.inr_injective (eT.injective h)))
  have hs : Function.Injective s := fun a b h =>
    Sum.inr_injective (Sum.inr_injective (Sum.inr_injective (eT.injective h)))
  have d1 : ∀ i j, tin i ≠ oF j := fun i j h => by cases eT.injective h
  have d2 : ∀ i j, tin i ≠ oG j := fun i j h => by cases eT.injective h
  have d3 : ∀ i j, oF i ≠ oG j := fun i j h => by cases eT.injective h
  have d4 : ∀ i j, tin i ≠ s j := fun i j h => by cases eT.injective h
  have d5 : ∀ i j, oF i ≠ s j := fun i j h => by cases eT.injective h
  have d6 : ∀ i j, oG i ≠ s j := fun i j h => by cases eT.injective h
  obtain ⟨cs1, w1, l1, in1, c1⟩ := hF.place tin oF s hi hF' d1 hs d4 d5 (by omega)
  obtain ⟨cs2, w2, l2, in2, c2⟩ := hG.place tin oG s hi hG' d2 hs d4 d6 (by omega)
  refine ⟨Fintype.card T, cs1 ++ cs2, tin, Sum.elim oF oG, ?_, hi, hF'.sumElim hG' d3, ?_, hT.le, ?_, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact w1 g hg
    · exact w2 g hg
  · rintro i (j | j)
    · exact d1 i j
    · exact d2 i j
  · simp only [List.length_append]; omega
  · intro b hb
    have hbs : ∀ k, b (s k) = false := fun k => hb _ ⟨fun i => d4 i k, by rintro (j | j); exacts [d5 j k, d6 j k]⟩
    rw [effC_append]
    have h1 : effC cs1 b = xr oF (F (fun i => b (tin i))) b := c1 b (by rintro q ⟨k, rfl⟩; exact hbs k)
    have hb1s : ∀ k, xr oF (F (fun i => b (tin i))) b (s k) = false := fun k => by
      rw [xr_of_not (fun j => d5 j k), hbs]
    have h2 := c2 (xr oF (F (fun i => b (tin i))) b) (by rintro q ⟨k, rfl⟩; exact hb1s k)
    have hb1t : (fun i => xr oF (F (fun i => b (tin i))) b (tin i)) = fun i => b (tin i) :=
      funext fun i => xr_of_not (fun j => (d1 i j).symm)
    rw [h1, h2, hb1t, xr_xr _ _ _ _ d3]


/-! ### Primitive circuits -/

theorem effC_blocks {κ : Type*} (out : κ → Fin N) (hout : Function.Injective out) (gate : κ → List (CG N))
    (w : κ → Bits N → Bool)
    (hg : ∀ k b, effC (gate k) b = Function.update b (out k) (xor (b (out k)) (w k b)))
    (hw : ∀ k b b', (∀ q, (∀ j, out j ≠ q) → b q = b' q) → w k b = w k b')
    (l : List κ) (hl : l.Nodup) (b : Bits N) :
    effC (l.flatMap gate) b = xr out (fun k => decide (k ∈ l) && w k b) b := by
  induction l generalizing b with
  | nil => funext q; simp [xr, effC_nil]
  | cons k l ih =>
    rw [List.flatMap_cons, effC_append, ih (List.nodup_cons.mp hl).2, hg]
    have hk : k ∉ l := (List.nodup_cons.mp hl).1
    have hw' : ∀ k', w k' (Function.update b (out k) (xor (b (out k)) (w k b))) = w k' b := fun k' =>
      hw k' _ _ fun q hq => Function.update_of_ne (fun h => hq k h.symm) _ _
    simp only [hw']
    funext q
    by_cases hq : ∃ j, out j = q
    · obtain ⟨j, rfl⟩ := hq
      rw [xr_at hout, xr_at hout]
      by_cases hjk : j = k
      · subst hjk; simp [hk]
      · simp [Function.update_apply, hout.eq_iff, hjk]
    · push_neg at hq
      rw [xr_of_not hq, xr_of_not hq, Function.update_of_ne (fun h => hq k h.symm)]

theorem flatMap_length_le {κ : Type*} (gate : κ → List (CG N)) (c : ℕ) (h : ∀ k, (gate k).length ≤ c)
    (l : List κ) : (l.flatMap gate).length ≤ c * l.length := by
  induction l with
  | nil => simp
  | cons k l ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]; have := h k; nlinarith

theorem Cap.blocks {F : (ι → Bool) → (κ → Bool)} (c : ℕ)
    (gate : ∀ {m : ℕ}, (ι → Fin m) → (κ → Fin m) → κ → List (CG m))
    (hlen : ∀ {m : ℕ} (inp : ι → Fin m) (out : κ → Fin m) k, (gate inp out k).length ≤ c)
    (hwf : ∀ {m : ℕ} (inp : ι → Fin m) (out : κ → Fin m), Function.Injective inp → Function.Injective out →
      (∀ i j, inp i ≠ out j) → ∀ k, ∀ g ∈ gate inp out k, g.WF)
    (hsem : ∀ {m : ℕ} (inp : ι → Fin m) (out : κ → Fin m), Function.Injective inp → Function.Injective out →
      (∀ i j, inp i ≠ out j) → ∀ k b, effC (gate inp out k) b =
        Function.update b (out k) (xor (b (out k)) (F (fun i => b (inp i)) k))) :
    Cap F (Fintype.card ι + Fintype.card κ) (c * Fintype.card κ) := by
  let T := ι ⊕ κ
  let eT : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  let inp : ι → Fin (Fintype.card T) := fun i => eT (Sum.inl i)
  let out : κ → Fin (Fintype.card T) := fun j => eT (Sum.inr j)
  have hi : Function.Injective inp := fun a b h => Sum.inl_injective (eT.injective h)
  have ho : Function.Injective out := fun a b h => Sum.inr_injective (eT.injective h)
  have hd : ∀ i j, inp i ≠ out j := fun i j h => by cases eT.injective h
  refine ⟨Fintype.card T, (Finset.univ : Finset κ).toList.flatMap (gate inp out), inp, out, ?_, hi, ho, hd,
    by simp [T], ?_, ?_⟩
  · intro g hg
    obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hg
    exact hwf inp out hi ho hd k g hk
  · refine (flatMap_length_le _ c (hlen inp out) _).trans ?_
    simp
  · intro b _
    have hw : ∀ k (b b' : Bits (Fintype.card T)), (∀ q, (∀ j, out j ≠ q) → b q = b' q) →
        F (fun i => b (inp i)) k = F (fun i => b' (inp i)) k := by
      intro k b b' h
      have : (fun i => b (inp i)) = fun i => b' (inp i) := funext fun i => h _ (fun j => (hd i j).symm)
      simp [this]
    rw [effC_blocks out ho (gate inp out) (fun k b => F (fun i => b (inp i)) k) (hsem inp out hi ho hd) hw _
      (Finset.nodup_toList _)]
    congr 1; funext k; simp

/-- `v ↦ (v (φ k) xor s k)_k`: copies with optional negation. -/
theorem Cap.wireN (φ : κ → ι) (s : κ → Bool) :
    Cap (fun v k => xor (v (φ k)) (s k)) (Fintype.card ι + Fintype.card κ) (2 * Fintype.card κ) := by
  refine Cap.blocks 2 (fun inp out k => CG.cnot (inp (φ k)) (out k) :: (if s k then [CG.x (out k)] else []))
    ?_ ?_ ?_
  · intro m inp out k; split_ifs <;> simp
  · intro m inp out hi ho hd k g hg
    have h := hd (φ k) k
    rcases List.mem_cons.mp hg with rfl | hg2
    · simp [CG.WF, h]
    · by_cases hs : s k
      · simp [hs] at hg2; subst hg2; simp [CG.WF]
      · simp [hs] at hg2
  · intro m inp out hi ho hd k b
    by_cases hs : s k <;> simp [hs, effC, CG.eff]

/-- Constant function. -/
theorem Cap.const (c : κ → Bool) :
    Cap (fun (_ : ι → Bool) => c) (Fintype.card ι + Fintype.card κ) (Fintype.card κ) := by
  refine Cap.mono (Cap.blocks (F := fun (_ : ι → Bool) => c) 1
    (fun inp out k => if c k then [CG.x (out k)] else []) ?_ ?_ ?_) le_rfl (by simp)
  · intro m inp out k; split_ifs <;> simp
  · intro m inp out hi ho hd k g hg
    by_cases hs : c k
    · simp [hs] at hg; subst hg; simp [CG.WF]
    · simp [hs] at hg
  · intro m inp out hi ho hd k b
    by_cases hs : c k <;> simp [hs, effC, CG.eff]

theorem Cap.wire (φ : κ → ι) :
    Cap (fun v => v ∘ φ) (Fintype.card ι + Fintype.card κ) (2 * Fintype.card κ) :=
  (Cap.wireN φ (fun _ => false)).congr (by funext v k; simp)

/-- Conjunction of the two bits of a pair. -/
theorem Cap.and2 :
    Cap (fun (v : Unit ⊕ Unit → Bool) (_ : Unit) => v (Sum.inl ()) && v (Sum.inr ())) 3 1 := by
  have := Cap.blocks (ι := Unit ⊕ Unit) (κ := Unit)
    (F := fun (v : Unit ⊕ Unit → Bool) (_ : Unit) => v (Sum.inl ()) && v (Sum.inr ())) 1
    (fun inp out k => [CG.ccx (inp (Sum.inl ())) (inp (Sum.inr ())) (out k)])
    (fun _ _ _ => by simp)
    (fun inp out hi ho hd k g hg => by
      simp at hg; subst hg
      refine ⟨fun h => ?_, hd _ _, hd _ _⟩
      have := hi h; simp at this)
    (fun inp out hi ho hd k b => by simp [effC, CG.eff])
  simpa using this

theorem Cap.reindex {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (e' : κ ≃ κ')
    {F : (ι → Bool) → (κ → Bool)} {n L : ℕ} (h : Cap F n L) :
    Cap (fun v' => (F (v' ∘ e)) ∘ e'.symm) n L := by
  obtain ⟨m, cs, inp, out, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨m, cs, inp ∘ e.symm, out ∘ e'.symm, h1, h2.comp e.symm.injective, h3.comp e'.symm.injective,
    fun i j => h4 _ _, h5, h6, ?_⟩
  intro b hb
  have hb' : ∀ q ∈ {q | (∀ i, inp i ≠ q) ∧ (∀ j, out j ≠ q)}, b q = false := by
    rintro q ⟨a1, a2⟩
    exact hb q ⟨fun i' => a1 _, fun j' => a2 _⟩
  rw [h7 b hb']
  have e1 : ((fun i => b ((inp ∘ e.symm) i)) ∘ e) = fun i => b (inp i) := by funext i; simp
  show _ = xr (out ∘ e'.symm) ((F ((fun i => b ((inp ∘ e.symm) i)) ∘ e)) ∘ e'.symm) b
  rw [e1]
  funext q
  have : (∃ j', out (e'.symm j') = q ∧ F (fun i => b (inp i)) (e'.symm j') = true) ↔
      ∃ j, out j = q ∧ F (fun i => b (inp i)) j = true :=
    ⟨fun ⟨j', h⟩ => ⟨_, h⟩, fun ⟨j, h⟩ => ⟨e' j, by simpa using h⟩⟩
  simp [xr, this]

theorem Cap.pre {ι' : Type*} [Fintype ι'] (φ : ι → ι') {F : (ι → Bool) → (κ → Bool)} {n L : ℕ}
    (h : Cap F n L) : Cap (fun v : ι' → Bool => F (v ∘ φ))
      (Fintype.card ι' + Fintype.card ι + Fintype.card κ + ((Fintype.card ι' + Fintype.card ι) + n))
      (2 * (2 * Fintype.card ι) + L) :=
  (((Cap.wire φ).comp h))


theorem effC_par {S κ0 ι : Type*} [DecidableEq S] (cs : S → List (CG N)) (tin : ι → Fin N)
    (out : S × κ0 → Fin N) (pool : Set (Fin N)) (hout : Function.Injective out)
    (hin : ∀ i x, tin i ≠ out x) (hpool : ∀ q ∈ pool, ∀ x, out x ≠ q)
    (F : S → (ι → Bool) → (κ0 → Bool)) (hcs : ∀ s, CS (cs s) tin (fun k => out (s, k)) (F s) pool)
    (l : List S) (hl : l.Nodup) (b : Bits N) (hb : ∀ q ∈ pool, b q = false) :
    effC (l.flatMap cs) b = xr out (fun x => decide (x.1 ∈ l) && F x.1 (fun i => b (tin i)) x.2) b := by
  induction l generalizing b with
  | nil => funext q; simp [xr, effC_nil]
  | cons s l ih =>
    have hs : s ∉ l := (List.nodup_cons.mp hl).1
    have hout' : Function.Injective (fun k => out (s, k)) := fun a b h => by
      have := hout h; simpa using this
    rw [List.flatMap_cons, effC_append, hcs s b hb]
    have hb1 : ∀ q ∈ pool, xr (fun k => out (s, k)) (F s (fun i => b (tin i))) b q = false := fun q hq => by
      rw [xr_of_not (fun k => hpool q hq (s, k)), hb q hq]
    have hb1t : (fun i => xr (fun k => out (s, k)) (F s (fun i => b (tin i))) b (tin i)) = fun i => b (tin i) :=
      funext fun i => xr_of_not (fun k => (hin i (s, k)).symm)
    rw [ih (List.nodup_cons.mp hl).2 _ hb1, hb1t]
    funext q
    by_cases hq : ∃ x, out x = q
    · obtain ⟨⟨s', k⟩, rfl⟩ := hq
      rw [xr_at hout, xr_at hout]
      by_cases hss : s' = s
      · subst hss
        rw [xr_at hout']
        simp [hs]
      · rw [xr_of_not (fun k' h => hss (Prod.mk.inj (hout h)).1.symm)]
        simp [hss]
    · push_neg at hq
      rw [xr_of_not hq, xr_of_not hq, xr_of_not (fun k => hq _)]

/-- Parallel composition of a family of circuits on a common input. -/
theorem Cap.par {S κ0 : Type*} [Fintype S] [Fintype κ0] {F : S → (ι → Bool) → (κ0 → Bool)} {n L : ℕ}
    (hF : ∀ s, Cap (F s) n L) :
    Cap (fun v (x : S × κ0) => F x.1 v x.2)
      (Fintype.card ι + Fintype.card S * Fintype.card κ0 + n) (L * Fintype.card S) := by
  let T := ι ⊕ (S × κ0) ⊕ Fin n
  let eT : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  have hT : Fintype.card T = Fintype.card ι + Fintype.card S * Fintype.card κ0 + n := by
    simp only [T, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega
  let tin : ι → Fin (Fintype.card T) := fun i => eT (Sum.inl i)
  let out : S × κ0 → Fin (Fintype.card T) := fun x => eT (Sum.inr (Sum.inl x))
  let pool : Fin n → Fin (Fintype.card T) := fun k => eT (Sum.inr (Sum.inr k))
  have hi : Function.Injective tin := fun a b h => Sum.inl_injective (eT.injective h)
  have ho : Function.Injective out := fun a b h => Sum.inl_injective (Sum.inr_injective (eT.injective h))
  have hp : Function.Injective pool := fun a b h =>
    Sum.inr_injective (Sum.inr_injective (eT.injective h))
  have d1 : ∀ i x, tin i ≠ out x := fun i x h => by cases eT.injective h
  have d2 : ∀ i k, tin i ≠ pool k := fun i x h => by cases eT.injective h
  have d3 : ∀ x k, out x ≠ pool k := fun i x h => by cases eT.injective h
  have hex : ∀ s, ∃ cs : List (CG (Fintype.card T)), (∀ g ∈ cs, g.WF) ∧ cs.length ≤ L ∧
      (∀ g ∈ cs, g.In (fun q => (∃ i, tin i = q) ∨ (∃ j, (fun k => out (s, k)) j = q) ∨ ∃ k, pool k = q)) ∧
      CS cs tin (fun k => out (s, k)) (F s) (Set.range pool) := fun s =>
    (hF s).place tin (fun k => out (s, k)) pool hi (fun a b h => by simpa using ho h) (fun i j => d1 i _) hp d2
      (fun j k => d3 _ k) (by omega)
  choose cs hwf hlen hin hcs using hex
  refine ⟨Fintype.card T, (Finset.univ : Finset S).toList.flatMap cs, tin, out, ?_, hi, ho, d1, hT.le, ?_, ?_⟩
  · intro g hg
    obtain ⟨s, _, hs⟩ := List.mem_flatMap.mp hg
    exact hwf s g hs
  · exact (flatMap_length_le cs L hlen _).trans (by simp)
  · intro b hb
    have hbp : ∀ q ∈ Set.range pool, b q = false := by
      rintro q ⟨k, rfl⟩
      exact hb _ ⟨fun i => d2 i k, fun x => (d3 x k)⟩
    classical
    rw [effC_par cs tin out (Set.range pool) ho d1 (by rintro q ⟨k, rfl⟩ x; exact d3 x k) F hcs _
      (Finset.nodup_toList _) b hbp]
    congr 1; funext x; simp

end CapDef

/-- Conversion to the circuit model of `Computes`. -/
theorem Cap.computes {a k n L : ℕ} {F : Bits a → Bits k} (h : Cap (ι := Fin a) (κ := Fin k) F n L) :
    ∃ (m : ℕ) (cs : List (CG m)) (inp : Fin a → Fin m) (out : Fin k → Fin m), (∀ g ∈ cs, g.WF) ∧
      Function.Injective inp ∧ Function.Injective out ∧ (∀ i j, inp i ≠ out j) ∧ m ≤ n ∧ cs.length ≤ L ∧
      Computes noOracle (cs.map CG.toI) inp out F := by
  obtain ⟨m, cs, inp, out, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨m, cs, inp, out, h1, h2, h3, h4, h5, h6, ?_⟩
  intro b hb
  rw [run_perm_basis noOracle _ (effC_wf_perm cs h1), effs_map_toI]
  have := h7 b (fun q hq => hb q hq.1 hq.2)
  rw [this]
  congr 1
  funext q
  simp only [xr, xorInto]
  congr 1
  exact decide_eq_decide.mpr Iff.rfl


/-- Conversion from the circuit model of `Computes`. -/
theorem Cap.of_computes {a k n L m : ℕ} {F : Bits a → Bits k} (cs : List (CG m)) (inp : Fin a → Fin m)
    (out : Fin k → Fin m) (h1 : ∀ g ∈ cs, g.WF) (h2 : Function.Injective inp) (h3 : Function.Injective out)
    (h4 : ∀ i j, inp i ≠ out j) (h5 : m ≤ n) (h6 : cs.length ≤ L)
    (h : Computes noOracle (cs.map CG.toI) inp out F) : Cap (ι := Fin a) (κ := Fin k) F n L := by
  refine ⟨m, cs, inp, out, h1, h2, h3, h4, h5, h6, ?_⟩
  intro b hb
  have := computes_effs (cs.map CG.toI) (effC_wf_perm cs h1) inp out F h b (fun q hq1 hq2 => hb q ⟨hq1, hq2⟩)
  rw [effs_map_toI] at this
  rw [this]
  funext q
  simp only [xr, xorInto]
  congr 1
  exact decide_eq_decide.mpr Iff.rfl

end U03M3
