import Mathlib
import ShorB
import U10C2_Rev

/-!
# Compiling Boolean circuits to assignment programs, and compute-copy-uncompute

A fan-in 2 Boolean circuit, given as an instruction list acting on a stack of wires, is compiled to an
assignment program: every gate gets a fresh target bit. The program, a copy step, and the reverse of the
program form a reversible circuit that xors the function values into an output register and restores
all ancillas.
-/

namespace U10C2
open ShorB

/-- All bits at address at least `n` are zero. -/
def ZeroFrom (n : ℕ) (s : St) : Prop := ∀ t, n ≤ t → s t = false

/-- Addresses that are inputs (`U`) or freshly allocated in `[n0, nx)`. -/
def Cl (U : ℕ → Prop) (n0 nx : ℕ) (a : ℕ) : Prop := U a ∨ (n0 ≤ a ∧ a < nx)

lemma Cl.mono {U : ℕ → Prop} {n0 nx nx' a : ℕ} (h : Cl U n0 nx a) (hn : nx ≤ nx') : Cl U n0 nx' a := by
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, by omega⟩

lemma Asg.Valid.mono {g : Asg} {m m' : ℕ} (h : g.Valid m) (hm : m ≤ m') : g.Valid m' := by
  cases g <;> simp_all [Asg.Valid] <;> omega

lemma Asg.In.mono {A B : ℕ → Prop} {g : Asg} (hAB : ∀ i, A i → B i) (h : g.In A) : g.In B := by
  cases g with
  | const t b => exact hAB _ h
  | un t a f => exact ⟨hAB _ h.1, hAB _ h.2⟩
  | bin t a b f => exact ⟨hAB _ h.1, hAB _ h.2.1, hAB _ h.2.2⟩

/-- Compilation of one instruction: assignments, new address stack, new allocation counter. -/
def insComp : Ins → List ℕ → ℕ → List Asg × List ℕ × ℕ
  | .g2 f, a :: b :: r, nx =>
    ((if a = b then [Asg.un nx a (fun x => f x x)] else [Asg.bin nx a b f]), nx :: r, nx + 1)
  | .g1 f, a :: r, nx => ([Asg.un nx a f], nx :: r, nx + 1)
  | .cp, a :: r, nx => ([], a :: a :: r, nx)
  | .cst b, st, nx => ([Asg.const nx b], nx :: st, nx + 1)
  | .wire ix, st, nx => ([], ix.map (fun i => st.getD i 0) ++ st.drop ix.length, nx)
  | _, st, nx => ([], st, nx)

/-- Compilation of a circuit. -/
def compileC : List Ins → List ℕ → ℕ → List Asg × List ℕ × ℕ
  | [], st, nx => ([], st, nx)
  | i :: c, st, nx =>
    let r := insComp i st nx
    let q := compileC c r.2.1 r.2.2
    (r.1 ++ q.1, q.2.1, q.2.2)

lemma getD_map_stack (st : List ℕ) (s : St) {i : ℕ} (hi : i < st.length) :
    (st.map s).getD i false = s (st.getD i 0) := by
  simp [List.getD_eq_getElem?_getD, hi]

lemma getD_mem_stack (st : List ℕ) {i : ℕ} (hi : i < st.length) : st.getD i 0 ∈ st := by
  rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi

/-- One-step facts for a single gate producing the new bit `nx` from stack entries. -/
lemma insComp_spec {U : ℕ → Prop} {n0 : ℕ} (i : Ins) (st : List ℕ) (nx : ℕ)
    (hok : i.ok st.length) (hlt : ∀ a ∈ st, a < nx) (hcl : ∀ a ∈ st, Cl U n0 nx a)
    (hn : n0 ≤ nx) (s : St) (hz : ZeroFrom nx s) :
    nx ≤ (insComp i st nx).2.2 ∧ (insComp i st nx).2.2 ≤ nx + i.cost ∧
    (insComp i st nx).1.length ≤ i.cost ∧
    (∀ g ∈ (insComp i st nx).1, g.Valid (insComp i st nx).2.2 ∧ nx ≤ g.tgt ∧
      g.In (Cl U n0 (insComp i st nx).2.2)) ∧
    (∀ a ∈ (insComp i st nx).2.1, a < (insComp i st nx).2.2 ∧ Cl U n0 (insComp i st nx).2.2 a) ∧
    (insComp i st nx).2.1.length = i.outLen st.length ∧
    (∀ t, t < nx → runP (insComp i st nx).1 s t = s t) ∧
    ZeroFrom (insComp i st nx).2.2 (runP (insComp i st nx).1 s) ∧
    (insComp i st nx).2.1.map (runP (insComp i st nx).1 s) = i.step (st.map s) := by
  have hs0 : s nx = false := hz nx le_rfl
  have hnx : Cl U n0 (nx+1) nx := Or.inr ⟨hn, by omega⟩
  -- generic facts for a single assignment with target `nx`
  have key : ∀ (g : Asg) (st' : List ℕ) (nx' : ℕ) (L : List Asg), L = [g] → g.tgt = nx →
      nx' = nx + 1 → g.Valid (nx+1) → g.In (Cl U n0 (nx+1)) →
      (∀ a ∈ st', a < nx + 1 ∧ Cl U n0 (nx+1) a) →
      (∀ t, t < nx → runP L s t = s t) ∧ ZeroFrom nx' (runP L s) ∧ runP L s nx = xor false (
        match g with
        | .const _ b => b
        | .un _ a f => f (s a)
        | .bin _ a b f => f (s a) (s b)) := by
    intro g st' nx' L hL hg hn' hv hin hst
    subst hL hn'
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      simp only [runP_cons, runP_nil]
      exact Asg.run_of_ne (by omega)
    · intro t ht
      simp only [runP_cons, runP_nil]
      rw [Asg.run_of_ne (by omega)]
      exact hz t (by omega)
    · simp only [runP_cons, runP_nil]
      cases g <;> simp_all [Asg.run, Asg.tgt]
  cases i with
  | g2 f =>
    match st, hok, hlt, hcl with
    | [], hok, _, _ => simp [Ins.ok] at hok
    | [a], hok, _, _ => simp [Ins.ok] at hok
    | a :: b :: r, hok, hlt, hcl =>
      have ha : a < nx := hlt a (by simp)
      have hb : b < nx := hlt b (by simp)
      have hr : ∀ x ∈ r, x < nx := fun x hx => hlt x (by simp [hx])
      have hcr : ∀ x ∈ r, Cl U n0 (nx + 1) x := fun x hx => (hcl x (by simp [hx])).mono (by omega)
      have hca : Cl U n0 (nx+1) a := (hcl a (by simp)).mono (by omega)
      have hcb : Cl U n0 (nx+1) b := (hcl b (by simp)).mono (by omega)
      have hst : ∀ x ∈ nx :: r, x < nx + 1 ∧ Cl U n0 (nx+1) x := by
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨by omega, hnx⟩
        · exact ⟨by have := hr x hx; omega, hcr x hx⟩
      by_cases hab : a = b
      · subst hab
        have e : insComp (Ins.g2 f) (a :: a :: r) nx
            = ([Asg.un nx a (fun x => f x x)], nx :: r, nx + 1) := by simp [insComp]
        rw [e]
        obtain ⟨k1, k2, k3⟩ := key (Asg.un nx a (fun x => f x x)) (nx :: r) (nx+1) _ rfl rfl rfl
          (by simp [Asg.Valid]; omega) (by simp [Asg.In, hnx, hca]) hst
        refine ⟨by simp, by simp [Ins.cost], by simp [Ins.cost], ?_, hst, by simp [Ins.outLen],
          k1, k2, ?_⟩
        · intro g hg
          simp only [List.mem_singleton] at hg
          subst hg
          exact ⟨by simp [Asg.Valid]; omega, le_rfl, by simp [Asg.In, hnx, hca]⟩
        · simp only [List.map_cons, Ins.step]
          refine congrArg₂ _ ?_ ?_
          · rw [k3]; simp [Asg.run, hs0]
          · apply List.map_congr_left
            intro x hx
            exact k1 x (hr x hx)
      · have e : insComp (Ins.g2 f) (a :: b :: r) nx
            = ([Asg.bin nx a b f], nx :: r, nx + 1) := by simp [insComp, hab]
        rw [e]
        obtain ⟨k1, k2, k3⟩ := key (Asg.bin nx a b f) (nx :: r) (nx+1) _ rfl rfl rfl
          (by simp [Asg.Valid]; omega) (by simp [Asg.In, hnx, hca, hcb]) hst
        refine ⟨by simp, by simp [Ins.cost], by simp [Ins.cost], ?_, hst, by simp [Ins.outLen],
          k1, k2, ?_⟩
        · intro g hg
          simp only [List.mem_singleton] at hg
          subst hg
          exact ⟨by simp [Asg.Valid]; omega, le_rfl, by simp [Asg.In, hnx, hca, hcb]⟩
        · simp only [List.map_cons, Ins.step]
          refine congrArg₂ _ ?_ ?_
          · rw [k3]; simp [Asg.run, hs0]
          · apply List.map_congr_left
            intro x hx
            exact k1 x (hr x hx)
  | g1 f =>
    match st, hok, hlt, hcl with
    | [], hok, _, _ => simp [Ins.ok] at hok
    | a :: r, hok, hlt, hcl =>
      have ha : a < nx := hlt a (by simp)
      have hr : ∀ x ∈ r, x < nx := fun x hx => hlt x (by simp [hx])
      have hcr : ∀ x ∈ r, Cl U n0 (nx + 1) x := fun x hx => (hcl x (by simp [hx])).mono (by omega)
      have hca : Cl U n0 (nx+1) a := (hcl a (by simp)).mono (by omega)
      have hst : ∀ x ∈ nx :: r, x < nx + 1 ∧ Cl U n0 (nx+1) x := by
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨by omega, hnx⟩
        · exact ⟨by have := hr x hx; omega, hcr x hx⟩
      have e : insComp (Ins.g1 f) (a :: r) nx = ([Asg.un nx a f], nx :: r, nx + 1) := by
        simp [insComp]
      rw [e]
      obtain ⟨k1, k2, k3⟩ := key (Asg.un nx a f) (nx :: r) (nx+1) _ rfl rfl rfl
        (by simp [Asg.Valid]; omega) (by simp [Asg.In, hnx, hca]) hst
      refine ⟨by simp, by simp [Ins.cost], by simp [Ins.cost], ?_, hst, by simp [Ins.outLen],
        k1, k2, ?_⟩
      · intro g hg
        simp only [List.mem_singleton] at hg
        subst hg
        exact ⟨by simp [Asg.Valid]; omega, le_rfl, by simp [Asg.In, hnx, hca]⟩
      · simp only [List.map_cons, Ins.step]
        refine congrArg₂ _ ?_ ?_
        · rw [k3]; simp [Asg.run, hs0]
        · apply List.map_congr_left
          intro x hx
          exact k1 x (hr x hx)
  | cp =>
    match st, hok, hlt, hcl with
    | [], hok, _, _ => simp [Ins.ok] at hok
    | a :: r, hok, hlt, hcl =>
      have ha : a < nx := hlt a (by simp)
      have hr : ∀ x ∈ r, x < nx := fun x hx => hlt x (by simp [hx])
      have e : insComp Ins.cp (a :: r) nx = ([], a :: a :: r, nx) := by simp [insComp]
      rw [e]
      refine ⟨le_rfl, by simp [Ins.cost], by simp [Ins.cost], by simp, ?_, by simp [Ins.outLen],
        fun t _ => rfl, hz, by simp [Ins.step]⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨ha, hcl x (by simp)⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨ha, hcl x (by simp)⟩
        · exact ⟨hr x hx, hcl x (by simp [hx])⟩
  | cst b =>
    have e : insComp (Ins.cst b) st nx = ([Asg.const nx b], nx :: st, nx + 1) := by simp [insComp]
    rw [e]
    have hcs : ∀ x ∈ st, Cl U n0 (nx + 1) x := fun x hx => (hcl x hx).mono (by omega)
    have hst : ∀ x ∈ nx :: st, x < nx + 1 ∧ Cl U n0 (nx+1) x := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨by omega, hnx⟩
      · exact ⟨by have := hlt x hx; omega, hcs x hx⟩
    obtain ⟨k1, k2, k3⟩ := key (Asg.const nx b) (nx :: st) (nx+1) _ rfl rfl rfl
      (by simp [Asg.Valid]) (by simp [Asg.In, hnx]) hst
    refine ⟨by simp, by simp [Ins.cost], by simp [Ins.cost], ?_, hst, by simp [Ins.outLen],
      k1, k2, ?_⟩
    · intro g hg
      simp only [List.mem_singleton] at hg
      subst hg
      exact ⟨by simp [Asg.Valid], le_rfl, by simp [Asg.In, hnx]⟩
    · simp only [List.map_cons, Ins.step]
      refine congrArg₂ _ ?_ ?_
      · rw [k3]; simp
      · apply List.map_congr_left
        intro x hx
        exact k1 x (hlt x hx)
  | wire ix =>
    obtain ⟨hlen, hperm⟩ := hok
    have hix : ∀ j ∈ ix, j < st.length := fun j hj => by
      have := (hperm.mem_iff).1 hj
      simp at this; omega
    have e : insComp (Ins.wire ix) st nx
        = ([], ix.map (fun i => st.getD i 0) ++ st.drop ix.length, nx) := by simp [insComp]
    rw [e]
    refine ⟨le_rfl, by simp [Ins.cost], by simp [Ins.cost], by simp, ?_, ?_, fun t _ => rfl, hz, ?_⟩
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
        have hm := getD_mem_stack st (hix j hj)
        exact ⟨hlt _ hm, (hcl _ hm)⟩
      · have hm := List.mem_of_mem_drop hx
        exact ⟨hlt _ hm, (hcl _ hm)⟩
    · simp [Ins.outLen]; omega
    · simp only [List.map_append, List.map_map, Ins.step, List.map_drop]
      congr 1
      apply List.map_congr_left
      intro j hj
      simp only [Function.comp]
      exact (getD_map_stack st s (hix j hj)).symm


lemma sizeC_cons (i : Ins) (c : List Ins) : sizeC (i :: c) = i.cost + sizeC c := by
  simp [sizeC]

/-- Correctness of the compilation of a circuit: the final address stack carries the values of the
final wire stack, only fresh bits are written, and the program has at most one assignment per gate. -/
lemma compileC_spec {U : ℕ → Prop} {n0 : ℕ} : ∀ (c : List Ins) (st : List ℕ) (nx : ℕ),
    ValidC c st.length → (∀ a ∈ st, a < nx) → (∀ a ∈ st, Cl U n0 nx a) → n0 ≤ nx →
    ∀ s : St, ZeroFrom nx s →
    nx ≤ (compileC c st nx).2.2 ∧ (compileC c st nx).2.2 ≤ nx + sizeC c ∧
    (compileC c st nx).1.length ≤ sizeC c ∧
    (∀ g ∈ (compileC c st nx).1, g.Valid (compileC c st nx).2.2 ∧ nx ≤ g.tgt ∧
      g.In (Cl U n0 (compileC c st nx).2.2)) ∧
    (∀ a ∈ (compileC c st nx).2.1, a < (compileC c st nx).2.2 ∧
      Cl U n0 (compileC c st nx).2.2 a) ∧
    (∀ t, t < nx → runP (compileC c st nx).1 s t = s t) ∧
    ZeroFrom (compileC c st nx).2.2 (runP (compileC c st nx).1 s) ∧
    (compileC c st nx).2.1.map (runP (compileC c st nx).1 s) = runC c (st.map s)
  | [], st, nx, _, hlt, hcl, hn, s, hz => by
    simp only [compileC]
    exact ⟨le_rfl, by simp [sizeC], by simp [sizeC], by simp,
      fun a ha => ⟨hlt a ha, hcl a ha⟩, fun _ _ => rfl, hz, rfl⟩
  | i :: c, st, nx, hv, hlt, hcl, hn, s, hz => by
    obtain ⟨hok, hv'⟩ := hv
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := insComp_spec (U := U) (n0 := n0) i st nx hok hlt hcl hn s hz
    rw [← h6] at hv'
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := compileC_spec c (insComp i st nx).2.1
      (insComp i st nx).2.2 hv' (fun a ha => (h5 a ha).1) (fun a ha => (h5 a ha).2)
      (by omega) (runP (insComp i st nx).1 s) h8
    have e : compileC (i :: c) st nx = ((insComp i st nx).1 ++
        (compileC c (insComp i st nx).2.1 (insComp i st nx).2.2).1,
        (compileC c (insComp i st nx).2.1 (insComp i st nx).2.2).2.1,
        (compileC c (insComp i st nx).2.1 (insComp i st nx).2.2).2.2) := rfl
    rw [e, sizeC_cons]
    dsimp only
    rw [runP_append]
    refine ⟨by omega, by omega, by simp only [List.length_append]; omega, ?_, g5, ?_, g7, ?_⟩
    · intro g hg
      rcases List.mem_append.1 hg with hg | hg
      · obtain ⟨a1, a2, a3⟩ := h4 g hg
        exact ⟨a1.mono g1, a2, a3.mono (fun x hx => hx.mono g1)⟩
      · obtain ⟨a1, a2, a3⟩ := g4 g hg
        exact ⟨a1, by omega, a3⟩
    · intro t ht
      rw [g6 t (by omega)]
      exact h7 t ht
    · rw [g8, h9]
      rfl

/-- Copy gates: xor the bit `oa j` into the bit `za j`. -/
def copyG (o : ℕ) (za oa : ℕ → ℕ) : List RG := (List.range o).map (fun j => RG.cnot (oa j) (za j))

/-- Controlled copy gates: xor `c AND (bit oa j)` into the bit `za j`. -/
def copyGc (c o : ℕ) (za oa : ℕ → ℕ) : List RG :=
  (List.range o).map (fun j => RG.tof c (oa j) (za j))

lemma copyG_length (o : ℕ) (za oa : ℕ → ℕ) : (copyG o za oa).length = o := by simp [copyG]
lemma copyGc_length (c o : ℕ) (za oa : ℕ → ℕ) : (copyGc c o za oa).length = o := by simp [copyGc]

lemma copyG_spec (o : ℕ) (za oa : ℕ → ℕ) (hinj : ∀ j < o, ∀ k < o, za j = za k → j = k)
    (hdis : ∀ j < o, ∀ k < o, za j ≠ oa k) (s : St) :
    (∀ j < o, runR (copyG o za oa) s (za j) = xor (s (za j)) (s (oa j))) ∧
    (∀ i, (∀ j < o, i ≠ za j) → runR (copyG o za oa) s i = s i) := by
  induction o with
  | zero => simp [copyG]
  | succ o ih =>
    have e : copyG (o+1) za oa = copyG o za oa ++ [RG.cnot (oa o) (za o)] := by
      simp [copyG, List.range_succ]
    obtain ⟨ih1, ih2⟩ := ih (fun j hj k hk => hinj j (by omega) k (by omega))
      (fun j hj k hk => hdis j (by omega) k (by omega))
    rw [e, runR_append]
    have h3 : runR (copyG o za oa) s (oa o) = s (oa o) :=
      ih2 _ (fun j hj => (hdis j (by omega) o (by omega)).symm)
    have h4 : runR (copyG o za oa) s (za o) = s (za o) :=
      ih2 _ (fun j hj h => by have := hinj o (by omega) j (by omega) h; omega)
    refine ⟨fun j hj => ?_, fun i hi => ?_⟩
    · by_cases hjo : j = o
      · subst hjo
        simp only [runR_cons, runR_nil, RG.run, Function.update_self]
        rw [h3, h4]
      · have hne : za j ≠ za o := fun h => hjo (hinj j hj o (by omega) h)
        simp only [runR_cons, runR_nil, RG.run]
        rw [Function.update_of_ne hne]
        exact ih1 j (by omega)
    · simp only [runR_cons, runR_nil, RG.run]
      rw [Function.update_of_ne (hi o (by omega))]
      exact ih2 i (fun j hj => hi j (by omega))

lemma copyGc_spec (c o : ℕ) (za oa : ℕ → ℕ) (hinj : ∀ j < o, ∀ k < o, za j = za k → j = k)
    (hdis : ∀ j < o, ∀ k < o, za j ≠ oa k) (hc : ∀ j < o, c ≠ za j) (s : St) :
    (∀ j < o, runR (copyGc c o za oa) s (za j) = xor (s (za j)) (s c && s (oa j))) ∧
    (∀ i, (∀ j < o, i ≠ za j) → runR (copyGc c o za oa) s i = s i) := by
  induction o with
  | zero => simp [copyGc]
  | succ o ih =>
    have e : copyGc c (o+1) za oa = copyGc c o za oa ++ [RG.tof c (oa o) (za o)] := by
      simp [copyGc, List.range_succ]
    obtain ⟨ih1, ih2⟩ := ih (fun j hj k hk => hinj j (by omega) k (by omega))
      (fun j hj k hk => hdis j (by omega) k (by omega)) (fun j hj => hc j (by omega))
    rw [e, runR_append]
    have h3 : runR (copyGc c o za oa) s (oa o) = s (oa o) :=
      ih2 _ (fun j hj => (hdis j (by omega) o (by omega)).symm)
    have h4 : runR (copyGc c o za oa) s (za o) = s (za o) :=
      ih2 _ (fun j hj h => by have := hinj o (by omega) j (by omega) h; omega)
    have h5 : runR (copyGc c o za oa) s c = s c := ih2 _ (fun j hj => hc j (by omega))
    refine ⟨fun j hj => ?_, fun i hi => ?_⟩
    · by_cases hjo : j = o
      · subst hjo
        simp only [runR_cons, runR_nil, RG.run, Function.update_self]
        rw [h3, h4, h5]
      · have hne : za j ≠ za o := fun h => hjo (hinj j hj o (by omega) h)
        simp only [runR_cons, runR_nil, RG.run]
        rw [Function.update_of_ne hne]
        exact ih1 j (by omega)
    · simp only [runR_cons, runR_nil, RG.run]
      rw [Function.update_of_ne (hi o (by omega))]
      exact ih2 i (fun j hj => hi j (by omega))

/-- Compute, act, uncompute: the circuit `Φ Γ Φ⁻¹` acts as `Γ` seen from the state after `Φ`, on bits
outside the support `A` of `Φ`, and leaves the support `A` unchanged, when `Γ` writes only outside `A`. -/
theorem bennett_core {A : ℕ → Prop} {m : ℕ} (Φ Γ : List RG) (hW : ∀ g ∈ Φ, g.Wf m)
    (hΦ : ∀ g ∈ Φ, g.In A) (hΓ : ∀ g ∈ Γ, ¬ A g.tgt) (s : St) :
    (∀ i, A i → runR (Φ ++ Γ ++ Φ.reverse) s i = s i) ∧
    (∀ i, ¬ A i → runR (Φ ++ Γ ++ Φ.reverse) s i = runR Γ (runR Φ s) i) := by
  have hR : ∀ g ∈ Φ.reverse, g.In A := fun g hg => hΦ g (List.mem_reverse.1 hg)
  rw [runR_append, runR_append]
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have hag : ∀ j, A j → runR Γ (runR Φ s) j = runR Φ s j := fun j hj =>
      runR_of_forall_tgt (fun g hg e => hΓ g hg (e ▸ hj)) _
    rw [runR_agree hR hag i hi, runR_reverse Φ hW s]
  · exact runR_of_not hR hi _

/-- Lemma 2(1): compute, copy the outputs by CNOT gates, uncompute. -/
theorem lemma2_copy {A : ℕ → Prop} {m : ℕ} (P : List Asg) (hV : ∀ g ∈ P, g.Valid m)
    (hA : ∀ g ∈ P, g.In A) (o : ℕ) (za oa : ℕ → ℕ)
    (hza : ∀ j < o, ¬ A (za j) ∧ za j < m) (hoa : ∀ j < o, A (oa j) ∧ oa j < m)
    (hinj : ∀ j < o, ∀ k < o, za j = za k → j = k) (s : St) :
    (∀ g ∈ compileP P ++ copyG o za oa ++ (compileP P).reverse, g.Wf m) ∧
    (compileP P ++ copyG o za oa ++ (compileP P).reverse).length ≤ 8 * P.length + o ∧
    (∀ i, A i → runR (compileP P ++ copyG o za oa ++ (compileP P).reverse) s i = s i) ∧
    (∀ j < o, runR (compileP P ++ copyG o za oa ++ (compileP P).reverse) s (za j)
      = xor (s (za j)) (runP P s (oa j))) ∧
    (∀ i, ¬ A i → (∀ j < o, i ≠ za j) →
      runR (compileP P ++ copyG o za oa ++ (compileP P).reverse) s i = s i) := by
  have hW := compileP_wf hV
  have hIn := compileP_in hA
  have hdis : ∀ j < o, ∀ k < o, za j ≠ oa k := fun j hj k hk h =>
    (hza j hj).1 (h ▸ (hoa k hk).1)
  have hΓ : ∀ g ∈ copyG o za oa, ¬ A g.tgt := by
    intro g hg
    simp only [copyG, List.mem_map, List.mem_range] at hg
    obtain ⟨j, hj, rfl⟩ := hg
    exact (hza j hj).1
  obtain ⟨b1, b2⟩ := bennett_core (compileP P) (copyG o za oa) hW hIn hΓ s
  obtain ⟨c1, c2⟩ := copyG_spec o za oa hinj hdis (runR (compileP P) s)
  have hs1 : runR (compileP P) s = runP P s := compileP_run hV s
  refine ⟨?_, ?_, b1, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_append, List.mem_reverse] at hg
    rcases hg with (hg | hg) | hg
    · exact hW g hg
    · simp only [copyG, List.mem_map, List.mem_range] at hg
      obtain ⟨j, hj, rfl⟩ := hg
      exact ⟨(hoa j hj).2, (hza j hj).2, fun h => (hza j hj).1 (by rw [← h]; exact (hoa j hj).1)⟩
    · exact hW g hg
  · simp only [List.length_append, List.length_reverse, copyG_length]
    have := compileP_length P
    omega
  · intro j hj
    rw [b2 _ (hza j hj).1, c1 j hj, runR_of_not hIn (hza j hj).1 s, hs1]
  · intro i hi hne
    rw [b2 i hi, c2 i hne, runR_of_not hIn hi s]


/-- Lemma 2(2): compute, copy `c AND output` by Toffoli gates, uncompute. -/
theorem lemma2_ctrl {A : ℕ → Prop} {m : ℕ} (P : List Asg) (hV : ∀ g ∈ P, g.Valid m)
    (hA : ∀ g ∈ P, g.In A) (c o : ℕ) (za oa : ℕ → ℕ)
    (hc : ¬ A c ∧ c < m) (hcz : ∀ j < o, c ≠ za j)
    (hza : ∀ j < o, ¬ A (za j) ∧ za j < m) (hoa : ∀ j < o, A (oa j) ∧ oa j < m)
    (hinj : ∀ j < o, ∀ k < o, za j = za k → j = k) (s : St) :
    (∀ g ∈ compileP P ++ copyGc c o za oa ++ (compileP P).reverse, g.Wf m) ∧
    (compileP P ++ copyGc c o za oa ++ (compileP P).reverse).length ≤ 8 * P.length + o ∧
    (∀ i, A i → runR (compileP P ++ copyGc c o za oa ++ (compileP P).reverse) s i = s i) ∧
    (∀ j < o, runR (compileP P ++ copyGc c o za oa ++ (compileP P).reverse) s (za j)
      = xor (s (za j)) (s c && runP P s (oa j))) ∧
    (∀ i, ¬ A i → (∀ j < o, i ≠ za j) →
      runR (compileP P ++ copyGc c o za oa ++ (compileP P).reverse) s i = s i) := by
  have hW := compileP_wf hV
  have hIn := compileP_in hA
  have hdis : ∀ j < o, ∀ k < o, za j ≠ oa k := fun j hj k hk h =>
    (hza j hj).1 (h ▸ (hoa k hk).1)
  have hΓ : ∀ g ∈ copyGc c o za oa, ¬ A g.tgt := by
    intro g hg
    simp only [copyGc, List.mem_map, List.mem_range] at hg
    obtain ⟨j, hj, rfl⟩ := hg
    exact (hza j hj).1
  obtain ⟨b1, b2⟩ := bennett_core (compileP P) (copyGc c o za oa) hW hIn hΓ s
  obtain ⟨c1, c2⟩ := copyGc_spec c o za oa hinj hdis hcz (runR (compileP P) s)
  have hs1 : runR (compileP P) s = runP P s := compileP_run hV s
  refine ⟨?_, ?_, b1, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_append, List.mem_reverse] at hg
    rcases hg with (hg | hg) | hg
    · exact hW g hg
    · simp only [copyGc, List.mem_map, List.mem_range] at hg
      obtain ⟨j, hj, rfl⟩ := hg
      refine ⟨hc.2, (hoa j hj).2, (hza j hj).2, ?_, hcz j hj, ?_⟩
      · intro h; exact hc.1 (h ▸ (hoa j hj).1)
      · intro h; exact (hza j hj).1 (by rw [← h]; exact (hoa j hj).1)
    · exact hW g hg
  · simp only [List.length_append, List.length_reverse, copyGc_length]
    have := compileP_length P
    omega
  · intro j hj
    rw [b2 _ (hza j hj).1, c1 j hj, runR_of_not hIn (hza j hj).1 s, runR_of_not hIn hc.1 s, hs1]
  · intro i hi hne
    rw [b2 i hi, c2 i hne, runR_of_not hIn hi s]

/-- Lemma 2(3): as (2), with the control negated. -/
theorem lemma2_anti {A : ℕ → Prop} {m : ℕ} (P : List Asg) (hV : ∀ g ∈ P, g.Valid m)
    (hA : ∀ g ∈ P, g.In A) (c o : ℕ) (za oa : ℕ → ℕ)
    (hc : ¬ A c ∧ c < m) (hcz : ∀ j < o, c ≠ za j)
    (hza : ∀ j < o, ¬ A (za j) ∧ za j < m) (hoa : ∀ j < o, A (oa j) ∧ oa j < m)
    (hinj : ∀ j < o, ∀ k < o, za j = za k → j = k) (s : St) :
    (∀ g ∈ compileP P ++ ([RG.not c] ++ copyGc c o za oa ++ [RG.not c]) ++ (compileP P).reverse,
      g.Wf m) ∧
    (compileP P ++ ([RG.not c] ++ copyGc c o za oa ++ [RG.not c]) ++ (compileP P).reverse).length
      ≤ 8 * P.length + o + 2 ∧
    (∀ i, A i → runR (compileP P ++ ([RG.not c] ++ copyGc c o za oa ++ [RG.not c]) ++
      (compileP P).reverse) s i = s i) ∧
    (∀ j < o, runR (compileP P ++ ([RG.not c] ++ copyGc c o za oa ++ [RG.not c]) ++
      (compileP P).reverse) s (za j) = xor (s (za j)) (!s c && runP P s (oa j))) ∧
    (∀ i, ¬ A i → (∀ j < o, i ≠ za j) →
      runR (compileP P ++ ([RG.not c] ++ copyGc c o za oa ++ [RG.not c]) ++
        (compileP P).reverse) s i = s i) := by
  have hW := compileP_wf hV
  have hIn := compileP_in hA
  have hdis : ∀ j < o, ∀ k < o, za j ≠ oa k := fun j hj k hk h =>
    (hza j hj).1 (h ▸ (hoa k hk).1)
  have hΓ : ∀ g ∈ [RG.not c] ++ copyGc c o za oa ++ [RG.not c], ¬ A g.tgt := by
    intro g hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with (rfl | hg) | rfl
    · exact hc.1
    · simp only [copyGc, List.mem_map, List.mem_range] at hg
      obtain ⟨j, hj, rfl⟩ := hg
      exact (hza j hj).1
    · exact hc.1
  obtain ⟨b1, b2⟩ := bennett_core (compileP P) ([RG.not c] ++ copyGc c o za oa ++ [RG.not c])
    hW hIn hΓ s
  have hs1 : runR (compileP P) s = runP P s := compileP_run hV s
  have hsc : runR (compileP P) s c = s c := runR_of_not hIn hc.1 s
  have hinner : ∀ i, runR ([RG.not c] ++ copyGc c o za oa ++ [RG.not c]) (runR (compileP P) s) i
      = RG.run (RG.not c) (runR (copyGc c o za oa) (RG.run (RG.not c) (runR (compileP P) s))) i := by
    intro i
    simp [runR_append, runR]
  refine ⟨?_, ?_, b1, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at hg
    rcases hg with (hg | (rfl | hg) | rfl) | hg
    · exact hW g hg
    · exact hc.2
    · simp only [copyGc, List.mem_map, List.mem_range] at hg
      obtain ⟨j, hj, rfl⟩ := hg
      refine ⟨hc.2, (hoa j hj).2, (hza j hj).2, ?_, hcz j hj, ?_⟩
      · intro h; exact hc.1 (h ▸ (hoa j hj).1)
      · intro h; exact (hza j hj).1 (by rw [← h]; exact (hoa j hj).1)
    · exact hc.2
    · exact hW g hg
  · simp only [List.length_append, List.length_reverse, copyGc_length, List.length_singleton]
    have := compileP_length P
    omega
  · intro j hj
    obtain ⟨c1, c2⟩ := copyGc_spec c o za oa hinj hdis hcz
      (RG.run (RG.not c) (runR (compileP P) s))
    rw [b2 _ (hza j hj).1, hinner, RG.run_of_ne (by simp [RG.tgt]; exact (hcz j hj).symm), c1 j hj]
    have hz : runR (compileP P) s (za j) = s (za j) := runR_of_not hIn (hza j hj).1 s
    have ho : runR (compileP P) s (oa j) = runP P s (oa j) := by rw [hs1]
    have hne : oa j ≠ c := fun h => hc.1 (h ▸ (hoa j hj).1)
    simp [RG.run, Function.update_apply, hz, hsc, hne, (hcz j hj).symm, ho]
  · intro i hi hne
    obtain ⟨c1, c2⟩ := copyGc_spec c o za oa hinj hdis hcz
      (RG.run (RG.not c) (runR (compileP P) s))
    rw [b2 i hi, hinner]
    have hz : runR (compileP P) s i = s i := runR_of_not hIn hi s
    by_cases hic : i = c
    · subst hic
      have h2 := c2 i (fun j hj => hcz j hj)
      rw [show (RG.not i).run (runR (copyGc i o za oa) ((RG.not i).run (runR (compileP P) s))) i
        = !runR (copyGc i o za oa) ((RG.not i).run (runR (compileP P) s)) i from by simp [RG.run], h2]
      simp [RG.run, hsc]
    · rw [RG.run_of_ne (by simp [RG.tgt]; exact hic), c2 i hne]
      simp [RG.run, Function.update_apply, hic, hz]

end U10C2
