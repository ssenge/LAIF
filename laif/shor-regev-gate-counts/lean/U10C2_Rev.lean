import Mathlib

/-!
# Reversible circuits and assignment programs

States are functions `ℕ → Bool` (the value of each bit address). A reversible circuit is a list of
`NOT`, `CNOT` and `Toffoli` gates. An assignment program is a list of assignments `W_t ⊕= g(...)` with a
function of at most two bits. Every assignment compiles to at most four reversible gates.
-/

namespace U10C2

/-- A state of the bit registers: the value of every bit address. -/
abbrev St := ℕ → Bool

/-- Reversible gates: `not t`, `cnot p t` (control `p`, target `t`), `tof p q t`. -/
inductive RG where
  | not (t : ℕ)
  | cnot (p t : ℕ)
  | tof (p q t : ℕ)

/-- Action of a gate on a state. -/
def RG.run : RG → St → St
  | .not t, s => Function.update s t (!s t)
  | .cnot p t, s => Function.update s t (xor (s t) (s p))
  | .tof p q t, s => Function.update s t (xor (s t) (s p && s q))

/-- The target bit of a gate. -/
def RG.tgt : RG → ℕ
  | .not t => t
  | .cnot _ t => t
  | .tof _ _ t => t

/-- All bits of the gate satisfy `A`. -/
def RG.In (A : ℕ → Prop) : RG → Prop
  | .not t => A t
  | .cnot p t => A p ∧ A t
  | .tof p q t => A p ∧ A q ∧ A t

/-- A gate acting on `m` bits: addresses below `m`, and controls and target pairwise distinct. -/
def RG.Wf (m : ℕ) : RG → Prop
  | .not t => t < m
  | .cnot p t => p < m ∧ t < m ∧ p ≠ t
  | .tof p q t => p < m ∧ q < m ∧ t < m ∧ p ≠ q ∧ p ≠ t ∧ q ≠ t

/-- Action of a reversible circuit (gates applied in list order). -/
def runR (c : List RG) (s : St) : St := c.foldl (fun s g => g.run s) s

@[simp] lemma runR_nil (s : St) : runR [] s = s := rfl
@[simp] lemma runR_cons (g : RG) (c : List RG) (s : St) : runR (g :: c) s = runR c (g.run s) := rfl
lemma runR_append (c d : List RG) (s : St) : runR (c ++ d) s = runR d (runR c s) := by
  simp [runR, List.foldl_append]

lemma RG.run_of_ne {g : RG} {s : St} {i : ℕ} (h : i ≠ g.tgt) : g.run s i = s i := by
  cases g <;> simp_all [RG.run, RG.tgt, Function.update_apply]

/-- Every gate of a well-formed circuit is an involution. -/
lemma RG.run_run {m : ℕ} {g : RG} (h : g.Wf m) (s : St) : g.run (g.run s) = s := by
  cases g with
  | not t => funext i; by_cases hi : i = t <;> simp [RG.run, Function.update_apply, hi]
  | cnot p t =>
    obtain ⟨_, _, hp⟩ := h
    funext i; by_cases hi : i = t <;> simp [RG.run, Function.update_apply, hi, hp]
  | tof p q t =>
    obtain ⟨_, _, _, _, hp, hq⟩ := h
    funext i; by_cases hi : i = t <;> simp [RG.run, Function.update_apply, hi, hp, hq]

/-- A well-formed circuit followed by its reverse is the identity: circuits are reversible. -/
lemma runR_reverse {m : ℕ} : ∀ (c : List RG), (∀ g ∈ c, g.Wf m) → ∀ s : St,
    runR c.reverse (runR c s) = s
  | [], _, s => rfl
  | g :: c, h, s => by
    simp only [List.reverse_cons, runR_append, runR_cons, runR_nil]
    rw [runR_reverse c (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))]
    exact RG.run_run (h g (List.mem_cons_self ..)) s

/-- A well-formed circuit is a bijection of the states. -/
theorem runR_bijective {m : ℕ} (c : List RG) (h : ∀ g ∈ c, g.Wf m) : Function.Bijective (runR c) := by
  refine ⟨fun a b hab => ?_, fun b => ⟨runR c.reverse b, ?_⟩⟩
  · have := congrArg (runR c.reverse) hab
    rwa [runR_reverse c h, runR_reverse c h] at this
  · have h' : ∀ g ∈ c.reverse, g.Wf m := fun g hg => h g (List.mem_reverse.1 hg)
    have := runR_reverse c.reverse h' b
    simpa using this

lemma runR_of_forall_tgt {c : List RG} {i : ℕ} (h : ∀ g ∈ c, g.tgt ≠ i) (s : St) :
    runR c s i = s i := by
  induction c generalizing s with
  | nil => rfl
  | cons g c ih =>
    simp only [runR_cons]
    rw [ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))]
    exact RG.run_of_ne (fun e => h g (List.mem_cons_self ..) e.symm)

lemma RG.run_agree {A : ℕ → Prop} {g : RG} (hg : g.In A) {s1 s2 : St}
    (h : ∀ i, A i → s1 i = s2 i) : ∀ i, A i → g.run s1 i = g.run s2 i := by
  intro i hi
  cases g with
  | not t =>
    by_cases hit : i = t <;> simp [RG.run, Function.update_apply, hit, h t hg]
    exact h i hi
  | cnot p t =>
    by_cases hit : i = t <;> simp [RG.run, Function.update_apply, hit, h t hg.2, h p hg.1]
    exact h i hi
  | tof p q t =>
    by_cases hit : i = t <;> simp [RG.run, Function.update_apply, hit, h t hg.2.2, h p hg.1, h q hg.2.1]
    exact h i hi

/-- Circuits supported on `A` act identically on states that agree on `A`. -/
lemma runR_agree {A : ℕ → Prop} : ∀ {c : List RG}, (∀ g ∈ c, g.In A) → ∀ {s1 s2 : St},
    (∀ i, A i → s1 i = s2 i) → ∀ i, A i → runR c s1 i = runR c s2 i
  | [], _, _, _, h => h
  | g :: c, hc, s1, s2, h => by
    simp only [runR_cons]
    exact runR_agree (fun g' hg' => hc g' (List.mem_cons_of_mem _ hg'))
      (RG.run_agree (hc g (List.mem_cons_self ..)) h)

/-- Circuits supported on `A` do not change bits outside `A`. -/
lemma runR_of_not {A : ℕ → Prop} {c : List RG} (hc : ∀ g ∈ c, g.In A) {i : ℕ} (hi : ¬ A i) (s : St) :
    runR c s i = s i := by
  apply runR_of_forall_tgt
  intro g hg e
  apply hi
  have := hc g hg
  cases g <;> simp_all [RG.In, RG.tgt]

/-! ### Assignment programs -/

/-- An assignment: `const t b` xors the constant `b` into bit `t`; `un t a f` xors `f (bit a)`;
`bin t a b f` xors `f (bit a) (bit b)`. -/
inductive Asg where
  | const (t : ℕ) (b : Bool)
  | un (t a : ℕ) (f : Bool → Bool)
  | bin (t a b : ℕ) (f : Bool → Bool → Bool)

/-- Action of an assignment. -/
def Asg.run : Asg → St → St
  | .const t b, s => Function.update s t (xor (s t) b)
  | .un t a f, s => Function.update s t (xor (s t) (f (s a)))
  | .bin t a b f, s => Function.update s t (xor (s t) (f (s a) (s b)))

/-- The target of an assignment. -/
def Asg.tgt : Asg → ℕ
  | .const t _ => t
  | .un t _ _ => t
  | .bin t _ _ _ => t

/-- All bits of the assignment satisfy `A`. -/
def Asg.In (A : ℕ → Prop) : Asg → Prop
  | .const t _ => A t
  | .un t a _ => A t ∧ A a
  | .bin t a b _ => A t ∧ A a ∧ A b

/-- Well-formedness of an assignment on `m` bits. -/
def Asg.Valid (m : ℕ) : Asg → Prop
  | .const t _ => t < m
  | .un t a _ => t < m ∧ a < m ∧ a ≠ t
  | .bin t a b _ => t < m ∧ a < m ∧ b < m ∧ a ≠ t ∧ b ≠ t

/-- Action of an assignment program. -/
def runP (P : List Asg) (s : St) : St := P.foldl (fun s g => g.run s) s

@[simp] lemma runP_nil (s : St) : runP [] s = s := rfl
@[simp] lemma runP_cons (g : Asg) (P : List Asg) (s : St) : runP (g :: P) s = runP P (g.run s) := rfl
lemma runP_append (P Q : List Asg) (s : St) : runP (P ++ Q) s = runP Q (runP P s) := by
  simp [runP, List.foldl_append]

lemma Asg.run_of_ne {g : Asg} {s : St} {i : ℕ} (h : i ≠ g.tgt) : g.run s i = s i := by
  cases g <;> simp_all [Asg.run, Asg.tgt, Function.update_apply]

lemma runP_of_lt {P : List Asg} {n : ℕ} (h : ∀ g ∈ P, n ≤ g.tgt) {i : ℕ} (hi : i < n) (s : St) :
    runP P s i = s i := by
  induction P generalizing s with
  | nil => rfl
  | cons g P ih =>
    simp only [runP_cons]
    rw [ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))]
    exact Asg.run_of_ne (by have := h g (List.mem_cons_self ..); omega)

/-- Algebraic normal form of a function of two bits. -/
lemma anf2 (f : Bool → Bool → Bool) (x y : Bool) :
    f x y = xor (xor (xor (f false false) (xor (f false false) (f true false) && x))
      (xor (f false false) (f false true) && y))
      (xor (xor (f false false) (f true false)) (xor (f false true) (f true true)) && (x && y)) := by
  have e : ∀ x y, f x y = bif x then (bif y then f true true else f true false)
      else (bif y then f false true else f false false) := by
    intro x y; cases x <;> cases y <;> rfl
  rw [e x y]
  generalize f true true = p11
  generalize f true false = p10
  generalize f false true = p01
  generalize f false false = p00
  revert p11 p10 p01 p00 x y
  decide

/-- Reversible gates for `t ⊕= f (bit a)`. -/
def compileUn (t a : ℕ) (f : Bool → Bool) : List RG :=
  (if xor (f false) (f true) then [.cnot a t] else []) ++ (if f false then [.not t] else [])

/-- Reversible gates for `t ⊕= f (bit a) (bit b)` with `a ≠ b`. -/
def compileBin (t a b : ℕ) (f : Bool → Bool → Bool) : List RG :=
  (if xor (xor (f false false) (f true false)) (xor (f false true) (f true true)) then [.tof a b t] else []) ++
  (if xor (f false false) (f true false) then [.cnot a t] else []) ++
  (if xor (f false false) (f false true) then [.cnot b t] else []) ++
  (if f false false then [.not t] else [])

/-- Reversible gates for one assignment. -/
def compileAsg : Asg → List RG
  | .const t b => if b then [.not t] else []
  | .un t a f => compileUn t a f
  | .bin t a b f => if a = b then compileUn t a (fun x => f x x) else compileBin t a b f

lemma compileAsg_length (g : Asg) : (compileAsg g).length ≤ 4 := by
  cases g <;> simp only [compileAsg, compileUn, compileBin] <;> split_ifs <;> simp

lemma compileAsg_wf {m : ℕ} {g : Asg} (h : g.Valid m) : ∀ r ∈ compileAsg g, r.Wf m := by
  cases g <;> simp only [compileAsg, compileUn, compileBin] <;> split_ifs <;>
    simp_all [RG.Wf, Asg.Valid]

lemma compileAsg_in {A : ℕ → Prop} {g : Asg} (h : g.In A) : ∀ r ∈ compileAsg g, r.In A := by
  cases g <;> simp only [compileAsg, compileUn, compileBin] <;> split_ifs <;>
    simp_all [RG.In, Asg.In]

lemma compileUn_run {t a : ℕ} (ha : a ≠ t) (f : Bool → Bool) (s : St) :
    runR (compileUn t a f) s = Function.update s t (xor (s t) (f (s a))) := by
  funext i
  by_cases hit : i = t <;>
  cases hf0 : f false <;> cases hf1 : f true <;> cases hsa : s a <;>
    simp_all [compileUn, runR, RG.run, Function.update_apply]

lemma compileAsg_run {m : ℕ} {g : Asg} (h : g.Valid m) (s : St) : runR (compileAsg g) s = g.run s := by
  cases g with
  | const t b => cases b <;> simp [compileAsg, runR, RG.run, Asg.run]
  | un t a f =>
    obtain ⟨_, _, ha⟩ := h
    exact compileUn_run ha f s
  | bin t a b f =>
    obtain ⟨_, _, _, ha, hb⟩ := h
    by_cases hab : a = b
    · subst hab
      simp only [compileAsg, if_true]
      rw [compileUn_run ha]
      rfl
    · simp only [compileAsg, hab, if_false]
      funext i
      have := anf2 f (s a) (s b)
      by_cases hit : i = t <;>
      cases hf00 : f false false <;> cases hf10 : f true false <;> cases hf01 : f false true <;>
      cases hf11 : f true true <;> cases hsa : s a <;> cases hsb : s b <;>
        simp_all [compileBin, runR, RG.run, Asg.run, Function.update_apply]

/-- Compile a program. -/
def compileP (P : List Asg) : List RG := P.flatMap compileAsg

lemma compileP_run {m : ℕ} : ∀ {P : List Asg}, (∀ g ∈ P, g.Valid m) → ∀ s : St,
    runR (compileP P) s = runP P s
  | [], _, _ => rfl
  | g :: P, h, s => by
    simp only [compileP, List.flatMap_cons, runR_append, runP_cons] at *
    rw [compileAsg_run (h g (List.mem_cons_self ..))]
    exact compileP_run (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')) _

lemma compileP_length : ∀ P : List Asg, (compileP P).length ≤ 4 * P.length
  | [] => by simp [compileP]
  | g :: P => by
    have := compileP_length P
    have h2 := compileAsg_length g
    simp only [compileP, List.flatMap_cons, List.length_append, List.length_cons] at *
    omega

lemma compileP_wf {m : ℕ} {P : List Asg} (h : ∀ g ∈ P, g.Valid m) : ∀ r ∈ compileP P, r.Wf m := by
  intro r hr
  simp only [compileP, List.mem_flatMap] at hr
  obtain ⟨g, hg, hr⟩ := hr
  exact compileAsg_wf (h g hg) r hr

lemma compileP_in {A : ℕ → Prop} {P : List Asg} (h : ∀ g ∈ P, g.In A) : ∀ r ∈ compileP P, r.In A := by
  intro r hr
  simp only [compileP, List.mem_flatMap] at hr
  obtain ⟨g, hg, hr⟩ := hr
  exact compileAsg_in (h g hg) r hr

end U10C2
