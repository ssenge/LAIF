import Mathlib

/-!
# Gates on an unbounded bit memory

Gates addressed by natural numbers acting on `ℕ → Bool`. A program that writes a value into
a zero cell by exclusive or, together with frame and reversibility lemmas.
-/

namespace U04W1

/-- Gates addressed by natural numbers. -/
inductive AG
  | x (a : ℕ)
  | cnot (a b : ℕ)
  | toff (a b c : ℕ)

abbrev Mem := ℕ → Bool

/-- Action of one gate on the memory. -/
def AG.apply : AG → Mem → Mem
  | .x a, s => fun j => if j = a then !s j else s j
  | .cnot a b, s => fun j => if j = b then xor (s j) (s a) else s j
  | .toff a b c, s => fun j => if j = c then xor (s j) (s a && s b) else s j

/-- Distinctness of the addresses of a gate. -/
def AG.valid : AG → Prop
  | .x _ => True
  | .cnot a b => a ≠ b
  | .toff a b c => a ≠ b ∧ a ≠ c ∧ b ≠ c

/-- Addresses mentioned by a gate. -/
def AG.addrs : AG → List ℕ
  | .x a => [a]
  | .cnot a b => [a, b]
  | .toff a b c => [a, b, c]

/-- Run a list of gates from left to right. -/
def runA (L : List AG) (s : Mem) : Mem := L.foldl (fun t g => g.apply t) s

theorem runA_nil (s : Mem) : runA [] s = s := rfl

theorem runA_cons (g : AG) (L : List AG) (s : Mem) : runA (g :: L) s = runA L (g.apply s) := rfl

theorem runA_append (L M : List AG) (s : Mem) : runA (L ++ M) s = runA M (runA L s) := by
  unfold runA; rw [List.foldl_append]

theorem runA_single (g : AG) (s : Mem) : runA [g] s = g.apply s := rfl

theorem AG.apply_apply (g : AG) (hg : g.valid) (s : Mem) : g.apply (g.apply s) = s := by
  cases g with
  | x a => funext j; by_cases h : j = a <;> simp [AG.apply, h]
  | cnot a b =>
    funext j
    by_cases h : j = b
    · subst h; simp [AG.apply, show a ≠ j from hg]
    · simp [AG.apply, h]
  | toff a b c =>
    obtain ⟨h1, h2, h3⟩ := hg
    funext j
    by_cases h : j = c
    · subst h; simp [AG.apply, h2, h3]
    · simp [AG.apply, h]

/-- Running the reverse undoes a program of valid gates. -/
theorem runA_reverse (L : List AG) (hL : ∀ g ∈ L, g.valid) (s : Mem) :
    runA L.reverse (runA L s) = s := by
  induction L generalizing s with
  | nil => rfl
  | cons g L ih =>
    rw [List.reverse_cons, runA_append, runA_cons g L s,
      ih (fun h hh => hL h (List.mem_cons_of_mem _ hh))]
    show g.apply (g.apply s) = s
    exact g.apply_apply (hL g (List.mem_cons_self ..)) s

/-- Cells that no gate of the program mentions are unchanged by it, and do not influence the rest. -/
theorem runA_frame (P : ℕ → Prop) [DecidablePred P] (v : Mem) (L : List AG)
    (hL : ∀ g ∈ L, ∀ a ∈ g.addrs, ¬ P a) (s : Mem) :
    runA L (fun m => if P m then v m else s m) = fun m => if P m then v m else runA L s m := by
  induction L generalizing s with
  | nil => rfl
  | cons g L ih =>
    rw [runA_cons, runA_cons]
    have hg := hL g (List.mem_cons_self ..)
    have key : g.apply (fun m => if P m then v m else s m)
        = fun m => if P m then v m else g.apply s m := by
      cases g with
      | x a =>
        have ha : ¬ P a := hg a (by simp [AG.addrs])
        funext j
        by_cases hj : j = a
        · subst hj; simp [AG.apply, ha]
        · simp [AG.apply, hj]
      | cnot a b =>
        have ha : ¬ P a := hg a (by simp [AG.addrs])
        have hb : ¬ P b := hg b (by simp [AG.addrs])
        funext j
        by_cases hj : j = b
        · subst hj; simp [AG.apply, ha, hb]
        · simp [AG.apply, hj]
      | toff a b c =>
        have ha : ¬ P a := hg a (by simp [AG.addrs])
        have hb : ¬ P b := hg b (by simp [AG.addrs])
        have hc : ¬ P c := hg c (by simp [AG.addrs])
        funext j
        by_cases hj : j = c
        · subst hj; simp [AG.apply, ha, hb, hc]
        · simp [AG.apply, hj]
    rw [key]
    exact ih (fun h hh => hL h (List.mem_cons_of_mem _ hh)) _

/-- A program that exclusive-ors the value `val` into the cell `t`. -/
def XorInto (L : List AG) (t : ℕ) (val : Mem → Bool) : Prop :=
  ∀ s, runA L s = fun m => if m = t then xor (s m) (val s) else s m

theorem XorInto.congr {L : List AG} {t : ℕ} {v w : Mem → Bool} (h : XorInto L t v)
    (e : ∀ s, v s = w s) : XorInto L t w := by
  intro s; rw [h s]; simp [e]

theorem XorInto.nil (t : ℕ) : XorInto [] t (fun _ => false) := by
  intro s; funext m; simp [runA_nil]

theorem XorInto.x (t : ℕ) : XorInto [AG.x t] t (fun _ => true) := by
  intro s; funext m
  by_cases h : m = t <;> simp [runA_single, AG.apply, h]

theorem XorInto.cnot {p t : ℕ} (h : p ≠ t) : XorInto [AG.cnot p t] t (fun s => s p) := by
  intro s; rfl

theorem XorInto.toff {p q t : ℕ} : XorInto [AG.toff p q t] t (fun s => s p && s q) := by
  intro s; rfl

theorem XorInto.opt {L : List AG} {t : ℕ} {v : Mem → Bool} (c : Bool) (h : XorInto L t v) :
    XorInto (if c = true then L else []) t (fun s => c && v s) := by
  cases c
  · simpa using (XorInto.nil t)
  · simpa using h

/-- Two programs writing into the same cell compose, if the second does not read it. -/
theorem XorInto.append {L M : List AG} {t : ℕ} {v w : Mem → Bool} (h1 : XorInto L t v)
    (h2 : XorInto M t w) (hw : ∀ s s', (∀ m, m ≠ t → s m = s' m) → w s = w s') :
    XorInto (L ++ M) t (fun s => xor (v s) (w s)) := by
  intro s
  rw [runA_append, h2, h1]
  funext m
  have : w (fun m => if m = t then xor (s m) (v s) else s m) = w s :=
    hw _ _ (fun m hm => by simp [hm])
  by_cases hm : m = t
  · subst hm; simp [this, Bool.xor_assoc]
  · simp [hm]

/-- Programs on a vector of cells `b, ..., b + N - 1`, one program per cell. -/
theorem run_vec (b N : ℕ) (g : ℕ → List AG) (v : ℕ → Mem → Bool)
    (hv : ∀ j s s', (∀ m, (m < b ∨ b + N ≤ m ∨ m = b + j) → s m = s' m) → v j s = v j s')
    (hg : ∀ j, j < N → XorInto (g j) (b + j) (v j)) :
    ∀ k, k ≤ N → ∀ s, runA ((List.range k).flatMap g) s =
      fun m => if b ≤ m ∧ m < b + k then xor (s m) (v (m - b) s) else s m := by
  intro k
  induction k with
  | zero => intro _ s; funext m; simp [runA_nil]
  | succ k ih =>
    intro hk s
    rw [List.range_succ, List.flatMap_append, runA_append, ih (by omega) s]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hg k (by omega)]
    have : v k (fun m => if b ≤ m ∧ m < b + k then xor (s m) (v (m - b) s) else s m) = v k s :=
      hv _ _ _ (fun m hm => by
        have : ¬ (b ≤ m ∧ m < b + k) := by omega
        simp [this])
    funext m
    rw [this]
    by_cases h1 : m = b + k
    · subst h1; simp
    · by_cases h2 : b ≤ m ∧ m < b + k
      · have : b ≤ m ∧ m < b + (k + 1) := by omega
        simp [h1, h2, this]
      · have : ¬ (b ≤ m ∧ m < b + (k + 1)) := by omega
        simp [h1, h2, this]

end U04W1
